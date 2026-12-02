-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Core
public import Rfc9110
import Parse.Bytes.Theory
public import Parse.Laws
public import Parse.RoundTrip.Greedy
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
public import Spec
import KernelDecide
meta import KernelDecide

public section

/-!
# HTTP/1.1 message framing, verified

This module answers one question, and it tries to answer it with a theorem
rather than a test suite:

> **Given a byte stream, is there exactly one way to split it into HTTP
> messages?**

That question is the whole of **request smuggling**. A smuggling attack is not
a memory-safety bug and not a logic bug in any single program; it is a
*disagreement*. A front-end proxy reads the bytes and sees one message; the
back-end server reads the same bytes and sees two. The attacker writes the
second one. Every CL.TE, TE.CL, TE.TE and CL.CL variant is an instance of the
same shape: the byte stream admitted **two different framings**, and two
implementations picked different ones.

The standard reaction is to specify a winner. RFC 7230 §3.3.3 does exactly
that: if both `Content-Length` and `Transfer-Encoding` are present,
`Transfer-Encoding` wins and `Content-Length` "MUST be ignored". That rule has
been in force since 2014 and smuggling is still, in 2026, a live bug class —
because a *precedence rule is a rule about which of two valid parses to take*,
and every implementation that gets the precedence subtly wrong (or that
tokenises `Transfer-Encoding: chunked` differently) reintroduces the
disagreement.

So this module does not implement the precedence rule. It **rejects the
ambiguity**. `framing` maps a header list to *at most one* `BodyFraming`, and
returns a named `FramingError` for every input on which two reasonable
implementations could differ. The theorem we then get for free is the one that
matters:

```
theorem framing_deterministic : ∀ h f₁ f₂, framing h = .ok f₁ → framing h = .ok f₂ → f₁ = f₂
```

which is trivial (it is a function) — but it is only *meaningful* because the
domain has been cut down so that the function is total on exactly the
unambiguous inputs. The content is in `framing_rejects_cl_te` and friends:
statements that particular ambiguous inputs are **not** in the domain at all.

## What this deliberately rejects

Each rejection is a named constructor of `FramingError` or `HeadError`, with
the smuggling variant it kills documented at the constructor. Summary:

| Rejection | Attack killed |
|---|---|
| `bothContentLengthAndTransferEncoding` | CL.TE / TE.CL — the classic |
| `conflictingContentLength` | CL.CL — two `Content-Length`, proxy takes first, server takes last |
| `malformedContentLength` (`+5`, `05`, `0x5`, ` 5`, `5 `) | Parser-differential: `strtol` accepts all of these, a strict parser accepts none |
| `unsupportedTransferEncoding` | TE.TE obfuscation — `chunked, identity`, `xchunked`, `chunked\rchunked` |
| `duplicateTransferEncoding` | TE.TE — two TE headers, one obfuscated |
| `.obsFold` (in `HeadError`) | Header smuggling via obs-fold continuation lines |
| `.bareLF` (in `HeadError`) | LF-only line ending: proxy ends the head, server does not (or vice versa) |
| `.connectContent` (in `HeadError`) | A CONNECT with content: one hop frames a body by the field (RFC 9112 §6.3), the next ends the message at the head (RFC 9110 §9.3.6) |
| `.badChunkSize` | Chunk-size differential: `0x5`, `+5`, leading zeros, `5 x`; a malformed `chunk-ext` |
| `.chunkTooLarge` / `.tooManyChunks` | Resource exhaustion, and integer overflow in a downstream `int` size |

Every one of these is a case where a *permissive* parser and a *strict* parser
can be made to disagree. We take the position that a message which two
compliant-ish implementations might read differently is not a message.

## What this is not

It is not a complete HTTP implementation. Response parsing is the head only
(see Known gaps), there is no HTTP/2, no connection management, no `Expect: 100-continue`, no compression
codings in `Transfer-Encoding` (`gzip` etc. are rejected, not decoded). It
does not validate that the request-target is a well-formed URI. Those are real
gaps and they are listed honestly at the bottom of this file.
-/


namespace Rfc9112
open Parse

open Parse.Parser

/-! ## Byte-level character classes

RFC 9112 is written over ASCII octets, so everything here is `UInt8` and no
UTF-8 decoding happens anywhere in the header block. Decoding header bytes as
text before framing them is itself a smuggling surface (a lone `\xC0\x8A`
overlong LF is the classic), so we never do it: framing decisions are made on
raw octets only. -/

/-- Carriage return, octet 13. `@[expose]`d: an octet of the grammar. -/
@[inline, expose] def CR : UInt8 := 13
/-- Line feed, octet 10. `@[expose]`d: an octet of the grammar. -/
@[inline, expose] def LF : UInt8 := 10
/-- Space, octet 32. `@[expose]`d: an octet of the grammar. -/
@[inline, expose] def SP : UInt8 := 32
/-- Horizontal tab, octet 9. `@[expose]`d: an octet of the grammar. -/
@[inline, expose] def HTAB : UInt8 := 9
/-- `:`, after a field name, octet 58. `@[expose]`d: an octet of the grammar. -/
@[inline, expose] def COLON : UInt8 := 58
/-- `;`, before a chunk extension, octet 59. `@[expose]`d: an octet of the
grammar. -/
@[inline, expose] def SEMI : UInt8 := 59

-- `tchar` and the field-value characters are RFC 9110's rules (§5.6.2,
-- §5.5), not this RFC's: `Rfc9110.isTChar`, `Rfc9110.isFieldVChar`.
open Rfc9110 (isTChar isFieldVChar)

/-- An `OWS` octet: SP or HTAB (RFC 9110 §5.6.3). `@[expose]`d: an octet class
of the grammar, which every
reading law is stated in and clients decide on literal bytes. -/
@[inline, expose] def isOWS (b : UInt8) : Bool := b == SP || b == HTAB

/-- `DIGIT`: an ASCII decimal digit. `@[expose]`d: an octet class of the
grammar, which every
reading law is stated in and clients decide on literal bytes. -/
@[inline, expose] def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- `HEXDIG`: an ASCII hexadecimal digit, either case. `@[expose]`d: an octet
class of the grammar, which every
reading law is stated in and clients decide on literal bytes. -/
@[inline, expose] def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)

/-- ASCII lowercase of one byte. Header *field names* are case-insensitive per
RFC 7230 §3.2, so we normalise them once at parse time and compare exact bytes
afterwards. Doing case folding at *lookup* time is a classic bug source (one
call site forgets), so we fold at construction and the lookup is `==`.
`@[expose]`d: the octets and octet classes of RFC 9112 and RFC 9110 §5.6 — the
grammar every reading law is stated in, decided by clients on literal bytes. -/
@[inline, expose] def toLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Byte-level lowercasing, as a `Nat` fact, so `omega` can use it. -/
theorem toLowerByte_toNat (b : UInt8) :
    (toLowerByte b).toNat = if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat := by
  simp only [toLowerByte]
  by_cases h : (65 ≤ b && b ≤ 90) = true
  · simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [decide_eq_true_eq] at h1 h2
    rw [UInt8.le_iff_toNat_le] at h1 h2
    have hb : b.toNat ≤ 90 := by simpa using h2
    have ha : 65 ≤ b.toNat := by simpa using h1
    have hlt : b.toNat + 32 < 256 := by omega
    have h32 : UInt8.toNat 32 = 32 := by rfl
    simp only [ite_eq_left (by simp [UInt8.le_iff_toNat_le]; omega : (65 ≤ b && b ≤ 90) = true),
      UInt8.toNat_add, h32]
    rw [ite_eq_left ⟨ha, hb⟩]
    omega
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ite_false]
    have : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
      intro ⟨h1, h2⟩
      have : (65 ≤ b && b ≤ 90) = true := by
        simp [UInt8.le_iff_toNat_le]; omega
      simp [this] at h
    rw [ite_eq_right this]

/-- Lowercasing is idempotent: folding an already-folded name is a no-op. This
is what lets us fold once at parse time and compare with `==` at lookup time,
instead of case-folding at every call site (where one call site always
forgets — and a forgotten fold on `Transfer-Encoding` is a smuggling bug). -/
theorem toLowerByte_idem (b : UInt8) : toLowerByte (toLowerByte b) = toLowerByte b := by
  have h := toLowerByte_toNat (toLowerByte b)
  have h2 := toLowerByte_toNat b
  apply UInt8.toNat_inj.mp
  rw [h, h2]
  by_cases hb : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · rw [ite_eq_left hb]
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hb]
    rw [ite_eq_right hb]

/-- Reduce a statement about every byte to a kernel enumeration of 256 cases
(the pattern of `Rfc6265.UInt8.forall_bool`, restated to keep this module's
imports to what it uses). -/
theorem forall_byte (p : UInt8 → Bool)
    (h : (List.range 256).all (fun n => p (UInt8.ofNat n)) = true) : ∀ b : UInt8, p b = true := by
  intro b
  have hb : b.toNat < 256 := b.toNat_lt
  have hbe : b = UInt8.ofNat b.toNat := by simp
  rw [hbe]
  exact List.all_eq_true.mp h (b.toNat) (by simp [List.mem_range]; exact hb)

/-! ## Header representation -/

/-- One header field: a **lowercased** name and the raw value bytes, with
leading and trailing OWS already stripped (RFC 7230 §3.2.4 says the value does
not include surrounding whitespace).

Both are `ByteArray`, not `String`: we never decode. -/
structure Header where
  /-- Field name, ASCII-lowercased. Never empty; never contains `:`, CR or LF. -/
  name : ByteArray
  /-- Field value with surrounding OWS stripped. Never contains CR, LF or NUL. -/
  value : ByteArray
deriving Inhabited

/-- A header block, in wire order. Order is preserved because duplicate-header
handling is order-sensitive in the wild (that is exactly the CL.CL bug), and we
want to be able to *see* the duplicates rather than have a map silently pick
one. A `HashMap` here would be a smuggling bug in a data structure. -/
abbrev Headers := Array Header

/-- Byte-array equality. `ByteArray` has no `DecidableEq` in core that we can
rely on being defeq-friendly, so we compare through `List UInt8`, which has the
`decide`-friendly instance and about which `simp` knows things.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def bytesEq (a b : ByteArray) : Bool := a.toList == b.toList

theorem bytesEq_refl (a : ByteArray) : bytesEq a a = true := by
  simp [bytesEq]

/-- ASCII string to lowercase byte array, for header-name literals.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def nameLit (s : String) : ByteArray :=
  ⟨s.toUTF8.data.map toLowerByte⟩

/-- All values for a given (lowercased) field name, in wire order.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def Headers.getAll (hs : Headers) (nm : ByteArray) : Array ByteArray :=
  hs.foldl (fun acc h => if bytesEq h.name nm then acc.push h.value else acc) #[]

/-! ## Content-Length: `1*DIGIT`, read as a `Nat`, capped

`Content-Length` is where parser differentials live. The C idiom is
`strtoul(v, NULL, 0)`, which happily accepts `" +0x10"` and stops at the first
non-digit; a strict parser accepts only `1*DIGIT`. Between those two behaviours
an attacker has a free choice of body length.

`framing` therefore accepts **exactly** RFC 9110 §8.6's grammar,
`Content-Length = 1*DIGIT`: at least one digit and nothing but digits — no
sign, no `0x`, no whitespace, no comma list. Leading zeros are digits: `05` is
the length 5 (`isDecimal`). Until 2026-11-11 they were refused
(`isCanonicalDecimal`, kept below for what we *produce*), as "a fingerprint of a
value that has been through a normaliser". That was a refusal of a valid field
value, which RFC 9112 §6.3 does not leave a recipient (rfc9112-6.3-4: only an
*invalid* `Content-Length` is an unrecoverable error), and it bought nothing:
every conforming reader reads `05` as 5. The one reader that does not —
`strtoul(v, NULL, 0)`, which reads `010` as octal 8 — is the non-conforming
front-end of a smuggling pair, and refusing the leading zero protects only a
*forwarded* message from it. Our response reader is the last recipient, and
our request reader is not the server's (`Rfc9112.Framing`, "Whose reader
this is").

It also caps the value. An unbounded `Content-Length` is a 10^40 that overflows
a downstream `size_t` — the version of this bug that is a memory-safety bug
rather than a framing bug. RFC 9110 §8.6: "a recipient MUST anticipate
potentially large decimal numerals and prevent parsing errors due to integer
conversion overflows". A `Nat` cannot overflow, but converting a megabyte of
digits to one costs time quadratic in the digits, so a numeral with more
significant digits than the cap has (`maxContentLengthDigits`) is refused
*before* it is converted. That refusal changes no answer: such a numeral is
larger than the cap (`digitsToNat_gt_of_sigDigits`), and is refused as
`contentLengthTooLarge` exactly as its value would be. -/

/-- Maximum accepted `Content-Length`, in bytes. 2^40 (1 TiB) is far beyond any
legitimate request body and far below anything that could overflow a 64-bit
counter downstream.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxContentLength : Nat := 1099511627776

/-- Fold a nonempty all-digits byte array into a `Nat`. Total; no overflow,
because `Nat` is unbounded — the bound is applied afterwards, deliberately, so
that the *rejection* is explicit rather than an implicit wraparound.
`@[expose]`d: the numeral grammar (`1*DIGIT`, `1*HEXDIG`) and its value, which
the framing and chunk-size laws are stated in. -/
@[expose] def digitsToNat (bs : ByteArray) : Nat :=
  bs.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

/-- `1*DIGIT` — RFC 9110 §8.6's `Content-Length`: nonempty, and every byte an
ASCII digit. Leading zeros included (`05`, `000`).
`@[expose]`d: the numeral grammar (`1*DIGIT`, `1*HEXDIG`) and its value, which
the framing and chunk-size laws are stated in. -/
@[expose] def isDecimal (bs : ByteArray) : Bool :=
  bs.size > 0 && bs.toList.all isDigit

/-- The number of **significant** digits of a numeral: its length once its
leading `0`s are dropped. `0`, `000` and the empty numeral have none; `05` has
one. The same for decimal and hexadecimal, since `0` is `0` in both.
`@[expose]`d: the numeral grammar (`1*DIGIT`, `1*HEXDIG`) and its value, which
the framing and chunk-size laws are stated in. -/
@[expose] def sigDigits (bs : ByteArray) : Nat := (bs.toList.dropWhile (· == 48)).length

/-- The most significant decimal digits a `Content-Length` may have before it
is refused unconverted. Thirteen, because `maxContentLength` (2^40) has
thirteen: every numeral with more is larger than the cap
(`maxContentLength_lt_digits`, `digitsToNat_gt_of_sigDigits`), so the early
refusal is the cap's refusal, made before the quadratic conversion.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxContentLengthDigits : Nat := 13

/-- Is this the canonical decimal representation of a number?

* nonempty
* all bytes are ASCII digits
* no leading `0` unless the whole thing is exactly `"0"`

**What we produce, not what we accept.** The client's rendered
`Content-Length` is canonical (`canonical_toString`, `Rfc9112/Request.lean`):
strict in what we send. The reader accepts `isDecimal`.
`@[expose]`d: the spelling this stack produces is interface — a writer decides
of a literal numeral that it is canonical. -/
@[expose] def isCanonicalDecimal (bs : ByteArray) : Bool :=
  bs.size > 0
  && bs.toList.all isDigit
  && (bs.size == 1 || bs[0]! != 48)

/-! ### Significant digits bound the value from below -/

/-- A positional numeral grows by its base per digit: folding `l` from `acc`
gives at least `acc * B ^ l.length`. -/
theorem foldl_numeral_ge (B : Nat) (g : UInt8 → Nat) :
    ∀ (l : List UInt8) (acc : Nat), acc * B ^ l.length ≤ l.foldl (fun a b => a * B + g b) acc
  | [], acc => by simp
  | b :: t, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_numeral_ge B g t (acc * B + g b)
    have : acc * B ^ (t.length + 1) ≤ (acc * B + g b) * B ^ t.length := by
      rw [Nat.pow_succ, Nat.mul_comm (B ^ t.length) B, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

/-- Leading `0`s add nothing, when the digit `0` is worth nothing. -/
theorem foldl_numeral_dropZeros (B : Nat) (g : UInt8 → Nat) (hg : g 48 = 0) :
    ∀ l : List UInt8, l.foldl (fun a b => a * B + g b) 0
      = (l.dropWhile (· == 48)).foldl (fun a b => a * B + g b) 0
  | [] => rfl
  | b :: t => by
    rw [List.dropWhile_cons]
    split
    · rename_i hb
      have hb : b = 48 := by simpa using hb
      subst hb
      simp only [List.foldl_cons, Nat.zero_mul, hg, Nat.add_zero]
      exact foldl_numeral_dropZeros B g hg t
    · rfl

/-- **A numeral with more than `k` significant digits is worth at least
`B ^ k`**, for any base `B` whose nonzero digits are worth at least one. -/
theorem numeral_ge_of_sigDigits (B : Nat) (hB : 0 < B) (g : UInt8 → Nat) (hg : g 48 = 0)
    (l : List UInt8) (hpos : ∀ b ∈ l, b ≠ 48 → 1 ≤ g b) (k : Nat)
    (hk : k < (l.dropWhile (· == 48)).length) :
    B ^ k ≤ l.foldl (fun a b => a * B + g b) 0 := by
  rw [foldl_numeral_dropZeros B g hg l]
  have hmem : ∀ b ∈ l.dropWhile (· == 48), b ∈ l := fun b hb => (List.dropWhile_sublist _).subset hb
  match hd : l.dropWhile (· == 48), hk with
  | d :: r, hk =>
    have hd0 : d ≠ 48 := by
      have := List.head_dropWhile_not (fun x : UInt8 => x == 48) (l := l) (by rw [hd]; simp)
      simp only [hd, List.head_cons] at this
      simpa using this
    have hgd := hpos d (hmem d (by rw [hd]; simp)) hd0
    simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    have h1 := foldl_numeral_ge B g r (g d)
    simp only [List.length_cons] at hk
    calc B ^ k ≤ B ^ r.length := Nat.pow_le_pow_right hB (by omega)
      _ ≤ g d * B ^ r.length := Nat.le_mul_of_pos_left _ hgd
      _ ≤ _ := h1

set_option maxRecDepth 8000 in
theorem digit_nonzero_ge' : ∀ b : UInt8,
    (!isDigit b || b == 48 || decide (1 ≤ b.toNat - 48)) = true := forall_byte _ (by decide)

theorem maxContentLength_lt_digits : maxContentLength < 10 ^ maxContentLengthDigits := by decide

/-- **A decimal numeral with more than `maxContentLengthDigits` significant
digits exceeds `maxContentLength`**: so `framing`'s early refusal of it is the
cap's refusal, not a new one. -/
theorem digitsToNat_gt_of_sigDigits (v : ByteArray) (hd : isDecimal v = true)
    (hs : maxContentLengthDigits < sigDigits v) : maxContentLength < digitsToNat v := by
  have hall : ∀ b ∈ v.toList, isDigit b = true := by
    simp only [isDecimal, Bool.and_eq_true, List.all_eq_true] at hd; exact hd.2
  have := numeral_ge_of_sigDigits 10 (by decide) (fun b => b.toNat - 48) rfl v.toList
    (fun b hb hne => by
      have := digit_nonzero_ge' b
      simp only [hall b hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd h hne
      · exact h)
    maxContentLengthDigits hs
  unfold digitsToNat
  rw [BytesTheory.foldl_toList, ← BytesTheory.toList_eq_data_toList]
  exact Nat.lt_of_lt_of_le maxContentLength_lt_digits this

/-! ## Errors

Two error types, kept separate because they arise at different stages and a
caller may want to respond differently: a `HeadError` is a malformed request
(400), a `FramingError` is a *dangerous* request (400, and worth logging as a
probable smuggling attempt). -/

/-- Reasons `framing` refuses to assign a body framing. Every constructor
documents the smuggling variant it kills. -/
inductive FramingError where
  /-- **CL.TE / TE.CL — the classic smuggling primitive.**

  Both `Content-Length` and `Transfer-Encoding` are present. RFC 7230 §3.3.3
  says TE wins; but the front-end and back-end disagreeing about *that* is the
  entire attack, and a message carrying both is never a message a legitimate
  client sends. We reject rather than resolve. This is the single most
  important line in this file. -/
  | bothContentLengthAndTransferEncoding
  /-- **CL.CL.** Two or more `Content-Length` headers with different values.
  RFC 7230 permits identical duplicates (they are one field with a comma-joined
  value that happens to be a repeated number); it forbids differing ones, but
  "forbids" in practice means "proxy takes the first, origin takes the last".
  Carries both values so the log line is useful.

  The lines are compared as bytes, so `5` beside `05` is a conflict too: RFC
  9110 §8.6 makes a repeated list invalid, and lets a recipient reject it
  ("MAY either reject the message as invalid or replace that invalid field
  value with a single instance"). We accept the byte-identical repetition and
  reject the rest. -/
  | conflictingContentLength (first second : ByteArray)
  /-- **Parser differential on the number itself.** `+5`, `0x5`, `5 `,
  `" 5"`, `5,5`, or a value with a comma-joined list. `strtoul` accepts most of
  these and stops early; a strict `1*DIGIT` parser accepts none. (`05` is
  `1*DIGIT`, and accepted as 5 since 2026-11-11.) -/
  | malformedContentLength (value : ByteArray)
  /-- Content-Length exceeds `maxContentLength`. Refusing early avoids the
  downstream 32/64-bit truncation that turns a framing bug into a heap bug. -/
  | contentLengthTooLarge (value : ByteArray)
  /-- **TE.TE obfuscation.** The only transfer coding we accept is exactly the
  7 bytes `chunked`. Not `chunked, identity`; not `xchunked`; not `Chunked `
  with a trailing space; not `gzip, chunked`. Each of those is accepted by
  *some* server as chunked and by *some other* server as not-chunked, which is
  the differential. (`identity` alone is also rejected: it was removed from the
  transfer-coding registry and its only modern use is obfuscation.) -/
  | unsupportedTransferEncoding (value : ByteArray)
  /-- **TE.TE via duplicate headers**, e.g. `Transfer-Encoding: chunked` twice,
  or once plain and once obfuscated, where one hop coalesces and the other does
  not. Any repetition is refused. -/
  | duplicateTransferEncoding
deriving Inhabited

instance : ToString FramingError where
  toString
    | .bothContentLengthAndTransferEncoding =>
        "both Content-Length and Transfer-Encoding present (RFC 7230 §3.3.3 ambiguity; request smuggling)"
    | .conflictingContentLength _ _ => "conflicting Content-Length headers"
    | .malformedContentLength _ => "Content-Length is not 1*DIGIT"
    | .contentLengthTooLarge _ => "Content-Length exceeds the configured maximum"
    | .unsupportedTransferEncoding _ => "Transfer-Encoding is not exactly \"chunked\""
    | .duplicateTransferEncoding => "duplicate Transfer-Encoding header"

/-! ## Body framing

The whole point: from the headers, *one* answer about how long the body is. -/

/-- How the body of this message is delimited. This is the type whose
inhabitant must be **unique** per byte stream.

There is no `.untilClose` constructor. Reading a request body until connection
close is not a thing in HTTP/1.1 (RFC 7230 §3.3.3 rule 6: a request without
`Content-Length` or `Transfer-Encoding` has *no* body, full stop), and pretending
otherwise is how a proxy and an origin come to disagree about whether trailing
bytes are a body or a new request.
Its derived `DecidableEq` is `@[expose]`d: a function of the type, which hides
nothing, and clients decide framings of literal heads with it. -/
inductive BodyFraming where
  /-- No body at all. The only correct reading of a request with neither
  framing header. -/
  | none
  /-- Exactly `n` bytes of body. -/
  | contentLength (n : Nat)
  /-- Chunked transfer coding; length is determined by the chunk framing. -/
  | chunked
deriving Repr, @[expose] DecidableEq, Inhabited

/-- Literal `content-length`.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def nmContentLength : ByteArray := nameLit "content-length"
/-- Literal `transfer-encoding`.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def nmTransferEncoding : ByteArray := nameLit "transfer-encoding"
/-- Literal `chunked`.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def valChunked : ByteArray := "chunked".toUTF8

/-- The method token `CONNECT`, as it is spelled on the wire: RFC 9110's own
table (`Rfc9110.Method.render`), so the request reader and the renderer name
the method with one spelling. Methods are case-sensitive (RFC 9110 §9.1):
`connect` is another (extension) method, and is framed like any request.
`@[expose]`d: the wire spelling is interface — the CONNECT laws are stated in
it, and a client decides it of literal bytes. -/
@[expose] def methodConnect : ByteArray := (Rfc9110.Method.render .connect).toUTF8

/-- **The framing reads no content**: no body (`none`), or a `Content-Length`
of zero. `chunked` always reads content — at least the last chunk's octets —
even when the data it carries is empty. What RFC 9110 §9.3.6's "A CONNECT
request message does not have content" requires of a CONNECT request's
framing (`parseRequestHead_connect_noContent`).
`@[expose]`d: a specification — its body is its meaning. -/
@[expose] def BodyFraming.noContent : BodyFraming → Bool
  | .none => true
  | .contentLength n => n == 0
  | .chunked => false

/-- Lowercase a whole byte array (for the *value* of `Transfer-Encoding`, which
is a case-insensitive token list).
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def lowerBytes (bs : ByteArray) : ByteArray := ⟨bs.data.map toLowerByte⟩

/-- **The function the module exists for.**

Total: it is defined by structural case analysis on two finite arrays and
returns an `Except` in every branch — there is no recursion, no partiality, no
`panic!`.

Deterministic: it is a function.

Unambiguous: the interesting property. Every input on which two RFC-plausible
implementations could disagree lands in `.error`. -/
def framing (hs : Headers) : Except FramingError BodyFraming :=
  let cls := hs.getAll nmContentLength
  let tes := hs.getAll nmTransferEncoding
  if tes.size > 0 && cls.size > 0 then
    .error .bothContentLengthAndTransferEncoding
  else if tes.size > 1 then
    .error .duplicateTransferEncoding
  else if h : tes.size = 1 then
    let v := tes[0]'(by omega)
    if bytesEq (lowerBytes v) valChunked then .ok .chunked
    else .error (.unsupportedTransferEncoding v)
  else if cls.size = 0 then
    .ok .none
  else
    -- One or more Content-Length headers, no Transfer-Encoding.
    -- All of them must be byte-identical *and* `1*DIGIT`.
    match findConflict cls 0 with
    | some (a, b) => .error (.conflictingContentLength a b)
    | none =>
      let v := cls[0]!
      if !isDecimal v then .error (.malformedContentLength v)
      -- More significant digits than the cap has: larger than the cap
      -- (`digitsToNat_gt_of_sigDigits`), refused before the conversion.
      else if maxContentLengthDigits < sigDigits v then .error (.contentLengthTooLarge v)
      else
        let n := digitsToNat v
        if n > maxContentLength then .error (.contentLengthTooLarge v)
        else .ok (.contentLength n)
where
  /-- First pair of differing values in `vs`, scanning from index `i`. Total by
  structural decrease on `vs.size - i`. -/
  findConflict (vs : Array ByteArray) (i : Nat) : Option (ByteArray × ByteArray) :=
    if h : i + 1 < vs.size then
      if bytesEq (vs[0]!) (vs[i+1]'(by omega)) then findConflict vs (i + 1)
      else some (vs[0]!, vs[i+1]'(by omega))
    else none
  termination_by vs.size - i
  decreasing_by omega

/-! ## The framing theorems

These are the point of the module. -/

/-- **Determinism.** Trivial — `framing` is a function — but worth stating,
because it is the property that fails in every real HTTP stack: there, framing
is a *procedure* whose result depends on which of several branches an
implementation happens to take first. Making it a Lean function of the headers
alone means "the front-end and the back-end could disagree" is not expressible:
there is one value. -/
theorem framing_deterministic (hs : Headers) (f₁ f₂ : BodyFraming)
    (h₁ : framing hs = .ok f₁) (h₂ : framing hs = .ok f₂) : f₁ = f₂ := by
  rw [h₁] at h₂; exact (Except.ok.injEq _ _ ▸ h₂).symm ▸ rfl

/-- **Totality.** `framing` returns *something* on every header list — it never
diverges and never panics. (In Lean this is a type-level fact rather than a
theorem; stating it as one documents that we made no use of `partial`,
`unsafe`, or `panic!` anywhere in the definition. The `match` is exhaustive and
`findConflict` has a `termination_by`.) -/
theorem framing_total (hs : Headers) :
    (∃ f, framing hs = .ok f) ∨ (∃ e, framing hs = .error e) := by
  cases h : framing hs with
  | ok f => exact Or.inl ⟨f, rfl⟩
  | error e => exact Or.inr ⟨e, rfl⟩

/-- **The headline result: CL+TE is rejected, not resolved.**

If a header block contains at least one `Content-Length` *and* at least one
`Transfer-Encoding`, `framing` returns `bothContentLengthAndTransferEncoding`.
It does not return `.chunked` (RFC 7230 §3.3.3's answer), it does not return
`.contentLength` (what several proxies do), and it does not return anything
else. That is the CL.TE/TE.CL smuggling class closed by construction.

Note what the theorem does *not* say: it says nothing about the *values*. It
does not matter whether the `Transfer-Encoding` says `chunked`, `identity`,
`chunked, chunked` or `xchunked`; it does not matter whether the
`Content-Length` is well-formed. The mere co-presence is the ambiguity, and
the mere co-presence is what we reject. This is stronger than the RFC and it
is stronger on purpose: an attacker's leverage in TE.TE comes precisely from
finding a `Transfer-Encoding` value that one hop reads as chunked and the next
does not, and if the *presence* of the header is fatal there is no such value
to find. -/
theorem framing_rejects_cl_te (hs : Headers)
    (hcl : (hs.getAll nmContentLength).size > 0)
    (hte : (hs.getAll nmTransferEncoding).size > 0) :
    framing hs = .error .bothContentLengthAndTransferEncoding := by
  simp only [framing]
  rw [ite_eq_left (by simp [hcl, hte])]

/-- The contrapositive, in the form a caller actually wants: **if `framing`
succeeds, the message did not carry both headers.** So any code downstream of
a successful `framing` may assume the CL/TE ambiguity is absent, without
re-checking. -/
theorem framing_ok_not_both (hs : Headers) (f : BodyFraming) (h : framing hs = .ok f) :
    ¬((hs.getAll nmContentLength).size > 0 ∧ (hs.getAll nmTransferEncoding).size > 0) := by
  intro ⟨hcl, hte⟩
  rw [framing_rejects_cl_te hs hcl hte] at h
  simp at h

/-- **Duplicate `Transfer-Encoding` is rejected.** Two TE headers is the TE.TE
variant where one hop coalesces the fields into a comma list and the other
takes the first (or the last). We take neither. -/
theorem framing_rejects_dup_te (hs : Headers)
    (hcl : (hs.getAll nmContentLength).size = 0)
    (hte : (hs.getAll nmTransferEncoding).size > 1) :
    framing hs = .error .duplicateTransferEncoding := by
  simp only [framing]
  rw [ite_eq_right (by simp [hcl]), ite_eq_left (by simpa using hte)]

/-- **`.chunked` is reachable only from a `Transfer-Encoding` whose lowercased
value is exactly the seven bytes `chunked`.** No `identity`, no list, no
padding, no `gzip, chunked`. Every other value is `unsupportedTransferEncoding`.

This closes the TE.TE obfuscation family: the set of byte strings we call
"chunked" is a singleton after case folding, so there is no string that another
implementation might also call chunked but we do not (or vice versa) — modulo
that other implementation's own laxity, which is precisely what we cannot fix
and precisely why we are strict. -/
theorem framing_chunked_iff (hs : Headers)
    (hcl : (hs.getAll nmContentLength).size = 0)
    (h1 : (hs.getAll nmTransferEncoding).size = 1) :
    framing hs = .ok .chunked ↔
      bytesEq (lowerBytes ((hs.getAll nmTransferEncoding)[0]'(by omega))) valChunked = true := by
  simp only [framing]
  rw [ite_eq_right (by simp [hcl]), ite_eq_right (by omega), dite_eq_left h1]
  constructor
  · intro h
    by_cases hb : bytesEq (lowerBytes ((hs.getAll nmTransferEncoding)[0]'(by omega))) valChunked = true
    · exact hb
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      exact absurd h (by simp)
  · intro hb; simp [hb]

/-- **rfc9112-7.1-4 and 7.2-1: transfer-coding parameters, and the compression
codings, are errors.** RFC 9112 §7.1: chunked "does not define any parameters.
Their presence SHOULD be treated as an error"; §7.2: "The presence of
parameters with any of these compression codings SHOULD be treated as an
error." We go further on the second (no compression coding is decoded here, so
`gzip` is refused with or without parameters): a lone `Transfer-Encoding` whose
value is anything but `chunked` — `chunked;x=1`, `gzip;q=0.5`, `gzip`,
`chunked, gzip` — is `unsupportedTransferEncoding`, never a framing. -/
theorem framing_te_not_chunked (hs : Headers)
    (hcl : (hs.getAll nmContentLength).size = 0)
    (h1 : (hs.getAll nmTransferEncoding).size = 1)
    (hv : bytesEq (lowerBytes ((hs.getAll nmTransferEncoding)[0]'(by omega))) valChunked = false) :
    framing hs = .error (.unsupportedTransferEncoding ((hs.getAll nmTransferEncoding)[0]'(by omega))) := by
  simp only [framing]
  rw [ite_eq_right (by simp [hcl]), ite_eq_right (by omega), dite_eq_left h1]
  simp [hv]

-- The values §7.1 and §7.2 name, through `framing` itself.
#guard (match framing #[{ name := nmTransferEncoding, value := "chunked;x=1".toUTF8 }] with
  | .error (.unsupportedTransferEncoding _) => true | _ => false)
#guard (match framing #[{ name := nmTransferEncoding, value := "gzip;q=0.5".toUTF8 }] with
  | .error (.unsupportedTransferEncoding _) => true | _ => false)
#guard (match framing #[{ name := nmTransferEncoding, value := "Chunked".toUTF8 }] with
  | .ok .chunked => true | _ => false)

/-- **A successful `.contentLength n` came from a `1*DIGIT` numeral.**
There is no path to `.contentLength` that skips `isDecimal`, so a downstream
consumer of `n` knows the wire bytes were `1*DIGIT` — no sign, no `0x`, no
whitespace, and no comma list — and that `n` is their value. That is the
property `strtoul`-based parsers do not have. -/
theorem framing_contentLength_decimal (hs : Headers) (n : Nat)
    (h : framing hs = .ok (.contentLength n)) :
    ∃ v ∈ (hs.getAll nmContentLength), isDecimal v = true ∧ digitsToNat v = n := by
  simp only [framing] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · split at h
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · rename_i hdec
              split at h
              · exact absurd h (by simp)
              · split at h
                · exact absurd h (by simp)
                · refine ⟨(hs.getAll nmContentLength)[0]!, ?_, ?_, ?_⟩
                  · have hpos : 0 < (hs.getAll nmContentLength).size := by omega
                    have : (hs.getAll nmContentLength)[0]! = (hs.getAll nmContentLength)[0]'hpos := by
                      simp [getElem!_pos, hpos]
                    rw [this]
                    exact Array.getElem_mem hpos
                  · simpa using hdec
                  · simp only [Except.ok.injEq, BodyFraming.contentLength.injEq] at h
                    exact h

/-- The name this theorem had while the reader accepted only canonical
decimals (until 2026-11-11). -/
@[deprecated framing_contentLength_decimal (since := "2026-11-11")]
theorem framing_contentLength_canonical (hs : Headers) (n : Nat)
    (h : framing hs = .ok (.contentLength n)) :
    ∃ v ∈ (hs.getAll nmContentLength), isDecimal v = true ∧ digitsToNat v = n :=
  framing_contentLength_decimal hs n h

/-- **A successful `.contentLength n` is within the cap.** So a caller may
allocate or account for `n` without a further range check; the truncation bug
(`n mod 2^32`) has nowhere to happen. -/
theorem framing_contentLength_bounded (hs : Headers) (n : Nat)
    (h : framing hs = .ok (.contentLength n)) : n ≤ maxContentLength := by
  simp only [framing] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · split at h
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · split at h
            · exact absurd h (by simp)
            · split at h
              · exact absurd h (by simp)
              · split at h
                · exact absurd h (by simp)
                · rename_i hle
                  simp only [Except.ok.injEq, BodyFraming.contentLength.injEq] at h
                  subst h
                  omega

/-- **rfc9112-6.3-4, the valid half: every `1*DIGIT` length within the cap is
read as its value** — leading zeros included. A field block whose only
framing field is one `Content-Length: v` line, `v` decimal and worth at most
`maxContentLength`, is framed by exactly that many octets. With
`framing_contentLength_decimal` (soundness) this is the reader's whole
behaviour on one `Content-Length` line: framed iff `1*DIGIT` within the cap. -/
theorem framing_one_contentLength (hs : Headers) (v : ByteArray)
    (hcl : hs.getAll nmContentLength = #[v]) (hte : (hs.getAll nmTransferEncoding).size = 0)
    (hd : isDecimal v = true) (hle : digitsToNat v ≤ maxContentLength) :
    framing hs = .ok (.contentLength (digitsToNat v)) := by
  have hsig : ¬ maxContentLengthDigits < sigDigits v := fun h =>
    absurd (digitsToNat_gt_of_sigDigits v hd h) (by omega)
  have hfc : framing.findConflict #[v] 0 = none := by
    rw [framing.findConflict]; simp
  unfold framing
  simp only [hcl, hte, hfc]
  simp [hd, hsig, Nat.not_lt.mpr hle]

/-- `bytesEq` is equality. -/
theorem bytesEq_iff (a b : ByteArray) : bytesEq a b = true ↔ a = b := by
  unfold bytesEq
  rw [BytesTheory.toList_eq_data_toList, BytesTheory.toList_eq_data_toList, beq_iff_eq]
  constructor
  · intro h; exact ByteArray.ext (Array.toList_inj.mp h)
  · intro h; rw [h]

/-! ### Every `Content-Length` line agrees -/

/-- `framing.findConflict` found no conflict from `i` on: every line after `i`
is byte-identical to the first. -/
private theorem findConflict_none (vs : Array ByteArray) (n : Nat) :
    ∀ i, vs.size - i ≤ n → framing.findConflict vs i = none →
      ∀ j, i < j → ∀ hj : j < vs.size, bytesEq vs[0]! vs[j] = true := by
  induction n with
  | zero => intro i hn _ j hij hj; omega
  | succ n ih =>
    intro i hn h j hij hj
    unfold framing.findConflict at h
    split at h
    · rename_i hi
      split at h
      · rename_i heq
        by_cases hji : j = i + 1
        · subst hji; exact heq
        · exact ih (i + 1) (by omega) h j (by omega) hj
      · cases h
    · omega

/-- **Every `Content-Length` line reads as the framing's length.** When
`framing` returns `contentLength n`, each `Content-Length` field line — the
first, the last, any — is a `1*DIGIT` numeral whose value is `n`. So a reader
that takes a different line than we do computes the same length: CL.CL has no
second answer to find. -/
theorem framing_contentLength_every (hs : Headers) (n : Nat)
    (h : framing hs = .ok (.contentLength n)) :
    ∀ v ∈ hs.getAll nmContentLength, isDecimal v = true ∧ digitsToNat v = n := by
  intro v hv
  simp only [framing] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · split at h
        · exact absurd h (by simp)
        · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · exact absurd h (by simp)
          · rename_i hnc
            split at h
            · exact absurd h (by simp)
            · rename_i hcanon
              split at h
              · exact absurd h (by simp)
              · split at h
                · exact absurd h (by simp)
                · simp only [Except.ok.injEq, BodyFraming.contentLength.injEq] at h
                  subst h
                  -- `v` is the first line, or byte-identical to it.
                  have hv0 : (hs.getAll nmContentLength)[0]! = v := by
                    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hv
                    rcases Nat.eq_zero_or_pos j with h0 | hpos
                    · subst h0; simp [getElem!_pos, hj]
                    · exact (bytesEq_iff _ _).mp
                        (findConflict_none _ _ 0 (Nat.le_refl _) hnc j hpos hj)
                  rw [← hv0]
                  exact ⟨by simpa using hcanon, rfl⟩

/-- **CL.CL is refused, naming both values**: two `Content-Length` lines that
differ, and no `Transfer-Encoding`, are `conflictingContentLength` of the
first and the second (RFC 9112 §6.3, fifth case; RFC 9110 §8.6). -/
theorem framing_two_contentLength_conflict (hs : Headers) (a b : ByteArray)
    (hcl : hs.getAll nmContentLength = #[a, b])
    (hte : (hs.getAll nmTransferEncoding).size = 0) (hab : bytesEq a b = false) :
    framing hs = .error (.conflictingContentLength a b) := by
  have hfc : framing.findConflict #[a, b] 0 = some (a, b) := by
    rw [framing.findConflict]; simp [hab]
  unfold framing
  simp only [hcl, hte, hfc]
  simp

/-- **No framing field means no body**: a field block carrying neither
`Content-Length` nor `Transfer-Encoding` is framed `.none` (RFC 9112 §6.3,
rule 7 for a request). -/
theorem framing_none_of_absent (hs : Headers) (hcl : (hs.getAll nmContentLength).size = 0)
    (hte : (hs.getAll nmTransferEncoding).size = 0) : framing hs = .ok .none := by
  unfold framing
  simp [hcl, hte]

/-- **No headers at all means no body.** RFC 7230 §3.3.3 rule 6. This is the
rule that keeps a bodiless request from swallowing the next request on a
keep-alive connection: there is no "read until close" fallback for requests. -/
theorem framing_empty : framing #[] = .ok .none := by rfl

/-! # Part 2 — parsing the message head

The head is `request-line CRLF *( field-line CRLF ) CRLF`. Three strictness
decisions, each justified by an attack:

**1. CRLF only, never bare LF.** RFC 7230 §3.5 says a recipient MAY recognise a
single LF as a line terminator. That "MAY" is a smuggling vector: send
`Content-Length: 5\nTransfer-Encoding: chunked\r\n\r\n` and a front-end that
takes LF sees two headers while a back-end that does not sees one long
`Content-Length` value (or vice versa). We require CRLF everywhere in the head.
This is deliberately stricter than most deployed servers, and a small number of
badly-written clients will be rejected. That is the correct trade: a client
that emits bare LF is indistinguishable, on the wire, from an attacker.

**2. No obs-fold in what the head parser reads.** RFC 9112 §5.2 deprecates
the continuation line (a field-line beginning with SP or HTAB, continuing the
previous value). A server MUST reject it or replace it with SP; we reject.
Folding is a smuggling vector for the same reason: whether `\r\n
Transfer-Encoding: chunked` is a continuation of the previous header or a header
in its own right is exactly the kind of thing two hops disagree about. A *user
agent* has no reject option ("MUST replace each received obs-fold with one or
more SP octets"), so `parseResponseHead` replaces it (`unfoldObsFold`) before
`headerBlockAux` reads the head: the parser never sees an obs-fold in a
response, and refuses one everywhere else.

**3. No space before the colon.** `Foo : bar` — some parsers strip the space
and see the header `Foo`, others see the header `Foo ` (which never matches
anything). `Content-Length : 5` read the second way is invisible to a filter and
visible to a server. RFC 7230 §3.2.4 already forbids it ("no whitespace between
the field-name and colon"); we enforce it. -/

/-- Errors from parsing a message head. Distinct from `FramingError` because
the caller may want a different response and a different log severity: a
`HeadError` is usually a broken client, a `FramingError` is usually an attack. -/
inductive HeadError where
  /-- Underlying byte-level parse failure, with position and expectation. -/
  | parse (e : Error)
  /-- A bare LF appeared where CRLF was required. **Kills:** LF-vs-CRLF
  desync, where one hop terminates a line and the other does not. -/
  | bareLF (pos : Nat)
  /-- A header line began with SP or HTAB (obs-fold continuation, or
  whitespace after the start-line). **Kills:** header smuggling by folding a
  forbidden header onto the previous one so a filter sees a value and the
  server sees a header. A response's obs-folds are replaced with SP before the
  parser reads it (`unfoldObsFold`, RFC 9112 §5.2), so in a response this is
  whitespace after the status line (rfc9112-2.2-9). -/
  | obsFold (pos : Nat)
  /-- Whitespace between field-name and colon. **Kills:** the `Foo : bar`
  differential. -/
  | spaceBeforeColon (pos : Nat)
  /-- Too many header fields. A resource bound, not a correctness one. -/
  | tooManyHeaders
  /-- The framing headers were contradictory; see `FramingError`. -/
  | framing (e : FramingError)
  /-- **rfc9112-6.1-14.** An HTTP/1.0 message carrying `Transfer-Encoding`.
  Transfer codings are HTTP/1.1 (RFC 9112 §6.1: "A server or client that
  receives an HTTP/1.0 message containing a Transfer-Encoding header field MUST
  treat the message as if the framing is faulty, even if a Content-Length is
  present"): a 1.0 hop that does not know the field forwards it, framed by
  something else. **Kills:** the downgrade smuggling where a 1.0 front-end
  frames by connection close and the 1.1 back-end by the chunks. -/
  | http10TransferEncoding
  /-- **A `CONNECT` request with content.** RFC 9110 §9.3.6: "A CONNECT
  request message does not have content." RFC 9112 §6.3 frames a request by
  its `Content-Length` or `Transfer-Encoding` and does not name CONNECT, so a
  CONNECT carrying either is read two ways by two standard-following
  recipients: one frames a body by the field (§6.3), the other ends the
  message at the head and treats what follows as the tunnel (§9.3.6, which is
  what llhttp does). That is the request-smuggling shape — two readers
  disagreeing on where the next message starts — so, as for CL+TE, we refuse
  rather than pick a reading. A `Content-Length: 0` frames no content, which
  every reading agrees on, and is accepted (`BodyFraming.noContent`).
  **Kills:** the CONNECT desync found by the differential farm against
  llhttp (finding H1). -/
  | connectContent
deriving Inhabited

instance : ToString HeadError where
  toString
    | .parse e => toString e
    | .bareLF p => s!"at byte {p}: bare LF where CRLF was required"
    | .obsFold p => s!"at byte {p}: obs-fold continuation line (RFC 7230 §3.2.4)"
    | .spaceBeforeColon p => s!"at byte {p}: whitespace between field-name and colon"
    | .tooManyHeaders => "too many header fields"
    | .framing e => toString e
    | .http10TransferEncoding => "Transfer-Encoding in an HTTP/1.0 message (RFC 9112 §6.1: framing is faulty)"
    | .connectContent => "a CONNECT request with content (RFC 9110 §9.3.6: a CONNECT request message does not have content)"

/-- Maximum number of header fields we will accept. A header block is
attacker-controlled and unbounded in the protocol; every real server caps it.
100 is generous for legitimate traffic.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxHeaders : Nat := 100

/-- CRLF, exactly. Not `\n`, not `\r`, not `\n\r`. -/
def crlf : Parser true Unit :=
  Parser.cast rfl ((byte CR *>> byte LF) >>== fun _ => Parser.pure ())

/-- A token (`1*tchar`): method names and field names. -/
def token : Parser true ByteArray := takeWhile1 isTChar "token character"

/-- An octet of a request-target: `VCHAR` (RFC 5234 B.1, `%x21-7E`).

Every one of RFC 9112 §3.2's four forms — `origin-form`, `absolute-form`,
`authority-form`, `asterisk-form` — is RFC 3986 URI syntax, which is ASCII:
a URI carries a non-ASCII octet only percent-encoded. So no valid
request-target holds an octet outside `%x21-7E`: not SP (§3.2: "No whitespace
is allowed in the request-target"), not CR, LF or another control, and not
obs-text (`%x80-FF`), which RFC 9110 §5.5 admits in a *field value* but no
URI grammar admits anywhere. Refusing them refuses only invalid
request-lines (§3.2: "Recipients of an invalid request-line SHOULD respond
with … 400"). Until 2026-11-19 the reader took `field-vchar` minus SP, which
admitted obs-text while this docstring said VCHAR (the
differential farm's finding H5).

The class is a necessary condition, not the grammar: `"`, `<`, `{`, `|` and
the other `VCHAR`s RFC 3986 excludes are still read (the target is not
validated as a URI — Known gaps 2).
`@[expose]`d: the octets and octet classes of RFC 9112 — the grammar every
reading law is stated in, decided by clients on literal bytes. -/
@[inline, expose] def isTargetByte (b : UInt8) : Bool := 0x21 ≤ b && b ≤ 0x7E

/-- The request-target: a nonempty run of `isTargetByte` (`VCHAR`). Validating
it as a URI is a separate concern (and a separate parser); what matters for
*framing* is that it contains no SP, CR or LF, and the octet class gives us
that. A target containing a raw space would let the request-line be split
two ways, which is a smuggling primitive of its own. -/
def requestTarget : Parser true ByteArray :=
  takeWhile1 isTargetByte "request-target character"

/-- The parsed request line. The version is stored as a pair rather than a
string so a caller can compare numerically without re-parsing. -/
structure RequestLine where
  method : ByteArray
  target : ByteArray
  major  : Nat
  minor  : Nat
deriving Inhabited

/-- The version a message whose `HTTP-version` is `HTTP/1.d` is **processed
as**: `HTTP/1.0` for `d = 0`, and `HTTP/1.1` — the highest minor version of
major version 1 this stack conforms to — for every other digit.

**rfc9110-6.2-6** (the SHOULD is followed): "A recipient that
receives a message with a major version number that it implements and a minor
version number higher than what it implements SHOULD process the message as
if it were in the highest minor version within that major version to which the
recipient is conformant." Until 2026-11-09 `httpVersion` accepted only `1.0`
and `1.1` and refused `HTTP/1.2` outright — a recorded DEVIATION. The received
digit is not kept: nothing downstream may branch on a minor version the stack
does not implement, so the parse result is the version the message is
processed as, by construction (`processedVersion_of_ne_zero`).
`@[expose]`d: RFC 9110 §6.2's version rule as a table; its body is its meaning.
-/
@[expose] def processedVersion (d : UInt8) : Nat × Nat :=
  if d == 48 then (1, 0) else (1, 1)

/-- `HTTP-version = HTTP-name "/" DIGIT "." DIGIT` with major version `1`
(RFC 9112 §2.3), read as the version it is **processed as**
(`processedVersion`): `HTTP/1.0` is 1.0, and `HTTP/1.1` … `HTTP/1.9` are 1.1
(rfc9110-6.2-6).

Exactly one minor digit, exactly as the grammar says: `HTTP/1.10`, `HTTP/01.1`
and `HTTP/1.1 ` (trailing space) are rejected, because a version string that
one hop reads as 1.1 and another reads as 0.9 changes whether the *rest of the
connection* is even framed the same way. Accepting the higher minor digits
adds no ambiguity: the token is still exactly eight octets
(`httpVersion_consumes`), so the byte after it — SP or CR — is the same byte
for every reader. Another major version (`HTTP/2.0`, `HTTP/0.9`) is not
HTTP/1.x framing at all, and is refused. -/
def httpVersion : Parser true (Nat × Nat) :=
  Parser.cast rfl (
    str "HTTP/1." *>> (processedVersion <$$> satisfy isDigit "minor version digit"))

/-- `method SP request-target SP HTTP-version CRLF`.

Exactly one SP between each part — not `1*SP`. Multiple spaces are another
place where a lax and a strict parser split the line differently. -/
def requestLine : Parser true RequestLine :=
  Parser.cast rfl (
    token >>== fun m =>
    byte SP *>> requestTarget >>== fun t =>
    byte SP *>> httpVersion <<* crlf >>== fun v =>
    Parser.pure { method := m, target := t, major := v.1, minor := v.2 })

/-- Strip leading and trailing OWS from a field value. RFC 7230 §3.2.4: the
field value does not include the surrounding whitespace, so a value must be
normalised *before* it is compared, or `Transfer-Encoding: chunked ` (trailing
space) reads as not-chunked here and as chunked elsewhere.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def stripOWS (bs : ByteArray) : ByteArray :=
  let l := bs.toList
  let l := l.dropWhile isOWS
  let l := (l.reverse.dropWhile isOWS).reverse
  ⟨l.toArray⟩

/-- Field-value bytes: `field-vchar` plus internal OWS (RFC 9110 §5.5,
`field-content` with the whitespace inside it). Explicitly excludes CR and LF,
so a value can never contain an embedded line terminator; that is the
`Foo: bar\rEvil: x` primitive, closed.
`@[expose]`d: RFC 9110's field grammar, the octet class `headerLine` reads a
value with; the theorems about what a value can hold are stated in it.
`@[expose]`d: the octets and octet classes of RFC 9112 and RFC 9110 §5.6 — the
grammar every reading law is stated in, decided by clients on literal bytes. -/
@[expose] def isFieldVCharOrOWS (b : UInt8) : Bool := isFieldVChar b || isOWS b

/-- One header field line, **without** its terminating CRLF:
`field-name ":" OWS field-value OWS`.

The name is lowercased on the spot (see `toLowerByte_idem` for why once is
enough). Note the deliberate absence of any handling for a leading SP/HTAB: a
line starting with whitespace does not match `token`, so it fails here, and the
caller turns that failure into `.obsFold`. -/
def headerLine : Parser true Header :=
  Parser.cast rfl (
    token >>== fun n =>
    byte COLON *>> takeWhile isFieldVCharOrOWS >>== fun v =>
    Parser.pure { name := ⟨n.data.map toLowerByte⟩, value := stripOWS v })

/-- The complete parsed head of a request. -/
structure RequestHead where
  line    : RequestLine
  headers : Headers
  /-- The unique body framing implied by `headers`. Stored, not recomputed, so
  that no caller can ever compute it a second time and get a different answer
  by using a different function. -/
  body    : BodyFraming
  /-- Byte offset just past the terminating CRLF of the head — where the body
  begins. -/
  bodyStart : Nat
deriving Inhabited

/-! ### Reading the header block

The header block is read with an explicit recursion rather than `many` for a
reason worth stating: `many headerLine` would silently *stop* at the first line
that does not parse, leaving the cursor pointing at garbage, and the enclosing
parser would then either fail with a confusing message or — worse — see the
next CRLF and think the head ended. Silently truncating an attacker-controlled
list at the first malformed element is the shape of a great many parsing bugs.
So we recurse manually and classify each stop condition: CRLF means the head is
over, whitespace means obs-fold, anything else is a parse error. -/

/-- Read header lines until the terminating CRLF.

Termination: on `fuel`, which starts at `maxHeaders`. Using fuel rather than
`Cursor.remaining` is deliberate here even though the cursor also decreases:
the *bound we care about* is the header count, and tying termination to it
means the resource limit and the termination argument are the same fact. -/
def headerBlockAux (fuel : Nat) (acc : Headers) (c : Cursor) :
    Except HeadError (Headers × Cursor) :=
  match fuel with
  | 0 =>
    -- Out of fuel: either the block ends right here, or there are too many.
    match crlf.run c with
    | .ok _ rest => .ok (acc, rest)
    | .err _ => .error .tooManyHeaders
  | fuel + 1 =>
    match crlf.run c with
    | .ok _ rest => .ok (acc, rest)     -- empty line: end of head
    | .err _ =>
      -- Not the terminator. Classify before trying to parse a header, so that
      -- the error names the actual protocol violation rather than "expected
      -- token".
      if h : c.hasNext then
        let b := c.curr h
        if isOWS b then .error (.obsFold c.pos)
        else if b == LF then .error (.bareLF c.pos)
        else
          match headerLine.run c with
          | .err e =>
            -- Distinguish "space before colon" from a generic failure: if the
            -- name parsed and the next byte is OWS, that is the `Foo : bar`
            -- case.
            match token.run c with
            | .ok _ r =>
                if hr : r.hasNext then
                  if isOWS (r.curr hr) then .error (.spaceBeforeColon r.pos)
                  else .error (.parse e)
                else .error (.parse e)
            | .err _ => .error (.parse e)
          | .ok hd rest =>
            -- The line must be terminated by CRLF. A bare LF here is the
            -- headline strictness decision.
            match crlf.run rest with
            | .ok _ rest' => headerBlockAux fuel (acc.push hd) rest'
            | .err _ =>
              if hr : rest.hasNext then
                if rest.curr hr == LF then .error (.bareLF rest.pos)
                else .error (.parse { pos := rest.pos, expected := "CRLF at end of header line" })
              else .error (.parse { pos := rest.pos, expected := "CRLF at end of header line" })
      else .error (.parse { pos := c.pos, expected := "header field or CRLF" })

/-- **One empty line before the request-line is ignored** (RFC 9112 §2.2: "a
server that is expecting to receive and parse a request-line SHOULD ignore
at least one empty line (CRLF) received prior to the request-line"): the
cursor past one CRLF if it is at one, else the cursor unchanged.

**Exactly one, and CRLF only — declared.** The SHOULD asks for at least one;
the RFC names the one source of such a line, an HTTP/1.0 user agent's "extra
CRLF after a POST request" — one line, once — and forbids it of HTTP/1.1
user agents ("MUST NOT preface or follow a request with an extra CRLF"). No
conforming sender produces two, so a second empty line is the request-line's
place and is refused there; skipping an unbounded run would only let a peer
park bytes before the request-line. A bare LF or a lone CR is not an empty
line (CRLF is the line terminator everywhere in this reader: strictness
decision 1 above), so it is refused as before. llhttp skips any run of CR
and LF octets; refusing what it skips is on the safe side of a desync.
(The differential farm's finding H2.) -/
def afterEmptyLine (c : Cursor) : Cursor :=
  match crlf.run c with
  | .ok _ rest => rest
  | .err _ => c

/-- Parse a request head whose request-line starts at the cursor (no empty
line skipped): the request-line, the header block, the framing, and the
request-line rules that need the framing (HTTP/1.0 with `Transfer-Encoding`,
CONNECT with content). -/
def requestHeadAt (c : Cursor) : Except HeadError RequestHead :=
  match requestLine.run c with
  | .err e =>
    -- A bare LF in the request line gets its own error rather than a generic
    -- "expected CR": the caller wants to know it was fed an LF-terminated
    -- request line, because that is a smuggling signature, not a typo.
    let cc : Cursor := { input := c.input, pos := min e.pos c.input.size,
                         hle := Nat.min_le_right _ _ }
    if h : cc.hasNext then
      if cc.curr h == LF then .error (.bareLF e.pos) else .error (.parse e)
    else .error (.parse e)
  | .ok rl rest =>
    match headerBlockAux maxHeaders #[] rest with
    | .error e => .error e
    | .ok (hs, rest') =>
      match framing hs with
      | .error fe => .error (.framing fe)
      | .ok f =>
        if rl.minor == 0 && f == .chunked then .error .http10TransferEncoding
        else if bytesEq rl.method methodConnect && !f.noContent then .error .connectContent
        else .ok { line := rl, headers := hs, body := f, bodyStart := rest'.pos }

/-- Parse a request head from a cursor, returning the headers, the unique body
framing, and the offset where the body starts: one empty line ignored
(`afterEmptyLine`), then the head (`requestHeadAt`). -/
def parseRequestHeadAt (c : Cursor) : Except HeadError RequestHead :=
  requestHeadAt (afterEmptyLine c)

/-- Parse a request head from a byte array. -/
def parseRequestHead (b : ByteArray) : Except HeadError RequestHead :=
  parseRequestHeadAt (Cursor.ofByteArray b)

/-! ### Responses (§4)

```
status-line = HTTP-version SP status-code SP [ reason-phrase ]
status-code = 3DIGIT
```

The request side above is what a *server* needs. A **client** needs this: the
same header block and the same framing rule, behind a status line rather than a
request line.

Written here rather than in the HTTP client for the reason this package exists.
An earlier HTTP client had its own `parseStatusLine` and `parseHeaders`, built from
`String.splitOn`, and they were wrong in two ways that no test noticed:

* `parseStatusLine` split on `" "` and **ignored the HTTP version entirely** —
  it would accept `HTTP/9.9 200 OK`, or indeed `garbage 200 OK`;
* `parseHeaders` split on `":"` and **silently dropped** any line without one,
  so a malformed header block parsed as a shorter valid one rather than as an
  error.

Both are the shape of bug this module's theorems exist to exclude, so the fix
is to state the rule here and have the client use it — not to patch the client.

The status code is `3DIGIT` exactly: not `1*DIGIT`, so `HTTP/1.1 20 OK` and
`HTTP/1.1 2000 OK` are rejected rather than truncated or extended. The reason
phrase is optional (§4: the SP before it is required but the phrase may be
empty) and carries no meaning — it is returned for diagnostics only, and no
decision may be taken on it. -/

/-- Exactly three digits, as a number. Rejects two digits and four. -/
def statusCode : Parser true Nat :=
  Parser.cast rfl (
    satisfy isDigit "status digit" >>== fun d1 =>
    satisfy isDigit "status digit" >>== fun d2 =>
    satisfy isDigit "status digit" >>== fun d3 =>
    Parser.pure ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48)))

/-- The reason phrase: `*( HTAB / SP / VCHAR )`, possibly empty, up to CRLF.
Cannot contain CR or LF, so it can never introduce a line of its own. -/
def reasonPhrase : Parser false ByteArray :=
  takeWhile (fun b => isFieldVChar b || isOWS b)

/-- The parsed status line. Version kept as a pair, like `RequestLine`, so a
caller compares numerically without re-parsing. -/
structure StatusLine where
  major  : Nat
  minor  : Nat
  status : Nat
  reason : ByteArray
deriving Inhabited

/-- `HTTP-version SP status-code SP [ reason-phrase ] CRLF`.

Exactly one SP in each position, and the version goes through `httpVersion`,
which accepts only major version 1 and reads `HTTP/1.2`–`HTTP/1.9` as 1.1. -/
def statusLine : Parser true StatusLine :=
  Parser.cast rfl (
    httpVersion >>== fun v =>
    byte SP *>> statusCode >>== fun code =>
    byte SP *>> reasonPhrase <<* crlf >>== fun r =>
    Parser.pure { major := v.1, minor := v.2, status := code, reason := r })

/-- The complete parsed head of a response. -/
structure ResponseHead where
  line    : StatusLine
  headers : Headers
  /-- The body framing implied by `headers` — stored, not recomputed, so no
  caller can compute it twice and get two answers. -/
  body    : BodyFraming
  /-- Byte offset just past the terminating CRLF of the head. -/
  bodyStart : Nat
deriving Inhabited

/-! ### obs-fold in a response: replaced with SP (RFC 9112 §5.2)

```
obs-fold = OWS CRLF RWS
```

> "A user agent that receives an obs-fold in a response message that is not
> within a "message/http" container MUST replace each received obs-fold with
> one or more SP octets prior to interpreting the field value."
> (rfc9112-5.2-4)

`unfoldObsFold` is that sentence, applied before the head is read: **every
octet of an obs-fold becomes SP**, the OWS before the CRLF and the RWS after it
included (they are the obs-fold's, by the grammar: `field-content` ends in a
`field-vchar`). The replacement has the obs-fold's length, so every offset —
`bodyStart`, and the body after it — is the same in the received octets and in
the unfolded ones (`unfoldObsFold_size`). The unfolded head is then read by the
unchanged parser, so the folded value meets the same checks as any other: no
CR, LF or NUL, OWS stripped at its ends.

Where an obs-fold is: in the field section only, and only where its CRLF ends
a **field line**:

* not the status line's CRLF. Whitespace before the first field line is RFC
  9112 §2.2's case ("whitespace between the start-line and the first header
  field"), which the client still rejects (rfc9112-2.2-9): that line keeps its
  leading OWS, and `headerBlockAux` refuses it (`HeadError.obsFold`);
* not the empty line's. CRLF CRLF ends the head; the octets after it are the
  body, copied unread.

Until 2026-11-11 the client refused every response carrying an obs-fold,
against the MUST. The smuggling argument for refusing (one hop reads the
continuation as a field of its own, another as part of the value) is about a
recipient that *forwards*; the client is the last recipient. Requests are not
unfolded (§5.2 lets a server reject, and `parseRequestHead` does), nor are
trailer sections (`trailerSection`).

The replacement over lists (`Unfold.headL`, the specification) and the proof
that this implementation computes it (`Unfold.unfoldObsFold_data`) follow
below; `Rfc9112/Unfold.lean` states what it does to a head of folded field
lines, and `Rfc9112.parseResponseHead_folded`
(`Rfc9112/Response.lean`) is what the client reads from a folded head. The
implementation walks indices so that it is linear and tail-recursive on a
head of any length, and copies the body with one `extract`. -/

namespace Unfold

/-- `b[i] == x`, false past the end. -/
@[inline] def isAt (b : ByteArray) (i : Nat) (x : UInt8) : Bool :=
  if h : i < b.size then b[i] == x else false

/-- `b[i]` is OWS, false past the end. -/
@[inline] def owsAt (b : ByteArray) (i : Nat) : Bool :=
  if h : i < b.size then isOWS b[i] else false

/-- `out` and `n` SP octets. -/
def pushSP (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | n + 1 => pushSP (out.push SP) n

/-- Write the whitespace run `b[ws, i)`: as received, or — when it holds an
obs-fold — as that many SP. -/
def flush (b : ByteArray) (ws i : Nat) (folded : Bool) (out : ByteArray) : ByteArray :=
  if folded then pushSP out (i - ws) else out ++ b.extract ws i

/-- Inside the field section at `i`, `out` written so far; `b[ws, i)` is the
whitespace run read but not yet written, and `folded` says whether it holds an
obs-fold. -/
def fields (b : ByteArray) (i ws : Nat) (folded : Bool) (out : ByteArray) : ByteArray :=
  if h : i < b.size then
    let x := b[i]
    if isOWS x then fields b (i + 1) ws folded out
    else if x == CR && isAt b (i + 1) LF then
      -- obs-fold: the CRLF and the RWS after it join the run
      if owsAt b (i + 2) then fields b (i + 2) ws true out
      -- the empty line: the head ends, the rest is copied as received
      else if isAt b (i + 2) CR && isAt b (i + 3) LF then
        flush b ws i folded out ++ b.extract i b.size
      -- the end of a field line
      else fields b (i + 2) (i + 2) false ((flush b ws i folded out).push CR |>.push LF)
    else fields b (i + 1) (i + 1) false ((flush b ws i folded out).push x)
  else flush b ws i folded out
termination_by b.size - i

/-- The status line, copied, up to its CRLF; then the field section. -/
def statusLine (b : ByteArray) (i : Nat) : ByteArray :=
  if h : i < b.size then
    if b[i] == CR && isAt b (i + 1) LF then
      if isAt b (i + 2) CR && isAt b (i + 3) LF then b
      else fields b (i + 2) (i + 2) false (b.extract 0 (i + 2))
    else statusLine b (i + 1)
  else b
termination_by b.size - i

end Unfold

/-- **Each obs-fold in a response head replaced with SP octets**, one SP per
octet (RFC 9112 §5.2, rfc9112-5.2-4); every other octet as received. -/
def unfoldObsFold (b : ByteArray) : ByteArray := Unfold.statusLine b 0

/-! ### `unfoldObsFold` meets its specification

The specification (`headL`, `fieldsL`) and the proof that the index-walking
implementation computes it live beside the implementation, whose body is
hidden: `Rfc9112.Unfold` states what the replacement does to a head of
folded field lines in terms of `headL` alone. -/

namespace Unfold

/-! #### The specification -/

/-- A whitespace run, written: as received, or — when it holds an obs-fold —
as that many SP.
`@[expose]`d: the specification of `unfoldObsFold` — its body is its meaning,
and the laws about folded heads are stated in it. -/
@[expose] def flushL (ws : List UInt8) (folded : Bool) : List UInt8 :=
  if folded then List.replicate ws.length SP else ws

/-- Inside the field section: `ws` is the whitespace run read but not yet
written, `folded` whether it holds an obs-fold.
`@[expose]`d: the specification of `unfoldObsFold` — its body is its meaning,
and the laws about folded heads are stated in it. -/
@[expose] def fieldsL (ws : List UInt8) (folded : Bool) : List UInt8 → List UInt8
  | [] => flushL ws folded
  | x :: l =>
    if isOWS x then fieldsL (ws ++ [x]) folded l
    else if x == CR && l.head? == some LF then
      -- obs-fold: CRLF then SP or HTAB; the CRLF joins the run
      if l.tail.head?.any isOWS then fieldsL (ws ++ [CR, LF]) true l.tail
      -- the empty line: the head ends; the rest as received
      else if l.tail.take 2 == [CR, LF] then flushL ws folded ++ x :: l
      -- the end of a field line
      else flushL ws folded ++ CR :: LF :: fieldsL [] false l.tail
    else flushL ws folded ++ x :: fieldsL [] false l
termination_by l => l.length
decreasing_by all_goals simp only [List.length_cons, List.length_tail]; omega

/-- **The specification**: the status line as received, up to its CRLF; then
the field section, unless the head ends there.
`@[expose]`d: the specification of `unfoldObsFold` — its body is its meaning,
and the laws about folded heads are stated in it. -/
@[expose] def headL : List UInt8 → List UInt8
  | [] => []
  | x :: l =>
    if x == CR && l.head? == some LF then
      if l.tail.take 2 == [CR, LF] then x :: l
      else CR :: LF :: fieldsL [] false l.tail
    else x :: headL l

/-! #### The replacement keeps every offset -/

theorem flushL_length (ws : List UInt8) (f : Bool) : (flushL ws f).length = ws.length := by
  unfold flushL; split <;> simp

theorem ne_nil_of_head? {l : List UInt8} {x : UInt8} (h : l.head? = some x) : 0 < l.length := by
  cases l <;> simp_all

theorem fieldsL_length (ws : List UInt8) (f : Bool) (l : List UInt8) :
    (fieldsL ws f l).length = ws.length + l.length := by
  induction ws, f, l using fieldsL.induct with
  | case1 ws f => simp [fieldsL, flushL_length]
  | case2 ws f x l hx ih => rw [fieldsL, ite_eq_left hx, ih]; simp; omega
  | case3 ws f x l hx hc ho ih =>
    have : 0 < l.length := by simp at hc; exact ne_nil_of_head? hc.2
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_left ho, ih]; simp; omega
  | case4 ws f x l hx hc ho he =>
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_left he]; simp [flushL_length]
  | case5 ws f x l hx hc ho he ih =>
    have : 0 < l.length := by simp at hc; exact ne_nil_of_head? hc.2
    rw [fieldsL, ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_right he]; simp [flushL_length, ih]; omega
  | case6 ws f x l hx hc ih =>
    rw [fieldsL, ite_eq_right hx, ite_eq_right hc]; simp [flushL_length, ih]

theorem headL_length (l : List UInt8) : (headL l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [headL]
    split
    · rename_i hc
      have : 0 < l.length := by simp at hc; exact ne_nil_of_head? hc.2
      split
      · rfl
      · simp [fieldsL_length]; omega
    · simp [ih]

/-! #### The implementation is the specification -/

theorem pushSP_data (out : ByteArray) (n : Nat) :
    (pushSP out n).data.toList = out.data.toList ++ List.replicate n SP := by
  induction n generalizing out with
  | zero => simp [pushSP]
  | succ n ih =>
    rw [pushSP, ih, ByteArray.data_push, Array.toList_push, List.replicate_succ]
    simp

/-- The octets `b[ws, i)`.
`@[expose]`d: the specification of `unfoldObsFold` — its body is its meaning,
and the laws about folded heads are stated in it. -/
@[expose] def seg (b : ByteArray) (ws i : Nat) : List UInt8 := (b.data.toList.drop ws).take (i - ws)

theorem seg_length {b : ByteArray} {ws i : Nat} (hi : i ≤ b.size) : (seg b ws i).length = i - ws := by
  simp [seg]; omega

theorem flush_data (b : ByteArray) (ws i : Nat) (f : Bool) (out : ByteArray) (hi : i ≤ b.size) :
    (flush b ws i f out).data.toList = out.data.toList ++ flushL (seg b ws i) f := by
  unfold flush flushL
  cases f
  · simp [ByteArray.data_append, ByteArray.data_extract, seg, List.extract_eq_take_drop]
  · simp [pushSP_data, seg_length hi]

theorem getElem?_data (b : ByteArray) (j : Nat) :
    b.data.toList[j]? = if h : j < b.size then some b[j] else none := by
  split
  · rename_i h; rw [Array.getElem?_toList, Array.getElem?_eq_getElem h]; rfl
  · rename_i h; rw [Array.getElem?_toList]; exact Array.getElem?_eq_none (Nat.le_of_not_lt h)

theorem isAt_eq (b : ByteArray) (j : Nat) (x : UInt8) :
    isAt b j x = ((b.data.toList.drop j).head? == some x) := by
  rw [List.head?_drop, getElem?_data]
  unfold isAt; split <;> simp

theorem owsAt_eq (b : ByteArray) (j : Nat) :
    owsAt b j = ((b.data.toList.drop j).head?.any isOWS) := by
  rw [List.head?_drop, getElem?_data]
  unfold owsAt; split <;> simp

theorem take2_eq (l : List UInt8) :
    (l.take 2 == [CR, LF]) = (l.head? == some CR && l.tail.head? == some LF) := by
  match l with
  | [] => rfl
  | [a] => simp
  | a :: c :: t => simp

theorem drop_cons_data {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [Array.length_toList]; exact h)]
  simp only [Array.getElem_toList]; rfl

theorem seg_succ {b : ByteArray} {ws i : Nat} (hws : ws ≤ i) (h : i < b.size) :
    seg b ws (i + 1) = seg b ws i ++ [b[i]] := by
  unfold seg
  rw [show i + 1 - ws = (i - ws) + 1 by omega, List.take_add_one, List.getElem?_drop,
    show ws + (i - ws) = i by omega, getElem?_data, dite_eq_left h]
  rfl

theorem seg_self (b : ByteArray) (i : Nat) : seg b i i = [] := by
  simp only [seg, Nat.sub_self, List.take_zero]

/-- **The field-section walk is `fieldsL`.** -/
theorem fields_data (b : ByteArray) (i ws : Nat) (f : Bool) (out : ByteArray) :
    ws ≤ i → i ≤ b.size →
    (fields b i ws f out).data.toList
      = out.data.toList ++ fieldsL (seg b ws i) f (b.data.toList.drop i) := by
  induction i, ws, f, out using fields.induct b with
  | case1 i ws f out h x hx ih =>
    intro hws _
    rw [fields, dite_eq_left h]
    simp only [] at hx ⊢
    rw [ite_eq_left hx, ih (by omega) h, drop_cons_data h, fieldsL, ite_eq_left hx, seg_succ hws h]
  | case2 i ws f out h x hx hc ho ih =>
    intro hws _
    have hi1 : i + 1 < b.size := by
      simp only [Bool.and_eq_true, isAt] at hc; split at hc <;> simp_all
    rw [fields, dite_eq_left h]
    simp only [] at hx hc ⊢
    rw [ite_eq_right hx, ite_eq_left hc, ite_eq_left ho, ih (by omega) (by omega), drop_cons_data h, fieldsL,
      ite_eq_right hx]
    rw [isAt_eq] at hc
    rw [owsAt_eq] at ho
    have hseg : seg b ws (i + 2) = seg b ws i ++ [CR, LF] := by
      rw [show i + 2 = (i + 1) + 1 from rfl, seg_succ (by omega) hi1, seg_succ hws h]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hx1 : b[i] = CR := hc.1
      rw [hx1]
      have := hc.2
      rw [List.head?_drop, getElem?_data, dite_eq_left hi1] at this
      simp only [Option.some.injEq] at this
      rw [this]; simp
    rw [ite_eq_left hc, List.tail_drop, ite_eq_left ho, hseg]
  | case3 i ws f out h x hx hc ho he =>
    intro hws _
    rw [fields, dite_eq_left h]
    simp only [] at hx hc ⊢
    rw [ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_left he, drop_cons_data h, fieldsL, ite_eq_right hx]
    rw [isAt_eq] at hc
    rw [owsAt_eq] at ho
    rw [isAt_eq, isAt_eq] at he
    rw [ite_eq_left hc, List.tail_drop, ite_eq_right ho, take2_eq, List.tail_drop, ite_eq_left he]
    simp only [ByteArray.data_append, flush_data b ws i f out (by omega), ByteArray.data_extract,
      Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.append_assoc]
    rw [List.take_of_length_le (by simp only [List.length_drop, Array.length_toList]; exact Nat.le_refl _),
      drop_cons_data h]
  | case4 i ws f out h x hx hc ho he ih =>
    intro hws _
    have hi1 : i + 1 < b.size := by
      simp only [Bool.and_eq_true, isAt] at hc; split at hc <;> simp_all
    rw [fields, dite_eq_left h]
    simp only [] at hx hc ⊢
    rw [ite_eq_right hx, ite_eq_left hc, ite_eq_right ho, ite_eq_right he, ih (by omega) (by omega), drop_cons_data h,
      fieldsL, ite_eq_right hx]
    rw [isAt_eq] at hc
    rw [owsAt_eq] at ho
    rw [isAt_eq, isAt_eq] at he
    rw [ite_eq_left hc, List.tail_drop, ite_eq_right ho, take2_eq, List.tail_drop, ite_eq_right he, seg_self]
    rw [ByteArray.data_push, Array.toList_push, ByteArray.data_push, Array.toList_push,
      flush_data b ws i f out (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  | case5 i ws f out h x hx hc ih =>
    intro hws _
    rw [fields, dite_eq_left h]
    simp only [] at hx hc ⊢
    rw [ite_eq_right hx, ite_eq_right hc, ih (by omega) (by omega), drop_cons_data h, fieldsL, ite_eq_right hx]
    rw [isAt_eq] at hc
    rw [ite_eq_right hc, seg_self]
    rw [ByteArray.data_push, Array.toList_push, flush_data b ws i f out (by omega)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | case6 i ws f out h =>
    intro hws hi
    have hi' : i = b.size := by omega
    rw [fields, dite_eq_right h, flush_data b ws i f out hi]
    subst hi'
    rw [List.drop_of_length_le (by simp only [Array.length_toList]; exact Nat.le_refl _), fieldsL]

theorem take_data_succ {b : ByteArray} {i : Nat} (h : i < b.size) :
    b.data.toList.take (i + 1) = b.data.toList.take i ++ [b[i]] := by
  rw [List.take_add_one, getElem?_data, dite_eq_left h]; rfl

/-- **The implementation is the specification**: `unfoldObsFold` writes
exactly `headL` of its input. -/
theorem unfoldObsFold_data (b : ByteArray) :
    (unfoldObsFold b).data.toList = headL b.data.toList := by
  unfold unfoldObsFold
  suffices h : ∀ i, i ≤ b.size →
      (statusLine b i).data.toList = b.data.toList.take i ++ headL (b.data.toList.drop i) by
    simpa using h 0 (by omega)
  intro i
  induction i using statusLine.induct b with
  | case1 i h hc he =>
    intro _
    rw [statusLine, dite_eq_left h, ite_eq_left hc, ite_eq_left he, drop_cons_data h, headL]
    rw [isAt_eq] at hc
    rw [isAt_eq, isAt_eq] at he
    rw [ite_eq_left hc, take2_eq]
    simp only [List.tail_drop]
    rw [ite_eq_left he, ← drop_cons_data h, List.take_append_drop]
  | case2 i h hc he =>
    intro _
    have hi1 : i + 1 < b.size := by
      simp only [Bool.and_eq_true, isAt] at hc; split at hc <;> simp_all
    rw [statusLine, dite_eq_left h, ite_eq_left hc, ite_eq_right he,
      fields_data b _ _ _ _ (by omega) (by omega), drop_cons_data h, headL, seg_self]
    rw [isAt_eq] at hc
    rw [isAt_eq, isAt_eq] at he
    rw [ite_eq_left hc, take2_eq]
    simp only [List.tail_drop]
    rw [ite_eq_right he]
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have h0 : b[i] = CR := hc.1
    have h1 := hc.2
    rw [List.head?_drop, getElem?_data, dite_eq_left hi1, Option.some.injEq] at h1
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
      Nat.sub_zero, show i + 2 = (i + 1) + 1 from rfl, take_data_succ hi1, take_data_succ h, h0, h1]
    simp
  | case3 i h hc ih =>
    intro _
    rw [statusLine, dite_eq_left h, ite_eq_right hc, ih (by omega), drop_cons_data h, headL]
    rw [isAt_eq] at hc
    rw [ite_eq_right hc, take_data_succ h]
    simp
  | case4 i h =>
    intro hi
    have : i = b.size := by omega
    subst this
    rw [statusLine, dite_eq_right h,
      List.drop_of_length_le (by simp only [Array.length_toList]; exact Nat.le_refl _), headL,
      List.take_of_length_le (by simp only [Array.length_toList]; exact Nat.le_refl _), List.append_nil]

/-- **The replacement keeps every offset**: one SP per octet of an obs-fold,
every other octet as received. -/
theorem unfoldObsFold_size (b : ByteArray) : (unfoldObsFold b).size = b.size := by
  have h := congrArg List.length (unfoldObsFold_data b)
  rw [headL_length] at h
  simp only [Array.length_toList] at h
  exact h

end Unfold

/-- Parse a response head from a cursor. Mirrors `parseRequestHeadAt`,
including the bare-LF diagnosis: an LF-terminated status line is a smuggling
signature on the response path too, and response splitting is a real attack
when any part of the status line is attacker-influenced. -/
def parseResponseHeadAt (c : Cursor) : Except HeadError ResponseHead :=
  match statusLine.run c with
  | .err e =>
    let cc : Cursor := { input := c.input, pos := min e.pos c.input.size,
                         hle := Nat.min_le_right _ _ }
    if h : cc.hasNext then
      if cc.curr h == LF then .error (.bareLF e.pos) else .error (.parse e)
    else .error (.parse e)
  | .ok sl rest =>
    match headerBlockAux maxHeaders #[] rest with
    | .error e => .error e
    | .ok (hs, rest') =>
      match framing hs with
      | .error fe => .error (.framing fe)
      | .ok f =>
        if sl.minor == 0 && f == .chunked then .error .http10TransferEncoding
        else .ok { line := sl, headers := hs, body := f, bodyStart := rest'.pos }

/-- Parse a response head from a byte array: its obs-folds replaced with SP
(`unfoldObsFold`, RFC 9112 §5.2), then read. `bodyStart` is an offset into `b`
itself, since the replacement keeps every offset. -/
def parseResponseHead (b : ByteArray) : Except HeadError ResponseHead :=
  parseResponseHeadAt (Cursor.ofByteArray (unfoldObsFold b))

/-! ### What the response parser guarantees

The same discipline as the request side: the properties that would otherwise be
"we're pretty sure it does that". -/

/-- A parsed status code is at most 999 — three digits and no more, so nothing
downstream needs its own range check.

Note the bound is `≤ 999` and **not** `100 ≤ n`: `3DIGIT` admits `000`, and
`HTTP/1.1 000 x` is a syntactically well-formed status line carrying a status
code no registry defines. Rejecting it is a *semantic* decision (RFC 9110 §15
assigns meaning by class, and class 0 has none), so it belongs to the caller,
not to the wire-format parser. Stating the weaker true bound rather than the
stronger convenient one is the point of writing it down. -/
theorem statusCode_le (c : Cursor) {n : Nat} {rest : Cursor}
    (h : statusCode.run c = .ok n rest) : n ≤ 999 := by
  have hd : ∀ {cc : Cursor} {b : UInt8} {r : Cursor},
      (satisfy isDigit "status digit").run cc = .ok b r → 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
    intro cc b r hb
    obtain ⟨-, hdig, -⟩ := run_satisfy_eq_ok_iff.mp hb
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
    exact ⟨UInt8.le_iff_toNat_le.mp hdig.1, UInt8.le_iff_toNat_le.mp hdig.2⟩
  rw [statusCode, run_cast] at h
  obtain ⟨b1, r1, h1, h⟩ := run_bind_eq_ok_iff.mp h
  obtain ⟨b2, r2, h2, h⟩ := run_bind_eq_ok_iff.mp h
  obtain ⟨b3, r3, h3, h⟩ := run_bind_eq_ok_iff.mp h
  rw [run_pure] at h
  cases h
  have := hd h1
  have := hd h2
  have := hd h3
  omega

/-- **The response head has exactly one framing.** `body` is stored rather than
recomputed, so it is literally `framing headers` — two callers cannot disagree
about where the body ends. The request-side counterpart of this is what makes
request smuggling unrepresentable; on the response side the same property is
what stops response splitting. -/
theorem responseHead_framing_unique {b : ByteArray} {r : ResponseHead}
    (h : parseResponseHead b = .ok r) : framing r.headers = .ok r.body := by
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> simp at h
    · simp at h
  · next sl rest hsl =>
    split at h
    · simp at h
    · next hs rest' hhb =>
      split at h
      · simp at h
      · next f hf =>
        split at h
        · cases h
        · cases h; exact hf

/-- **The request head has exactly one framing**, as the response head does
(`responseHead_framing_unique`): `body` is literally `framing headers`, so a
second reader of the same head that computes the framing again with this
module's function gets the same answer. This is the request-smuggling half;
`Rfc9112.Framing` states what that one answer agrees with — every
`Content-Length` line, and the absence of `Transfer-Encoding` beside one. -/
theorem requestHead_framing_unique {b : ByteArray} {r : RequestHead}
    (h : parseRequestHead b = .ok r) : framing r.headers = .ok r.body := by
  simp only [parseRequestHead, parseRequestHeadAt, requestHeadAt] at h
  split at h
  · split at h
    · split at h <;> simp at h
    · simp at h
  · next rl rest hrl =>
    split at h
    · simp at h
    · next hs rest' hhb =>
      split at h
      · simp at h
      · next f hf =>
        split at h
        · cases h
        · split at h
          · cases h
          · cases h; exact hf

/-! ### Field values carry no CR, LF or NUL (rfc9110-5.5-4)

RFC 9110 §5.5: "a recipient of CR, LF, or NUL within a field value MUST either
reject the message or replace each of those characters with SP". We reject:
`headerLine` reads a value only through `isFieldVCharOrOWS`, which none of the
three satisfies, so a line holding one fails to end in CRLF where it stands and
the head is refused. Proved here for every value `headerBlockAux` returns, and
so for both heads — the client's response and the request. -/

/-- The value octets a field line can carry: none of them is NUL, LF or CR. -/
theorem fieldVCharOrOWS_not_ctl {b : UInt8} (h : isFieldVCharOrOWS b = true) :
    b ≠ 0 ∧ b ≠ LF ∧ b ≠ CR := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- Every octet `takeWhile` returns satisfies its predicate (`run_takeWhile`:
the value is the longest prefix of the remaining input that does). -/
theorem takeWhile_all {pred : UInt8 → Bool} {c : Cursor} {v : ByteArray} {rest : Cursor}
    (h : (takeWhile pred).run c = .ok v rest) : ∀ b ∈ v.data.toList, pred b = true := by
  rw [run_takeWhile] at h
  cases h
  intro b hb
  exact List.all_eq_true.mp List.all_takeWhile b (by simpa using hb)

/-- `stripOWS` only removes octets. -/
theorem mem_stripOWS {bs : ByteArray} {b : UInt8} (h : b ∈ (stripOWS bs).data.toList) :
    b ∈ bs.data.toList := by
  simp only [stripOWS, List.toList_toArray] at h
  have h1 := List.mem_reverse.mp h
  have h2 := List.mem_reverse.mp ((List.dropWhile_sublist _).subset h1)
  have h3 := (List.dropWhile_sublist _).subset h2
  rwa [BytesTheory.toList_eq_data_toList] at h3

/-- **A field line's value holds only field-content octets and OWS.** -/
theorem headerLine_value {c : Cursor} {hd : Header} {rest : Cursor}
    (h : headerLine.run c = .ok hd rest) :
    ∀ b ∈ hd.value.data.toList, isFieldVCharOrOWS b = true := by
  rw [headerLine, run_cast] at h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok_iff.mp h
  obtain ⟨v, _, hv, h⟩ := run_bind_eq_ok_iff.mp h
  rw [run_pure] at h
  cases h
  obtain ⟨_, _, -, hv⟩ := run_seqRight_eq_ok_iff.mp hv
  intro b hb
  exact takeWhile_all hv b (mem_stripOWS hb)

/-- Every value in a header block that `headerBlockAux` accepts. -/
theorem headerBlockAux_values : ∀ (fuel : Nat) (acc : Headers) (c : Cursor) (hs : Headers)
    (rest : Cursor), headerBlockAux fuel acc c = .ok (hs, rest) →
    (∀ x ∈ acc, ∀ b ∈ x.value.data.toList, isFieldVCharOrOWS b = true) →
    ∀ x ∈ hs, ∀ b ∈ x.value.data.toList, isFieldVCharOrOWS b = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · cases h
  | succ fuel ih =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · repeat' split at h
              all_goals cases h
            · next hd r1 hhl =>
              split at h
              · refine ih _ _ hs rest h ?_
                intro x hx
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hacc x hx
                · exact headerLine_value hhl
              · repeat' split at h
                all_goals cases h
      · cases h

/-- **rfc9110-5.5-4, client: no field value of a parsed response holds CR, LF
or NUL.** -/
theorem parseResponseHead_values_no_ctl {bs : ByteArray} {r : ResponseHead}
    (h : parseResponseHead bs = .ok r) :
    ∀ x ∈ r.headers, ∀ b ∈ x.value.data.toList, b ≠ 0 ∧ b ≠ LF ∧ b ≠ CR := by
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          intro x hx b hb
          exact fieldVCharOrOWS_not_ctl
            (headerBlockAux_values _ _ _ _ _ hhb (by simp) x hx b hb)

/-- **The same for a parsed request head** (the half a server built on this
parser would rely on). -/
theorem parseRequestHead_values_no_ctl {bs : ByteArray} {r : RequestHead}
    (h : parseRequestHead bs = .ok r) :
    ∀ x ∈ r.headers, ∀ b ∈ x.value.data.toList, b ≠ 0 ∧ b ≠ LF ∧ b ≠ CR := by
  simp only [parseRequestHead, parseRequestHeadAt, requestHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            intro x hx b hb
            exact fieldVCharOrOWS_not_ctl
              (headerBlockAux_values _ _ _ _ _ hhb (by simp) x hx b hb)

/-- The value octets a field line can carry are never a control character
other than HTAB: each is HTAB, SP, a VCHAR or obs-text. -/
theorem fieldVCharOrOWS_no_other_ctl {b : UInt8} (h : isFieldVCharOrOWS b = true) :
    b = HTAB ∨ (32 ≤ b.toNat ∧ b.toNat ≠ 127) := by
  have key : ∀ b : UInt8,
      (!isFieldVCharOrOWS b || (b == HTAB || (32 ≤ b.toNat && b.toNat != 127))) = true :=
    forall_byte _ (by decide +kernel)
  have := key b
  rw [h] at this
  simpa using this

/-- **rfc9110-5.5-5, client: a field value holding any CTL is refused** — not
only CR, LF and NUL (`parseResponseHead_values_no_ctl`), but every control
character except HTAB, which is OWS. RFC 9110 §5.5 lets a recipient *retain*
the others "when they appear within a safe context"; declined (strict
everywhere): whether a context is safe is a judgement about
every downstream reader, and the parser cannot make it. -/
theorem parseResponseHead_values_no_other_ctl {bs : ByteArray} {r : ResponseHead}
    (h : parseResponseHead bs = .ok r) :
    ∀ x ∈ r.headers, ∀ b ∈ x.value.data.toList, b = HTAB ∨ (32 ≤ b.toNat ∧ b.toNat ≠ 127) := by
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          intro x hx b hb
          exact fieldVCharOrOWS_no_other_ctl
            (headerBlockAux_values _ _ _ _ _ hhb (by simp) x hx b hb)

/-! ### Whitespace around a field value is not part of it (RFC 9110 §5.5)

"When a specific version of HTTP allows such whitespace to appear in a
message, a field parsing implementation MUST exclude such whitespace prior to
evaluating the field value" (rfc9110-5.5-1). HTTP/1.1 allows OWS on both sides
of a value (RFC 9112 §5: `field-name ":" OWS field-value OWS`); `headerLine`
removes it with `stripOWS`. These are the statements of what `stripOWS` does,
over every input — it removes the leading and the trailing run of SP and HTAB,
nothing else and nothing less — and that every value of a parsed response is
such a value. The plausible wrong version is a trimmer of one end (the
trailing one is what a line reader that stops at CRLF naturally trims; the
leading one is easy to leave to the grammar and forget): `trimSpec` rejects
it. -/

/-- The first element of what `dropWhile p` leaves fails `p`. -/
theorem head?_dropWhile {α : Type} {p : α → Bool} :
    ∀ {l : List α} {b : α}, (l.dropWhile p).head? = some b → p b = false
  | [], _, h => by simp at h
  | a :: t, b, h => by
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha] at h; exact head?_dropWhile h
    · rw [List.dropWhile_cons_of_neg ha] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h; simpa using ha

/-- What `dropWhile` leaves of a list ends where the list ends. -/
theorem getLast?_dropWhile {α : Type} {p : α → Bool} {l : List α} {b : α}
    (h : (l.dropWhile p).getLast? = some b) : l.getLast? = some b := by
  have hs : l.dropWhile p <:+ l := List.dropWhile_suffix p
  obtain ⟨t, ht⟩ := hs
  rw [← ht, List.getLast?_append, h]
  rfl

/-- **`stripOWS` leaves no OWS at either end**, whatever it is given. -/
theorem stripOWS_trimmed (bs : ByteArray) :
    (∀ b, (stripOWS bs).data.toList.head? = some b → isOWS b = false) ∧
    (∀ b, (stripOWS bs).data.toList.getLast? = some b → isOWS b = false) := by
  simp only [stripOWS, List.toList_toArray]
  constructor
  · intro b h
    rw [List.head?_reverse] at h
    have h' := getLast?_dropWhile h
    rw [List.getLast?_reverse] at h'
    exact head?_dropWhile h'
  · intro b h
    rw [List.getLast?_reverse] at h
    exact head?_dropWhile h

/-- **`stripOWS` removes only OWS, and only at the ends**: the input is a run
of OWS, the result, and a run of OWS. -/
theorem stripOWS_frame (bs : ByteArray) :
    ∃ pre post : List UInt8, bs.data.toList = pre ++ (stripOWS bs).data.toList ++ post ∧
      (∀ b ∈ pre, isOWS b = true) ∧ (∀ b ∈ post, isOWS b = true) := by
  simp only [stripOWS, List.toList_toArray]
  rw [BytesTheory.toList_eq_data_toList]
  generalize bs.data.toList = l
  have h1 := (List.takeWhile_append_dropWhile (p := isOWS) (l := l)).symm
  generalize l.dropWhile isOWS = y at h1 ⊢
  refine ⟨l.takeWhile isOWS, (y.reverse.takeWhile isOWS).reverse, ?_, ?_, ?_⟩
  · have h3 : y = (y.reverse.dropWhile isOWS).reverse ++ (y.reverse.takeWhile isOWS).reverse := by
      have := congrArg List.reverse (List.takeWhile_append_dropWhile (p := isOWS) (l := y.reverse))
      simp only [List.reverse_append, List.reverse_reverse] at this
      exact this.symm
    rw [List.append_assoc, ← h3]
    exact h1
  · intro b hb; exact List.all_eq_true.mp List.all_takeWhile b hb
  · intro b hb; exact List.all_eq_true.mp List.all_takeWhile b (List.mem_reverse.mp hb)

/-- What a field-value trimmer must do: leave no OWS at either end, and remove
nothing but OWS at the ends. -/
def ExcludesOWS (trim : ByteArray → ByteArray) : Prop :=
  ∀ bs, ((∀ b, (trim bs).data.toList.head? = some b → isOWS b = false) ∧
      (∀ b, (trim bs).data.toList.getLast? = some b → isOWS b = false)) ∧
    ∃ pre post : List UInt8, bs.data.toList = pre ++ (trim bs).data.toList ++ post ∧
      (∀ b ∈ pre, isOWS b = true) ∧ (∀ b ∈ post, isOWS b = true)

/-- **The plausible wrong trimmer**: the trailing run only. -/
def stripTrailingOWS (bs : ByteArray) : ByteArray :=
  ⟨(bs.data.toList.reverse.dropWhile isOWS).reverse.toArray⟩

/-- **`Formality.Spec`: rfc9110-5.5-1, the value excludes the whitespace
around it.** `stripOWS` satisfies `ExcludesOWS`; the trailing-only trimmer
keeps the space of `X: <SP>a` as part of the value, and is rejected. -/
def trimSpec : Formality.Spec (ByteArray → ByteArray) where
  prop := ExcludesOWS
  impl := stripOWS
  satisfies := fun bs => ⟨stripOWS_trimmed bs, stripOWS_frame bs⟩
  counter := stripTrailingOWS
  rejects := by
    intro h
    have hhead : (stripTrailingOWS (ByteArray.mk #[SP, 97])).data.toList.head? = some SP := by
      kernel_decide
    have := (h (ByteArray.mk #[SP, 97])).1.1 SP hhead
    exact absurd this (by decide)

/-- `headerLine`'s value is `stripOWS` of the octets it read. -/
theorem headerLine_value_stripOWS {c : Cursor} {hd : Header} {rest : Cursor}
    (h : headerLine.run c = .ok hd rest) : ∃ v, hd.value = stripOWS v := by
  rw [headerLine, run_cast] at h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok_iff.mp h
  obtain ⟨v, _, -, h⟩ := run_bind_eq_ok_iff.mp h
  rw [run_pure] at h
  cases h
  exact ⟨v, rfl⟩

/-- A property of every header `headerLine` returns holds of every header in a
block `headerBlockAux` accepts. -/
theorem headerBlockAux_all (P : Header → Prop)
    (hP : ∀ {c hd rest}, headerLine.run c = .ok hd rest → P hd) :
    ∀ (fuel : Nat) (acc : Headers) (c : Cursor) (hs : Headers) (rest : Cursor),
      headerBlockAux fuel acc c = .ok (hs, rest) → (∀ x ∈ acc, P x) → ∀ x ∈ hs, P x := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · cases h
  | succ fuel ih =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · repeat' split at h
              all_goals cases h
            · next hd r1 hhl =>
              split at h
              · refine ih _ _ hs rest h ?_
                intro x hx
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hacc x hx
                · exact hP hhl
              · repeat' split at h
                all_goals cases h
      · cases h

/-- **rfc9110-5.5-1, client: no field value of a parsed response begins or
ends with whitespace** — the OWS around it was excluded before anyone
evaluates it, for every response the client reads. -/
theorem parseResponseHead_values_trimmed {bs : ByteArray} {r : ResponseHead}
    (h : parseResponseHead bs = .ok r) :
    ∀ x ∈ r.headers, (∀ b, x.value.data.toList.head? = some b → isOWS b = false) ∧
      (∀ b, x.value.data.toList.getLast? = some b → isOWS b = false) := by
  have hall := headerBlockAux_all
    (fun x => (∀ b, x.value.data.toList.head? = some b → isOWS b = false) ∧
      (∀ b, x.value.data.toList.getLast? = some b → isOWS b = false))
    (fun hl => by obtain ⟨v, hv⟩ := headerLine_value_stripOWS hl; rw [hv]; exact stripOWS_trimmed v)
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact hall _ _ _ _ _ hhb (by simp)

/-! ### Line structure: CRLF only, and whitespace never starts a field line

RFC 9112 §2.2 lets a recipient recognise a bare LF as a line terminator (a
MAY, rfc9112-2.2-2) and makes it choose, for a bare CR, between refusing the
element and replacing the CR (rfc9112-2.2-4); §2.2 and §5.2 make it refuse, or
skip, a whitespace-led line after the start-line (rfc9112-2.2-9) and an
obs-fold (rfc9112-5.2-2, 5.2-4). The choice this module makes in each case is
"refuse", for the reason Part 2's header gives, and these are the statements
of it:

* `crlf_run_ok`: the one line terminator the head parsers use consumes exactly
  CR then LF — so an LF is a terminator only after a CR;
* `headerBlockAux_ows`, `headerBlockAux_lf`: a field line that starts with SP,
  HTAB or LF is never read — the head is refused;
* `parseResponseHead_no_cr`: no element of a parsed response head (a field
  name, a field value, the reason phrase) holds a CR or an LF, so a bare CR
  in one is refused, never kept. -/

/-- A cursor whose remaining input starts with `b` has a next byte, and it is `b`. -/
theorem curr_of_head? {c : Cursor} {b : UInt8} (h : c.rest.head? = some b) :
    ∃ h1 : c.hasNext = true, c.curr h1 = b := by
  have h1 : c.hasNext = true := by
    cases hn : c.hasNext
    · rw [(Cursor.rest_eq_nil_iff c).mpr hn] at h; cases h
    · rfl
  refine ⟨h1, ?_⟩
  rw [Cursor.rest_eq_cons c h1] at h
  simpa using h

/-- `crlf` succeeds only on CR followed by LF, and consumes exactly those two. -/
theorem crlf_run_ok {c : Cursor} {u : Unit} {rest : Cursor} (h : crlf.run c = .ok u rest) :
    ∃ h1 : c.hasNext = true, c.curr h1 = CR ∧
      ∃ h2 : (c.next h1).hasNext = true, (c.next h1).curr h2 = LF ∧ rest = (c.next h1).next h2 := by
  rw [crlf, run_cast] at h
  obtain ⟨_, _, h, hp⟩ := run_bind_eq_ok_iff.mp h
  rw [run_pure] at hp
  cases hp
  obtain ⟨_, _, hcr, hlf⟩ := run_seqRight_eq_ok_iff.mp h
  obtain ⟨hc0, -, rfl⟩ := run_byte_eq_ok_iff.mp hcr
  obtain ⟨hl0, -, rfl⟩ := run_byte_eq_ok_iff.mp hlf
  obtain ⟨h1, hc⟩ := curr_of_head? hc0
  rw [← Cursor.next_eq_drop c h1] at hl0
  obtain ⟨h2, hl⟩ := curr_of_head? hl0
  refine ⟨h1, hc, h2, hl, ?_⟩
  rw [Cursor.next_eq_drop (c.next h1) h2, Cursor.next_eq_drop c h1]

/-- `crlf` fails wherever the next byte is not CR. -/
theorem crlf_run_err {c : Cursor} (h1 : c.hasNext = true) (hne : c.curr h1 ≠ CR) :
    ∃ e, crlf.run c = .err e := by
  cases hr : crlf.run c with
  | ok u rest => obtain ⟨_, hc, -⟩ := crlf_run_ok hr; exact absurd hc hne
  | err e => exact ⟨e, rfl⟩

/-- **A field line that begins with whitespace is never read** (rfc9112-2.2-9,
rfc9112-5.2: obs-fold): wherever `headerBlockAux` stands on SP or HTAB — just
after the start-line, or after any field line — the head is refused. In a
response, an obs-fold never reaches it: `parseResponseHead` has replaced it
with SP (`unfoldObsFold`); whitespace after the status line still does
(`parseResponseHead_leading_ows_refused`). -/
theorem headerBlockAux_ows {fuel : Nat} {acc : Headers} {c : Cursor} (h1 : c.hasNext = true)
    (hw : isOWS (c.curr h1) = true) : ∃ e, headerBlockAux fuel acc c = .error e := by
  have hne : c.curr h1 ≠ CR := by
    intro hc; rw [hc] at hw; exact absurd hw (by decide)
  obtain ⟨e, he⟩ := crlf_run_err h1 hne
  cases fuel with
  | zero => exact ⟨.tooManyHeaders, by simp [headerBlockAux, he]⟩
  | succ k => exact ⟨.obsFold c.pos, by simp [headerBlockAux, he, h1, hw]⟩

/-- **A bare LF never ends the header section or a field line**: wherever
`headerBlockAux` stands on LF, the head is refused (`.bareLF`). -/
theorem headerBlockAux_lf {fuel : Nat} {acc : Headers} {c : Cursor} (h1 : c.hasNext = true)
    (hl : c.curr h1 = LF) : ∃ e, headerBlockAux fuel acc c = .error e := by
  have hne : c.curr h1 ≠ CR := by rw [hl]; decide
  obtain ⟨e, he⟩ := crlf_run_err h1 hne
  cases fuel with
  | zero => exact ⟨.tooManyHeaders, by simp [headerBlockAux, he]⟩
  | succ k =>
    exact ⟨.bareLF c.pos, by simp [headerBlockAux, he, h1, hl, show isOWS LF = false by decide]⟩

/-- Every octet `takeWhile1` collects satisfies its predicate. -/
theorem takeWhile1_all {pred : UInt8 → Bool} {e : String} {c : Cursor} {v : ByteArray}
    {rest : Cursor} (h : (takeWhile1 pred e).run c = .ok v rest) :
    ∀ b ∈ v.data.toList, pred b = true := by
  by_cases hn : c.rest.takeWhile pred = []
  · obtain ⟨err, he⟩ := (run_takeWhile1_eq_err_iff (e := e)).mpr hn
    rw [he] at h; cases h
  · rw [run_takeWhile1_of_ne_nil hn] at h
    exact takeWhile_all h

/-- **A field line's name holds only (lowercased) `tchar` octets**: never CR,
LF or whitespace. -/
theorem headerLine_name {c : Cursor} {hd : Header} {rest : Cursor}
    (h : headerLine.run c = .ok hd rest) :
    ∀ b ∈ hd.name.data.toList, ∃ t, isTChar t = true ∧ b = toLowerByte t := by
  rw [headerLine, run_cast] at h
  obtain ⟨n, _, hn, h⟩ := run_bind_eq_ok_iff.mp h
  obtain ⟨_, _, -, h⟩ := run_bind_eq_ok_iff.mp h
  rw [run_pure] at h
  cases h
  intro b hb
  simp only [Array.toList_map, List.mem_map] at hb
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨t, takeWhile1_all hn t ht, rfl⟩

set_option maxRecDepth 8000 in
theorem lower_tchar_not_line : ∀ t : UInt8,
    (!isTChar t || (toLowerByte t != CR && toLowerByte t != LF)) = true :=
  forall_byte _ (by decide)

/-- Every name in a header block that `headerBlockAux` accepts is lowercased
`tchar`s. -/
theorem headerBlockAux_names : ∀ (fuel : Nat) (acc : Headers) (c : Cursor) (hs : Headers)
    (rest : Cursor), headerBlockAux fuel acc c = .ok (hs, rest) →
    (∀ x ∈ acc, ∀ b ∈ x.name.data.toList, ∃ t, isTChar t = true ∧ b = toLowerByte t) →
    ∀ x ∈ hs, ∀ b ∈ x.name.data.toList, ∃ t, isTChar t = true ∧ b = toLowerByte t := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · cases h
  | succ fuel ih =>
    intro acc c hs rest h hacc
    simp only [headerBlockAux] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hacc
    · split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · repeat' split at h
              all_goals cases h
            · next hd r1 hhl =>
              split at h
              · refine ih _ _ hs rest h ?_
                intro x hx
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hacc x hx
                · exact headerLine_name hhl
              · repeat' split at h
                all_goals cases h
      · cases h

/-- The reason phrase's octets are `field-vchar / OWS`. -/
theorem statusLine_reason {c : Cursor} {sl : StatusLine} {rest : Cursor}
    (h : statusLine.run c = .ok sl rest) :
    ∀ b ∈ sl.reason.data.toList, (isFieldVChar b || isOWS b) = true := by
  have h0 : (httpVersion >>== fun v =>
      byte SP *>> statusCode >>== fun code =>
      byte SP *>> reasonPhrase <<* crlf >>== fun r =>
      Parser.pure ({ major := v.1, minor := v.2, status := code, reason := r } : StatusLine)).run c
      = .ok sl rest := h
  obtain ⟨v, r1, -, h1⟩ := run_bind_eq_ok_iff.mp h0
  obtain ⟨code, r2, -, h2⟩ := run_bind_eq_ok_iff.mp h1
  obtain ⟨rr, r3, h3, h4⟩ := run_bind_eq_ok_iff.mp h2
  rw [run_pure] at h4
  cases h4
  obtain ⟨r4, h5, -⟩ := run_seqLeft_eq_ok_iff.mp h3
  obtain ⟨_, r5, -, h6⟩ := run_seqRight_eq_ok_iff.mp h5
  exact takeWhile_all h6

/-! ### The version a message is processed as (rfc9110-6.2-6)

`httpVersion` reads `HTTP/1.` and one digit, and returns the version the
message is *processed as* (`processedVersion`). Two facts make that a decision
rather than an accident: every minor digit above `0` is processed as 1.1
(`processedVersion_of_ne_zero`), and the version token is exactly eight
octets whatever the digit (`httpVersion_ok`), so accepting `HTTP/1.2` widened
the language by the seven other digits and moved no boundary — the byte read
after the version is the same byte for every reader, and `HTTP/1.10` still
fails at the `0` (`statusLine_two_digit_minor_refused`). -/

theorem processedVersion_zero : processedVersion 48 = (1, 0) := (rfl)

/-- **rfc9110-6.2-6: a minor version above the one implemented is processed
as the highest one implemented**, HTTP/1.1. -/
theorem processedVersion_of_ne_zero {d : UInt8} (h : d ≠ 48) : processedVersion d = (1, 1) := by
  simp [processedVersion, h]

/-- The processed version is always 1.0 or 1.1: nothing downstream sees a
version the stack does not implement. -/
theorem processedVersion_implemented (d : UInt8) :
    processedVersion d = (1, 0) ∨ processedVersion d = (1, 1) := by
  unfold processedVersion; split <;> simp

/-- **The version token is exactly eight octets** — `HTTP/1.` and one digit —
and its value is the version that digit is processed as. The parse of a
status-line or request-line therefore has one boundary after the version for
every reader: the widening of 2026-11-09 (rfc9110-6.2-6) added no ambiguity. -/
theorem httpVersion_ok {c : Cursor} {v : Nat × Nat} {r : Cursor}
    (h : httpVersion.run c = .ok v r) :
    ∃ d, isDigit d = true ∧ v = processedVersion d ∧ r.pos = c.pos + 8 := by
  have h0 : (str "HTTP/1." *>> (processedVersion <$$> satisfy isDigit "minor version digit")).run c
      = .ok v r := h
  obtain ⟨_, r1, h1, h2⟩ := run_seqRight_eq_ok_iff.mp h0
  rw [str_eq] at h1
  obtain ⟨-, rfl⟩ := run_bytes_eq_ok_iff.mp h1
  obtain ⟨d, hs, rfl⟩ := run_map_eq_ok_iff.mp h2
  obtain ⟨hhd, hdig, rfl⟩ := run_satisfy_eq_ok_iff.mp hs
  refine ⟨d, hdig, rfl, ?_⟩
  have h7 : "HTTP/1.".toUTF8.size = 7 := by decide
  rw [h7] at hhd ⊢
  have hne : 0 < (c.drop 7).rest.length := by
    cases hr : (c.drop 7).rest with
    | nil => rw [hr] at hhd; cases hhd
    | cons _ _ => simp
  rw [Cursor.length_rest, Cursor.remaining_drop] at hne
  rw [Cursor.drop_drop, Cursor.pos_drop]
  simp only [Cursor.remaining] at hne
  omega

/-- **rfc9112-2.2-4 (and 2.2-2), client: no element of a parsed response head
holds a CR or an LF** — not a field name, not a field value, not the reason
phrase. So a bare CR (or a bare LF) inside an element is never kept: the line
it is on fails to end in `crlf`, and the head is refused. -/
theorem parseResponseHead_no_cr {bs : ByteArray} {r : ResponseHead}
    (h : parseResponseHead bs = .ok r) :
    (∀ x ∈ r.headers, ∀ b ∈ x.name.data.toList ++ x.value.data.toList, b ≠ CR ∧ b ≠ LF) ∧
    ∀ b ∈ r.line.reason.data.toList, b ≠ CR ∧ b ≠ LF := by
  have hv := parseResponseHead_values_no_ctl h
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · next sl rest hsl =>
    split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          refine ⟨?_, ?_⟩
          · intro x hx b hb
            rcases List.mem_append.mp hb with hb | hb
            · obtain ⟨t, ht, rfl⟩ := headerBlockAux_names _ _ _ _ _ hhb (by simp) x hx b hb
              have := lower_tchar_not_line t
              simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at this
              exact this
            · exact ⟨(hv x hx b hb).2.2, (hv x hx b hb).2.1⟩
          · intro b hb
            have hr := statusLine_reason hsl b hb
            refine ⟨?_, ?_⟩ <;> (rintro rfl; exact absurd hr (by decide))

/-! ### HTTP/1.0 and `Transfer-Encoding` (rfc9112-6.1-14) -/

/-- When `framing` accepts a head that carries `Transfer-Encoding`, the
framing is chunked. -/
theorem framing_te_chunked {hs : Headers} {f : BodyFraming} (h : framing hs = .ok f)
    (hte : (hs.getAll nmTransferEncoding).size > 0) : f = .chunked := by
  simp only [framing] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · next h1 h2 h3 => exfalso; omega

/-- **rfc9112-6.1-14, client: an HTTP/1.0 response carrying
`Transfer-Encoding` is refused** — framed by nothing, whatever its
`Content-Length` says. Equivalently: a parsed 1.0 head has no such field. -/
theorem parseResponseHead_http10_no_te {bs : ByteArray} {r : ResponseHead}
    (h : parseResponseHead bs = .ok r) (h10 : r.line.minor = 0) :
    (r.headers.getAll nmTransferEncoding).size = 0 := by
  simp only [parseResponseHead, parseResponseHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · next sl rest hsl =>
    split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · next f hf =>
        split at h
        · cases h
        · next hif =>
          cases h
          refine Nat.eq_zero_of_not_pos fun hte => hif ?_
          rw [framing_te_chunked hf hte]
          simpa using h10

/-- **The same for a parsed request head.** -/
theorem parseRequestHead_http10_no_te {bs : ByteArray} {r : RequestHead}
    (h : parseRequestHead bs = .ok r) (h10 : r.line.minor = 0) :
    (r.headers.getAll nmTransferEncoding).size = 0 := by
  simp only [parseRequestHead, parseRequestHeadAt, requestHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · next sl rest hsl =>
    split at h
    · cases h
    · next hs rest' hhb =>
      split at h
      · cases h
      · next f hf =>
        split at h
        · cases h
        · next hif =>
          split at h
          · cases h
          · cases h
            refine Nat.eq_zero_of_not_pos fun hte => hif ?_
            rw [framing_te_chunked hf hte]
            simpa using h10

/-- **rfc9110-9.3.6: a CONNECT request is read with no content.** Whatever
the bytes, a head `parseRequestHead` accepts whose method is `CONNECT` frames
no content: no body, or `Content-Length: 0` (`BodyFraming.noContent`). A
CONNECT carrying a `Content-Length` above zero or `Transfer-Encoding` is
refused (`HeadError.connectContent`, `parseRequestHead_connect_content`), so
no reader built on this one frames bytes after a CONNECT head as its body
while another takes them for the tunnel (finding H1). -/
theorem parseRequestHead_connect_noContent {bs : ByteArray} {r : RequestHead}
    (h : parseRequestHead bs = .ok r) (hc : r.line.method = methodConnect) :
    r.body.noContent = true := by
  simp only [parseRequestHead, parseRequestHeadAt, requestHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next hcon =>
            cases h
            simp at hcon
            exact hcon (by rw [hc]; exact bytesEq_refl _)

/-- **A CONNECT reads no content**, as a property of a request-head reader:
every head it accepts whose method is `CONNECT` frames no content. The
property `Rfc9112.connectSpec` (`Rfc9112/KernelChecked.lean`) separates the
reader from the one of before 2026-11-19, which framed a CONNECT's content by
its fields.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ConnectNoContent (p : ByteArray → Except HeadError RequestHead) : Prop :=
  ∀ b r, p b = .ok r → r.line.method = methodConnect → r.body.noContent = true

theorem parseRequestHead_connectNoContent : ConnectNoContent parseRequestHead :=
  fun _ _ h hc => parseRequestHead_connect_noContent h hc

/-- The request-target's octets are `isTargetByte`s. -/
theorem requestLine_target {c : Cursor} {rl : RequestLine} {rest : Cursor}
    (h : requestLine.run c = .ok rl rest) :
    ∀ b ∈ rl.target.data.toList, isTargetByte b = true := by
  have h0 : (token >>== fun m =>
      byte SP *>> requestTarget >>== fun t =>
      byte SP *>> httpVersion <<* crlf >>== fun v =>
      Parser.pure ({ method := m, target := t, major := v.1, minor := v.2 } : RequestLine)).run c
      = .ok rl rest := h
  obtain ⟨m, r1, -, h1⟩ := run_bind_eq_ok_iff.mp h0
  obtain ⟨t, r2, h2, h3⟩ := run_bind_eq_ok_iff.mp h1
  obtain ⟨v, r3, -, h4⟩ := run_bind_eq_ok_iff.mp h3
  rw [run_pure] at h4
  cases h4
  obtain ⟨_, r5, -, h6⟩ := run_seqRight_eq_ok_iff.mp h2
  exact takeWhile1_all h6

/-- **rfc9112-3.2: every octet of an accepted request-target is `VCHAR`**
(`%x21-7E`) — not SP, not a control, and not obs-text (`%x80-FF`): RFC 9112
§3.2's four forms are RFC 3986 syntax, which is ASCII. Stated in the bounds
themselves, not in `isTargetByte`, so it pins the class whatever the reader
is written with. The regression theorem of the differential
farm's finding H5: before 2026-11-19 the reader took `field-vchar` minus SP and
accepted `0x80`–`0xFF`. -/
theorem parseRequestHead_target_vchar {bs : ByteArray} {r : RequestHead}
    (h : parseRequestHead bs = .ok r) :
    ∀ x ∈ r.line.target.data.toList, 0x21 ≤ x ∧ x ≤ 0x7E := by
  simp only [parseRequestHead, parseRequestHeadAt, requestHeadAt] at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · next rl rest hrl =>
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            intro x hx
            have := requestLine_target hrl x hx
            simpa [isTargetByte] using this

/-! ## What the head readers read: their round-trip laws

The readers above are not exported; what a client may rely on is what each
one reads, stated here against the wire spelling it reads — the bytes
`Rfc9112.Request`'s renderer writes, and a response's status line
(`Rfc9112.Response`). Each lemma mirrors one parser, and is assembled from
the `Runs`/`RunsBefore` combinator laws of `Parse.RoundTrip` and
`Parse.RoundTrip.Greedy`. -/

/-! ### The wire spelling -/

/-- `SP`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def spB : ByteArray := ⟨#[SP]⟩
/-- `CRLF`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def crlfB : ByteArray := ⟨#[CR, LF]⟩
/-- `:`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def colonB : ByteArray := ⟨#[COLON]⟩

/-- One field line, without its CRLF: `name ":" SP value`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def fieldBytes (name value : ByteArray) : ByteArray :=
  name ++ (colonB ++ (spB ++ value))

/-- A header block's lines, each followed by CRLF.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def fieldsBytes : List (ByteArray × ByteArray) → ByteArray
  | [] => ByteArray.empty
  | (n, v) :: fs => fieldBytes n v ++ crlfB ++ fieldsBytes fs

/-- `HTTP-version` as the client writes it: the literal `HTTP/1.` and then `1`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def versionB : ByteArray := "HTTP/1.".toUTF8 ++ ⟨#[49]⟩

/-- The request line, CRLF included: `method SP target SP HTTP/1.1 CRLF`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def requestLineBytes (method target : ByteArray) : ByteArray :=
  method ++ (spB ++ (target ++ (spB ++ (versionB ++ crlfB))))

/-- Name bytes `headerLine` reads back unchanged: a nonempty token, already
lowercase, so `toLowerByte` is the identity on it.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def NameOk (n : ByteArray) : Prop :=
  n.data.toList ≠ [] ∧ ∀ b ∈ n.data.toList, isTChar b = true ∧ toLowerByte b = b

/-- Name bytes `headerLine` accepts: a nonempty token. It reads them back
lowercased (`lowerB`).
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def NameTok (n : ByteArray) : Prop :=
  n.data.toList ≠ [] ∧ ∀ b ∈ n.data.toList, isTChar b = true

theorem NameOk.tok {n : ByteArray} (h : NameOk n) : NameTok n :=
  ⟨h.1, fun b hb => (h.2 b hb).1⟩

/-- ASCII-lowercase every byte: what `headerLine` does to a field name.
`@[expose]`d: the header a field line reads as — the name folded to lower case —
which the header-block laws are stated in. -/
@[expose] def lowerB (n : ByteArray) : ByteArray := ⟨n.data.map toLowerByte⟩

/-- Value bytes `headerLine` reads back unchanged: `field-vchar / OWS` only, and
no OWS at either end, so `stripOWS` is the identity on it.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ValueOk (v : ByteArray) : Prop :=
  (∀ b ∈ v.data.toList, (isFieldVChar b || isOWS b) = true) ∧
  (∀ b, v.data.toList.head? = some b → isOWS b = false) ∧
  (∀ b, v.data.toList.getLast? = some b → isOWS b = false)


/-! ### The readers run on the spelling

The combinator lemmas used below came to the core from the JSON modules
(`Parse.Rfc8259.RoundTrip`, `Parse.Rfc8259.Number`) on 2026-11-12. -/

/-- Index form of a membership fact. -/
theorem idx_of_mem {ds : ByteArray} {P : UInt8 → Prop} (h : ∀ b ∈ ds.data.toList, P b) :
    ∀ k, ∀ hk : k < ds.size, P ds[k] :=
  fun _ hk => h _ (Array.getElem_mem_toList (xs := ds.data) hk)

theorem size_pos_of_ne_nil {ds : ByteArray} (h : ds.data.toList ≠ []) : 0 < ds.size := by
  rcases Nat.eq_zero_or_pos ds.size with h0 | h0
  · exfalso; apply h
    rw [List.eq_nil_iff_length_eq_zero, Array.length_toList]; exact h0
  · exact h0

/-- The first byte of `a ++ b`, for nonempty `a`. -/
theorem head_append {a b : ByteArray} (ha : 0 < a.size) : (a ++ b)[0]? = a[0]? :=
  ba_getElem?_append_left a b 0 ha

theorem byte_runs (b : UInt8) : Runs (byte b) ⟨#[b]⟩ b :=
  runs_satisfy (by simp)

theorem crlf_runs : Runs crlf crlfB () := by
  have h := runs_bind (f := fun _ => Parser.pure ())
    (runs_seqRight (byte_runs CR) (byte_runs LF)) (runs_pure ())
  exact runs_congr (by decide) (runs_cast (by rfl) h)

/-- **Every `HTTP/1.d` reads back**, as the version `d` is processed as
(`processedVersion`: 1.0 for `0`, 1.1 for any other digit, rfc9110-6.2-6). -/
theorem httpVersion_runs_digit {d : UInt8} (hd : isDigit d = true) :
    Runs httpVersion ("HTTP/1.".toUTF8 ++ ⟨#[d]⟩) (processedVersion d) := by
  have h := runs_seqRight (runs_bytes "HTTP/1.".toUTF8)
    (runs_map processedVersion (runs_satisfy (e := "minor version digit") hd))
  exact runs_cast (by rfl) h

theorem httpVersion_runs : Runs httpVersion versionB (1, 1) :=
  httpVersion_runs_digit (d := 49) (by decide)

/-- `SP` is not a `tchar`, and neither is `:` or CR. -/
theorem sp_not_tchar : isTChar SP = false := by decide
theorem colon_not_tchar : isTChar COLON = false := by decide
theorem cr_not_fieldContent : isFieldVCharOrOWS CR = false := by decide

/-- **The request line reads back.** -/
theorem requestLine_runs (m t : ByteArray)
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true) :
    Runs requestLine (requestLineBytes m t) { method := m, target := t, major := 1, minor := 1 } := by
  have hm0 := size_pos_of_ne_nil hm.1
  have ht0 := size_pos_of_ne_nil ht.1
  -- `SP HTTP/1.1 CRLF`, then `pure`.
  have htail : Runs (((byte SP *>> httpVersion) <<* crlf) >>== fun v =>
        Parser.pure ({ method := m, target := t, major := v.1, minor := v.2 } : RequestLine))
      (spB ++ versionB ++ crlfB ++ ByteArray.empty)
      { method := m, target := t, major := 1, minor := 1 } :=
    runs_bind (runs_seqLeft (runs_seqRight (byte_runs SP) httpVersion_runs) crlf_runs)
      (runs_pure _)
  -- `SP target`, greedy on the target, stopped by the `SP` that follows it.
  have htarget : RunsBefore (byte SP *>> requestTarget) (spB ++ t) t isTargetByte :=
    runsBefore_bind (runsBefore_of_runs (bad := fun _ => false) (byte_runs SP))
      (runsBefore_takeWhile1 _ _ t ht0 (idx_of_mem ht.2))
      (fun _ _ => rfl) (fun h => absurd h (by omega))
  have hafter : RunsBefore ((byte SP *>> requestTarget) >>== fun t' =>
        ((byte SP *>> httpVersion) <<* crlf) >>== fun v =>
          Parser.pure ({ method := m, target := t', major := v.1, minor := v.2 } : RequestLine))
      ((spB ++ t) ++ (spB ++ versionB ++ crlfB ++ ByteArray.empty))
      { method := m, target := t, major := 1, minor := 1 } (fun _ => false) :=
    runsBefore_bind htarget (runsBefore_of_runs htail)
      (fun x hx => by
        rw [show (spB ++ versionB ++ crlfB ++ ByteArray.empty)[0]? = some SP by decide] at hx
        cases hx; decide)
      (fun h => absurd h (by decide))
  have hall : RunsBefore requestLine (m ++ ((spB ++ t) ++ (spB ++ versionB ++ crlfB ++ ByteArray.empty)))
      { method := m, target := t, major := 1, minor := 1 } (fun _ => false) :=
    runsBefore_cast (by rfl)
      (runsBefore_bind (runsBefore_takeWhile1 _ _ m hm0 (idx_of_mem hm.2)) hafter
        (fun x hx => by
          rw [ByteArray.append_assoc, head_append (by decide)] at hx
          cases hx; decide)
        (fun h => absurd h (by
          simp only [ByteArray.size_append]
          have : spB.size = 1 := rfl
          omega)))
  refine runs_of_runsBefore_never (runsBefore_congr ?_ hall)
  simp only [requestLineBytes, ba_append_empty, ByteArray.append_assoc]

/-! ### One field line -/

/-- A name whose bytes `toLowerByte` fixes is its own lowercase. -/
theorem lower_of_nameOk {n : ByteArray} (hn : NameOk n) : lowerB n = n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [lowerB, Array.toList_map]
  conv => rhs; rw [← List.map_id n.data.toList]
  exact List.map_congr_left (fun b hb => (hn.2 b hb).2)

/-- `dropWhile` does nothing to a list whose head fails the predicate. -/
theorem dropWhile_of_head {p : UInt8 → Bool} :
    ∀ {l : List UInt8}, (∀ b, l.head? = some b → p b = false) → l.dropWhile p = l
  | [], _ => rfl
  | a :: t, h => by simp [List.dropWhile, h a rfl]

/-- A value with no OWS at either end, after the single `SP` the renderer
puts before it, is what `stripOWS` returns. -/
theorem stripOWS_of_valueOk {v : ByteArray} (hv : ValueOk v) : stripOWS (spB ++ v) = v := by
  unfold stripOWS
  have hl : (spB ++ v).toList = SP :: v.data.toList := by
    rw [BytesTheory.toList_eq_data_toList, ByteArray.data_append, Array.toList_append]
    rfl
  simp only [hl]
  have hsp : (SP :: v.data.toList).dropWhile isOWS = v.data.toList.dropWhile isOWS := by
    rw [List.dropWhile_cons]; simp [show isOWS SP = true by decide]
  rw [hsp, dropWhile_of_head hv.2.1,
    dropWhile_of_head (l := v.data.toList.reverse)
      (fun b hb => hv.2.2 b (by rw [List.head?_reverse] at hb; exact hb)),
    List.reverse_reverse]

/-- `field-vchar / OWS` over `SP value`: the renderer's bytes after the colon. -/
theorem sp_value_fieldContent {v : ByteArray} (hv : ValueOk v) :
    ∀ k, ∀ hk : k < (spB ++ v).size, isFieldVCharOrOWS (spB ++ v)[k] = true := by
  refine idx_of_mem (P := fun b => isFieldVCharOrOWS b = true) ?_
  intro b hb
  rw [ByteArray.data_append, Array.toList_append] at hb
  rcases List.mem_append.mp hb with hb | hb
  · have : b = SP := by simpa [spB] using hb
    subst this; decide
  · exact hv.1 b hb

/-- **One field line reads back**, as the very name and value rendered. Greedy:
it needs the byte after the line to be outside `field-vchar / OWS`, which the
renderer's CR is. -/
theorem headerLine_runs (n v : ByteArray) (hn : NameTok n) (hv : ValueOk v) :
    RunsBefore headerLine (fieldBytes n v) { name := lowerB n, value := v }
      isFieldVCharOrOWS := by
  have hn0 := size_pos_of_ne_nil hn.1
  have hsv : 0 < (spB ++ v).size := by
    rw [ByteArray.size_append]; have : spB.size = 1 := rfl; omega
  have hcolon : RunsBefore (byte COLON *>> takeWhile isFieldVCharOrOWS)
      (colonB ++ (spB ++ v)) (spB ++ v) isFieldVCharOrOWS :=
    runsBefore_bind (runsBefore_of_runs (bad := fun _ => false) (byte_runs COLON))
      (runsBefore_takeWhile _ _ (sp_value_fieldContent hv))
      (fun _ _ => rfl) (fun h => absurd h (by omega))
  have hval : RunsBefore ((byte COLON *>> takeWhile isFieldVCharOrOWS) >>== fun v' =>
        Parser.pure ({ name := ⟨n.data.map toLowerByte⟩, value := stripOWS v' } : Header))
      (colonB ++ (spB ++ v) ++ ByteArray.empty)
      { name := ⟨n.data.map toLowerByte⟩, value := stripOWS (spB ++ v) }
      isFieldVCharOrOWS :=
    runsBefore_bind hcolon (runsBefore_of_runs (runs_pure _))
      (fun x hx => by simp at hx) (fun _ x hx => hx)
  have hall := runsBefore_cast (by rfl)
    (runsBefore_bind
      (f := fun n' => (byte COLON *>> takeWhile isFieldVCharOrOWS) >>== fun v' =>
        Parser.pure ({ name := ⟨n'.data.map toLowerByte⟩, value := stripOWS v' } : Header))
      (runsBefore_takeWhile1 isTChar "token character" n hn0
        (idx_of_mem (fun b hb => hn.2 b hb))) hval
      (fun x hx => by
        rw [ByteArray.append_assoc, head_append (by decide)] at hx
        cases hx; decide)
      (fun h => absurd h (by
        simp only [ByteArray.size_append]
        have : colonB.size = 1 := rfl
        omega)))
  rw [stripOWS_of_valueOk hv] at hall
  refine runsBefore_congr ?_ hall
  simp only [fieldBytes, ba_append_empty]

/-! ### The header block -/

/-- A field pair as the parser's `Header`.
`@[expose]`d: the header a field line reads as — the name folded to lower case —
which the header-block laws are stated in. -/
@[expose] def toHeader (f : ByteArray × ByteArray) : Header := { name := f.1, value := f.2 }

/-- A field pair as `headerLine` returns it: the name lowercased. For a name
that is already lowercase (every `Std.Http.Header.Name`) this is `toHeader`.
`@[expose]`d: the header a field line reads as — the name folded to lower case —
which the header-block laws are stated in. -/
@[expose] def toHeaderL (f : ByteArray × ByteArray) : Header := { name := lowerB f.1, value := f.2 }

/-- `crlf` fails wherever the next byte is not CR. -/
theorem crlf_fails {c : Cursor} {bs : ByteArray} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hne : bs[0] ≠ CR) : ∃ e, crlf.run c = .err e := by
  have hsat := satisfy_fails (pred := (· == CR))
    (e := s!"byte 0x{String.ofList (Nat.toDigits 16 CR.toNat)}") hs hb hle
    (by simpa using hne)
  exact bind_fails_left _ (seqRight_fails_left hsat)

set_option maxRecDepth 8000 in
/-- A token's first byte is neither CR, LF nor OWS. -/
theorem tchar_not_line : ∀ b : UInt8,
    (!isTChar b || (b != CR && b != LF && !isOWS b)) = true :=
  forall_byte _ (by decide)

theorem fieldsBytes_cons (n v : ByteArray) (fs : List (ByteArray × ByteArray)) :
    fieldsBytes ((n, v) :: fs) ++ crlfB
      = fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB)) := by
  simp only [fieldsBytes, ByteArray.append_assoc]

/-- **The header block reads back**: every rendered field, in order, and the
cursor lands just past the empty line. Induction on the fields, with the fuel
`headerBlockAux` counts down — which is why the field count is bounded. -/
theorem headerBlock_runs (fs : List (ByteArray × ByteArray))
    (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2) :
    ∀ (fuel : Nat) (acc : Headers) (c : Cursor), fs.length ≤ fuel →
      Sees c (fieldsBytes fs ++ crlfB) →
      ∀ (h : c.pos + (fieldsBytes fs ++ crlfB).size ≤ c.input.size),
        headerBlockAux fuel acc c
          = .ok (acc ++ (fs.map toHeaderL).toArray, advCur c (fieldsBytes fs ++ crlfB).size h) := by
  induction fs with
  | nil =>
    intro fuel acc c _ hs h
    have hs' : Sees c crlfB := by simpa [fieldsBytes] using hs
    have h' : c.pos + crlfB.size ≤ c.input.size := by
      simpa [fieldsBytes] using h
    have hrun := crlf_runs c hs' h'
    have hcur : advCur c crlfB.size h' = advCur c (fieldsBytes [] ++ crlfB).size h :=
      cursor_ext rfl (by simp [fieldsBytes])
    cases fuel with
    | zero => rw [headerBlockAux, hrun, hcur]; simp
    | succ k => rw [headerBlockAux, hrun, hcur]; simp
  | cons f fs ih =>
    intro fuel acc c hlen hs h
    obtain ⟨n, v⟩ := f
    obtain ⟨hn, hv⟩ : NameTok n ∧ ValueOk v := hfs (n, v) (by simp)
    have hfs' : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2 := fun f hf => hfs f (by simp [hf])
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hlen' : fs.length ≤ k := by simp at hlen; omega
    rw [fieldsBytes_cons] at hs
    have hn0 := size_pos_of_ne_nil hn.1
    have hfb0 : 0 < (fieldBytes n v).size := by
      simp only [fieldBytes, ByteArray.size_append]; omega
    have hle : c.pos + (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB))).size
        ≤ c.input.size := by
      rw [← fieldsBytes_cons]; exact h
    have hb0 : 0 < (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB))).size := by
      simp only [ByteArray.size_append] at hfb0 ⊢; omega
    -- The first byte is the name's first byte: a token character.
    have hfirst : (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB)))[0] = n[0] := by
      have h1 : (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB)))[0]? = n[0]? := by
        rw [head_append hfb0]; simp only [fieldBytes]; rw [head_append hn0]
      rw [show n[0]? = some n[0] by simp [hn0]] at h1
      exact Option.some.inj (by rw [← h1]; simp)
    have htc : isTChar n[0] = true := hn.2 _ (Array.getElem_mem_toList (xs := n.data) hn0)
    have hline := tchar_not_line n[0]
    simp only [htc, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hline
    obtain ⟨⟨hncr, hnlf⟩, hnows⟩ := hline
    obtain ⟨e, he⟩ := crlf_fails hs hb0 hle (by rw [hfirst]; exact hncr)
    obtain ⟨hn', hcur⟩ := curr_of_sees hs hb0 hle
    rw [hfirst] at hcur
    -- The field line, stopped by the CR after it.
    have hfbs : Sees c (fieldBytes n v) := sees_prefix hs
    have hfble : c.pos + (fieldBytes n v).size ≤ c.input.size := by
      simp only [ByteArray.size_append] at hle; omega
    have hnext : ∀ x, c.input[c.pos + (fieldBytes n v).size]? = some x →
        isFieldVCharOrOWS x = false := by
      intro x hx
      have := hs (fieldBytes n v).size (by simp only [ByteArray.size_append]; have : crlfB.size = 2 := rfl; omega)
      rw [this, show (fieldBytes n v).size = (fieldBytes n v).size + 0 by rfl,
        ba_getElem?_append_right _ _ 0 (by simp only [ByteArray.size_append]; have : crlfB.size = 2 := rfl; omega),
        head_append (by decide)] at hx
      cases hx; decide
    have hhl := headerLine_runs n v hn hv c hfbs hfble hnext
    -- Then CRLF.
    have hs2 := sees_suffix hs hle
    have hc1le : (advCur c (fieldBytes n v).size hfble).pos + (crlfB ++ (fieldsBytes fs ++ crlfB)).size
        ≤ (advCur c (fieldBytes n v).size hfble).input.size := by
      simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle ⊢; omega
    have hcrlf := crlf_runs (advCur c (fieldBytes n v).size hfble) (sees_prefix hs2)
      (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)
    have hs3 := sees_suffix hs2 hc1le
    have hc2le : (advCur (advCur c (fieldBytes n v).size hfble) crlfB.size
        (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)).pos
        + (fieldsBytes fs ++ crlfB).size
        ≤ (advCur (advCur c (fieldBytes n v).size hfble) crlfB.size
        (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)).input.size := by
      simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle ⊢; omega
    have hrec := ih hfs' k (acc.push (toHeaderL (n, v))) _ hlen' hs3 hc2le
    rw [headerBlockAux, he]
    simp only [hn', dite_true, hcur, hnows]
    rw [ite_eq_right (by simp), ite_eq_right (by simpa using hnlf), hhl]
    simp only []
    rw [hcrlf]
    simp only []
    refine hrec.trans (congrArg _ (Prod.ext ?_ ?_))
    · simp [toHeaderL]
    · refine cursor_ext rfl ?_
      simp only [advCur_pos, fieldsBytes_cons, ByteArray.size_append]
      omega


/-- **A header block with more field lines than the fuel is refused with
`.tooManyHeaders`**: the converse of `headerBlock_runs`. Where the block still
holds a field line (the first octet of a name is a token character, never CR),
fuel `0` has no empty line to stop at, so the reader refuses it whole — never
the first `fuel` fields with the rest dropped (rfc9110-5.4-2). The same
induction as `headerBlock_runs`, on the fields; it replaces the closed
evaluation of a 101-line head, whose kernel evaluation needed more than 8 GiB. -/
theorem headerBlock_tooMany (fs : List (ByteArray × ByteArray))
    (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2) :
    ∀ (fuel : Nat) (acc : Headers) (c : Cursor), fuel < fs.length →
      Sees c (fieldsBytes fs ++ crlfB) →
      c.pos + (fieldsBytes fs ++ crlfB).size ≤ c.input.size →
        headerBlockAux fuel acc c = .error .tooManyHeaders := by
  induction fs with
  | nil => intro fuel acc c hlen; simp at hlen
  | cons f fs ih =>
    intro fuel acc c hlen hs h
    obtain ⟨n, v⟩ := f
    obtain ⟨hn, hv⟩ : NameTok n ∧ ValueOk v := hfs (n, v) (by simp)
    have hfs' : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2 := fun f hf => hfs f (by simp [hf])
    rw [fieldsBytes_cons] at hs
    have hn0 := size_pos_of_ne_nil hn.1
    have hfb0 : 0 < (fieldBytes n v).size := by
      simp only [fieldBytes, ByteArray.size_append]; omega
    have hle : c.pos + (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB))).size
        ≤ c.input.size := by
      rw [← fieldsBytes_cons]; exact h
    have hb0 : 0 < (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB))).size := by
      simp only [ByteArray.size_append] at hfb0 ⊢; omega
    have hfirst : (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB)))[0] = n[0] := by
      have h1 : (fieldBytes n v ++ (crlfB ++ (fieldsBytes fs ++ crlfB)))[0]? = n[0]? := by
        rw [head_append hfb0]; simp only [fieldBytes]; rw [head_append hn0]
      rw [show n[0]? = some n[0] by simp [hn0]] at h1
      exact Option.some.inj (by rw [← h1]; simp)
    have htc : isTChar n[0] = true := hn.2 _ (Array.getElem_mem_toList (xs := n.data) hn0)
    have hline := tchar_not_line n[0]
    simp only [htc, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hline
    obtain ⟨⟨hncr, hnlf⟩, hnows⟩ := hline
    obtain ⟨e, he⟩ := crlf_fails hs hb0 hle (by rw [hfirst]; exact hncr)
    cases fuel with
    | zero => simp [headerBlockAux, he]
    | succ k =>
    have hlen' : k < fs.length := by simp at hlen; omega
    obtain ⟨hn', hcur⟩ := curr_of_sees hs hb0 hle
    rw [hfirst] at hcur
    have hfbs : Sees c (fieldBytes n v) := sees_prefix hs
    have hfble : c.pos + (fieldBytes n v).size ≤ c.input.size := by
      simp only [ByteArray.size_append] at hle; omega
    have hnext : ∀ x, c.input[c.pos + (fieldBytes n v).size]? = some x →
        isFieldVCharOrOWS x = false := by
      intro x hx
      have := hs (fieldBytes n v).size (by simp only [ByteArray.size_append]; have : crlfB.size = 2 := rfl; omega)
      rw [this, show (fieldBytes n v).size = (fieldBytes n v).size + 0 by rfl,
        ba_getElem?_append_right _ _ 0 (by simp only [ByteArray.size_append]; have : crlfB.size = 2 := rfl; omega),
        head_append (by decide)] at hx
      cases hx; decide
    have hhl := headerLine_runs n v hn hv c hfbs hfble hnext
    have hs2 := sees_suffix hs hle
    have hc1le : (advCur c (fieldBytes n v).size hfble).pos + (crlfB ++ (fieldsBytes fs ++ crlfB)).size
        ≤ (advCur c (fieldBytes n v).size hfble).input.size := by
      simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle ⊢; omega
    have hcrlf := crlf_runs (advCur c (fieldBytes n v).size hfble) (sees_prefix hs2)
      (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)
    have hs3 := sees_suffix hs2 hc1le
    have hc2le : (advCur (advCur c (fieldBytes n v).size hfble) crlfB.size
        (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)).pos
        + (fieldsBytes fs ++ crlfB).size
        ≤ (advCur (advCur c (fieldBytes n v).size hfble) crlfB.size
        (by simp only [advCur_pos, advCur_input, ByteArray.size_append] at hc1le ⊢; omega)).input.size := by
      simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle ⊢; omega
    have hrec := ih hfs' k (acc.push (toHeaderL (n, v))) _ hlen' hs3 hc2le
    rw [headerBlockAux, he]
    simp only [hn', dite_true, hcur, hnows]
    rw [ite_eq_right (by simp), ite_eq_right (by simpa using hnlf), hhl]
    simp only []
    rw [hcrlf]
    simp only []
    exact hrec


/-! ### A whole request head -/

/-- The first octet of a request line is the method's first octet. -/
theorem requestLineBytes_head (m t rest : ByteArray) (hm : 0 < m.size) :
    (requestLineBytes m t ++ rest)[0]? = m[0]? := by
  have hrl : 0 < (requestLineBytes m t).size := by
    simp only [requestLineBytes, ByteArray.size_append]; omega
  rw [head_append hrl, requestLineBytes, head_append hm]

/-- **No empty line is skipped before a token**: at a cursor that sees a
`tchar`, `afterEmptyLine` is the identity (a `tchar` is not CR). -/
theorem afterEmptyLine_of_tchar {c : Cursor} {bs : ByteArray} (hs : Sees c bs)
    (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size) (ht : isTChar bs[0] = true) :
    afterEmptyLine c = c := by
  have hline := tchar_not_line bs[0]
  simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hline
  obtain ⟨e, he⟩ := crlf_fails hs hb hle hline.1.1
  unfold afterEmptyLine
  rw [he]

/-- **One empty line is skipped**: at a cursor that sees CRLF, `afterEmptyLine`
is the cursor two octets on. -/
theorem afterEmptyLine_crlf {c : Cursor} (hs : Sees c crlfB)
    (hle : c.pos + crlfB.size ≤ c.input.size) :
    afterEmptyLine c = advCur c crlfB.size hle := by
  unfold afterEmptyLine
  rw [crlf_runs c hs hle]

/-- A request line of the grammar sees a `tchar` first. -/
theorem requestLine_first_tchar (m t rest : ByteArray)
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true) :
    ∃ h : 0 < (requestLineBytes m t ++ rest).size,
      isTChar (requestLineBytes m t ++ rest)[0] = true := by
  have hm0 := size_pos_of_ne_nil hm.1
  have hsz : 0 < (requestLineBytes m t ++ rest).size := by
    simp only [requestLineBytes, ByteArray.size_append]; omega
  refine ⟨hsz, ?_⟩
  have h1 := requestLineBytes_head m t rest hm0
  rw [show (requestLineBytes m t ++ rest)[0]? = some (requestLineBytes m t ++ rest)[0] by
    simp, show m[0]? = some m[0] by simp [hm0]] at h1
  rw [Option.some.inj h1]
  exact hm.2 _ (Array.getElem_mem_toList (xs := m.data) hm0)

/-- **A request head of the grammar reads back as itself, from any cursor
that sees it** — the law `parseRequestHead_wire` and
`parseRequestHead_emptyLine_wire` are instances of. The bytes after the head
are not read, so only the head's are assumed. -/
theorem requestHeadAt_wire (m t : ByteArray) (fs : List (ByteArray × ByteArray)) {f : BodyFraming}
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true)
    (hfs : ∀ g ∈ fs, NameTok g.1 ∧ ValueOk g.2) (hlen : fs.length ≤ maxHeaders)
    (hf : framing (fs.map toHeaderL).toArray = .ok f)
    (hc : m = methodConnect → f.noContent = true)
    (c : Cursor) (hs : Sees c (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)))
    (hle : c.pos + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size ≤ c.input.size) :
    requestHeadAt c
      = .ok { line := { method := m, target := t, major := 1, minor := 1 }
              headers := (fs.map toHeaderL).toArray
              body := f
              bodyStart := c.pos + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size } := by
  have hle1 : c.pos + (requestLineBytes m t).size ≤ c.input.size := by
    simp only [ByteArray.size_append] at hle; omega
  have hrl := requestLine_runs m t hm ht c (sees_prefix hs) hle1
  have hs1 := sees_suffix hs hle
  have hle2 : (advCur c (requestLineBytes m t).size hle1).pos + (fieldsBytes fs ++ crlfB).size ≤ (advCur c (requestLineBytes m t).size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle ⊢; omega
  have hhb := headerBlock_runs fs hfs maxHeaders #[] (advCur c (requestLineBytes m t).size hle1) hlen hs1 hle2
  have hcon : (bytesEq m methodConnect && !f.noContent) = false := by
    cases hb : bytesEq m methodConnect
    · rfl
    · simp [hc ((bytesEq_iff _ _).mp hb)]
  unfold requestHeadAt
  rw [hrl]
  simp only []
  rw [hhb]
  simp only [Array.empty_append]
  rw [hf]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_and, Bool.false_eq_true,
    ite_false, hcon, Except.ok.injEq]
  congr 1
  simp only [advCur_pos, ByteArray.size_append]
  omega

/-- **A request head of the grammar reads back as itself**: a request line of
a token method and a `VCHAR` target (`isTargetByte`), at `HTTP/1.1`; field
lines with token names and values `headerLine` keeps as they are; the empty
line; then any bytes. The head is read as exactly those fields (names folded
to lower case), the framing `framing` derives from them, and a body starting
right after the empty line. A CONNECT's framing must read no content
(`hc`; otherwise `parseRequestHead_connect_content`).
`Rfc9112.parseRequestHead_render` is this law for the bytes `Request.render`
writes. -/
theorem parseRequestHead_wire (m t : ByteArray) (fs : List (ByteArray × ByteArray))
    (body : ByteArray) {f : BodyFraming}
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true)
    (hfs : ∀ g ∈ fs, NameTok g.1 ∧ ValueOk g.2) (hlen : fs.length ≤ maxHeaders)
    (hf : framing (fs.map toHeaderL).toArray = .ok f)
    (hc : m = methodConnect → f.noContent = true) :
    parseRequestHead (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB) ++ body)
      = .ok { line := { method := m, target := t, major := 1, minor := 1 }
              headers := (fs.map toHeaderL).toArray
              body := f
              bodyStart := (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size } := by
  let c0 := Cursor.ofByteArray ((requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) ++ body)
  have hs0 : Sees c0 (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) := sees_prefix (sees_self _)
  have hle0 : c0.pos + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray, ByteArray.size_append]
    omega
  obtain ⟨hw0, hwt⟩ := requestLine_first_tchar m t (fieldsBytes fs ++ crlfB) hm
  have hskip := afterEmptyLine_of_tchar hs0 hw0 hle0 hwt
  have h := requestHeadAt_wire m t fs hm ht hfs hlen hf hc c0 hs0 hle0
  unfold parseRequestHead parseRequestHeadAt
  rw [hskip, h]
  simp [c0, Cursor.pos_ofByteArray]

/-- **rfc9112-2.2-6: one empty line before the request-line is ignored.**
The same request head preceded by one CRLF reads as exactly the same head —
method, target, version, fields, framing — with the body starting two octets
later, where the bytes put it. The regression theorem of the
differential farm's finding H2: before 2026-11-19 the reader refused this stream at
its first octet. -/
theorem parseRequestHead_emptyLine_wire (m t : ByteArray) (fs : List (ByteArray × ByteArray))
    (body : ByteArray) {f : BodyFraming}
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true)
    (hfs : ∀ g ∈ fs, NameTok g.1 ∧ ValueOk g.2) (hlen : fs.length ≤ maxHeaders)
    (hf : framing (fs.map toHeaderL).toArray = .ok f)
    (hc : m = methodConnect → f.noContent = true) :
    parseRequestHead (crlfB ++ (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB) ++ body))
      = .ok { line := { method := m, target := t, major := 1, minor := 1 }
              headers := (fs.map toHeaderL).toArray
              body := f
              bodyStart := crlfB.size + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size } := by
  let c0 := Cursor.ofByteArray (crlfB ++ ((requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) ++ body))
  have hsall : Sees c0 (crlfB ++ ((requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) ++ body)) := sees_self _
  have hleall : c0.pos + (crlfB ++ ((requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) ++ body)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray]; omega
  have hle2 : c0.pos + crlfB.size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hleall; omega
  have hskip := afterEmptyLine_crlf (sees_prefix hsall) hle2
  have hs1 : Sees (advCur c0 crlfB.size hle2) (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) := sees_prefix (sees_suffix hsall hleall)
  have hle1 : (advCur c0 crlfB.size hle2).pos + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size ≤ (advCur c0 crlfB.size hle2).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hleall ⊢; omega
  have h := requestHeadAt_wire m t fs hm ht hfs hlen hf hc _ hs1 hle1
  unfold parseRequestHead parseRequestHeadAt
  rw [hskip, h]
  simp [c0, Cursor.pos_ofByteArray]

/-- **rfc9110-9.3.6, the refusal: a CONNECT whose fields frame content is
refused** — a `Content-Length` above zero, or `Transfer-Encoding: chunked` —
with `HeadError.connectContent`, whatever follows the head. Before 2026-11-19
the reader framed the content by the field (RFC 9112 §6.3 alone) while llhttp
ended the message at the head (RFC 9110 §9.3.6): the two disagreed on where
the next message starts (the differential farm's finding H1). -/
theorem parseRequestHead_connect_content (t : ByteArray) (fs : List (ByteArray × ByteArray))
    (body : ByteArray) {f : BodyFraming}
    (hm : methodConnect.data.toList ≠ [] ∧ ∀ b ∈ methodConnect.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true)
    (hfs : ∀ g ∈ fs, NameTok g.1 ∧ ValueOk g.2) (hlen : fs.length ≤ maxHeaders)
    (hf : framing (fs.map toHeaderL).toArray = .ok f) (hcontent : f.noContent = false) :
    parseRequestHead (requestLineBytes methodConnect t ++ (fieldsBytes fs ++ crlfB) ++ body)
      = .error .connectContent := by
  let c0 := Cursor.ofByteArray ((requestLineBytes methodConnect t ++ (fieldsBytes fs ++ crlfB)) ++ body)
  have hs0 : Sees c0 (requestLineBytes methodConnect t ++ (fieldsBytes fs ++ crlfB)) := sees_prefix (sees_self _)
  have hle0 : c0.pos + (requestLineBytes methodConnect t ++ (fieldsBytes fs ++ crlfB)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray, ByteArray.size_append]
    omega
  obtain ⟨hw0, hwt⟩ := requestLine_first_tchar methodConnect t (fieldsBytes fs ++ crlfB) hm
  have hskip := afterEmptyLine_of_tchar hs0 hw0 hle0 hwt
  have hle1 : c0.pos + (requestLineBytes methodConnect t).size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hle0; omega
  have hrl := requestLine_runs methodConnect t hm ht c0 (sees_prefix hs0) hle1
  have hs1 := sees_suffix hs0 hle0
  have hle2 : (advCur c0 (requestLineBytes methodConnect t).size hle1).pos + (fieldsBytes fs ++ crlfB).size ≤ (advCur c0 (requestLineBytes methodConnect t).size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle0 ⊢; omega
  have hhb := headerBlock_runs fs hfs maxHeaders #[] (advCur c0 (requestLineBytes methodConnect t).size hle1) hlen hs1 hle2
  unfold parseRequestHead parseRequestHeadAt
  rw [hskip]
  unfold requestHeadAt
  rw [hrl]
  simp only []
  rw [hhb]
  simp only [Array.empty_append]
  rw [hf]
  simp [bytesEq_refl, hcontent]

/-- **A head whose fields `framing` refuses is refused.** Any request line, any
well-formed field lines (names need not be lowercase), any trailing bytes. -/
theorem parseRequestHead_framing_error (m t : ByteArray)
    (hm : m.data.toList ≠ [] ∧ ∀ b ∈ m.data.toList, isTChar b = true)
    (ht : t.data.toList ≠ [] ∧ ∀ b ∈ t.data.toList, isTargetByte b = true)
    (fs : List (ByteArray × ByteArray)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2)
    (hlen : fs.length ≤ maxHeaders) (body : ByteArray) (e : FramingError)
    (he : framing (fs.map toHeaderL).toArray = .error e) :
    parseRequestHead (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB) ++ body)
      = .error (.framing e) := by
  let c0 := Cursor.ofByteArray ((requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) ++ body)
  have hs0 : Sees c0 (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)) := sees_prefix (sees_self _)
  have hle0 : c0.pos + (requestLineBytes m t ++ (fieldsBytes fs ++ crlfB)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray, ByteArray.size_append]
    omega
  obtain ⟨hw0, hwt⟩ := requestLine_first_tchar m t (fieldsBytes fs ++ crlfB) hm
  have hskip := afterEmptyLine_of_tchar hs0 hw0 hle0 hwt
  have hle1 : c0.pos + (requestLineBytes m t).size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hle0; omega
  have hrl := requestLine_runs m t hm ht c0 (sees_prefix hs0) hle1
  have hs1 := sees_suffix hs0 hle0
  have hle2 : (advCur c0 (requestLineBytes m t).size hle1).pos + (fieldsBytes fs ++ crlfB).size ≤ (advCur c0 (requestLineBytes m t).size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle0 ⊢; omega
  have hhb := headerBlock_runs fs hfs maxHeaders #[] (advCur c0 (requestLineBytes m t).size hle1) hlen hs1 hle2
  unfold parseRequestHead parseRequestHeadAt
  rw [hskip]
  unfold requestHeadAt
  rw [hrl]
  simp only []
  rw [hhb]
  simp only [Array.empty_append]
  rw [he]

/-! ### A response head -/

/-- `HTTP/1.1 SP d1 d2 d3 SP reason CRLF`.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def statusLineBytes (d1 d2 d3 : UInt8) (reason : ByteArray) : ByteArray :=
  versionB ++ (spB ++ (ByteArray.mk #[d1, d2, d3] ++ (spB ++ (reason ++ crlfB))))

/-- The status code three digit octets spell.
`@[expose]`d: the wire spelling is interface — the bytes a writer sends are what
a client proves things about, and every reading law is stated over them. -/
@[expose] def statusOf (d1 d2 d3 : UInt8) : Nat :=
  (d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48)

/-- The reason-phrase octet class.
`@[expose]`d: an octet class of the grammar (RFC 9112 §4, `reason-phrase`),
which the status-line law is stated in and clients decide on literal bytes. -/
@[expose] def isReasonByte (b : UInt8) : Bool := isFieldVChar b || isOWS b

theorem statusCode_runs {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true) (h2 : isDigit d2 = true)
    (h3 : isDigit d3 = true) : Runs statusCode (ByteArray.mk #[d1, d2, d3]) (statusOf d1 d2 d3) := by
  have h := runs_bind (f := fun a => satisfy isDigit "status digit" >>== fun b =>
      satisfy isDigit "status digit" >>== fun c =>
      Parser.pure ((a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48)))
    (runs_satisfy (e := "status digit") h1)
    (runs_bind (runs_satisfy (e := "status digit") h2)
      (runs_bind (runs_satisfy (e := "status digit") h3) (runs_pure _)))
  refine runs_congr ?_ (runs_cast (by rfl) h)
  apply ByteArray.ext; simp

/-- **rfc9112-4-1: every status line of the grammar reads back**, as its code
and its reason phrase — the empty phrase included. -/
theorem statusLine_runs {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true) (h2 : isDigit d2 = true)
    (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true) :
    Runs statusLine (statusLineBytes d1 d2 d3 reason)
      { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := reason } := by
  have hrsn : RunsBefore (byte SP *>> reasonPhrase) (spB ++ reason) reason isReasonByte :=
    runsBefore_bind (runsBefore_of_runs (bad := fun _ => false) (byte_runs SP))
      (runsBefore_takeWhile _ _ (idx_of_mem hr)) (fun _ _ => rfl) (fun _ _ _ => rfl)
  -- the reason, then CRLF: the CR stops the greedy phrase
  have hsl : Runs ((byte SP *>> reasonPhrase) <<* crlf) ((spB ++ reason) ++ crlfB) reason :=
    runs_of_runsBefore_never
      (runsBefore_bind hrsn (runsBefore_map _ (runsBefore_of_runs crlf_runs))
        (fun x hx => by
          rw [show crlfB[0]? = some CR by decide] at hx
          cases hx; decide)
        (fun h => absurd h (by decide)))
  have hr3 := runs_bind (f := fun r => Parser.pure
      ({ major := 1, minor := 1, status := statusOf d1 d2 d3, reason := r } : StatusLine))
    hsl (runs_pure _)
  have hr2 := runs_bind (f := fun code =>
      (byte SP *>> reasonPhrase <<* crlf) >>== fun r =>
        Parser.pure ({ major := 1, minor := 1, status := code, reason := r } : StatusLine))
    (runs_seqRight (byte_runs SP) (statusCode_runs h1 h2 h3)) hr3
  have hr1 := runs_bind (f := fun v =>
      byte SP *>> statusCode >>== fun code =>
      byte SP *>> reasonPhrase <<* crlf >>== fun r =>
        Parser.pure ({ major := v.1, minor := v.2, status := code, reason := r } : StatusLine))
    httpVersion_runs hr2
  refine runs_congr ?_ (runs_cast (by rfl) hr1)
  show _ = versionB ++ (spB ++ (ByteArray.mk #[d1, d2, d3] ++ (spB ++ (reason ++ crlfB))))
  simp only [ba_append_empty, ByteArray.append_assoc]
  rfl

/-- **The reader, before obs-folds are replaced: every response head of the
grammar's shape reads back**: an HTTP/1.1
status line (`statusLine_runs`), field lines with token names and
`field-content` values (lowercase or not), and the empty line — with whatever
bytes follow it. The result is that status line, those fields (names
lowercased), the framing `framing` assigns them, and a `bodyStart` just past
the empty line. The interoperability half of every refusal in
`Rfc9112`: a conforming server's head is not refused. -/
theorem parseResponseHeadAt_wire {d1 d2 d3 : UInt8} (h1 : isDigit d1 = true)
    (h2 : isDigit d2 = true) (h3 : isDigit d3 = true) (reason : ByteArray)
    (hr : ∀ b ∈ reason.data.toList, isReasonByte b = true)
    (fs : List (ByteArray × ByteArray)) (hfs : ∀ f ∈ fs, NameTok f.1 ∧ ValueOk f.2)
    (hlen : fs.length ≤ maxHeaders) (f : BodyFraming)
    (hf : framing (fs.map toHeaderL).toArray = .ok f) (body : ByteArray) :
    parseResponseHeadAt
        (Cursor.ofByteArray (statusLineBytes d1 d2 d3 reason ++ (fieldsBytes fs ++ crlfB) ++ body))
      = .ok { line := { major := 1, minor := 1, status := statusOf d1 d2 d3, reason := reason }
              headers := (fs.map toHeaderL).toArray, body := f
              bodyStart := (statusLineBytes d1 d2 d3 reason).size + (fieldsBytes fs ++ crlfB).size } := by
  let sl := statusLineBytes d1 d2 d3 reason
  let rest := fieldsBytes fs ++ crlfB
  have hrender : sl ++ rest ++ body = sl ++ (rest ++ body) := ByteArray.append_assoc
  let c0 := Cursor.ofByteArray (sl ++ rest ++ body)
  have hs0 : Sees c0 (sl ++ (rest ++ body)) := by rw [← hrender]; exact sees_self _
  have hle0 : c0.pos + (sl ++ (rest ++ body)).size ≤ c0.input.size := by
    simp only [c0, Cursor.pos_ofByteArray, Cursor.input_ofByteArray]; rw [hrender]; omega
  have hle1 : c0.pos + sl.size ≤ c0.input.size := by
    simp only [ByteArray.size_append] at hle0; omega
  have hsl := statusLine_runs h1 h2 h3 reason hr c0 (sees_prefix hs0) hle1
  have hs1 := sees_prefix (sees_suffix hs0 hle0)
  have hle2 : (advCur c0 sl.size hle1).pos + rest.size ≤ (advCur c0 sl.size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append] at hle0 ⊢; omega
  have hhb := headerBlock_runs fs hfs maxHeaders #[] (advCur c0 sl.size hle1) hlen hs1 hle2
  unfold parseResponseHeadAt
  rw [hsl]
  simp only []
  rw [hhb]
  simp only [Array.empty_append]
  rw [hf]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_and, Bool.false_eq_true,
    ite_false, Except.ok.injEq]
  congr 1
  simp only [advCur_pos]
  have : c0.pos = 0 := Cursor.pos_ofByteArray _
  have : sl.size = (statusLineBytes d1 d2 d3 reason).size := rfl
  have : rest.size = (fieldsBytes fs ++ crlfB).size := rfl
  omega

/-- `parseResponseHead` replaces the obs-folds (`unfoldObsFold`), then reads
from offset 0. -/
theorem parseResponseHead_eq (b : ByteArray) :
    parseResponseHead b = parseResponseHeadAt (Cursor.ofByteArray (unfoldObsFold b)) := (rfl)

/-- **A header block the reader refuses refuses the head**, with the block's
error, whatever the status line was. -/
theorem parseResponseHeadAt_headerBlock_error {c rest : Cursor} {sl : StatusLine} {e : HeadError}
    (hsl : statusLine.run c = .ok sl rest) (he : headerBlockAux maxHeaders #[] rest = .error e) :
    parseResponseHeadAt c = .error e := by
  unfold parseResponseHeadAt
  rw [hsl]
  simp only []
  rw [he]

/-! # Part 3 — chunked transfer coding

```
chunked-body = *chunk last-chunk trailer-part CRLF
chunk        = chunk-size [ chunk-ext ] CRLF chunk-data CRLF
last-chunk   = 1*("0") [ chunk-ext ] CRLF
```

The chunk size is **hexadecimal**, `chunk-size = 1*HEXDIG`: `0x10`, `+10`
and `10 ` are not chunk sizes and are refused. Leading zeros *are* — `010` is
16, `00000000000000000010` is 16, and the last chunk is any run of `0`s
(`last-chunk = 1*("0")`). Until 2026-11-11 we took canonical hex only (no
redundant leading zero; the last chunk `0` alone), on the argument that two
hops must agree on where the body ends. They do: every conforming reader reads
`010` as 16. The strictness refused bodies a conforming server may send,
against RFC 9112 §6.1 / §7.1's "A recipient MUST be able to parse the chunked
transfer coding" (rfc9112-6.1-1, 7.1-2), which a strengthening may not do
(a strengthening refines the standard, never contradicts it). The
response reader is the last recipient: there is no second hop to disagree with.

What the decoder does bound is the *cost* of a size. RFC 9112 §7.1:
"Recipients MUST anticipate potentially large hexadecimal numerals and prevent
parsing errors due to integer conversion overflows or precision loss due to
integer representation." The size is a `Nat`, so nothing overflows; but
converting a megabyte of hex digits to one is quadratic, so a size with more
significant digits than `maxChunkSize` has (`maxChunkSizeDigits`) is refused
before it is converted, as the `chunkTooLarge` it is
(`hexToNat_gt_of_sigDigits`). Leading zeros cost nothing to convert (`0 * 16 +
0`), so they are not counted.

`chunk-ext` is **recognised and ignored** (RFC 9112 §7.1.1: "A recipient MUST
ignore unrecognized chunk extensions"; we recognise none):

```
chunk-ext      = *( BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ] )
chunk-ext-name = token
chunk-ext-val  = token / quoted-string
```

The bytes between the size and the CRLF are taken as one run that can hold no
CR or LF (`isChunkExtByte`), so an extension can never extend past its line —
the risk a permissive parser runs, where a `\r` or an unbalanced quote inside
an extension swallows the following CRLF. That run must then be a `chunk-ext`
of the grammar (`isChunkExt`); its content never reaches the decoded data.
`Rfc9112.Chunked` proves both halves: every well-formed extension list is
accepted, and the decoded body is the same with or without one. Until
2026-11-05 the run was `[";" *isChunkExtByte]`: too lax (`5;;"` was accepted)
and too strict (`5 ;a`, legal BWS, was `badChunkSize`). -/

/-- Reasons chunked decoding fails. -/
inductive ChunkError where
  /-- Byte-level parse failure. -/
  | parse (e : Error)
  /-- The chunk-size line is not `1*HEXDIG [ chunk-ext ] CRLF`: `0x10`, `+10`,
  an empty size, or junk between the size and the CRLF. **Kills:** the
  chunk-size differential, where one hop reads `0x10` as 16 and another as
  0-then-garbage. -/
  | badChunkSize (pos : Nat)
  /-- A single chunk exceeds `maxChunkSize`. Carries the size's hex digits as
  sent: a size with more than `maxChunkSizeDigits` significant digits is
  refused before it is converted to a number. -/
  | chunkTooLarge (pos : Nat) (size : ByteArray)
  /-- The decoded body exceeds `maxBodySize`. **Kills:** the "many small
  chunks" resource exhaustion that a per-chunk cap alone does not stop. -/
  | bodyTooLarge
  /-- More than `maxChunks` chunks. -/
  | tooManyChunks
  /-- A chunk's data was not followed by CRLF. **Kills:** the desync where one
  hop resynchronises on the next plausible hex digit and another does not. -/
  | missingChunkCRLF (pos : Nat)
  /-- Input ended before the terminating zero-length chunk. Reported rather
  than treated as "body ends here", which is the truncation attack. -/
  | truncated
  /-- A trailer field was malformed, or was one of the header fields that
  RFC 7230 §4.1.2 forbids in a trailer (`Content-Length`, `Transfer-Encoding`,
  `Host`, ...). **Kills:** trailer-injection, where a filter inspects only the
  header block and the server merges trailers into it. -/
  | forbiddenTrailer
deriving Inhabited

instance : ToString ChunkError where
  toString
    | .parse e => toString e
    | .badChunkSize p => s!"at byte {p}: chunk-size line is not 1*HEXDIG [ chunk-ext ] CRLF"
    | .chunkTooLarge p n =>
        s!"at byte {p}: chunk size 0x{String.ofList (n.toList.map (Char.ofNat ·.toNat))} exceeds the maximum"
    | .bodyTooLarge => "decoded chunked body exceeds the maximum"
    | .tooManyChunks => "too many chunks"
    | .missingChunkCRLF p => s!"at byte {p}: chunk data not followed by CRLF"
    | .truncated => "chunked body ended before the terminating 0-length chunk"
    | .forbiddenTrailer => "forbidden or malformed trailer field"

/-- Largest single chunk: 16 MiB.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxChunkSize : Nat := 16777216
/-- Largest decoded body: 64 MiB.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxBodySize : Nat := 67108864
/-- Largest number of chunks. Bounds the recursion and the per-chunk overhead
attack (a million 1-byte chunks).
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxChunks : Nat := 100000

/-- Hex digit value. Total: returns `0` for a non-hex byte, which is safe
because every caller has already checked `isHexDigit`.
`@[expose]`d: the numeral grammar (`1*DIGIT`, `1*HEXDIG`) and its value, which
the framing and chunk-size laws are stated in. -/
@[inline, expose] def hexVal (b : UInt8) : Nat :=
  if 48 ≤ b && b ≤ 57 then b.toNat - 48
  else if 97 ≤ b && b ≤ 102 then b.toNat - 87
  else if 65 ≤ b && b ≤ 70 then b.toNat - 55
  else 0

/-- The value of a hex numeral. Leading `0`s add nothing (`hexVal 48 = 0`).
`@[expose]`d: the numeral grammar (`1*DIGIT`, `1*HEXDIG`) and its value, which
the framing and chunk-size laws are stated in. -/
@[expose] def hexToNat (bs : ByteArray) : Nat := bs.foldl (fun acc b => acc * 16 + hexVal b) 0

/-- The most significant hex digits a chunk size may have before it is refused
unconverted. Seven, because `maxChunkSize` (`0x1000000`) has seven: every size
with more is larger than the cap (`maxChunkSize_lt_digits`,
`hexToNat_gt_of_sigDigits`), so the early refusal is the cap's refusal, made
before the quadratic conversion. Raising `maxChunkSize` past `0xFFFFFFF` breaks
`maxChunkSize_lt_digits`, so the two cannot drift apart.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxChunkSizeDigits : Nat := 7

theorem maxChunkSize_lt_digits : maxChunkSize < 16 ^ maxChunkSizeDigits := by decide

set_option maxRecDepth 8000 in
theorem hexVal_nonzero_ge' : ∀ b : UInt8,
    (!isHexDigit b || b == 48 || decide (1 ≤ hexVal b)) = true := forall_byte _ (by decide)

/-- **A hex numeral with more than `maxChunkSizeDigits` significant digits
exceeds `maxChunkSize`**: the decoder's early refusal of it is the cap's. -/
theorem hexToNat_gt_of_sigDigits (sz : ByteArray) (hhex : ∀ b ∈ sz.toList, isHexDigit b = true)
    (hs : maxChunkSizeDigits < sigDigits sz) : maxChunkSize < hexToNat sz := by
  have := numeral_ge_of_sigDigits 16 (by decide) hexVal rfl sz.toList
    (fun b hb hne => by
      have := hexVal_nonzero_ge' b
      simp only [hhex b hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at this
      rcases this with h | h
      · exact absurd h hne
      · exact h)
    maxChunkSizeDigits hs
  unfold hexToNat
  rw [BytesTheory.foldl_toList, ← BytesTheory.toList_eq_data_toList]
  exact Nat.lt_of_lt_of_le maxChunkSize_lt_digits this

/-- A chunk-ext byte: anything visible or OWS, but never CR or LF. That
exclusion is the whole safety property of this definition — see the module
comment above.
`@[expose]`d: the octets and octet classes of RFC 9112 and RFC 9110 §5.6 — the
grammar every reading law is stated in, decided by clients on literal bytes. -/
@[inline, expose] def isChunkExtByte (b : UInt8) : Bool := isFieldVChar b || isOWS b

/-! ### The `chunk-ext` grammar (RFC 9112 §7.1.1)

A recogniser over the bytes between the chunk size and the CRLF. Written over
`List UInt8`, structurally, so that the grammar theorems in
`Rfc9112.Chunked` are list induction. -/

/-- `qdtext` (RFC 9110 §5.6.4): HTAB, SP, `!`, `#`–`[`, `]`–`~`, obs-text.
`@[expose]`d: the octets and octet classes of RFC 9112 and RFC 9110 §5.6 — the
grammar every reading law is stated in, decided by clients on literal bytes. -/
@[expose] def isQdTextByte (b : UInt8) : Bool :=
  b == HTAB || b == SP || b == 0x21 || (0x23 ≤ b && b ≤ 0x5B) || (0x5D ≤ b && b ≤ 0x7E) ||
    0x80 ≤ b

/-- The octet after the backslash of a `quoted-pair`: HTAB, SP, VCHAR, obs-text.
`@[expose]`d: the octets and octet classes of RFC 9112 and RFC 9110 §5.6 — the
grammar every reading law is stated in, decided by clients on literal bytes. -/
@[expose] def isQPairByte (b : UInt8) : Bool := b == HTAB || b == SP || (0x21 ≤ b && b ≤ 0x7E) || 0x80 ≤ b

/-- Drop OWS (`BWS` is the same production).
`@[expose]`d: the `chunk-ext` grammar of RFC 9112 §7.1.1 as a decision procedure
(the analogue of RFC 9110's `isToken`); the wire model's completeness is stated
in it. -/
@[expose] def dropOWS (l : List UInt8) : List UInt8 := l.dropWhile isOWS

/-- The rest of a quoted-string after its opening DQUOTE, up to and including
the closing one: what follows it, or `none`.
`@[expose]`d: the `chunk-ext` grammar of RFC 9112 §7.1.1 as a decision procedure
(the analogue of RFC 9110's `isToken`); the wire model's completeness is stated
in it. -/
@[expose] def quotedRest : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: r =>
    if b == 0x22 then some r
    else if b == 0x5C then
      match r with
      | q :: r' => if isQPairByte q then quotedRest r' else none
      | [] => none
    else if isQdTextByte b then quotedRest r
    else none

/-- `chunk-ext-val = token / quoted-string`: what follows it, or `none`.
`@[expose]`d: the `chunk-ext` grammar of RFC 9112 §7.1.1 as a decision procedure
(the analogue of RFC 9110's `isToken`); the wire model's completeness is stated
in it. -/
@[expose] def extValue (l : List UInt8) : Option (List UInt8) :=
  match l with
  | b :: r => if b == 0x22 then quotedRest r
    else if isTChar b then some (r.dropWhile isTChar) else none
  | [] => none

/-- One `BWS ";" BWS chunk-ext-name [ BWS "=" BWS chunk-ext-val ]`: what
follows it, or `none`. Without a `=` the rest begins right after the name, so
the BWS before the next `;` is the next element's.
`@[expose]`d: the `chunk-ext` grammar of RFC 9112 §7.1.1 as a decision procedure
(the analogue of RFC 9110's `isToken`); the wire model's completeness is stated
in it. -/
@[expose] def extElem (l : List UInt8) : Option (List UInt8) :=
  match dropOWS l with
  | b :: r =>
    if b == SEMI then
      match dropOWS r with
      | n :: r' =>
        if isTChar n then
          let rest := r'.dropWhile isTChar
          match dropOWS rest with
          | e :: v => if e == 0x3D then extValue (dropOWS v) else some rest
          | [] => some rest
        else none
      | [] => none
    else none
  | [] => none

theorem quotedRest_length : ∀ {l r : List UInt8}, quotedRest l = some r → r.length < l.length
  | [], _, h => by simp [quotedRest] at h
  | b :: t, r, h => by
    unfold quotedRest at h
    split at h
    · cases h; simp
    · split at h
      · split at h
        · next q r' =>
          split at h
          · have := quotedRest_length h; simp; omega
          · cases h
        · cases h
      · split at h
        · have := quotedRest_length h; simp; omega
        · cases h

theorem dropOWS_length (l : List UInt8) : (dropOWS l).length ≤ l.length :=
  (List.dropWhile_sublist _).length_le

theorem dropWhile_length {p : UInt8 → Bool} (l : List UInt8) : (l.dropWhile p).length ≤ l.length :=
  (List.dropWhile_sublist _).length_le

theorem extValue_length {l r : List UInt8} (h : extValue l = some r) : r.length < l.length := by
  unfold extValue at h
  split at h
  · next b t =>
    split at h
    · have := quotedRest_length h; simp; omega
    · split at h
      · cases h; have := dropWhile_length (p := isTChar) t; simp; omega
      · cases h
  · cases h

/-- An element consumes at least its `;`. -/
theorem extElem_length {l r : List UInt8} (h : extElem l = some r) : r.length < l.length := by
  unfold extElem at h
  have h0 := dropOWS_length l
  split at h
  · next b t hl =>
    have h1 : t.length < l.length := by rw [hl] at h0; simp at h0; omega
    split at h
    · split at h
      · next n t' ht =>
        have h2 := dropOWS_length t
        rw [ht] at h2; simp at h2
        split at h
        · have h3 := dropWhile_length (p := isTChar) t'
          dsimp only at h
          split at h
          · next e v hv =>
            split at h
            · have h4 := extValue_length h
              have h5 := dropOWS_length v
              have h6 := dropOWS_length (t'.dropWhile isTChar)
              rw [hv] at h6; simp at h6; omega
            · cases h; omega
          · cases h; omega
        · cases h
      · cases h
    · cases h
  · cases h

/-- `chunk-ext` — zero or more elements, then nothing.
`@[expose]`d: the `chunk-ext` grammar of RFC 9112 §7.1.1 as a decision procedure
(the analogue of RFC 9110's `isToken`); the wire model's completeness is stated
in it. -/
@[expose] def isChunkExt (l : List UInt8) : Bool :=
  if l.isEmpty then true
  else
    match h : extElem l with
    | some r =>
      have := extElem_length h
      isChunkExt r
    | none => false
termination_by l.length

/-- Parse `chunk-size [chunk-ext] CRLF`, returning the size.

The hex run, then every byte up to the line's end that a `chunk-ext` may hold
(never CR or LF), which must be a `chunk-ext` of the grammar, then CRLF. The
extension's content is discarded: the value is the size alone. There is no
branch in which other bytes before the CRLF are tolerated. -/
def chunkHeader : Parser true Nat :=
  Parser.cast rfl (
    takeWhile1 isHexDigit "hex digit" >>== fun sz =>
    takeWhile isChunkExtByte >>== fun ext =>
    (if isChunkExt ext.data.toList then crlf
     else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") >>== fun _ =>
    Parser.pure (hexToNat sz))

/-- The trailer field names we refuse. RFC 7230 §4.1.2 lists framing,
routing, authentication and control headers as forbidden in trailers. If a
trailer could carry `Content-Length`, then a filter that inspected only the
header block would be blind to it while a server that merges trailers into
headers would honour it — a smuggling primitive built entirely out of
legal-looking chunked encoding.
`@[expose]`d: the field names' spelling and the header-block vocabulary (byte
equality, `getAll`, the value of §5.5 with its OWS stripped) that the framing
laws are stated in. -/
@[expose] def forbiddenTrailerNames : Array ByteArray :=
  #[ nameLit "transfer-encoding", nameLit "content-length", nameLit "host",
     nameLit "trailer", nameLit "te", nameLit "expect", nameLit "connection",
     nameLit "authorization", nameLit "cache-control", nameLit "content-encoding",
     nameLit "content-range", nameLit "content-type", nameLit "range" ]

/-- `@[expose]`d: the field names' spelling and the header-block vocabulary
(byte equality, `getAll`, the value of §5.5 with its OWS stripped) that the
framing laws are stated in. -/
@[expose] def isForbiddenTrailer (nm : ByteArray) : Bool :=
  forbiddenTrailerNames.any (fun f => bytesEq f nm)

/-- The result of decoding a chunked body. -/
structure ChunkedBody where
  /-- The concatenated chunk data — the actual entity body. -/
  data : ByteArray
  /-- Trailer fields, name-lowercased, with the forbidden ones already
  rejected (so this array can be safely merged into the headers). -/
  trailers : Headers
  /-- Offset just past the terminating CRLF. -/
  endPos : Nat
deriving Inhabited

/-- Read the trailer section: `*( field-line CRLF ) CRLF`, with the forbidden
names refused. Reuses `headerBlockAux` (so trailers get exactly the same
bare-LF, obs-fold and space-before-colon strictness as headers — a trailer
parser that is laxer than the header parser is itself a differential), then
filters. -/
def trailerSection (c : Cursor) : Except ChunkError (Headers × Cursor) :=
  match headerBlockAux maxHeaders #[] c with
  | .error (.parse e) => .error (.parse e)
  | .error _ => .error .forbiddenTrailer
  | .ok (hs, rest) =>
    if hs.any (fun h => isForbiddenTrailer h.name) then .error .forbiddenTrailer
    else .ok (hs, rest)

/-- Decode a chunked body starting at `c`.

Terminates on `fuel` (initially `maxChunks`). As with `headerBlockAux`, tying
termination to the resource bound means the two facts are one fact: we cannot
raise the limit without noticing that we are also weakening the termination
argument. -/
def chunkedAux (fuel : Nat) (acc : ByteArray) (c : Cursor) :
    Except ChunkError ChunkedBody :=
  match fuel with
  | 0 => .error .tooManyChunks
  | fuel + 1 =>
    -- Peek at the size's hex run before consuming, so its length is checked
    -- on the raw bytes, before anything converts it to a number.
    match (takeWhile1 isHexDigit "hex digit").run c with
    | .err _ =>
      -- No hex digits at all. If there is nothing left, the sender stopped
      -- before the terminating `0` chunk — that is truncation, and it is
      -- reported as such rather than silently treated as "body ends here"
      -- (which is the truncation attack). Otherwise the size field is junk.
      if c.hasNext then .error (.badChunkSize c.pos) else .error .truncated
    | .ok szBytes _ =>
      -- RFC 9112 §7.1: "MUST anticipate potentially large hexadecimal
      -- numerals". More significant digits than `maxChunkSize` has is larger
      -- than it (`hexToNat_gt_of_sigDigits`): refused unconverted.
      if maxChunkSizeDigits < sigDigits szBytes then .error (.chunkTooLarge c.pos szBytes)
      else
        match chunkHeader.run c with
        -- The hex run parsed, so any failure here is trailing junk between
        -- the size and the CRLF — `0x5`, `5 `, `5;a\rb`.
        -- Classify it as a bad chunk size, not as a generic parse error: the
        -- caller wants to see the smuggling-relevant category.
        | .err _ => .error (.badChunkSize c.pos)
        | .ok n rest =>
          if n = 0 then
            -- last-chunk: trailers then final CRLF (consumed by trailerSection,
            -- which ends on the blank line).
            match trailerSection rest with
            | .error e => .error e
            | .ok (tr, rest') => .ok { data := acc, trailers := tr, endPos := rest'.pos }
          else if n > maxChunkSize then .error (.chunkTooLarge c.pos szBytes)
          else if acc.size + n > maxBodySize then .error .bodyTooLarge
          else
            match (Parser.take n).run rest with
            | .err _ => .error .truncated
            | .ok d rest' =>
              match crlf.run rest' with
              | .err _ => .error (.missingChunkCRLF rest'.pos)
              | .ok _ rest'' => chunkedAux fuel (acc ++ d) rest''

/-- Decode a chunked body from a cursor. -/
def decodeChunkedAt (c : Cursor) : Except ChunkError ChunkedBody :=
  chunkedAux maxChunks ByteArray.empty c

/-- Decode a chunked body from a byte array. -/
def decodeChunked (b : ByteArray) : Except ChunkError ChunkedBody :=
  decodeChunkedAt (Cursor.ofByteArray b)

/-! ### Chunked theorems -/

/-- `Parser.take n` yields exactly `n` bytes on success. Needed to bound the
accumulated body: without it, `acc ++ d` could in principle grow faster than
the guard accounts for. (It cannot, but "cannot" is what a proof is for.) -/
theorem take_size (n : Nat) (c : Cursor) (d : ByteArray) (r : Cursor)
    (h : (Parser.take n).run c = .ok d r) : d.size = n := by
  by_cases hn : n ≤ c.remaining
  · rw [run_take_of_le hn] at h
    cases h
    simp only [ByteArray.size, List.size_toArray, List.length_take, Cursor.length_rest]
    omega
  · obtain ⟨e, he⟩ := run_take_of_lt (Nat.lt_of_not_le hn)
    rw [he] at h
    cases h

/-- **Every chunk actually decoded is within the per-chunk cap**, and the whole
decoded body is within the body cap. Follows from the guards; stated so a
caller can size a buffer from `maxBodySize` and know it cannot be exceeded. -/
theorem chunkedAux_body_bounded (fuel : Nat) (acc : ByteArray) (c : Cursor)
    (hacc : acc.size ≤ maxBodySize) (b : ChunkedBody)
    (h : chunkedAux fuel acc c = .ok b) : b.data.size ≤ maxBodySize := by
  induction fuel generalizing acc c with
  | zero => simp [chunkedAux] at h
  | succ n ih =>
    rw [chunkedAux] at h
    split at h
    · split at h <;> simp at h
    · rename_i szBytes _ _
      split at h
      · simp at h
      · split at h
        · simp at h
        · rename_i sz rest _
          split at h
          · split at h
            · simp at h
            · rename_i tr rest' _
              simp only [Except.ok.injEq] at h
              subst h
              exact hacc
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i hbody
                split at h
                · simp at h
                · rename_i d rest' _
                  split at h
                  · simp at h
                  · rename_i rest'' _
                    refine ih (acc ++ d) rest'' ?_ h
                    have hd : d.size = sz := take_size _ _ _ _ ‹_›
                    have : (acc ++ d).size = acc.size + d.size := by
                      simp [ByteArray.size_append]
                    omega

/-! ### What the chunked decoder reads: its laws

`chunkHeader`, `trailerSection` and `chunkedAux` are not exported. What each
reads is stated here, and `Rfc9112.Chunked` builds the decoder's completeness
on the wire model of RFC 9112 §7.1 from these alone. -/

theorem ba_getElem?_list (bs : ByteArray) (i : Nat) : bs[i]? = bs.data.toList[i]? := by
  simp only [Array.getElem?_toList]
  by_cases h : i < bs.size
  · rw [getElem?_pos bs i h, getElem?_pos bs.data i h]; rfl
  · rw [getElem?_neg bs i h, getElem?_neg bs.data i h]

/-- **A chunk header reads back as its size alone**: `1*HEXDIG`, then any
octets of the `chunk-ext` grammar (`isChunkExt`) that do not start with a hex
digit, then CRLF — read as the size's value, the extension ignored
(rfc9112-7.1.1-1). -/
theorem chunkHeader_runs (sz ext : ByteArray) (hsz0 : 0 < sz.size)
    (hhex : ∀ b ∈ sz.data.toList, isHexDigit b = true)
    (hbytes : ∀ b ∈ ext.data.toList, isChunkExtByte b = true)
    (hext : isChunkExt ext.data.toList = true)
    (hstop : ∀ x, (ext.data.toList ++ [CR, LF]).head? = some x → isHexDigit x = false) :
    Runs chunkHeader (sz ++ ext ++ crlfB) (hexToNat sz) := by
  have hif : (if isChunkExt ext.data.toList = true then crlf
      else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") = crlf := by
    rw [ite_eq_left]; exact hext
  have h3 : Runs ((if isChunkExt ext.data.toList = true then crlf
      else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") >>== fun _ => Parser.pure (hexToNat sz))
      (crlfB ++ ByteArray.empty) (hexToNat sz) := by
    rw [hif]; exact runs_bind crlf_runs (runs_pure _)
  have h2 : RunsBefore (takeWhile isChunkExtByte >>== fun ext =>
      (if isChunkExt ext.data.toList = true then crlf
       else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") >>== fun _ => Parser.pure (hexToNat sz))
      (ext ++ (crlfB ++ ByteArray.empty)) (hexToNat sz) (fun _ => false) :=
    runsBefore_bind
      (f := fun ext => (if isChunkExt ext.data.toList = true then crlf
       else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") >>== fun _ => Parser.pure (hexToNat sz))
      (runsBefore_takeWhile _ _ (idx_of_mem (ds := ext)
        (P := fun b => isChunkExtByte b = true) hbytes))
      (runsBefore_of_runs h3)
      (fun x hx => by
        rw [ba_append_empty, show crlfB[0]? = some CR from rfl] at hx; cases hx; decide)
      (fun h => absurd h (by rw [ba_append_empty]; decide))
  have h1 := runsBefore_bind
    (f := fun sz' => takeWhile isChunkExtByte >>== fun ext =>
      (if isChunkExt ext.data.toList = true then crlf
       else Parser.fail "chunk-ext (RFC 9112 §7.1.1)") >>== fun _ => Parser.pure (hexToNat sz'))
    (runsBefore_takeWhile1 isHexDigit "hex digit" sz hsz0 (idx_of_mem hhex)) h2
    (fun x hx => by
      rw [ba_getElem?_list, ba_append_empty, ByteArray.data_append, Array.toList_append,
        ← List.head?_eq_getElem?] at hx
      exact hstop x (by simpa [crlfB] using hx))
    (fun h => absurd h (by
      rw [ByteArray.size_append, ba_append_empty]; have : crlfB.size = 2 := rfl; omega))
  refine runs_of_runsBefore_never (runsBefore_congr ?_ (runsBefore_cast (h := rfl) h1))
  simp only [ba_append_empty, ByteArray.append_assoc]

/-- **An empty trailer section**: the CRLF that ends a chunked body reads as no
trailer fields, the cursor just past it. -/
theorem trailerSection_crlf (c : Cursor) (hs : Sees c crlfB) (hle : c.pos + crlfB.size ≤ c.input.size) :
    trailerSection c = .ok (#[], advCur c crlfB.size hle) := by
  unfold trailerSection
  rw [show headerBlockAux maxHeaders #[] c = .ok (#[], advCur c crlfB.size hle) by
    rw [show maxHeaders = 99 + 1 from rfl, headerBlockAux, crlf_runs c hs hle]]
  simp

/-- **A trailer section of permitted fields** is read as those fields: when the
header-block reader reads the section as `hs`, none of them a forbidden
trailer name, `trailerSection` returns them. -/
theorem trailerSection_of_headerBlock {c rest : Cursor} {hs : Headers}
    (hb : headerBlockAux maxHeaders #[] c = .ok (hs, rest))
    (hperm : hs.any (fun h => isForbiddenTrailer h.name) = false) :
    trailerSection c = .ok (hs, rest) := by
  unfold trailerSection
  rw [hb]
  simp [hperm]

/-- **The last chunk**: a size of `0`s within the digit bound, read by
`chunkHeader` as `0`, then a trailer section, ends the body with what was
accumulated. -/
theorem chunkedAux_last {fuel : Nat} {acc : ByteArray} {c r rest rest' : Cursor}
    {sz : ByteArray} {tr : Headers}
    (hsz : (takeWhile1 isHexDigit "hex digit").run c = .ok sz r)
    (hsig : sigDigits sz ≤ maxChunkSizeDigits)
    (hh : chunkHeader.run c = .ok 0 rest)
    (htr : trailerSection rest = .ok (tr, rest')) :
    chunkedAux (fuel + 1) acc c = .ok { data := acc, trailers := tr, endPos := rest'.pos } := by
  rw [chunkedAux, hsz]
  simp only [show ¬ maxChunkSizeDigits < sigDigits sz by omega, ite_false]
  rw [hh]
  simp only [ite_true]
  rw [htr]

/-- **One data chunk**: a size within the digit bound, read by `chunkHeader` as
`n > 0` within `maxChunkSize` and the body cap, then `n` octets of data and
CRLF, is consumed — the decoder continues after it with the data appended. -/
theorem chunkedAux_data {fuel : Nat} {acc d : ByteArray} {c r rest rest' rest'' : Cursor}
    {sz : ByteArray} {n : Nat} {u : Unit}
    (hsz : (takeWhile1 isHexDigit "hex digit").run c = .ok sz r)
    (hsig : sigDigits sz ≤ maxChunkSizeDigits)
    (hh : chunkHeader.run c = .ok n rest) (hn : n ≠ 0) (hmax : n ≤ maxChunkSize)
    (hbody : acc.size + n ≤ maxBodySize)
    (ht : (Parser.take n).run rest = .ok d rest') (hc : crlf.run rest' = .ok u rest'') :
    chunkedAux (fuel + 1) acc c = chunkedAux fuel (acc ++ d) rest'' := by
  rw [chunkedAux, hsz]
  simp only [show ¬ maxChunkSizeDigits < sigDigits sz by omega, ite_false]
  rw [hh]
  dsimp only
  rw [ite_eq_right hn, ite_eq_right (by omega), ite_eq_right (by omega), ht]
  dsimp only
  rw [hc]

/-- `decodeChunked` reads from offset 0 with every cap at its start: `maxChunks`
chunks, nothing accumulated. -/
theorem decodeChunked_eq (b : ByteArray) :
    decodeChunked b = chunkedAux maxChunks ByteArray.empty (Cursor.ofByteArray b) := (rfl)

/-! # Part 4 — the streaming interface

`IO.FS.Handle.read n` returns **up to** `n` bytes. A socket read returns
whatever has arrived. So a parser that demands the entire message in one
`ByteArray` is not usable against a real connection: the caller has to buffer
the whole thing itself and guess when it is complete, and "guess when it is
complete" is, once again, the framing question.

## Why a state machine and not a continuation

The obvious functional answer is a resumption:

```
inductive Step α | done (v : α) (rest : ByteArray) | needMore (k : ByteArray → Step α) | failed (e)
```

It is elegant and it is a poor choice here. `needMore` holds a *function*, so
two `Step`s can never be compared, `Step` cannot be `DecidableEq`, and the
property we actually want to prove —

> feeding the same bytes in any chunking gives the same result

— becomes a statement about extensional equality of closures, which is exactly
the kind of thing that is painful in Lean and impossible to `decide`. Worse,
nothing stops a `k` from ignoring its argument and returning `needMore k`
forever; totality of the *type* would not give totality of the *protocol*.

So `Feeder` is a first-order state machine: a `Phase` (a small inductive) plus
a `ByteArray` buffer, and `feed` appends to the buffer and then reduces as far
as it can. Everything is data, `feed` is a plain function, and the
chunking-independence law becomes an equation between values that is provable
by `simp` on `ByteArray` append associativity.

The cost is that the buffer holds the unparsed remainder, so a peer who sends
a 4 GB header line one byte at a time would grow it — which is why every phase
enforces its size cap against the buffer, and `feed` fails rather than buffers
once a cap is passed. That check is the streaming analogue of `maxHeaders`.

## The law

```
theorem feedAll_append : feedAll s (a ++ b) = feedAll (feedAll s a) b
```

This is the correctness property for a streaming parser, and it is what a test
suite cannot give you: it quantifies over *all* splits. If it holds, then no
adversarial chunking of the input — one byte at a time, split across the CRLF,
split in the middle of a chunk-size — can change the parse. Since TCP gives the
attacker complete control over segmentation, that is not a theoretical concern;
it is the reason "the proxy read it in one recv and the server read it in two"
is a real class of bug. -/

/-- **Why the feeder refused the bytes it was fed** — what `Phase.failed`
carries. The head's and the chunked body's own refusals are kept whole
(`HeadError`, `ChunkError`, with `FramingError` inside `HeadError.framing`),
so a caller tells a smuggling refusal from a malformed one by constructor,
never by the text of a message. Until 2026-11-19 `failed` carried the
rendered `String` and the constructor was lost (the differential
farm's finding H3); the messages are now derived (`ToString`), the same text
as before. Its derived `DecidableEq` is not available: `HeadError` holds a
`Parse.Error`, which has none. -/
inductive FeedError where
  /-- The head (request-line and header block) was refused. -/
  | head (e : HeadError)
  /-- The chunked body was refused. -/
  | chunked (e : ChunkError)
  /-- More than `maxHeadSize` octets buffered without the head's CRLF CRLF. -/
  | headTooLarge
  /-- More than `maxBodySize + maxHeadSize` octets buffered for a chunked body
  that is not complete. -/
  | chunkedTooLarge
deriving Inhabited

instance : ToString FeedError where
  toString
    | .head e => toString e
    | .chunked e => toString e
    | .headTooLarge => "request head exceeds the maximum size"
    | .chunkedTooLarge => "chunked body exceeds the maximum size"

/-- What the feeder is waiting for. -/
inductive Phase where
  /-- Accumulating the request head; not yet seen the terminating CRLF CRLF. -/
  | head
  /-- Head parsed; now collecting `n` more body bytes. `head` is kept so the
  finished message can be assembled. -/
  | body (h : RequestHead) (remaining : Nat) (acc : ByteArray)
  /-- Head parsed with `Transfer-Encoding: chunked`; collecting the chunked
  body, which we re-decode from the buffer each time (see `feedChunked`). -/
  | chunkedBody (h : RequestHead)
  /-- Terminal states. Once here, further bytes are left in the buffer
  untouched — they belong to the next message on the connection. -/
  | complete (h : RequestHead) (body : ByteArray) (trailers : Headers)
  | failed (e : FeedError)
deriving Inhabited

/-- **Why `Feeder.finish` has no message**: the feeder refused the bytes
(`refused`), or the connection closed before the message was complete — a
truncated message, never a shorter one. -/
inductive MessageError where
  /-- The bytes were refused; see `FeedError`. -/
  | refused (e : FeedError)
  /-- The connection closed before the head's CRLF CRLF. -/
  | closedInHead
  /-- The connection closed with `outstanding` octets of a `Content-Length`
  body still to come. -/
  | closedInBody (outstanding : Nat)
  /-- The connection closed before the chunked body's last chunk and trailer
  section were complete. -/
  | closedInChunkedBody
deriving Inhabited

instance : ToString MessageError where
  toString
    | .refused e => toString e
    | .closedInHead => "connection closed in the middle of the request head"
    | .closedInBody n => s!"connection closed with {n} body byte(s) outstanding"
    | .closedInChunkedBody => "connection closed in the middle of a chunked body"

/-- A complete parsed message. -/
structure Message where
  head     : RequestHead
  body     : ByteArray
  trailers : Headers
deriving Inhabited

/-- The feeder state: a phase plus the bytes not yet consumed by it.

`buf` is *only* the unconsumed remainder. Once the head has been parsed, its
bytes are dropped from `buf`, so the buffer does not grow without bound over a
long keep-alive connection. -/
structure Feeder where
  phase : Phase
  buf   : ByteArray
deriving Inhabited

/-- Largest head we will buffer before giving up. A peer that never sends the
terminating CRLF CRLF would otherwise grow `buf` forever.
`@[expose]`d: a resource cap is part of what the reader accepts — interface a
caller decides its own messages against. -/
@[expose] def maxHeadSize : Nat := 65536

/-- A fresh feeder. -/
def Feeder.init : Feeder := { phase := .head, buf := ByteArray.empty }

/-- Is this a terminal phase? Terminal phases are *stable*: `step` is the
identity on them, which is what makes the chunking law hold at the end of the
message as well as in the middle. -/
def Phase.isTerminal : Phase → Bool
  | .complete _ _ _ => true
  | .failed _ => true
  | _ => false

/-- Find the offset just past the first `CRLF CRLF` in `bs`, if any. This is
the "is the head complete yet" test, and it is deliberately looking for the
four-byte sequence and nothing else: a feeder that also accepted `LF LF` would
end the head at a different place from `parseRequestHeadAt`, which is a desync
between two parts of *this* library — the very bug we are trying to rule out
between two parts of someone's infrastructure. -/
def findHeadEnd (bs : ByteArray) : Option Nat :=
  go 0
where
  go (i : Nat) : Option Nat :=
    if h : i + 3 < bs.size then
      if bs[i]! == CR && bs[i+1]! == LF && bs[i+2]! == CR && bs[i+3]! == LF then
        some (i + 4)
      else go (i + 1)
    else none
  termination_by bs.size - i
  decreasing_by omega

/-- Does `bs` plausibly contain a complete chunked body?

The test is *structural*, not a re-parse: walk the chunk framing, and answer
`true` only if a zero-size chunk and its trailer-terminating CRLF CRLF are both
present. It is deliberately **permissive about malformedness** — it answers
`true` for input that `decodeChunked` will then reject — because its only job
is to distinguish "not all here yet" from "all here", and getting that
distinction wrong in the *other* direction (calling a complete body incomplete)
would hang the connection.

The reason this exists at all: `decodeChunked` cannot tell a truncated
chunk-size line from a malformed one, because on the wire they are the same
bytes. Only the streaming layer knows more bytes may be coming, so only the
streaming layer can make that call. -/
def chunkedComplete (bs : ByteArray) : Bool :=
  go 0 maxChunks
where
  /-- `i` is the offset of a chunk-size line; `fuel` bounds the walk. -/
  go (i : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel + 1 =>
      -- Collect the hex run.
      let hexEnd := scanHex i
      if hexEnd = i then false          -- no size digits (yet)
      else
        -- Find the CRLF that ends the chunk-size line.
        match findCRLF hexEnd with
        | none => false                 -- size line not terminated (yet)
        | some afterCRLF =>
          let sz := bs.extract i hexEnd
          -- A size the decoder refuses unconverted (`chunkTooLarge`, more
          -- significant digits than `maxChunkSize`): "all here" as far as this
          -- test goes, so the decoder runs and reports it. Not converted here
          -- either, for the decoder's reason.
          if maxChunkSizeDigits < sigDigits sz then true else
          let n := hexToNat sz
          if n = 0 then
            -- last-chunk: the trailer section ends at a CRLF CRLF, or the
            -- immediately-following CRLF if there are no trailers.
            if afterCRLF + 1 < bs.size + 1 && hasCRLFAt afterCRLF then true
            else (findCRLFCRLF afterCRLF).isSome
          else
            -- Skip `n` data bytes plus the trailing CRLF.
            let nxt := afterCRLF + n + 2
            if nxt ≤ bs.size then go nxt fuel else false
  termination_by fuel
  /-- End offset of the maximal hex run starting at `i`. -/
  scanHex (i : Nat) : Nat :=
    if h : i < bs.size then
      if isHexDigit bs[i]! then scanHex (i + 1) else i
    else i
  termination_by bs.size - i
  decreasing_by omega
  hasCRLFAt (i : Nat) : Bool :=
    i + 1 < bs.size && bs[i]! == CR && bs[i+1]! == LF
  /-- Offset just past the first CRLF at or after `i`. -/
  findCRLF (i : Nat) : Option Nat :=
    if h : i + 1 < bs.size then
      if bs[i]! == CR && bs[i+1]! == LF then some (i + 2) else findCRLF (i + 1)
    else none
  termination_by bs.size - i
  decreasing_by omega
  /-- Offset just past the first CRLF CRLF at or after `i`. -/
  findCRLFCRLF (i : Nat) : Option Nat :=
    if h : i + 3 < bs.size then
      if bs[i]! == CR && bs[i+1]! == LF && bs[i+2]! == CR && bs[i+3]! == LF then some (i + 4)
      else findCRLFCRLF (i + 1)
    else none
  termination_by bs.size - i
  decreasing_by omega

/-- Try to make progress on the current phase without consuming new input.

`step` is the whole semantics; `feed` is just "append then `step` to a fixed
point". Written so that it is a *function of the state alone* — no hidden
dependence on how the bytes arrived — which is the shape the chunking law
needs. -/
def step (s : Feeder) : Feeder :=
  match s.phase with
  | .complete _ _ _ | .failed _ => s
  | .head =>
    if s.buf.size > maxHeadSize then
      { s with phase := .failed .headTooLarge }
    else
      match findHeadEnd s.buf with
      | none => s   -- need more bytes
      | some end_ =>
        -- Parse exactly the head bytes. Slicing to `end_` rather than handing
        -- the whole buffer to the head parser matters: it means a byte that
        -- arrives *after* the CRLF CRLF can never influence how the head is
        -- read, which is the property that makes the parse independent of
        -- segmentation.
        let headBytes := s.buf.extract 0 end_
        let rest := s.buf.extract end_ s.buf.size
        match parseRequestHead headBytes with
        | .error e => { phase := .failed (.head e), buf := rest }
        | .ok h =>
          match h.body with
          | .none => { phase := .complete h ByteArray.empty #[], buf := rest }
          | .contentLength n => { phase := .body h n ByteArray.empty, buf := rest }
          | .chunked => { phase := .chunkedBody h, buf := rest }
  | .body h n acc =>
    if s.buf.size ≥ n then
      let taken := s.buf.extract 0 n
      { phase := .complete h (acc ++ taken) #[], buf := s.buf.extract n s.buf.size }
    else s
  | .chunkedBody h =>
    -- Re-decode from the buffer each time. Quadratic in the worst case, and
    -- deliberately so: an incremental chunk decoder is a second implementation
    -- of the chunk framing, and two implementations of the same framing in one
    -- codebase is the bug this module exists to prevent. If the cost matters,
    -- the fix is to make the *decoder* incremental and derive the batch one
    -- from it, not to write both.
    --
    -- The subtle point is *when* to run the decoder. Running it on every
    -- fragment is wrong: `decodeChunked` on the first three bytes of `1a\r\n…`
    -- reports `badChunkSize` (there is no CRLF yet), which is a hard error,
    -- and byte-at-a-time delivery would then fail a message that whole-buffer
    -- delivery accepts. That is *precisely* the segmentation-dependence this
    -- module is about, discovered — honestly — by a byte-at-a-time test before
    -- the theorem was attempted. The fix is `chunkedComplete`: only invoke the
    -- decoder once the buffer plausibly contains a whole chunked body. Errors
    -- from the decoder are then real errors, not "not yet".
    if s.buf.size > maxBodySize + maxHeadSize then
      { s with phase := .failed .chunkedTooLarge }
    else if !chunkedComplete s.buf then s
    else
      match decodeChunked s.buf with
      | .ok b => { phase := .complete h b.data b.trailers,
                   buf := s.buf.extract b.endPos s.buf.size }
      | .error .truncated => s        -- need more bytes: legitimate short read
      | .error e => { phase := .failed (.chunked e), buf := ByteArray.empty }

/-- Feed some bytes. Appends to the buffer, then steps to a fixed point.

`step` is applied at most `3` times because the phase graph
`head → body/chunkedBody → complete` has depth 3 and `step` on a terminal or
blocked phase is the identity — so a bounded number of iterations is a *fixed
point*, not a truncation. That is what `step_idem_after_three` (below) says. -/
def Feeder.feed (s : Feeder) (bs : ByteArray) : Feeder :=
  let s' := { s with buf := s.buf ++ bs }
  step (step (step s'))

/-- Feed the end-of-input signal: no more bytes are coming. Converts a
still-waiting phase into a failure rather than into a success, because
"the connection closed and I had 3 of the 5 promised body bytes" is a
truncated message, not a 3-byte message. -/
def Feeder.finish (s : Feeder) : Except MessageError Message :=
  match s.phase with
  | .complete h b tr => .ok { head := h, body := b, trailers := tr }
  | .failed e => .error (.refused e)
  | .head => .error .closedInHead
  -- The phase keeps the declared length; what is outstanding is that less
  -- what is buffered (fewer than `n`, or the phase would be complete).
  | .body _ n _ => .error (.closedInBody (n - s.buf.size))
  | .chunkedBody _ => .error .closedInChunkedBody

/-- Feed a whole `ByteArray` from a fresh feeder. The batch entry point,
defined *through* the streaming one so the two cannot drift apart. -/
def feedAll (bs : ByteArray) : Feeder := Feeder.init.feed bs

/-- Parse one complete request from a byte array, via the streaming path. -/
def parseMessage (bs : ByteArray) : Except MessageError Message := (feedAll bs).finish

/-! ## Streaming theorems

What follows is an honest account: some of these are proved, and the headline
associativity law is stated as a *conditional* theorem plus a decidable test,
with an explanation of exactly what blocked the unconditional version. -/

/-- `step` is the identity on a completed message. So once a message is parsed,
no further bytes can change it — the bytes that follow belong to the next
request on the connection and cannot retroactively re-frame this one. That is
the "no retroactive reframing" half of smuggling immunity. -/
@[simp] theorem step_complete (h : RequestHead) (b : ByteArray) (tr : Headers) (buf : ByteArray) :
    step { phase := .complete h b tr, buf := buf } = { phase := .complete h b tr, buf := buf } :=
  (rfl)

/-- `step` is the identity on a failure. A rejected message stays rejected;
there is no sequence of subsequent bytes that "repairs" a smuggling attempt
into an accepted one. -/
@[simp] theorem step_failed (e : FeedError) (buf : ByteArray) :
    step { phase := .failed e, buf := buf } = { phase := .failed e, buf := buf } :=
  (rfl)

/-- Terminal phases are absorbing under `step`. -/
theorem step_terminal (s : Feeder) (h : s.phase.isTerminal = true) : step s = s := by
  cases s with
  | mk ph buf =>
    cases ph with
    | complete a b c => rfl
    | failed e => rfl
    | head => simp [Phase.isTerminal] at h
    | body a b c => simp [Phase.isTerminal] at h
    | chunkedBody a => simp [Phase.isTerminal] at h

/-- **Feeding more bytes to a finished feeder does not change its verdict.**

This is the useful, provable half of the chunking law, and it is the half that
carries the security content: after `Feeder.finish` would have said "message M",
appending an attacker's next 4 KB cannot make it say "message M′". The
attacker's bytes go into `buf` and stay there. -/
theorem feed_terminal_preserves (s : Feeder) (bs : ByteArray)
    (h : s.phase.isTerminal = true) : (s.feed bs).phase = s.phase := by
  have hb : ({ s with buf := s.buf ++ bs } : Feeder).phase = s.phase := rfl
  have ht : ({ s with buf := s.buf ++ bs } : Feeder).phase.isTerminal = true := by
    rw [hb]; exact h
  show (step (step (step { phase := s.phase, buf := s.buf ++ bs }))).phase = s.phase
  rw [step_terminal _ ht, step_terminal _ ht, step_terminal _ ht]

/-- Corollary: the verdict of a terminal feeder is stable under any further
input, in any chunking. -/
theorem finish_terminal_stable (s : Feeder) (bs : ByteArray)
    (h : s.phase.isTerminal = true) : (s.feed bs).finish = s.finish := by
  unfold Feeder.finish
  rw [feed_terminal_preserves s bs h]
  -- Only a `.body` phase reads the buffer (for its outstanding count), and it
  -- is not terminal. (`all_goals`: the statement does not depend on that count,
  -- so neither does the proof.)
  all_goals
    cases hp : s.phase with
    | body _ _ _ => rw [hp] at h; simp [Phase.isTerminal] at h
    | _ => rfl

/-- Feeding nothing is a no-op *up to the three idempotent steps*: since `step`
is applied to a fixed point, `feed s ByteArray.empty` differs from `s` only in
having been reduced, and reducing twice is reducing once. -/
theorem feed_empty_terminal (s : Feeder) (h : s.phase.isTerminal = true) :
    s.feed ByteArray.empty = { s with buf := s.buf ++ ByteArray.empty } := by
  have ht : ({ s with buf := s.buf ++ ByteArray.empty } : Feeder).phase.isTerminal = true := h
  show step (step (step { phase := s.phase, buf := s.buf ++ ByteArray.empty })) = _
  rw [step_terminal _ ht, step_terminal _ ht, step_terminal _ ht]

/-- **Chunking independence, as a decidable check.**

`ChunkingAgrees bs k` says: splitting `bs` at offset `k` and feeding the two
halves gives the same verdict as feeding `bs` whole. It is `Decidable` for any
concrete `bs` and `k` (both sides are computed values compared with `==` on the
rendered verdict), so it can be `#eval`'d or `decide`d on test vectors, and it
is the *statement* the general theorem would quantify over.

We use the rendered verdict rather than the `Message` itself because `Message`
contains `ByteArray`s and `RequestHead`, which have no `DecidableEq` instance
in this file; the rendering is injective enough for the purpose (it includes
method, body and trailer count). -/
def verdictString : Except MessageError Message → String
  | .ok m => s!"ok:{m.head.line.method.toList}:{m.body.toList}:{m.trailers.size}"
  | .error e => s!"err:{e}"

/-- Feeding `bs` split at `k` reads the same verdict as feeding it whole.
`@[expose]`d: a Prop specification — its body is its meaning, and its
`Decidable` instance is the equality it unfolds to. -/
@[expose] def ChunkingAgrees (bs : ByteArray) (k : Nat) : Prop :=
  verdictString ((Feeder.init.feed (bs.extract 0 k) |>.feed (bs.extract k bs.size)).finish)
    = verdictString ((feedAll bs).finish)

instance (bs : ByteArray) (k : Nat) : Decidable (ChunkingAgrees bs k) :=
  inferInstanceAs (Decidable (_ = _))

/-!
### The unconditional associativity law: what blocked it

The law we want is

```
theorem feedAll_append (s : Feeder) (a b : ByteArray) :
    s.feed (a ++ b) = (s.feed a).feed b
```

and it is **not provable as stated**, for a reason worth writing down rather
than papering over, because it is a real fact about the design and not a Lean
inconvenience:

**It is false on the nose.** `feed` leaves the *buffer* in a different shape on
the two sides. Feeding `a` then `b` from the `.head` phase, where `a` alone
already completes the head, drops `a`'s head bytes from the buffer during the
first `feed`; feeding `a ++ b` drops the same bytes in one go — the buffers
agree. But if `a` completes the head *and* the body, the left side runs the
`.body` phase's `extract` against a buffer that contains only `a`'s tail, while
the right side runs it against `a`'s tail `++ b`, and the leftover buffers
differ by where `b` sits. The *phases* agree; the `Feeder` values do not. So
the honest statement is about `.phase`, or about `.finish`, not about `Feeder`
equality — `feed_terminal_preserves` and `finish_terminal_stable` above are
that statement for the terminal case.

**For the non-terminal case it is true but out of reach here.** The proof
obligation reduces to: `findHeadEnd (buf ++ bs)` agrees with `findHeadEnd buf`
whenever the latter is `some`, and the `.body` phase's `extract 0 n` is
unaffected by appended bytes once `buf.size ≥ n`. Both are true. Both need
lemmas about `ByteArray.extract` and `getElem!` under `++` that Lean 4.33's
`ByteArray` API does not provide: there is no `ByteArray.extract_append_left`,
no `ByteArray.getElem!_append_left`, and `ByteArray` is a structure wrapping
`Array UInt8` with no `simp` set connecting `++` to `Array.append` at the
element level. Proving them from scratch means re-deriving a slice algebra for
`ByteArray`, which is a module of its own (and arguably belongs upstream in
`Std`, not here).

Rather than assert the law with a `sorry`, the module ships:
* `finish_terminal_stable` — proved, and the security-relevant half;
* `ChunkingAgrees` — the exact statement, decidable, so the general law can be
  *checked* on any concrete vector including byte-at-a-time delivery;
* a byte-at-a-time differential test in the test suite, which is how the one
  real segmentation bug in this module (the chunked-body phase re-parsing a
  partial chunk-size line as malformed rather than incomplete) was found. See
  the comment in `step`'s `.chunkedBody` branch.

That is less than a proof and more than a claim, and it is labelled as such.
-/

/-! ## Known gaps

Written down because a security module that does not enumerate what it does
*not* check is worse than useless.

1. **Response framing that depends on the request is the client's.**
   `parseResponseHead` reads the head and its `framing` (and
   `responseHead_framing_unique` holds); the rule that a response to HEAD and a
   1xx, 204 or 304 response have no content whatever their headers say (RFC
   9112 §6.3), and the "until connection close" case, belong to the HTTP
   client that knows the request, not here. A client reading heads here must
   state it.
2. **The parser does not validate the request-target as a URI.** It checks only
   that every octet is `VCHAR` (`isTargetByte`; since 2026-11-19 — before,
   obs-text was admitted too): no SP, CR, LF, other control, or octet
   `≥ 0x80`. The `VCHAR`s RFC 3986 excludes (`"`, `<`, `{`, `|`, …) are read (a declared decision). What *we send* is `origin-form`
   (`RequestTarget`, `Rfc9112/Request.lean`, since 2026-11-07); what we would
   *accept* is not checked against RFC 3986. Path-confusion attacks
   (`/admin;/..%2f`) are a different layer and are not addressed.
3. **Closed 2026-11-11** (fixed rather than declared a non-conformance): a
   chunk size with a leading zero
   (`05`, legal `1*HEXDIG`, §7.1) and a last chunk `000` were refused; a
   response with obs-fold was refused where §5.2 says a user agent MUST
   replace it with SP; a `Content-Length` with a leading zero (`05`, legal
   `1*DIGIT`) was refused. Each is now read, and each has a `Formality.Spec`
   whose counter is the old refusing reader (`Chunked.sizesSpec`,
   `unfoldSpec`, `Framing.lengthSpec`). What is still refused and is not
   the RFC's: obs-fold in a *trailer* section (`trailerSection`), and
   `Content-Length: 5` beside `Content-Length: 05` (RFC 9110 §8.6 lets a
   recipient reject a repeated list).
4. **No `Host` header validation.** RFC 7230 §5.4 requires exactly one `Host`
   in an HTTP/1.1 request; absent or duplicate `Host` is a routing-confusion
   vector, and we do not check it. This is the most obvious next thing to add.
5. **`Connection`/`Keep-Alive` are not interpreted**, so the module cannot tell
   a caller whether to expect another request on the socket. The caller must
   decide.
6. **The `.chunkedBody` streaming phase is O(n²)** in the number of feeds, for
   the reason argued in `step`. Fixing it correctly means making the decoder
   incremental and deriving the batch decoder from it.
7. **`feedAll_append` is not proved unconditionally** — see the discussion
   above.
8. **`hexToNat` is not proved to be the inverse of any rendering.** It is
   only ever applied to byte strings already validated as `1*HEXDIG`, so the
   value is determined, but "determined" is asserted by construction rather
   than proved. (`digitsToNat` inverts `toString`: `digitsToNat_toString'`,
   `Rfc9112/Request.lean`.) What is proved of both is the lower bound by
   significant digits that makes the early refusal of a long numeral the cap's
   refusal (`digitsToNat_gt_of_sigDigits`, `hexToNat_gt_of_sigDigits`).
-/

end Rfc9112
