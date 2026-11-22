-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9112
public import Rfc9112.Request
public import Spec
public meta import Spec
import KernelDecide
meta import KernelDecide

public section

/-!
# One framing, whichever line a second reader takes — RFC 9112 §6.1 and §6.3

Request smuggling is two readers of the same bytes disagreeing about where a
message ends (`Rfc9112`'s module note). `framing_deterministic` says our
reader gives one answer; it is trivial, because `framing` is a function. The
property that does the work is that the one answer is **the answer every other
reasonable reader would give too**: the reader that takes the first
`Content-Length` line, the one that takes the last, and the one that lets
`Transfer-Encoding` win (RFC 7230 §3.3.3's rule, and RFC 9112 §6.3's third
case). This module states that, for the function and for every head the two
head parsers return:

* `framing_contentLength_every` — when the framing is `contentLength n`,
  **every** `Content-Length` line is `1*DIGIT` and reads as `n`. A reader taking
  any one of them agrees. (RFC 9112 §6.3, fifth case: a differing list is an
  invalid `Content-Length`, an unrecoverable error; RFC 9110 §8.6.)
* `framing_ok_not_both` (`Rfc9112`) — a successful framing never comes
  from a field block carrying both `Content-Length` and `Transfer-Encoding`,
  so the TE-reader and the CL-reader are never both in play.
* `parseRequestHead_readerIndependent`, `parseResponseHead_readerIndependent`
  — both, for the head a parser returns (`requestHead_framing_unique`,
  `responseHead_framing_unique`).

`framingSpec` is the `Formality.Spec`: `ReaderIndependent` holds of `framing`
and rejects `framingFirstContentLength`, the parser that resolves a
`Content-Length` conflict by taking the first line — the proxy half of CL.CL.
`transferEncodingWins_not_readerIndependent` rejects the second plausible
version, the one that resolves CL + TE by RFC 7230's precedence. Both, and
`lengthSpec`, are in `Rfc9112/KernelChecked.lean`: each refutes its counter by
running `framing` on a literal field block in the kernel, which needs bodies a
module does not export.

## Which kind of rule each is

* **Differing `Content-Length` lines refused — correctness.** RFC 9112 §6.3:
  "If a message is received without Transfer-Encoding and with an invalid
  Content-Length header field, then the message framing is invalid and the
  recipient MUST treat it as an unrecoverable error"; RFC 9110 §8.6 makes a
  list of differing values invalid. `framingFirstContentLength` violates a MUST.
* **CL + TE refused — best practice, taken as the rule.** RFC 9112 §6.3,
  third case, for any message carrying both: "the Transfer-Encoding overrides
  the Content-Length. Such a message might indicate an attempt to perform
  request smuggling (Section 11.2) or response splitting (Section 11.1) and
  ought to be handled as an error." A server MAY reject it (§6.1, rfc9112-6.1-12);
  we always do, request and response alike. That is narrower than the
  standard's rule, never contrary to it: wherever `framing` frames a field
  block, the TE-wins reader frames it identically, and where they differ
  `framing` refuses (`framing_refines_transferEncodingWins`). Declared in
  `Rfc9112`'s module note ("We reject rather than resolve").

## Whose reader this is

`parseResponseHead` is a client's: an HTTP client reads every response with
it. `parseRequestHead` is not necessarily a server's: a server on Lean's
`Std.Http` reads requests with its own parser (`Protocol/H1/Message.lean`,
`getSize`), so the request theorems here say nothing of that server. They are
what a client's own rendered requests are checked against
(`parseRequestHead_render`), and what a proof about `Std.Http`'s `getSize`
would be stated as.
-/

namespace Rfc9112.Framing
open Parse

open Parse Rfc9112

/-! ## Every `Content-Length` line agrees

`framing_contentLength_every` is a law of the reader, stated beside it in
`Rfc9112`: when the framing is `contentLength n`, every `Content-Length` line
is `1*DIGIT` and reads as `n`. -/

/-! ## For the heads the parsers return -/

/-- **A request head's framing is the one every reader agrees on**: it did not
carry both framing fields, and every `Content-Length` line it carries reads as
its length. -/
theorem parseRequestHead_readerIndependent {b : ByteArray} {r : RequestHead}
    (h : parseRequestHead b = .ok r) :
    ¬((r.headers.getAll nmContentLength).size > 0 ∧
        (r.headers.getAll nmTransferEncoding).size > 0) ∧
    ∀ n, r.body = .contentLength n →
      ∀ v ∈ r.headers.getAll nmContentLength, isDecimal v = true ∧ digitsToNat v = n := by
  have hf := requestHead_framing_unique h
  exact ⟨framing_ok_not_both _ _ hf,
    fun n hn => framing_contentLength_every _ n (hn ▸ hf)⟩

/-- **A response head's framing is the one every reader agrees on** — the
client's side, where response splitting is the attack. -/
theorem parseResponseHead_readerIndependent {b : ByteArray} {r : ResponseHead}
    (h : parseResponseHead b = .ok r) :
    ¬((r.headers.getAll nmContentLength).size > 0 ∧
        (r.headers.getAll nmTransferEncoding).size > 0) ∧
    ∀ n, r.body = .contentLength n →
      ∀ v ∈ r.headers.getAll nmContentLength, isDecimal v = true ∧ digitsToNat v = n := by
  have hf := responseHead_framing_unique h
  exact ⟨framing_ok_not_both _ _ hf,
    fun n hn => framing_contentLength_every _ n (hn ▸ hf)⟩

/-! ## The `Formality.Spec` -/

/-- An `Except` whose `toOption` is `some a` is `.ok a`: how a closed framing
result is checked by the kernel (`FramingError` has no decidable equality). -/
theorem ok_of_toOption {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  cases e <;> simp_all [Except.toOption]

/-- **A framing function is reader-independent** when every framing it returns
is the one a reader taking any single `Content-Length` line, or the
`Transfer-Encoding`, would also compute: it never frames a field block carrying
both, and every `Content-Length` line of a block it frames by length reads as
that length. -/
def ReaderIndependent (f : Headers → Except FramingError BodyFraming) : Prop :=
  ∀ hs b, f hs = .ok b →
    ¬((hs.getAll nmContentLength).size > 0 ∧ (hs.getAll nmTransferEncoding).size > 0) ∧
    ∀ n, b = .contentLength n →
      ∀ v ∈ hs.getAll nmContentLength, isDecimal v = true ∧ digitsToNat v = n

theorem framing_readerIndependent : ReaderIndependent framing :=
  fun hs b h => ⟨framing_ok_not_both hs b h,
    fun n hn => framing_contentLength_every hs n (hn ▸ h)⟩

/-- **The mistake: resolve a `Content-Length` conflict by taking the first
line.** `framing`, except that `conflictingContentLength` is "fixed" by
believing the first value — what a front-end proxy does when it is lenient,
and the proxy half of CL.CL (the origin taking the last line is the other
half). A plausible relaxation: it turns an error a real client never triggers
into a success. -/
def framingFirstContentLength (hs : Headers) : Except FramingError BodyFraming :=
  match framing hs with
  | .error (.conflictingContentLength a _) =>
      if isDecimal a then .ok (.contentLength (digitsToNat a))
      else .error (.malformedContentLength a)
  | r => r

/-- Two `Content-Length` lines, `5` and `6`. -/
def clConflict : Headers :=
  #[{ name := nmContentLength, value := "5".toUTF8 },
    { name := nmContentLength, value := "6".toUTF8 }]

/-! ## Every valid length is read — leading zeros included

RFC 9110 §8.6: `Content-Length = 1*DIGIT`. RFC 9112 §6.3 makes only an
*invalid* `Content-Length` an unrecoverable error (rfc9112-6.3-4), so a
reader that refuses `05` refuses a valid field value. Until 2026-11-11
`framing` did (`isCanonicalDecimal`). -/

/-- **A framing function reads every valid `Content-Length`**: a field block
whose one framing field is a single `Content-Length: v`, `v` being `1*DIGIT`
worth at most `maxContentLength`, is framed by `v`'s value. -/
def ReadsEveryLength (f : Headers → Except FramingError BodyFraming) : Prop :=
  ∀ hs v, hs.getAll nmContentLength = #[v] → (hs.getAll nmTransferEncoding).size = 0 →
    isDecimal v = true → digitsToNat v ≤ maxContentLength →
    f hs = .ok (.contentLength (digitsToNat v))

theorem framing_readsEveryLength : ReadsEveryLength framing :=
  fun hs v hcl hte hd hle => framing_one_contentLength hs v hcl hte hd hle

/-- **The reader as it was until 2026-11-11**: `framing`, but a length whose
`Content-Length` lines are not canonical decimals — a redundant leading zero,
`05` — is `malformedContentLength`. The strictness of the old `framing`, kept
as the counter that `lengthSpec` must refuse. -/
def framingCanonical (hs : Headers) : Except FramingError BodyFraming :=
  match framing hs with
  | .ok (.contentLength n) =>
      match (hs.getAll nmContentLength).find? (fun v => !isCanonicalDecimal v) with
      | some v => .error (.malformedContentLength v)
      | none => .ok (.contentLength n)
  | r => r

/-- `Content-Length: 05`. -/
def clLeadingZero : Headers := #[{ name := nmContentLength, value := "05".toUTF8 }]

/-- **The other mistake: resolve CL + TE by RFC 7230 §3.3.3's precedence** —
drop the `Content-Length` lines and frame by the `Transfer-Encoding`. -/
def framingTransferEncodingWins (hs : Headers) : Except FramingError BodyFraming :=
  match framing hs with
  | .error .bothContentLengthAndTransferEncoding =>
      framing (hs.filter fun h => !bytesEq h.name nmContentLength)
  | r => r

/-- `Content-Length: 5` beside `Transfer-Encoding: chunked`. -/
def clAndTe : Headers :=
  #[{ name := nmContentLength, value := "5".toUTF8 },
    { name := nmTransferEncoding, value := "chunked".toUTF8 }]

/-- **The strengthening only narrows** (a strengthening must refine the
standard, never contradict it). Wherever `framing` frames a field block,
the TE-wins reader — RFC 9112 §6.3's own rule for a message carrying both —
frames it identically: `framing` never chooses a framing the standard's rule
would not. Where they differ, `framing` refuses. -/
theorem framing_refines_transferEncodingWins (hs : Headers) (b : BodyFraming)
    (h : framing hs = .ok b) : framingTransferEncodingWins hs = .ok b := by
  simp only [framingTransferEncodingWins, h]

end Rfc9112.Framing
