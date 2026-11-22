-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.Origin
public import Spec
-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only. This package's own modules are imported plainly:
-- Lake hashes an `import all` target's `.olean.server` (declaration positions)
-- into this file's trace, so every proof edit there would rebuild this file.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# `LocalPath` — a redirect target that cannot leave the site

A sign-in flow remembers where the user was going and sends them there
afterwards. Where they were going arrives in a request — `?next=/inbox` — so it
is attacker-chosen, and the classic defect is to redirect to it after checking
that it "starts with `/`". `//evil.com` starts with `/`. So does `/\evil.com`,
which every browser reads as `//evil.com` (WHATWG URL §4.4). Both are open
redirects (RFC 9700 §4.11), and RFC 9700 §2.1 says a client "MUST NOT expose"
one.

`LocalPath` is the type of a value that cannot be one. It is the RFC 3986
`path-absolute [ "?" query ]` shape — one leading `/`, a first segment that is
not empty (so never `//`), and only the characters RFC 3986 allows in a path or
query (`pchar`, `/`, `?`). That excludes the scheme separator in first position
(the first character is `/`), the authority prefix (`path-absolute` forbids
`//`), and every character the browser rewrites: `\`, tab, CR, LF, and the
C0/space run it strips. `isLocalPath_keepsOrigin` is the theorem that says so,
against the browser model in `Url.Reference`.

## Kind: correctness, and the strengthening on top of it

"No open redirector" is a **correctness** rule — RFC 9700 §2.1's MUST, and the
vulnerability class §4.11 names. What this type does beyond it is a
**declared strengthening**: a conforming client may redirect to any same-origin
reference (a fragment, an empty reference, `?x` alone), and `LocalPath` admits
only `path-absolute [? query]`.

* *What the standard permits:* any reference that resolves to the client's own
  origin.
* *What we do instead:* only `/segment-nz...[?query]`, from RFC 3986's own
  `path-absolute` grammar.
* *The attack it blocks:* every one of the parser-differential tricks above,
  without having to enumerate them — they all need a character this grammar
  does not have.
* *Refinement:* `isLocalPath_keepsOrigin` — everything the strengthening admits,
  the correctness rule admits. The strengthening only ever *narrows* conformant
  behaviour, which is the condition Formality puts on any strengthening. Its cost is only on what *we* produce (a return target is our
  own data), so "careful in what we refuse" is not engaged.
* *Who accepted it:* the Formality project, 2026-10-14. It appears as the
  RFC 9700 conformance clause `formality.client.local-return`, whose report
  prints this module as its decision record.

## One deliberate looseness

A `%` is admitted without checking that two hex digits follow, so this is the
RFC 3986 path/query *alphabet* rather than its exact grammar. A stray `%` is
not a delimiter: it cannot introduce a scheme, an authority, a query or a
fragment, so it cannot move the origin, and `isLocalPath_keepsOrigin` holds
without it. Checking the triplets would make every renderer that wants to
produce a `LocalPath` prove a fact about its percent-encoder's hex output that
the security property does not need.
-/

namespace Url
open Parse

/-! ## The alphabet (RFC 3986 §2.2, §2.3, §3.3, §3.4) -/

/-- §2.3 unreserved: `ALPHA / DIGIT / "-" / "." / "_" / "~"` — formality-rfc3986's
`Rfc3986.Percent.isUnreserved` (this module's own copy was deleted 2026-10-30).
`@[expose]`d: part of `isLocalPath`'s alphabet; see `isLocalPath`. -/
@[expose] def isUnreservedChar (c : Char) : Bool := Rfc3986.Percent.isUnreserved c

/-- §2.2 sub-delims: `"!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="`.
`@[expose]`d: part of `isLocalPath`'s alphabet; see `isLocalPath`. -/
@[expose] def isSubDelimChar (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')'
    || c == '*' || c == '+' || c == ',' || c == ';' || c == '='

/-- A character that may appear after the leading `/` of a path-and-query:
§3.3 `pchar` (unreserved, `%`, sub-delims, `:`, `@`), plus `/` and `?` (§3.4).
**Not** `#`, `\`, space, or any control character.
`@[expose]`d: part of `isLocalPath`'s alphabet; see `isLocalPath`. Clients
also decide it alone, of a literal key (`addParam`'s `hk`) or a separator a
codec reserves. -/
@[expose] def isPathQueryChar (c : Char) : Bool :=
  isUnreservedChar c || isSubDelimChar c || c == ':' || c == '@' || c == '%'
    || c == '/' || c == '?'

/-- Is `s` an RFC 3986 `path-absolute [ "?" query ]` (modulo `%` triplets)?

One leading `/`; the next character, if any, is not `/` (`path-absolute`'s
`segment-nz`); every character after the first is in `isPathQueryChar`.
`@[expose]`d: the predicate behind a smart constructor, evaluated at every
literal: a `LocalPath` written in source is `⟨"/callback", by decide⟩`, so
each call site's `decide` runs this body and the alphabet's. That is the
interface, and the RFC 3986 grammar above is its meaning. -/
@[expose] def isLocalPath (s : String) : Bool :=
  match s.toList with
  | '/' :: rest =>
      (match rest with
       | '/' :: _ => false
       | _ => true) && rest.all isPathQueryChar
  | _ => false

/-- **The alphabet is RFC 3986's path-and-query, without the fragment**: no
`#` (which would start a fragment, so a parameter appended after it would not
be sent), no space, no C0 control and no DEL. Stated on the characters, so an
alphabet that admits one of them is refuted. -/
theorem isPathQueryChar_excludes :
    isPathQueryChar '#' = false ∧ isPathQueryChar ' ' = false
      ∧ isPathQueryChar (Char.ofNat 0x7F) = false
      ∧ ∀ n < 0x20, isPathQueryChar (Char.ofNat n) = false := by
  decide

/-- No character of the alphabet is one the browser rewrites. -/
theorem isPathQueryChar_safe (c : Char) (h : isPathQueryChar c = true) :
    c ≠ '\\' ∧ isTabOrNewline c = false := by
  unfold isPathQueryChar isUnreservedChar Rfc3986.Percent.isUnreserved isSubDelimChar at h
  constructor
  · intro hc; subst hc; simp at h
  · cases hc : isTabOrNewline c with
    | false => rfl
    | true =>
      unfold isTabOrNewline at hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with (hc | hc) | hc <;> (subst hc; simp at h)

/-- **The refinement theorem: a `LocalPath` keeps the origin.**

Every string the strengthening admits is one the correctness rule admits. Read
against `Url.keepsOrigin`'s browser model, so the backslash, tab and
leading-space tricks are inside the statement, not beside it. -/
theorem isLocalPath_keepsOrigin (s : String) (h : isLocalPath s = true) :
    keepsOrigin s = true := by
  unfold isLocalPath at h
  split at h
  · rename_i rest hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hhead, hall⟩ := h
    refine keepsOrigin_of_head s rest hs ?_
    intro d hd
    have hmem : d ∈ rest := List.mem_of_mem_head? hd
    obtain ⟨hb, ht⟩ := isPathQueryChar_safe d (hall d hmem)
    refine ⟨?_, hb, ht⟩
    intro hdslash
    subst hdslash
    cases rest with
    | nil => simp at hd
    | cons e es =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
      subst hd
      simp at hhead
  · simp at h

/-! ## The type -/

/-- A same-origin path-and-query. The proof field is the whole point: a value
of this type is evidence that the string passed `isLocalPath`, so a redirect to
`p.value` keeps the origin (`LocalPath.keepsOrigin`) with nothing left to check
at the use site. -/
structure LocalPath where
  value : String
  isLocal : isLocalPath value = true
  deriving @[expose] DecidableEq
  -- `@[expose]` on the derived equality: decidable equality is a function of
  -- the type, so exposing it hides nothing; clients decide equations of these
  -- values (a classified host, a literal path) by evaluation.

namespace LocalPath

/-- Read an untrusted string as a local path. `none` for anything that is not
one — **refused, not repaired**: stripping a second slash or a backslash would
be guessing what the sender meant, and guessing is where the parser
differentials live. -/
def parse? (s : String) : Option LocalPath :=
  if h : isLocalPath s = true then some ⟨s, h⟩ else none

/-- `/`, the site root.
`@[expose]`d: a literal, and clients decide facts about values built from it
(a route table's distinct paths). -/
@[expose] def root : LocalPath := ⟨"/", by decide⟩

instance : ToString LocalPath := ⟨LocalPath.value⟩
instance : Repr LocalPath := ⟨fun p _ => repr p.value⟩
instance : Inhabited LocalPath := ⟨root⟩

/-- A redirect to a `LocalPath` stays on the site. -/
theorem keepsOrigin (p : LocalPath) : Url.keepsOrigin p.value = true :=
  isLocalPath_keepsOrigin p.value p.isLocal

/-- **`parse?` admits every local path**, as itself. -/
theorem parse?_of_isLocalPath {s : String} (h : isLocalPath s = true) :
    parse? s = some ⟨s, h⟩ := by
  unfold parse?; simp [h]

/-- **…and refuses everything else** — refused, not repaired. -/
theorem parse?_of_not_isLocalPath {s : String} (h : isLocalPath s = false) :
    parse? s = none := by
  unfold parse?; simp [h]

/-- `parse?` accepts exactly the local paths, and returns the string unchanged. -/
theorem parse?_value (p : LocalPath) : parse? p.value = some p := by
  unfold parse?
  rw [dite_eq_left p.isLocal]

theorem parse?_eq_some {s : String} {p : LocalPath} (h : parse? s = some p) :
    p.value = s := by
  unfold parse? at h
  split at h
  · cases h; rfl
  · cases h

/-- A local path is never empty: it starts with `/`. -/
theorem head (p : LocalPath) : ∃ rest, p.value.toList = '/' :: rest := by
  have h := p.isLocal
  unfold isLocalPath at h
  split at h
  · rename_i rest hs; exact ⟨rest, hs⟩
  · simp at h

theorem value_ne_empty (p : LocalPath) : p.value ≠ "" := by
  intro he
  obtain ⟨rest, hr⟩ := p.head
  rw [he] at hr
  simp at hr

/-- **Every character of a local path is `/` or in the path/query alphabet.**
What a codec needs to know to carry one: a separator outside the alphabet (a
control character, `#`, a space) cannot occur inside it. -/
theorem chars (p : LocalPath) : ∀ c ∈ p.value.toList, c = '/' ∨ isPathQueryChar c = true := by
  have h := p.isLocal
  unfold isLocalPath at h
  split at h
  · rename_i rest hs
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    intro c hc
    rw [hs] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (h.2 c hc)
  · simp at h

/-- A character outside the alphabet, other than `/`, never occurs in a local
path — the form a separator-based codec uses (a cookie that joins fields with
the US separator, 0x1F). -/
theorem not_mem_of {c : Char} (hc : isPathQueryChar c = false) (hs : c ≠ '/') (p : LocalPath) :
    c ∉ p.value.toList := by
  intro hm
  rcases p.chars c hm with h | h
  · exact hs h
  · rw [hc] at h; cases h

/-- **A local path has no fragment**: `#` never occurs in one, so every
parameter appended to it (`addParam`) is part of the query a server receives. -/
theorem no_fragment (p : LocalPath) : '#' ∉ p.value.toList :=
  not_mem_of isPathQueryChar_excludes.1 (by decide) p

end LocalPath

/-- **Appending path/query characters keeps a local path local**, provided
the appended text does not begin with `/` (which, after a bare `/`, would make
`//`). -/
theorem isLocalPath_append (p : LocalPath) (s : String)
    (hs : ∀ c ∈ s.toList, isPathQueryChar c = true) (hs0 : s.toList.head? ≠ some '/') :
    isLocalPath (p.value ++ s) = true := by
  have h := p.isLocal
  unfold isLocalPath at h ⊢
  split at h
  · rename_i rest hr
    rw [String.toList_append, hr]
    simp only [List.cons_append, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨?_, ?_⟩
    · cases rest with
      | nil =>
        cases hsl : s.toList with
        | nil => rfl
        | cons d ds =>
          rw [hsl] at hs0
          simp only [List.nil_append]
          split
          · rename_i x heq; cases heq; simp at hs0
          · rfl
      | cons d ds =>
        have h1 := h.1
        by_cases hd : d = '/'
        · subst hd; simp at h1
        · simp only [List.cons_append]
          split
          · rename_i x heq; cases heq; exact absurd rfl hd
          · rfl
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h.2 c hc
      · exact hs c hc
  · simp at h

/-- Every character `percentEncodeStr` emits is in the path/query alphabet. -/
theorem percentEncodeStr_pathQuery (b : ByteArray) :
    ∀ c ∈ (percentEncodeStr b).toList, isPathQueryChar c = true := by
  intro c hc
  obtain ⟨h128, henc⟩ := percentEncodeStr_chars b c hc
  have table : ∀ n < 128, isEncodedOutput (UInt8.ofNat n) = true →
      isPathQueryChar (Char.ofNat n) = true := by decide
  have := table c.toNat h128 henc
  rwa [Char.ofNat_toNat] at this

namespace LocalPath

/-- `p` with one more query parameter, `key=` and the percent-encoded value —
`?` if `p` has no query yet, `&` otherwise. The key must be unreserved
characters (it is a literal at every call site; `decide` checks it). -/
def addParam (p : LocalPath) (key : String) (hk : key.toList.all isUnreservedChar = true)
    (value : String) : LocalPath :=
  let sep := if p.value.toList.contains '?' then "&" else "?"
  ⟨p.value ++ (sep ++ key ++ "=" ++ percentEncodeStr value.toUTF8), by
    apply isLocalPath_append
    · intro c hc
      simp only [String.toList_append, List.mem_append] at hc
      rcases hc with ((h | h) | h) | h
      · unfold sep at h; split at h <;> (simp at h; subst h; decide)
      · have := List.all_eq_true.mp hk c h
        simp [isPathQueryChar, this]
      · simp at h; subst h; decide
      · exact percentEncodeStr_pathQuery _ c h
    · unfold sep; split <;> simp⟩

theorem addParam_value (p : LocalPath) (key : String) (hk : key.toList.all isUnreservedChar = true)
    (value : String) :
    (p.addParam key hk value).value
      = p.value ++ ((if p.value.toList.contains '?' then "&" else "?") ++ key ++ "=" ++
          percentEncodeStr value.toUTF8) := (rfl)

end LocalPath


/-! ## The property has teeth

`Formality.Spec` over **validators**: a function deciding which strings may be
redirected to is *safe* when everything it admits keeps the origin. The real
validator satisfies it; the one people actually write — "it starts with a
slash" — does not, and the counterexample is the attack. -/

/-- A redirect-target validator is safe: whatever it admits keeps the origin.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def SafeReturnValidator (v : String → Bool) : Prop :=
  ∀ s, v s = true → keepsOrigin s = true

/-- **`isLocalPath` is safe; `startsWith "/"` is not.**

The counter is the check a sign-in flow's "where was the user going" field is
guarded with while its type is still `Option String` — "never redirect to it
without checking it is a path on our own site". The check almost everyone
writes for that is this one, and `//evil.com` passes it. -/
def localPathSpec : Formality.Spec (String → Bool) where
  prop := SafeReturnValidator
  impl := isLocalPath
  satisfies := isLocalPath_keepsOrigin
  counter := fun s => s.startsWith "/"
  rejects := fun h => by
    have := h "//evil.com" (by simp)
    exact absurd this (by decide)

/-- **And the fix people make next is not safe either.** Refusing a leading
`//` stops the first attack and not the browser's: `/\evil.com` passes, and
WHATWG URL reads the backslash as a slash. This is why the model normalises
before it asks — and why `LocalPath` is an alphabet rather than a blacklist. -/
theorem noDoubleSlash_not_safe :
    ¬ SafeReturnValidator (fun s => s.startsWith "/" && !s.startsWith "//") := by
  intro h
  have := h "/\\evil.com" (by simp)
  exact absurd this (by decide)

end Url
