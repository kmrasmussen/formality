-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9110
public import Spec
public meta import Spec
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

public section

/-!
# RFC 9110 §14 — `Range` and `Content-Range`, typed

**Why this exists.** An S3 client built on this stack sent `Range: bytes=0-N` as a
string it formatted itself and read the answer with
`(v.splitOn "/")[1].toNat?` — a string lookup into a header it never parsed.
That reader accepted `bytes 9-3/2` (last before first), `items 0-15/1003` (a
unit it does not understand, §14.4), `bytes */1003` in a `206`, and — the one
with consequences — a `206` whose content was not the range it described: it
read the total and trusted the body. The probe's "first bytes" are what an
upload's type is sniffed from, so bytes from the wrong offset are a wrong
verdict, not a cosmetic error.

TheoDD-comment-required: made unrepresentable — a `Content-Range` is now a
`ContentRange`, whose `Satisfied` carries `first ≤ last` and `last < complete`
as fields (§14.4's validity rule), so an invalid one has no inhabitant; and a
`206` is accepted only through `interpret`, whose `interpret_partial` states
that the content length is the described range's length and the range is one
the request admits. `interpretSpec` pins it: its `counter` is the reader that
trusts the Content-Range and skips the length check, which is what the S3
client did.

## What is here

* `ContentRange` — §14.4's `Content-Range` for the `bytes` unit: a satisfied
  range (`bytes 42-1233/1234`, `bytes 42-1233/*`) or an unsatisfied one
  (`bytes */1234`). `ContentRange.parse` refuses an unknown unit as
  `unknownUnit` — §14.4: a recipient MUST NOT recombine a range in a unit it
  does not understand — and §14.4's invalid values as `invalid`.
* `Ranges` — §14.1.1's `ranges-specifier` for `bytes`, a non-empty list of
  `int-range`s (valid by a field) and `suffix-range`s, with the `1#` list
  syntax's optional whitespace and empty elements on the parsing side (§5.6.1).
* `Request` — what OUR client sends: exactly one range. A client that cannot
  process `multipart/byteranges` MUST NOT ask for several (§15.3.7.2-8); with
  one constructor per single range, several have no inhabitant.
* `interpret` — what a client may conclude from the answer to a single-range
  `GET`: the partial content it describes (`206`), the whole representation
  (`200`: §14.2, a server MAY ignore `Range`), or "not satisfiable" (`416`).

## Laws

* `ContentRange.parse_render`, `Ranges.parse_render` — parse ∘ render = id,
  over every value. The numerals are `Nat`, so the laws hold for every length:
  §14.1.2's "MUST anticipate potentially large decimal numerals and prevent
  parsing errors due to integer conversion overflows" has nothing to overflow.
* `interpret_partial` — a `206` is accepted only when its content is exactly
  the range its `Content-Range` describes, and that range is admitted by the
  request.

Over `List Char`, not the byte cursor of `Parse.Core`: both grammars are
ASCII field values that `Std.Http` has already delimited and trimmed, and a
structurally recursive reader over characters is one whose round trip the
kernel can follow without a cursor-position argument.
-/

namespace Rfc9110.Range

/-! ## Numerals (`1*DIGIT`) -/

/-- The value of a digit character. -/
def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- The value of a decimal numeral, most significant digit first. -/
def valueOf (l : List Char) : Nat := l.foldl (fun acc c => 10 * acc + digitValue c) 0

/-- `1*DIGIT`. Leading zeros are allowed (the grammar has them), so this is
not injective; `numeral` below never writes one. -/
def numeral? (l : List Char) : Option Nat :=
  if !l.isEmpty && l.all Char.isDigit then some (valueOf l) else none

/-- The canonical decimal spelling, `Nat.repr`'s characters. -/
def numeral (n : Nat) : List Char := Nat.toDigits 10 n

theorem valueOf_append_digit (l : List Char) (c : Char) :
    valueOf (l ++ [c]) = 10 * valueOf l + digitValue c := by
  simp [valueOf, List.foldl_append]

theorem digitValue_digitChar (d : Nat) (h : d < 10) : digitValue (Nat.digitChar d) = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem valueOf_numeral (n : Nat) : valueOf (numeral n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold numeral
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      simp [valueOf, digitValue_digitChar n h]
    · rename_i h
      rw [valueOf_append_digit, digitValue_digitChar _ (Nat.mod_lt _ (by decide))]
      have := ih (n / 10) (by omega)
      unfold numeral at this
      rw [this]
      omega

theorem numeral_isDigit {n : Nat} {c : Char} (h : c ∈ numeral n) : c.isDigit = true :=
  Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem numeral_ne_nil (n : Nat) : numeral n ≠ [] := Nat.toDigits_ne_nil

/-- **Every numeral reads back as itself** — for every `Nat`, so there is no
length past which the reader overflows (§14.1.2). -/
theorem numeral?_numeral (n : Nat) : numeral? (numeral n) = some n := by
  have hne : (numeral n).isEmpty = false := by
    cases h : numeral n with
    | nil => exact absurd h (numeral_ne_nil n)
    | cons _ _ => rfl
  have hall : (numeral n).all Char.isDigit = true :=
    List.all_eq_true.mpr (fun _ hc => numeral_isDigit hc)
  simp [numeral?, hne, hall, valueOf_numeral]

/-- A character that is not a digit does not occur in a numeral. -/
theorem not_mem_numeral {c : Char} (hc : c.isDigit = false) (n : Nat) : c ∉ numeral n := by
  intro h
  rw [numeral_isDigit h] at hc
  exact Bool.noConfusion hc

/-- A numeral's first character is a digit. -/
theorem numeral_head (n : Nat) : ∃ d ds, numeral n = d :: ds ∧ d.isDigit = true := by
  cases h : numeral n with
  | nil => exact absurd h (numeral_ne_nil n)
  | cons d ds => exact ⟨d, ds, rfl, numeral_isDigit (h ▸ List.mem_cons_self)⟩

/-! ## Splitting -/

/-- Split at the first `sep`. -/
def splitAt? (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs => if c = sep then some ([], cs) else (splitAt? sep cs).map (fun p => (c :: p.1, p.2))

theorem splitAt?_append {sep : Char} {l₁ : List Char} (l₂ : List Char) (h : sep ∉ l₁) :
    splitAt? sep (l₁ ++ sep :: l₂) = some (l₁, l₂) := by
  induction l₁ with
  | nil => simp [splitAt?]
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have hcs : sep ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitAt?, hc, ih hcs]

/-- Split at every `sep`; `n` separators give `n + 1` pieces. -/
def splitAll (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitAll sep cs
    else match splitAll sep cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

theorem splitAll_no_sep {sep : Char} {l : List Char} (h : sep ∉ l) : splitAll sep l = [l] := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have hcs : sep ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitAll, hc, ih hcs]

theorem splitAll_append {sep : Char} {l₁ : List Char} (l₂ : List Char) (h : sep ∉ l₁) :
    splitAll sep (l₁ ++ sep :: l₂) = l₁ :: splitAll sep l₂ := by
  induction l₁ with
  | nil => simp [splitAll]
  | cons c cs ih =>
    have hc : c ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have hcs : sep ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [splitAll, hc, ih hcs]

theorem splitAll_intercalate {sep : Char} :
    ∀ (parts : List (List Char)), parts ≠ [] → (∀ p ∈ parts, sep ∉ p) →
      splitAll sep ([sep].intercalate parts) = parts
  | [], h, _ => absurd rfl h
  | [p], _, hs => by simpa using splitAll_no_sep (hs p (by simp))
  | p :: q :: ps, _, hs => by
    rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append,
      splitAll_append _ (hs p (by simp))]
    rw [splitAll_intercalate (q :: ps) (by simp) (fun r hr => hs r (List.mem_cons_of_mem _ hr))]

/-! ## The unit (§14.1: `range-unit = token`, case-insensitive) -/

/-- The `bytes` unit, as sent. -/
def bytesUnit : List Char := "bytes".toList

/-- ASCII lowercase; every other character unchanged. -/
def lowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Is this the `bytes` unit? §14.1: "All range unit names are
case-insensitive", so `Bytes` is `bytes`. -/
def isBytesUnit (u : List Char) : Bool := u.map lowerAscii == bytesUnit

theorem isBytesUnit_bytes : isBytesUnit bytesUnit = true := by decide

/-- Why a field value was refused. The distinction is the one a recipient acts
on: `unknownUnit` is a well-formed value this recipient does not understand
(§14.4: it MUST NOT recombine it), `invalid` is well-formed syntax with
impossible numbers (§14.1.1, §14.4), `malformed` is not the grammar at all. -/
inductive Refusal where
  | malformed
  | unknownUnit
  | invalid
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-! ## `Content-Range` (§14.4) -/

/-- `incl-range "/" ( complete-length / "*" )`, valid: §14.4 — "A
Content-Range field value is invalid if it contains a range-resp that has a
last-pos value less than its first-pos value, or a complete-length value less
than or equal to its last-pos value." Both are fields, so no invalid one is a
value of this type. Offsets are inclusive and start at zero (§14.1.2). -/
structure Satisfied where
  first : Nat
  last : Nat
  /-- `none` is `*`: the length was unknown when the field was generated. -/
  complete : Option Nat
  ordered : first ≤ last
  bounded : complete.all (fun n => decide (last < n)) = true
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- The number of bytes a satisfied range encloses. -/
def Satisfied.length (r : Satisfied) : Nat := r.last + 1 - r.first

/-- A `bytes` `Content-Range`. -/
inductive ContentRange where
  /-- `bytes first-last/complete` or `bytes first-last/*` — in a `206`. -/
  | range (r : Satisfied)
  /-- `bytes */complete` — in a `416`: the representation's current length. -/
  | unsatisfied (complete : Nat)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

namespace ContentRange

/-- `complete-length / "*"`. -/
def renderLength : Option Nat → List Char
  | some n => numeral n
  | none => ['*']

/-- The field value. -/
def render : ContentRange → List Char
  | .range r => bytesUnit ++ ' ' :: (numeral r.first ++ '-' :: (numeral r.last ++ '/' :: renderLength r.complete))
  | .unsatisfied n => bytesUnit ++ ' ' :: '*' :: '/' :: numeral n

/-- `complete-length / "*"`. -/
def parseLength (l : List Char) : Except Refusal (Option Nat) :=
  if l = ['*'] then .ok none
  else match numeral? l with
    | some n => .ok (some n)
    | none => .error .malformed

/-- Check §14.4's validity rule and build the value. -/
def mkSatisfied (f l : Nat) (c : Option Nat) : Except Refusal ContentRange :=
  if h : f ≤ l then
    if h₂ : c.all (fun n => decide (l < n)) = true then .ok (.range ⟨f, l, c, h, h₂⟩)
    else .error .invalid
  else .error .invalid

/-- `incl-range "/" ( complete-length / "*" )`. -/
def parseIncl (l : List Char) : Except Refusal ContentRange :=
  match splitAt? '/' l with
  | none => .error .malformed
  | some (incl, len) =>
    match splitAt? '-' incl with
    | none => .error .malformed
    | some (f, la) =>
      match numeral? f, numeral? la, parseLength len with
      | some f, some la, .ok c => mkSatisfied f la c
      | _, _, _ => .error .malformed

/-- `"*/" complete-length`, after the `*`. -/
def parseUnsatisfied : List Char → Except Refusal ContentRange
  | c :: len =>
    if c = '/' then
      match numeral? len with
      | some n => .ok (.unsatisfied n)
      | none => .error .malformed
    else .error .malformed
  | [] => .error .malformed

/-- `range-resp / unsatisfied-range`. -/
def parseResp (l : List Char) : Except Refusal ContentRange :=
  if l.head? = some '*' then parseUnsatisfied l.tail else parseIncl l

/-- `Content-Range = range-unit SP ( range-resp / unsatisfied-range )`, over
the field value's characters. -/
def parseChars (l : List Char) : Except Refusal ContentRange :=
  match splitAt? ' ' l with
  | none => .error .malformed
  | some (u, rest) =>
    if isBytesUnit u then parseResp rest
    else if Rfc9110.isToken u then .error .unknownUnit
    else .error .malformed

/-- Parse a `Content-Range` field value. -/
def parse (s : String) : Except Refusal ContentRange := parseChars s.toList

/-- The field value, as a string. -/
def renderString (c : ContentRange) : String := String.ofList c.render

theorem space_not_in_bytesUnit : ' ' ∉ bytesUnit := by decide

theorem parseLength_render (c : Option Nat) : parseLength (renderLength c) = .ok c := by
  cases c with
  | none => rfl
  | some n =>
    obtain ⟨d, ds, h, hd⟩ := numeral_head n
    have hne : numeral n ≠ ['*'] := by
      rw [h]; intro e; injection e with e; rw [e] at hd; exact absurd hd (by decide)
    simp [parseLength, renderLength, hne, numeral?_numeral]

/-- **parse ∘ render = id**, for every `Content-Range`. -/
theorem parseChars_render (c : ContentRange) : parseChars c.render = .ok c := by
  cases c with
  | range r =>
    obtain ⟨d, ds, h, hd⟩ := numeral_head r.first
    have hstar : d ≠ '*' := by intro e; rw [e] at hd; exact absurd hd (by decide)
    have hslash : '/' ∉ numeral r.first ++ '-' :: numeral r.last := by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨not_mem_numeral (by decide) _, by decide, not_mem_numeral (by decide) _⟩
    have hhead : (numeral r.first ++ '-' :: (numeral r.last ++ '/' :: renderLength r.complete)).head?
        ≠ some '*' := by
      rw [h]; simp [hstar]
    have hsplit : numeral r.first ++ '-' :: (numeral r.last ++ '/' :: renderLength r.complete)
        = (numeral r.first ++ '-' :: numeral r.last) ++ '/' :: renderLength r.complete := by simp
    simp only [parseChars, render, splitAt?_append _ space_not_in_bytesUnit, isBytesUnit_bytes,
      ↓reduceIte, parseResp, hhead, parseIncl]
    rw [hsplit, splitAt?_append _ hslash]
    simp only []
    rw [splitAt?_append (sep := '-') (l₁ := numeral r.first) (numeral r.last)
      (not_mem_numeral (by decide) _)]
    simp only [numeral?_numeral, parseLength_render, mkSatisfied, r.ordered, r.bounded,
      dite_true]
  | unsatisfied n =>
    simp [parseChars, render, splitAt?_append _ space_not_in_bytesUnit, isBytesUnit_bytes,
      parseResp, parseUnsatisfied, numeral?_numeral]

theorem parse_render (c : ContentRange) : parse c.renderString = .ok c := by
  simp only [parse, renderString, String.toList_ofList, parseChars_render]

/-- Rendering is injective: two `Content-Range`s that are different values are
different field values. A corollary of the round trip. -/
theorem render_injective {c d : ContentRange} (h : c.render = d.render) : c = d := by
  have := parseChars_render c
  rw [h, parseChars_render d] at this
  exact (Except.ok.inj this).symm

end ContentRange

/-! ## `Range` (§14.1.1, §14.2) -/

/-- One `range-spec` of the `bytes` unit. Byte ranges use no `other-range`
(§14.1.2), so there are two forms. -/
inductive RangeSpec where
  /-- `first-pos "-" [ last-pos ]`, valid: §14.1.1 — "An int-range is invalid
  if the last-pos value is present and less than the first-pos." -/
  | int (first : Nat) (last : Option Nat) (valid : last.all (fun l => decide (first ≤ l)) = true)
  /-- `"-" suffix-length`: the last `length` bytes. -/
  | suffix (length : Nat)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- A `bytes` `ranges-specifier`: `range-set = 1#range-spec`, so non-empty. -/
structure Ranges where
  specs : List RangeSpec
  nonempty : specs ≠ []
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

namespace RangeSpec

def render : RangeSpec → List Char
  | .int f (some l) _ => numeral f ++ '-' :: numeral l
  | .int f none _ => numeral f ++ ['-']
  | .suffix n => '-' :: numeral n

/-- One element, already trimmed. -/
def parse (l : List Char) : Except Refusal RangeSpec :=
  if l.head? = some '-' then
    match numeral? l.tail with
    | some n => .ok (.suffix n)
    | none => .error .malformed
  else
    match splitAt? '-' l with
    | none => .error .malformed
    | some (f, la) =>
      match numeral? f with
      | none => .error .malformed
      | some f =>
        if la = [] then .ok (.int f none rfl)
        else match numeral? la with
          | none => .error .malformed
          | some la =>
            if h : f ≤ la then .ok (.int f (some la) (by simp [h])) else .error .invalid

theorem parse_render (s : RangeSpec) : parse s.render = .ok s := by
  cases s with
  | suffix n => simp [render, parse, numeral?_numeral]
  | int f last v =>
    obtain ⟨d, ds, h, hd⟩ := numeral_head f
    have hdash : d ≠ '-' := by intro e; rw [e] at hd; exact absurd hd (by decide)
    cases last with
    | none =>
      have hh : (numeral f ++ ['-']).head? ≠ some '-' := by rw [h]; simp [hdash]
      simp only [render, parse, hh, ↓reduceIte]
      rw [splitAt?_append _ (not_mem_numeral (by decide) _)]
      simp [numeral?_numeral]
    | some l =>
      have hfl : f ≤ l := by simpa using v
      have hne : numeral l ≠ [] := numeral_ne_nil l
      have hh : (numeral f ++ '-' :: numeral l).head? ≠ some '-' := by rw [h]; simp [hdash]
      simp only [render, parse, hh, ↓reduceIte]
      rw [splitAt?_append _ (not_mem_numeral (by decide) _)]
      simp [numeral?_numeral, hne, hfl]

theorem render_ne_nil (s : RangeSpec) : s.render ≠ [] := by
  cases s with
  | suffix n => simp [render]
  | int f l _ => cases l <;> simp [render, numeral_ne_nil]

theorem comma_not_in_render (s : RangeSpec) : ',' ∉ s.render := by
  cases s with
  | suffix n => simp only [render, List.mem_cons, not_or]; exact ⟨by decide, not_mem_numeral (by decide) _⟩
  | int f l _ =>
    cases l with
    | none =>
      simp only [render, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨not_mem_numeral (by decide) _, by decide⟩
    | some l =>
      simp only [render, List.mem_append, List.mem_cons, not_or]
      exact ⟨not_mem_numeral (by decide) _, by decide, not_mem_numeral (by decide) _⟩

/-- No rendered element contains optional whitespace. -/
theorem render_no_ows (s : RangeSpec) : ∀ c ∈ s.render, c ≠ ' ' ∧ c ≠ '\t' := by
  intro c hc
  have digit_ok : ∀ n, c ∈ numeral n → c ≠ ' ' ∧ c ≠ '\t' := by
    intro n h
    have := numeral_isDigit h
    constructor <;> (intro e; rw [e] at this; exact absurd this (by decide))
  cases s with
  | suffix n =>
    simp only [render, List.mem_cons] at hc
    rcases hc with rfl | h
    · decide
    · exact digit_ok n h
  | int f l _ =>
    cases l with
    | none =>
      simp only [render, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | rfl
      · exact digit_ok f h
      · decide
    | some l =>
      simp only [render, List.mem_append, List.mem_cons] at hc
      rcases hc with h | rfl | h
      · exact digit_ok f h
      · decide
      · exact digit_ok l h

end RangeSpec

/-- `OWS`: space or tab (§5.6.3). -/
def isOws (c : Char) : Bool := c == ' ' || c == '\t'

/-- Drop leading and trailing `OWS`. -/
def trimOws (l : List Char) : List Char :=
  ((l.dropWhile isOws).reverse.dropWhile isOws).reverse

theorem dropWhile_ows_id {l : List Char} (h : ∀ c ∈ l, c ≠ ' ' ∧ c ≠ '\t') :
    l.dropWhile isOws = l := by
  cases l with
  | nil => rfl
  | cons c cs =>
    have hc := h c List.mem_cons_self
    have : isOws c = false := by simp [isOws, hc.1, hc.2]
    simp [List.dropWhile, this]

theorem trimOws_id {l : List Char} (h : ∀ c ∈ l, c ≠ ' ' ∧ c ≠ '\t') : trimOws l = l := by
  unfold trimOws
  rw [dropWhile_ows_id h, dropWhile_ows_id (fun c hc => h c (List.mem_reverse.mp hc)),
    List.reverse_reverse]

namespace Ranges

/-- `bytes=` then the elements, comma-separated, no whitespace. -/
def render (r : Ranges) : List Char :=
  bytesUnit ++ '=' :: [','].intercalate (r.specs.map RangeSpec.render)

/-- Each element in turn. -/
def parseAll : List (List Char) → Except Refusal (List RangeSpec)
  | [] => .ok []
  | e :: es =>
    match RangeSpec.parse e, parseAll es with
    | .ok s, .ok ss => .ok (s :: ss)
    | .error x, _ => .error x
    | _, .error x => .error x

/-- The `1#range-spec` list: split at commas, trim `OWS`, drop empty elements
(§5.6.1.2: a recipient MUST accept empty list elements), at least one left. -/
def parseSet (l : List Char) : Except Refusal Ranges :=
  let elems := ((splitAll ',' l).map trimOws).filter (fun e => !e.isEmpty)
  match parseAll elems with
  | .error e => .error e
  | .ok specs => if h : specs ≠ [] then .ok ⟨specs, h⟩ else .error .malformed

/-- `ranges-specifier = range-unit "=" range-set`. An origin server MUST
ignore a unit it does not understand (§14.2); `unknownUnit` is that case. -/
def parseChars (l : List Char) : Except Refusal Ranges :=
  match splitAt? '=' l with
  | none => .error .malformed
  | some (u, set) =>
    if isBytesUnit u then parseSet set
    else if Rfc9110.isToken u then .error .unknownUnit
    else .error .malformed

def parse (s : String) : Except Refusal Ranges := parseChars s.toList

def renderString (r : Ranges) : String := String.ofList r.render

theorem parseAll_map (specs : List RangeSpec) :
    parseAll (specs.map RangeSpec.render) = .ok specs := by
  induction specs with
  | nil => rfl
  | cons s ss ih => simp [parseAll, RangeSpec.parse_render, ih]

/-- **parse ∘ render = id**, for every `bytes` ranges-specifier. -/
theorem parseChars_render (r : Ranges) : parseChars r.render = .ok r := by
  obtain ⟨specs, hne⟩ := r
  have eqUnit : '=' ∉ bytesUnit := by decide
  have hsplit : splitAll ',' ([','].intercalate (specs.map RangeSpec.render))
      = specs.map RangeSpec.render :=
    splitAll_intercalate _ (by simpa using hne)
      (fun p hp => by
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
        exact RangeSpec.comma_not_in_render s)
  have htrim : (specs.map RangeSpec.render).map trimOws = specs.map RangeSpec.render := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s _
    exact trimOws_id (RangeSpec.render_no_ows s)
  have hfilter : (specs.map RangeSpec.render).filter (fun e => !e.isEmpty)
      = specs.map RangeSpec.render := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    simpa [List.isEmpty_iff] using RangeSpec.render_ne_nil s
  simp only [parseChars, render, splitAt?_append _ eqUnit, isBytesUnit_bytes, ↓reduceIte, parseSet,
    hsplit, htrim, hfilter, parseAll_map, ne_eq, hne, not_false_eq_true, dite_true]

theorem parse_render (r : Ranges) : parse r.renderString = .ok r := by
  simp only [parse, renderString, String.toList_ofList, parseChars_render]

end Ranges

/-! ## What our client sends -/

/-- A single byte range: the only kind of `Range` this stack's client sends.

**Several ranges have no inhabitant.** §15.3.7.2: "A client that cannot
process a multipart/byteranges response MUST NOT generate a request that asks
for multiple ranges." Nothing in the tree parses `multipart/byteranges`, so
the type the client sends has one range per value, and §14.2's two SHOULDs
about multiple ranges (no inefficient sets; ascending order) bind nothing. -/
inductive Request where
  /-- `bytes=first-last`, `first ≤ last`. -/
  | between (first last : Nat) (h : first ≤ last)
  /-- `bytes=first-`: from `first` to the end. -/
  | from (first : Nat)
  /-- `bytes=-n`, the last `n` bytes. §14.1.2 refers to "the last N bytes
  (N > 0)": a zero-length suffix is never satisfiable, so it is not sendable. -/
  | lastN (n : Nat) (pos : 0 < n)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

namespace Request

/-- The one `range-spec`. -/
def spec : Request → RangeSpec
  | .between f l h => .int f (some l) (by simp [h])
  | .from f => .int f none rfl
  | .lastN n _ => .suffix n

/-- The `ranges-specifier` sent: exactly one element. -/
def toRanges (q : Request) : Ranges := ⟨[q.spec], by simp⟩

/-- The `Range` field value. -/
def renderString (q : Request) : String := q.toRanges.renderString

/-- **One range, always.** -/
theorem toRanges_single (q : Request) : q.toRanges.specs.length = 1 := (rfl)

/-- What the client sends parses back to what it meant. -/
theorem parse_render (q : Request) : Ranges.parse q.renderString = .ok q.toRanges :=
  Ranges.parse_render _

/-- Does a `206`'s range answer this request? The range lies inside what was
asked for — a server may send less than requested and expect the client to
ask again (§14.2), never other bytes. A suffix needs the complete length to be
checked, so `bytes 0-99/*` does not answer `bytes=-100`. -/
def admits (q : Request) (r : Satisfied) : Bool :=
  match q with
  | .between f l _ => f ≤ r.first && r.last ≤ l
  | .from f => f ≤ r.first
  | .lastN n _ =>
    match r.complete with
    | some c => r.last + 1 == c && c - r.first ≤ n
    | none => false

end Request

/-! ## The answer to a single-range `GET` (§14.2, §15.3.7, §15.5.17) -/

/-- What the client may conclude. -/
inductive Answer where
  /-- `206`: the content is exactly bytes `r.first … r.last`. -/
  | partialContent (r : Satisfied)
  /-- `200`: the server ignored `Range`, which it MAY (§14.2); the content is
  the whole representation. -/
  | whole
  /-- `416`: not satisfiable; the representation's length if the server said
  (§15.5.17 SHOULD). -/
  | unsatisfiable (complete : Option Nat)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- Why an answer was refused. -/
inductive Refused where
  /-- A status that is not an answer to a range request. -/
  | status (code : Nat)
  /-- A `206` with no `Content-Range`: §15.3.7.1 makes it a MUST for a single
  part, and a multipart answer to a single range is forbidden (§15.3.7.2). -/
  | noContentRange
  /-- The `Content-Range` was refused by `ContentRange.parse`. -/
  | contentRange (why : Refusal)
  /-- A `206` that says "unsatisfied". -/
  | unsatisfiedIn206
  /-- The range sent is not inside the range asked for. -/
  | notRequested (r : Satisfied)
  /-- The content is not as long as the range it claims to be. -/
  | lengthMismatch (r : Satisfied) (contentLength : Nat)
  deriving @[expose] DecidableEq, Repr
  -- `@[expose]` on the derived equality: a function of the type, so exposing
  -- it hides nothing; clients decide equations of these values by evaluation.

/-- §15.3.7: "A client MUST inspect a 206 response's Content-Type and
Content-Range field(s) to determine what parts are enclosed". The
`Content-Range` is parsed, checked against the request, and checked against
the content it describes. -/
def interpret (q : Request) (status : Nat) (contentRange : Option String) (contentLength : Nat) :
    Except Refused Answer :=
  if status = 206 then
    match contentRange with
    | none => .error .noContentRange
    | some v =>
      match ContentRange.parse v with
      | .error e => .error (.contentRange e)
      | .ok (.unsatisfied _) => .error .unsatisfiedIn206
      | .ok (.range r) =>
        if !q.admits r then .error (.notRequested r)
        else if contentLength = r.length then .ok (.partialContent r)
        else .error (.lengthMismatch r contentLength)
  else if status = 200 then .ok .whole
  else if status = 416 then
    .ok (.unsatisfiable (match contentRange.map ContentRange.parse with
      | some (.ok (.unsatisfied n)) => some n
      | _ => none))
  else .error (.status status)

/-- **What a `206` that is accepted means.** The status was `206`, the
`Content-Range` parsed to a valid range, that range is inside the request,
and the content is exactly that range's length. -/
theorem interpret_partial {q : Request} {status : Nat} {cr : Option String} {len : Nat}
    {r : Satisfied} (h : interpret q status cr len = .ok (.partialContent r)) :
    status = 206 ∧ (∃ v, cr = some v ∧ ContentRange.parse v = .ok (.range r)) ∧
      q.admits r = true ∧ len = r.length := by
  unfold interpret at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    cases cr with
    | none => simp at h
    | some v =>
      simp only at h
      split at h
      · simp at h
      · simp at h
      · rename_i r' hp
        split at h
        · simp at h
        · rename_i hadm
          split at h
          · rename_i hl
            have e : r' = r := by injection h with h; injection h
            subst e
            exact ⟨⟨v, rfl, hp⟩, by simpa using hadm, hl⟩
          · simp at h
  · split at h
    · simp at h
    · split at h <;> simp at h

/-- **A `200` is the whole representation**, whatever was asked for and
whatever `Accept-Ranges` said before: a server MAY ignore `Range` (§14.2), and
§14.3: "a client MUST NOT assume that receiving an Accept-Ranges field means
that future range requests will return partial responses". -/
theorem interpret_200 (q : Request) (cr : Option String) (len : Nat) :
    interpret q 200 cr len = .ok .whole := by
  simp [interpret]

/-- **Only the `bytes` unit is accepted.** A `Content-Range` that parses has a
unit that is `bytes` up to case; any other unit is refused, so a range in a
unit this recipient does not understand (§14.4) never reaches a caller. -/
theorem ContentRange.parseChars_bytes {l : List Char} {c : ContentRange}
    (h : ContentRange.parseChars l = .ok c) :
    ∃ u rest, splitAt? ' ' l = some (u, rest) ∧ isBytesUnit u = true := by
  unfold ContentRange.parseChars at h
  split at h
  · simp at h
  · rename_i u rest hs
    refine ⟨u, rest, hs, ?_⟩
    cases hb : isBytesUnit u with
    | true => rfl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> cases h

/-- A reader that trusts the `Content-Range`: it parses it (so the value is
valid) but neither checks it against the request nor against the content.
This is what an S3 client's object probe did until 2026-11-07, less its
string lookup. -/
def trustingInterpret (_q : Request) (status : Nat) (contentRange : Option String) (_len : Nat) :
    Except Refused Answer :=
  if status = 206 then
    match contentRange.map ContentRange.parse with
    | some (.ok (.range r)) => .ok (.partialContent r)
    | _ => .error .noContentRange
  else if status = 200 then .ok .whole
  else .error (.status status)

/-- The property `interpret` is held to: an accepted partial answer is the
bytes it says it is, from the range that was asked for.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Faithful (f : Request → Nat → Option String → Nat → Except Refused Answer) : Prop :=
  ∀ q status cr len r, f q status cr len = .ok (.partialContent r) → q.admits r = true ∧ len = r.length

/-- The example the counter fails on: `bytes 0-15/1003` with three bytes of
content. -/
def shortSatisfied : Satisfied := ⟨0, 15, some 1003, by decide, by decide⟩

theorem trusting_accepts_short :
    trustingInterpret (.between 0 15 (by decide)) 206 (some "bytes 0-15/1003") 3
      = .ok (.partialContent shortSatisfied) := (rfl)

/-- **`interpret` is faithful, and a reader that trusts the field is not.** -/
def interpretSpec : Formality.Spec (Request → Nat → Option String → Nat → Except Refused Answer) where
  prop := Faithful
  impl := interpret
  satisfies := fun _ _ _ _ _ h =>
    let ⟨_, _, ha, hl⟩ := interpret_partial h
    ⟨ha, hl⟩
  counter := trustingInterpret
  rejects := fun h => by
    have := (h _ _ _ _ _ trusting_accepts_short).2
    exact absurd this (by decide)

/-! ## Compile-time vectors (RFC 9110 §14's own examples) -/

/-- `Except` has no `BEq`; the vectors compare through this. -/
private def sameAs {ε α : Type} [DecidableEq ε] [DecidableEq α] (x y : Except ε α) : Bool :=
  match x, y with
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

#guard sameAs (ContentRange.parse "bytes 42-1233/1234")
  (.ok (.range ⟨42, 1233, some 1234, by decide, by decide⟩))
#guard sameAs (ContentRange.parse "bytes 42-1233/*")
  (.ok (.range ⟨42, 1233, none, by decide, rfl⟩))
#guard sameAs (ContentRange.parse "bytes */1234")
  (.ok (.unsatisfied 1234))
#guard sameAs (ContentRange.parse "Bytes 0-499/1234")
  (.ok (.range ⟨0, 499, some 1234, by decide, by decide⟩))
#guard sameAs (ContentRange.parse "bytes 9-3/20")
  (.error .invalid)         -- last before first
#guard sameAs (ContentRange.parse "bytes 0-15/15")
  (.error .invalid)        -- complete ≤ last
/-- A unit this recipient does not understand (kernel-evaluated: `isToken`
is another module's, which `#guard`'s interpreter cannot run here). -/
example : sameAs (ContentRange.parse "items 0-15/1003") (.error .unknownUnit) = true := by decide
#guard sameAs (ContentRange.parse "bytes 0-15")
  (.error .malformed)
#guard sameAs (ContentRange.parse "bytes 0-/16")
  (.error .malformed)
#guard sameAs (ContentRange.parse "bytes -1-15/16")
  (.error .malformed)
#guard sameAs (ContentRange.parse "bytes 0-15/1_003")
  (.error .malformed)
#guard sameAs (ContentRange.parse "bytes 0-99999999999999999999999/100000000000000000000000")
  (.ok (.range ⟨0, 99999999999999999999999, some 100000000000000000000000, by decide, by decide⟩))
#guard (Request.between 0 499 (by decide)).renderString == "bytes=0-499"
#guard (Request.from 9500).renderString == "bytes=9500-"
#guard (Request.lastN 500 (by decide)).renderString == "bytes=-500"
#guard sameAs ((Ranges.parse "bytes=0-0,-1").map (·.specs.length))
  (.ok 2)
#guard sameAs ((Ranges.parse "bytes= 0-999, 4500-5499, -1000").map (·.specs.length))
  (.ok 3)
#guard sameAs ((Ranges.parse "bytes=500-600,,601-999").map (·.specs.length))
  (.ok 2)
#guard sameAs (Ranges.parse "bytes=5-1")
  (.error .invalid)
#guard sameAs (Ranges.parse "bytes=")
  (.error .malformed)
example : sameAs (Ranges.parse "pages=1-2") (.error .unknownUnit) = true := by decide
#guard sameAs (interpret (.between 0 15 (by decide)) 206 (some "bytes 0-15/1003") 16)
  (.ok (.partialContent ⟨0, 15, some 1003, by decide, by decide⟩))
#guard sameAs (interpret (.between 0 15 (by decide)) 206 (some "bytes 0-15/1003") 3)
  (.error (.lengthMismatch ⟨0, 15, some 1003, by decide, by decide⟩ 3))
#guard sameAs (interpret (.between 0 15 (by decide)) 206 (some "bytes 20-35/1003") 16)
  (.error (.notRequested ⟨20, 35, some 1003, by decide, by decide⟩))
#guard sameAs (interpret (.between 0 15 (by decide)) 206 none 16)
  (.error .noContentRange)
#guard sameAs (interpret (.between 0 15 (by decide)) 200 none 1003)
  (.ok .whole)
#guard sameAs (interpret (.between 0 15 (by decide)) 416 (some "bytes */0") 0)
  (.ok (.unsatisfiable (some 0)))

end Rfc9110.Range
