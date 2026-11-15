-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
-- `fromUTF8?_toUTF8`, for the fragment round trip.
import Parse.Bytes.Utf8
-- §6: UTF-8 octets, percent-encoded where the fragment rule says.
public import Rfc3986.Percent
public import Spec

public section

/-!
# RFC 6901 — JSON Pointer

A JSON Pointer names one value inside a JSON document: `/items/3/price`, each
`/`-prefixed **reference token** one step down — an object's member, by name,
or an array's element, by index. Until this module the tree printed pointers
in three places with no law between them: formality-json's `DecodeError`
paths, formality-json-schema's `SchemaError` paths, and that package's `$ref`
targets, whose emitter once wrote a definition name unescaped and whose reader
carried its own `unescapeToken`. All three now print and read through here.

## What is here, and what is proved

* **Reference tokens (§3).** `escapeChars` writes `~` as `~0` and `/` as
  `~1`; `unescapeChars` reads them back and refuses anything else after a `~`
  (`~2`, a trailing `~`) and a bare `/`. `TokenSyntax` is §3's ABNF for a
  token, as an inductive predicate. Proved:
  `unescapeChars_escapeChars` (unescape ∘ escape = id),
  `escapeChars_of_unescapeChars` (a token has one spelling: escape ∘ unescape
  = id on what is accepted), and `unescapeChars_isSome_iff` (the reader
  accepts exactly §3's grammar). One left-to-right scan is §4's two ordered
  substitutions: `~01` is `~1`, never `/` (`Vectors.unescape_tilde01`).
* **Pointers (§3).** `Pointer` is a list of unescaped tokens; `Pointer.print`
  and `Pointer.parse`. Proved: `parse_print` (print, then parse, is the same
  pointer), `print_parse` (a pointer has one text), `parse_isSome_iff` (the
  reader accepts exactly `json-pointer = *( "/" reference-token )`), and the
  refusals `parse_bad_escape`, `parse_trailing_tilde`, `parse_not_slash`.
* **Evaluation (§4).** `Pointer.eval` over the stack's `JsonValue`:
  a member by exact code-point equality; a member name the object repeats is
  an error, not a choice (§4: "the member that is referenced is undefined,
  and evaluation fails"); an array index is `array-index` (`0`, or digits
  without a leading zero, `arrayIndex?`); `-` is always an error (§4: "it
  refers to a nonexistent array element"); every failure is an `EvalError`
  naming the prefix that did evaluate and why the next token did not.
* **URI fragments (§6).** `Pointer.toFragment` is the pointer's UTF-8 octets,
  percent-encoded exactly where RFC 3986's `fragment` rule requires
  (formality-rfc3986's `Percent.isFragmentChar`); `Pointer.ofFragment` reads
  one back and refuses text that is not a fragment. Proved:
  `ofFragment_toFragment` and `toFragment_lang` (what we write is a fragment).
* **The test vectors of §5 and §6** are theorems (`Vectors.s5_*`,
  `Vectors.s6_*`, in the plain file `Rfc6901/Vectors.lean`), decided by the
  kernel, as are the error conditions and the bytes we write for each.
* **Teeth.** `printSpec`: the round-trip property, refuted for a printer that
  escapes `~` and forgets `/` (`a/b` reads back as two tokens).

## What a pointer is not

A pointer does not say whether a token addresses a member or an element: that
depends on the value it is applied to (`"0"` is a member name of an object
and an index of an array). Callers that know which — formality-json's
`Step` — keep that knowledge and print through `Pointer`.

No `Lean*` module is imported here at any phase.
-/

namespace Rfc6901
open Parse

open Rfc8259 (JsonValue)

/-! ## Reference tokens (§3) -/

/-- `unescaped = %x00-2E / %x30-7D / %x7F-10FFFF` — every character but `/`
and `~`. -/
def isUnescaped (c : Char) : Bool := c != '/' && c != '~'

/-- **§3's grammar for a reference token**:

```
reference-token = *( unescaped / escaped )
unescaped       = %x00-2E / %x30-7D / %x7F-10FFFF
escaped         = "~" ( "0" / "1" )
```
-/
inductive TokenSyntax : List Char → Prop
  | nil : TokenSyntax []
  | unescaped {c : Char} {cs : List Char} : isUnescaped c = true → TokenSyntax cs → TokenSyntax (c :: cs)
  | tilde {cs : List Char} : TokenSyntax cs → TokenSyntax ('~' :: '0' :: cs)
  | slash {cs : List Char} : TokenSyntax cs → TokenSyntax ('~' :: '1' :: cs)

/-- One character of a token, escaped: `~` as `~0`, `/` as `~1`. -/
def escapeChar (c : Char) : List Char :=
  if c = '~' then ['~', '0'] else if c = '/' then ['~', '1'] else [c]

/-- A token's characters, escaped (§3). -/
def escapeChars (cs : List Char) : List Char := cs.flatMap escapeChar

/-- **A token, escaped** (§3). -/
def escape (s : String) : String := String.ofList (escapeChars s.toList)

/-- **A token's characters, unescaped** (§4: "Evaluation of each reference
token begins by decoding any escaped character sequence"). One scan, left to
right, so `~01` is `~1` — never `/`, the mistake §4 warns of. `none` for a
`~` followed by anything but `0` or `1` (a trailing `~` included) and for a
bare `/`: neither is in §3's grammar (`unescapeChars_isSome_iff`). -/
def unescapeChars : List Char → Option (List Char)
  | [] => some []
  | c :: rest =>
    if c = '~' then
      match rest with
      | d :: rest' =>
        if d = '0' then ('~' :: ·) <$> unescapeChars rest'
        else if d = '1' then ('/' :: ·) <$> unescapeChars rest'
        else none
      | [] => none
    else if c = '/' then none
    else (c :: ·) <$> unescapeChars rest

/-- **A token, unescaped.** -/
def unescape (s : String) : Option String := String.ofList <$> unescapeChars s.toList

/-! ### Laws of a token -/

/-- A character that is neither `~` nor `/` stands for itself. -/
theorem unescapeChars_plain {c : Char} (h1 : c ≠ '~') (h2 : c ≠ '/') (rest : List Char) :
    unescapeChars (c :: rest) = (c :: ·) <$> unescapeChars rest := by
  rw [unescapeChars.eq_def]
  simp [h1, h2]

theorem escapeChars_nil : escapeChars [] = [] := (rfl)

theorem escapeChars_cons (c : Char) (cs : List Char) :
    escapeChars (c :: cs) = escapeChar c ++ escapeChars cs := by
  simp [escapeChars]

theorem escapeChars_append (a b : List Char) :
    escapeChars (a ++ b) = escapeChars a ++ escapeChars b := by
  simp [escapeChars]

/-- **unescape ∘ escape = id**, on characters. -/
theorem unescapeChars_escapeChars : ∀ cs : List Char, unescapeChars (escapeChars cs) = some cs
  | [] => rfl
  | c :: cs => by
    have ih := unescapeChars_escapeChars cs
    rw [escapeChars_cons]
    unfold escapeChar
    by_cases h1 : c = '~'
    · subst h1; simp [unescapeChars, ih]
    · by_cases h2 : c = '/'
      · subst h2; simp [unescapeChars, ih]
      · simp only [h1, h2, ite_false, List.singleton_append]
        rw [unescapeChars_plain h1 h2, ih]; rfl

/-- **unescape ∘ escape = id.** -/
theorem unescape_escape (s : String) : unescape (escape s) = some s := by
  simp [unescape, escape, unescapeChars_escapeChars]

/-- **A token has one spelling**: whatever `unescapeChars` accepts is the
escaping of what it returns. -/
theorem escapeChars_of_unescapeChars : ∀ {t cs : List Char}, unescapeChars t = some cs → escapeChars cs = t
  | [], cs, h => by simp [unescapeChars] at h; subst h; rfl
  | c :: rest, cs, h => by
    unfold unescapeChars at h
    by_cases h1 : c = '~'
    · subst h1
      simp only [ite_true] at h
      match rest, h with
      | d :: rest', h =>
        by_cases h0 : d = '0'
        · subst h0
          simp only [ite_true, Option.map_eq_map] at h
          cases e : unescapeChars rest' with
          | none => simp [e] at h
          | some xs =>
            simp only [e, Option.map_some, Option.some.injEq] at h
            subst h
            rw [escapeChars_cons, escapeChars_of_unescapeChars e]; rfl
        · by_cases h1' : d = '1'
          · subst h1'
            simp only [show ('1' : Char) ≠ '0' by decide, ite_false, ite_true, Option.map_eq_map] at h
            cases e : unescapeChars rest' with
            | none => simp [e] at h
            | some xs =>
              simp only [e, Option.map_some, Option.some.injEq] at h
              subst h
              rw [escapeChars_cons, escapeChars_of_unescapeChars e]; rfl
          · simp [h0, h1'] at h
      | [], h => simp at h
    · by_cases h2 : c = '/'
      · simp [h2] at h
      · simp only [h1, h2, ite_false, Option.map_eq_map] at h
        cases e : unescapeChars rest with
        | none => simp [e] at h
        | some xs =>
          simp only [e, Option.map_some, Option.some.injEq] at h
          subst h
          rw [escapeChars_cons, escapeChars_of_unescapeChars e]
          simp [escapeChar, h1, h2]

/-- An escaped token is in §3's grammar. -/
theorem tokenSyntax_escapeChars : ∀ cs : List Char, TokenSyntax (escapeChars cs)
  | [] => .nil
  | c :: cs => by
    rw [escapeChars_cons]
    unfold escapeChar
    by_cases h1 : c = '~'
    · subst h1; exact .tilde (tokenSyntax_escapeChars cs)
    · by_cases h2 : c = '/'
      · subst h2; exact .slash (tokenSyntax_escapeChars cs)
      · simp only [h1, h2, ite_false, List.singleton_append]
        exact .unescaped (by simp [isUnescaped, h1, h2]) (tokenSyntax_escapeChars cs)

/-- What §3's grammar admits, `unescapeChars` reads. -/
theorem unescapeChars_isSome_of_syntax {t : List Char} (h : TokenSyntax t) : (unescapeChars t).isSome := by
  induction h with
  | nil => rfl
  | @unescaped c cs hc _ ih =>
    have h1 : c ≠ '~' := by simp [isUnescaped] at hc; exact hc.2
    have h2 : c ≠ '/' := by simp [isUnescaped] at hc; exact hc.1
    cases e : unescapeChars cs with
    | none => simp [e] at ih
    | some _ => rw [unescapeChars_plain h1 h2, e]; rfl
  | @tilde cs _ ih =>
    cases e : unescapeChars cs with
    | none => simp [e] at ih
    | some _ => simp [unescapeChars, e]
  | @slash cs _ ih =>
    cases e : unescapeChars cs with
    | none => simp [e] at ih
    | some _ => simp [unescapeChars, e]

/-- **The reader accepts exactly §3's grammar for a token.** -/
theorem unescapeChars_isSome_iff {t : List Char} : (unescapeChars t).isSome ↔ TokenSyntax t := by
  constructor
  · intro h
    cases e : unescapeChars t with
    | none => simp [e] at h
    | some cs => rw [← escapeChars_of_unescapeChars e]; exact tokenSyntax_escapeChars cs
  · exact unescapeChars_isSome_of_syntax

/-- No token holds a bare `/`: that is the pointer's separator. -/
theorem slash_not_mem_of_syntax {t : List Char} (h : TokenSyntax t) : '/' ∉ t := by
  induction h with
  | nil => simp
  | @unescaped c cs hc _ ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => by subst e; simp [isUnescaped] at hc, ih⟩
  | tilde _ ih => simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, ih⟩
  | slash _ ih => simp only [List.mem_cons, not_or]; exact ⟨by decide, by decide, ih⟩

/-- **Every `~` in a token is followed by `0` or `1`.** -/
theorem tilde_followed_of_syntax {t : List Char} (h : TokenSyntax t) :
    ∀ pre rest, t = pre ++ '~' :: rest → ∃ d r, rest = d :: r ∧ (d = '0' ∨ d = '1') := by
  induction h with
  | nil => intro pre rest e; cases pre <;> simp at e
  | @unescaped c cs hc _ ih =>
    intro pre rest e
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      simp [isUnescaped] at hc
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih pre' rest e.2
  | @tilde cs _ ih =>
    intro pre rest e
    match pre, e with
    | [], e => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨'0', cs, e.2.symm, Or.inl rfl⟩
    | [p], e => simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; exact absurd e.2.1 (by decide)
    | p :: q :: pre', e =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih pre' rest e.2.2
  | @slash cs _ ih =>
    intro pre rest e
    match pre, e with
    | [], e => simp only [List.nil_append, List.cons.injEq] at e; exact ⟨'1', cs, e.2.symm, Or.inr rfl⟩
    | [p], e => simp only [List.cons_append, List.nil_append, List.cons.injEq] at e; exact absurd e.2.1 (by decide)
    | p :: q :: pre', e =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact ih pre' rest e.2.2

/-! ## Pointers (§3) -/

/-- **A JSON Pointer**: its reference tokens, unescaped, from the root.
`⟨[]⟩` is the whole document. -/
structure Pointer where
  tokens : List String
  deriving DecidableEq, Repr, Inhabited

namespace Pointer

/-- The whole document: `""`. -/
def root : Pointer := ⟨[]⟩

/-- One step further down. -/
def push (p : Pointer) (t : String) : Pointer := ⟨p.tokens ++ [t]⟩

end Pointer

/-- `json-pointer = *( "/" reference-token )`, as an inductive predicate. -/
inductive PointerSyntax : List Char → Prop
  | nil : PointerSyntax []
  | cons {t rest : List Char} : TokenSyntax t → PointerSyntax rest → PointerSyntax ('/' :: (t ++ rest))

/-- The text of a token list: each token escaped, after a `/`. -/
def printChars (ts : List String) : List Char := ts.flatMap fun t => '/' :: escapeChars t.toList

/-- Split at every `/`: the first piece, and the pieces after each `/`. -/
def split : List Char → List Char × List (List Char)
  | [] => ([], [])
  | c :: rest =>
    if c = '/' then ([], (split rest).1 :: (split rest).2)
    else (c :: (split rest).1, (split rest).2)

/-- Every piece of a text, unescaped. -/
def unescapeAll : List (List Char) → Option (List String)
  | [] => some []
  | p :: ps =>
    match unescapeChars p, unescapeAll ps with
    | some t, some ts => some (String.ofList t :: ts)
    | _, _ => none

/-- **Parse a pointer's characters**: empty, or a `/` and the `/`-separated
tokens, each unescaped. -/
def parseChars : List Char → Option (List String)
  | [] => some []
  | c :: rest => if c = '/' then unescapeAll ((split rest).1 :: (split rest).2) else none

namespace Pointer

/-- **A pointer's text** (§3): `""` for the root, else each token escaped
after a `/`. -/
def print (p : Pointer) : String := String.ofList (printChars p.tokens)

instance : ToString Pointer := ⟨print⟩

/-- **Read a pointer** (§3). `none` for text outside §3's grammar
(`parse_isSome_iff`): not starting with `/`, or a `~` not followed by `0` or
`1`. -/
def parse (s : String) : Option Pointer := (parseChars s.toList).map Pointer.mk

end Pointer

/-! ### Laws of a pointer -/

theorem split_slash (rest : List Char) :
    split ('/' :: rest) = ([], (split rest).1 :: (split rest).2) := by
  simp [split]

theorem split_append_of_not_mem : ∀ (a b : List Char), '/' ∉ a →
    split (a ++ b) = (a ++ (split b).1, (split b).2)
  | [], b, _ => rfl
  | c :: a, b, h => by
    simp only [List.mem_cons, not_or] at h
    have hc : c ≠ '/' := fun e => h.1 e.symm
    simp only [List.cons_append, split, hc, ite_false, split_append_of_not_mem a b h.2]

theorem slash_not_mem_escapeChars (cs : List Char) : '/' ∉ escapeChars cs :=
  slash_not_mem_of_syntax (tokenSyntax_escapeChars cs)

/-- The pieces of a printed token list: an empty one before the first `/`,
then each token, escaped. -/
theorem split_printChars : ∀ ts : List String,
    split (printChars ts) = ([], ts.map fun t => escapeChars t.toList)
  | [] => rfl
  | t :: ts => by
    have : printChars (t :: ts) = '/' :: (escapeChars t.toList ++ printChars ts) := by
      simp [printChars]
    rw [this, split_slash, split_append_of_not_mem _ _ (slash_not_mem_escapeChars _),
      split_printChars ts]
    simp

theorem unescapeAll_map_escape : ∀ ts : List String,
    unescapeAll (ts.map fun t => escapeChars t.toList) = some ts
  | [] => rfl
  | t :: ts => by simp [unescapeAll, unescapeChars_escapeChars, unescapeAll_map_escape ts]

/-- **print, then parse, is the same pointer.** -/
theorem parseChars_printChars : ∀ ts : List String, parseChars (printChars ts) = some ts
  | [] => rfl
  | t :: ts => by
    have : printChars (t :: ts) = '/' :: (escapeChars t.toList ++ printChars ts) := by
      simp [printChars]
    rw [this]
    simp only [parseChars, ite_true]
    rw [split_append_of_not_mem _ _ (slash_not_mem_escapeChars _), split_printChars]
    simpa using unescapeAll_map_escape (t :: ts)

theorem Pointer.parse_print (p : Pointer) : Pointer.parse p.print = some p := by
  simp [Pointer.parse, Pointer.print, parseChars_printChars]

/-- The pieces of a text, joined again by `/`, are the text. -/
theorem split_join : ∀ cs : List Char,
    (split cs).1 ++ ((split cs).2.flatMap fun p => '/' :: p) = cs
  | [] => rfl
  | c :: rest => by
    have ih := split_join rest
    by_cases hc : c = '/'
    · subst hc; simp [split, ih]
    · simp [split, hc, ih]

theorem printChars_of_unescapeAll : ∀ {ps : List (List Char)} {ts : List String},
    unescapeAll ps = some ts → printChars ts = ps.flatMap fun p => '/' :: p
  | [], ts, h => by simp [unescapeAll] at h; subst h; rfl
  | p :: ps, ts, h => by
    simp only [unescapeAll] at h
    cases e1 : unescapeChars p with
    | none => simp [e1] at h
    | some t =>
      cases e2 : unescapeAll ps with
      | none => simp [e1, e2] at h
      | some ts' =>
        simp only [e1, e2, Option.some.injEq] at h
        subst h
        have := printChars_of_unescapeAll e2
        simp only [printChars, List.flatMap_cons, String.toList_ofList] at this ⊢
        rw [escapeChars_of_unescapeChars e1, this]

/-- **A pointer has one text**: what `parse` accepts is what `print` writes. -/
theorem printChars_of_parseChars {s : List Char} {ts : List String} (h : parseChars s = some ts) :
    printChars ts = s := by
  match s, h with
  | [], h => simp [parseChars] at h; subst h; rfl
  | c :: rest, h =>
    simp only [parseChars] at h
    by_cases hc : c = '/'
    · subst hc
      simp only [ite_true] at h
      rw [printChars_of_unescapeAll h]
      simp only [List.flatMap_cons, List.cons_append]
      rw [split_join]
    · simp [hc] at h

theorem Pointer.print_parse {s : String} {p : Pointer} (h : Pointer.parse s = some p) : p.print = s := by
  simp only [Pointer.parse, Option.map_eq_some_iff] at h
  obtain ⟨ts, h, rfl⟩ := h
  simp [Pointer.print, printChars_of_parseChars h]

/-- A printed token list is in §3's grammar. -/
theorem pointerSyntax_printChars : ∀ ts : List String, PointerSyntax (printChars ts)
  | [] => .nil
  | t :: ts => by
    have : printChars (t :: ts) = '/' :: (escapeChars t.toList ++ printChars ts) := by
      simp [printChars]
    rw [this]
    exact .cons (tokenSyntax_escapeChars _) (pointerSyntax_printChars ts)

/-- What §3's grammar admits is a printed token list. -/
theorem printChars_of_syntax {s : List Char} (h : PointerSyntax s) : ∃ ts, printChars ts = s := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | @cons t rest ht _ ih =>
    obtain ⟨ts, hts⟩ := ih
    have hu := unescapeChars_isSome_of_syntax ht
    cases e : unescapeChars t with
    | none => simp [e] at hu
    | some cs =>
      refine ⟨String.ofList cs :: ts, ?_⟩
      simp only [printChars, List.flatMap_cons, String.toList_ofList] at hts ⊢
      rw [escapeChars_of_unescapeChars e, hts]
      rfl

/-- **The reader accepts exactly §3's grammar for a pointer.** -/
theorem parseChars_isSome_iff {s : List Char} : (parseChars s).isSome ↔ PointerSyntax s := by
  constructor
  · intro h
    cases e : parseChars s with
    | none => simp [e] at h
    | some ts => rw [← printChars_of_parseChars e]; exact pointerSyntax_printChars ts
  · intro h
    obtain ⟨ts, rfl⟩ := printChars_of_syntax h
    simp [parseChars_printChars]

theorem Pointer.parse_isSome_iff {s : String} : (Pointer.parse s).isSome ↔ PointerSyntax s.toList := by
  simp [Pointer.parse, ← parseChars_isSome_iff]

/-- **Every `~` in a pointer is followed by `0` or `1`.** -/
theorem tilde_followed {s : List Char} (h : PointerSyntax s) :
    ∀ pre rest, s = pre ++ '~' :: rest → ∃ d r, rest = d :: r ∧ (d = '0' ∨ d = '1') := by
  induction h with
  | nil => intro pre rest e; cases pre <;> simp at e
  | @cons t rest' ht hr ih =>
    intro pre rest e
    cases pre with
    | nil => simp at e
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨-, e⟩ := e
      rcases List.append_eq_append_iff.mp e with ⟨a', rfl, hr'⟩ | ⟨c', rfl, hc'⟩
      · exact ih a' rest hr'
      · cases c' with
        | nil =>
          simp only [List.nil_append] at hc'
          cases hr with
          | nil => simp at hc'
          | cons _ _ => simp at hc'
        | cons x c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, rfl⟩ := hc'
          obtain ⟨d, r, hd, h01⟩ := tilde_followed_of_syntax ht pre' c'' rfl
          exact ⟨d, r ++ rest', by simp [hd], h01⟩

/-- **A `~` not followed by `0` or `1` is refused** (`~2`, `~/`, `~~`). -/
theorem Pointer.parse_bad_escape {s : String} {pre rest : List Char} {c : Char}
    (hs : s.toList = pre ++ '~' :: c :: rest) (h0 : c ≠ '0') (h1 : c ≠ '1') :
    Pointer.parse s = none := by
  cases e : Pointer.parse s with
  | none => rfl
  | some p =>
    have hsyn := (Pointer.parse_isSome_iff (s := s)).mp (by simp [e])
    obtain ⟨d, r, hd, h01⟩ := tilde_followed hsyn pre (c :: rest) hs
    simp only [List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    rcases h01 with rfl | rfl <;> simp_all

/-- **A trailing `~` is refused.** -/
theorem Pointer.parse_trailing_tilde {s : String} {pre : List Char} (hs : s.toList = pre ++ ['~']) :
    Pointer.parse s = none := by
  cases e : Pointer.parse s with
  | none => rfl
  | some p =>
    have hsyn := (Pointer.parse_isSome_iff (s := s)).mp (by simp [e])
    obtain ⟨d, r, hd, -⟩ := tilde_followed hsyn pre [] hs
    simp at hd

/-- **A non-empty pointer begins with `/`.** -/
theorem Pointer.parse_not_slash {s : String} {c : Char} {rest : List Char} (hs : s.toList = c :: rest)
    (hc : c ≠ '/') : Pointer.parse s = none := by
  simp [Pointer.parse, hs, parseChars, hc]

/-! ## Evaluation (§4) -/

/-- `array-index = %x30 / ( %x31-39 *(%x30-39) )` — "0", or digits without a
leading "0" — and its value. -/
def arrayIndex? : List Char → Option Nat
  | ['0'] => some 0
  | c :: cs =>
    if '1' ≤ c ∧ c ≤ '9' ∧ cs.all (fun d => '0' ≤ d ∧ d ≤ '9') then
      some ((c :: cs).foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
    else none
  | [] => none

/-- **No leading zeros** (§4: "note that leading zeros are not allowed"). -/
theorem arrayIndex?_leading_zero (c : Char) (cs : List Char) : arrayIndex? ('0' :: c :: cs) = none := by
  simp [arrayIndex?]

/-- Why a token did not resolve (§4, §7). -/
inductive EvalError.Reason where
  /-- The object has no member named so. -/
  | missingMember (name : String)
  /-- §4: "If a referenced member name is not unique in an object, the member
  that is referenced is undefined, and evaluation fails". -/
  | duplicateMember (name : String)
  /-- An array, and a token that is neither `array-index` nor `-`. -/
  | notAnIndex (token : String)
  /-- An index at or beyond the array's length. -/
  | indexOutOfRange (index : Nat) (length : Nat)
  /-- `-`: "the (nonexistent) member after the last array element" — always
  an error (§4), until an application of pointers gives it a meaning. -/
  | pastTheEnd
  /-- A token applied to a value that is neither an object nor an array. -/
  | notAContainer (token : String)
  deriving DecidableEq, Repr

/-- **Why and where evaluation stopped**: `reached` is the pointer to the value the
failing token was applied to (it resolved), `reason` what that token could
not do there. -/
structure EvalError where
  reached : Pointer
  reason : EvalError.Reason
  deriving DecidableEq, Repr

/-- The members of an object named `t`, in document order. -/
def membersNamed (ms : List (String × JsonValue)) (t : String) : List JsonValue :=
  (ms.filter fun m => m.1 == t).map Prod.snd

/-- Evaluate `ts` from `v`; `done` is the tokens already resolved, reversed. -/
def evalFrom (done : List String) : JsonValue → List String → Except EvalError JsonValue
  | v, [] => .ok v
  | v, t :: ts =>
    let fail (r : EvalError.Reason) : Except EvalError JsonValue := .error { reached := ⟨done.reverse⟩, reason := r }
    match v with
    | .obj ms =>
      match membersNamed ms t with
      | [w] => evalFrom (t :: done) w ts
      | [] => fail (.missingMember t)
      | _ :: _ :: _ => fail (.duplicateMember t)
    | .arr xs =>
      if t = "-" then fail .pastTheEnd else
      match arrayIndex? t.toList with
      | none => fail (.notAnIndex t)
      | some i =>
        match xs[i]? with
        | some w => evalFrom (t :: done) w ts
        | none => fail (.indexOutOfRange i xs.length)
    | _ => fail (.notAContainer t)

/-- **Evaluate a pointer against a value** (§4): each token in turn, from the
root. -/
def Pointer.eval (p : Pointer) (v : JsonValue) : Except EvalError JsonValue := evalFrom [] v p.tokens

/-- The root pointer is the whole document. -/
theorem Pointer.eval_root (v : JsonValue) : Pointer.root.eval v = .ok v := (rfl)

/-- A member named exactly once is the token's value. -/
theorem evalFrom_member {done : List String} {ms : List (String × JsonValue)} {t : String} {w : JsonValue}
    (h : membersNamed ms t = [w]) (ts : List String) :
    evalFrom done (.obj ms) (t :: ts) = evalFrom (t :: done) w ts := by
  simp [evalFrom, h]

/-- **A repeated member name is an error**, whatever follows (§4). -/
theorem evalFrom_duplicate {done : List String} {ms : List (String × JsonValue)} {t : String}
    {a b : JsonValue} {rest : List JsonValue} (h : membersNamed ms t = a :: b :: rest) (ts : List String) :
    evalFrom done (.obj ms) (t :: ts) = .error { reached := ⟨done.reverse⟩, reason := .duplicateMember t } := by
  simp [evalFrom, h]

/-- **`-` is always an error on an array** (§4). -/
theorem evalFrom_dash (done : List String) (xs : List JsonValue) (ts : List String) :
    evalFrom done (.arr xs) ("-" :: ts) = .error { reached := ⟨done.reverse⟩, reason := .pastTheEnd } := by
  simp [evalFrom]

/-- Evaluation composes: resolving `p` and then `q` from where `p` landed is
resolving `p ++ q`. -/
theorem evalFrom_append : ∀ (done : List String) (v : JsonValue) (ps qs : List String) {w : JsonValue},
    evalFrom done v ps = .ok w → evalFrom done v (ps ++ qs) = evalFrom (ps.reverse ++ done) w qs
  | done, v, [], qs, w, h => by simp [evalFrom] at h; subst h; simp
  | done, v, t :: ps, qs, w, h => by
    have key : ∀ w', evalFrom (t :: done) w' ps = .ok w →
        evalFrom (t :: done) w' (ps ++ qs) = evalFrom ((t :: ps).reverse ++ done) w qs := fun w' h' => by
      rw [evalFrom_append (t :: done) w' ps qs h']; simp
    cases v with
    | obj ms =>
      cases hm : membersNamed ms t with
      | nil => simp [evalFrom, hm] at h
      | cons a rest =>
        cases rest with
        | nil => rw [evalFrom_member hm] at h; rw [List.cons_append, evalFrom_member hm]; exact key a h
        | cons b rest => rw [evalFrom_duplicate hm] at h; cases h
    | arr xs =>
      by_cases hd : t = "-"
      · subst hd; rw [evalFrom_dash] at h; cases h
      · cases hi : arrayIndex? t.toList with
        | none => simp [evalFrom, hd, hi] at h
        | some i =>
          cases hx : xs[i]? with
          | none => simp [evalFrom, hd, hi, hx] at h
          | some a =>
            have e1 : ∀ zs, evalFrom done (.arr xs) (t :: zs) = evalFrom (t :: done) a zs := fun zs => by
              simp [evalFrom, hd, hi, hx]
            rw [e1] at h; rw [List.cons_append, e1]; exact key a h
    | null => simp [evalFrom] at h
    | bool _ => simp [evalFrom] at h
    | num _ => simp [evalFrom] at h
    | str _ => simp [evalFrom] at h

/-! ## URI fragment identifiers (§6) -/

namespace Pointer

open Rfc3986 in
/-- **A pointer as a URI fragment** (§6), without the `#`: its text encoded
"into octets using UTF-8, while percent-encoding those characters not
allowed by the fragment rule". -/
def toFragment (p : Pointer) : String :=
  String.ofList (Percent.encode Percent.isFragmentChar p.print.toUTF8.data.toList)

open Rfc3986 in
/-- **Read a pointer from a URI fragment** (§6), without the `#`. `none` for
text that is not a fragment (RFC 3986 §3.5), whose octets are not UTF-8, or
whose decoding is not a pointer. A `%00` is decoded: a pointer may hold
U+0000 (§8), so it is data here, not RFC 3986 §7.3's unexpected raw octet. -/
def ofFragment (f : String) : Option Pointer :=
  if Grammar.fragment.accepts f.toList then
    match Percent.decode f.toList with
    | some bytes =>
      match String.fromUTF8? ⟨bytes.toArray⟩ with
      | some s => parse s
      | none => none
    | none => none
  else none

end Pointer

open Rfc3986 in
/-- **What `toFragment` writes is a fragment** (RFC 3986 §3.5). -/
theorem Pointer.toFragment_lang (p : Pointer) : Grammar.fragment.Lang p.toFragment.toList := by
  simp only [Pointer.toFragment, String.toList_ofList]
  exact Percent.encode_fragment_lang _

open Rfc3986 in
/-- **A pointer read back from its fragment is the same pointer.** -/
theorem Pointer.ofFragment_toFragment (p : Pointer) : Pointer.ofFragment p.toFragment = some p := by
  have hacc : Grammar.fragment.accepts p.toFragment.toList = true :=
    (Abnf.accepts_iff Grammar.fragment_wf).mpr (Pointer.toFragment_lang p)
  have hdec : Percent.decode p.toFragment.toList = some p.print.toUTF8.data.toList := by
    simp only [Pointer.toFragment, String.toList_ofList]
    exact Percent.decode_encode _ _
  have hba : (⟨p.print.toUTF8.data.toList.toArray⟩ : ByteArray) = p.print.toUTF8 := by
    simp
  simp only [Pointer.ofFragment, hacc, ite_true, hdec, hba, Parse.fromUTF8?_toUTF8,
    Pointer.parse_print]

/-! ## Teeth: a printer that forgets to escape `/`

The property is the round trip, over printers: whatever a printer writes for
a pointer, `parse` reads back as that pointer. The counter is the mistake
this tree made once (formality-json-schema's `$ref` emitter, found
2026-11-11): a printer that knows about `~` and forgets `/`. It writes the
member name `a/b` as `/a/b`, which reads back as two tokens. -/

/-- The round trip, as a property of a printer. -/
def RoundTrips (pr : Pointer → String) : Prop := ∀ p, Pointer.parse (pr p) = some p

/-- The counter: escapes `~` and writes `/` raw. -/
def printForgetsSlash (p : Pointer) : String :=
  String.ofList (p.tokens.flatMap fun t => '/' :: t.toList.flatMap fun c => if c = '~' then ['~', '0'] else [c])

/-- **`Pointer.print` round-trips; a printer that forgets to escape `/` does
not.** -/
def printSpec : Formality.Spec (Pointer → String) where
  prop := RoundTrips
  impl := Pointer.print
  satisfies := Pointer.parse_print
  counter := printForgetsSlash
  rejects := fun h => by
    have := congrArg (Option.map fun p => p.tokens.length) (h ⟨["a/b"]⟩)
    simp only [printForgetsSlash, Pointer.parse, String.toList_ofList, Option.map_map] at this
    revert this
    decide

end Rfc6901
