-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
/-
# `Html.Form.Path` — a form field's name, structured, with one spelling on the wire

A field of an HTML form is named by the `name` attribute of its control, and
that name is the key of the `name=value` pair a browser submits. Forms are
assembled from parts — a field inside a group inside a repeated part — so a
field's name is a PATH of segments, not a string someone concatenates:

  * `Seg.name i` — a literal identifier, `[a-z][A-Za-z0-9_]*` (a field name);
  * `Seg.index n` — a position in a repeated group.

`Path.wire` spells a path the one way the renderer ever writes it — segments
joined by `.`, an index in decimal (`narrowing.0.max_messages`) — and
`Path.parse?` reads a submitted key back. The law this module exists for is
`parse?_wire`: **every non-empty path reads back as itself**, so two distinct
paths never share a wire name (`wire_injective`). That is what lets a form
assembled from independently written parts be checked for clashes on the
STRUCTURED names, where a clash is a list comparison, and still be sure the
keys a browser sends do not collide.

`parse?` refuses every non-canonical spelling (`entry.01.x`, `a..b`, `A`): it
re-renders what it parsed and compares. One meaning has one spelling; a second
spelling is how two layers come to disagree about which pair they are reading.

**How repeated groups are named on the wire** (`a.0.b`, not `a[0][b]`) is a
choice, recorded here: `.` and decimal digits are unreserved in
`application/x-www-form-urlencoded`, so the key travels unescaped and reads the
same in a server log as in the page source.
-/

namespace Html.Form

/-! ## Identifiers -/

/-- First character of an identifier segment. -/
def isIdentStart (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- A decimal digit. -/
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Subsequent characters of an identifier segment: letters of either case
(a Lean field name is camelCase, and it IS the wire name), digits, `_`. No `.`
(the separator) and nothing a form encoding escapes. -/
def isIdentRest (c : Char) : Bool :=
  isIdentStart c || ('A' ≤ c && c ≤ 'Z') || isDigitChar c || c == '_'

/-- `[a-z][A-Za-z0-9_]*`. -/
def identOk (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentRest

/-- A literal name segment, with the proof it is well formed as a FIELD (the
`Html.TagName` discipline: the validity proof is carried, not assumed). -/
structure Ident where
  val : String
  ok : identOk val = true
  deriving DecidableEq, Repr

/-- An identifier from a literal, checked at elaboration: `Ident.ofLit "Max"`
does not compile. -/
abbrev Ident.ofLit (s : String) (h : identOk s = true := by decide) : Ident := ⟨s, h⟩

/-- An identifier from a runtime string. -/
def Ident.mk? (s : String) : Option Ident := if h : identOk s then some ⟨s, h⟩ else none

/-! ## Decimal digits, with their inverse -/

/-- The digit character of `d < 10`. -/
def digitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- The value of a digit character (`0` for anything else; `Seg.parse` only
calls it on digits). -/
def digitVal (c : Char) : Nat :=
  if c = '1' then 1 else if c = '2' then 2 else if c = '3' then 3
  else if c = '4' then 4 else if c = '5' then 5 else if c = '6' then 6
  else if c = '7' then 7 else if c = '8' then 8 else if c = '9' then 9 else 0

/-- `n` in decimal, most significant digit first, no leading zeros. -/
def digits (n : Nat) : List Char :=
  if n < 10 then [digitChar n] else digits (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-- Read decimal digits. -/
def ofDigits (cs : List Char) : Nat := cs.foldl (fun acc c => acc * 10 + digitVal c) 0

theorem digitVal_digitChar : ∀ d : Fin 10, digitVal (digitChar d.val) = d.val := by decide

theorem isDigitChar_digitChar : ∀ d : Fin 10, isDigitChar (digitChar d.val) = true := by decide

theorem digits_ne_nil (n : Nat) : digits n ≠ [] := by
  unfold digits; split <;> simp

theorem digits_all_digit (n : Nat) : (digits n).all isDigitChar = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold digits
    split
    · rename_i h; simpa using isDigitChar_digitChar ⟨n, h⟩
    · rename_i h
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      exact ⟨ih _ (by omega), isDigitChar_digitChar ⟨n % 10, Nat.mod_lt _ (by omega)⟩⟩

/-- **Decimal digits read back.** -/
theorem ofDigits_digits (n : Nat) : ofDigits (digits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold digits
    split
    · rename_i h
      simpa [ofDigits] using digitVal_digitChar ⟨n, h⟩
    · rename_i h
      simp only [ofDigits, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih _ (by omega), digitVal_digitChar ⟨n % 10, Nat.mod_lt _ (by omega)⟩]
      have := Nat.div_add_mod n 10
      simp only at this ⊢
      omega

/-! ## Segments and paths -/

/-- One segment of a field's name. -/
inductive Seg where
  | name (i : Ident)
  | index (n : Nat)
  deriving DecidableEq, Repr

/-- A segment as it is spelled. -/
def Seg.chars : Seg → List Char
  | .name i => i.val.toList
  | .index n => digits n

/-- Read one segment: all digits is an index, an identifier is a name. -/
def Seg.parse (cs : List Char) : Option Seg :=
  if cs ≠ [] ∧ cs.all isDigitChar = true then some (.index (ofDigits cs))
  else if h : identOk (String.ofList cs) = true then some (.name ⟨_, h⟩) else none

/-- A field's full name. Non-empty for every field (a field's path ends with
its own name), which is what `parse?_wire` needs. -/
abbrev Path := List Seg

/-- **The one spelling of a path**: segments joined by `.`. -/
def Path.wire (p : Path) : String := String.ofList (['.'].intercalate (p.map Seg.chars))

/-- Read a submitted key back to a path. Canonical spellings only: what was
parsed must re-render to exactly the key. -/
def Path.parse? (s : String) : Option Path :=
  match (s.toList.splitOn '.').mapM Seg.parse with
  | some p => if Path.wire p = s then some p else none
  | none => none

theorem identOk_head {s : String} (h : identOk s = true) :
    ∃ c cs, s.toList = c :: cs ∧ isIdentStart c = true ∧ cs.all isIdentRest = true := by
  unfold identOk at h
  split at h
  · cases h
  · rename_i c cs heq
    simp only [Bool.and_eq_true] at h
    exact ⟨c, cs, heq, h.1, h.2⟩

theorem isIdentStart_not_digit {c : Char} (h : isIdentStart c = true) : isDigitChar c = false := by
  simp only [isIdentStart, isDigitChar, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have h1 : 'a'.toNat ≤ c.toNat := h.1
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  intro h2
  have h3 : c.toNat ≤ '9'.toNat := h2
  simp at h1 h3
  omega

theorem seg_parse_chars (s : Seg) : Seg.parse s.chars = some s := by
  cases s with
  | index n =>
    simp [Seg.parse, Seg.chars, digits_ne_nil, digits_all_digit, ofDigits_digits]
  | name i =>
    obtain ⟨c, cs, hl, hc, _⟩ := identOk_head i.ok
    have hnd : ¬ (i.val.toList ≠ [] ∧ i.val.toList.all isDigitChar = true) := by
      rw [hl]; simp [isIdentStart_not_digit hc]
    unfold Seg.parse Seg.chars
    rw [ite_eq_right hnd]
    have hok : identOk (String.ofList i.val.toList) = true := by rw [String.ofList_toList]; exact i.ok
    rw [dite_eq_left hok]
    congr 2
    cases i
    simp [String.ofList_toList]

theorem dot_not_ident {c : Char} (h : isIdentRest c = true) : c ≠ '.' := by
  intro hc; subst hc; revert h; decide

theorem dot_not_start {c : Char} (h : isIdentStart c = true) : c ≠ '.' := by
  intro hc; subst hc; revert h; decide

theorem dot_not_digit {c : Char} (h : isDigitChar c = true) : c ≠ '.' := by
  intro hc; subst hc; revert h; decide

theorem dot_not_mem_chars (s : Seg) : '.' ∉ s.chars := by
  cases s with
  | index n =>
    intro hm
    have := List.all_eq_true.mp (digits_all_digit n) _ hm
    exact dot_not_digit this rfl
  | name i =>
    obtain ⟨c, cs, hl, hc, hcs⟩ := identOk_head i.ok
    simp only [Seg.chars, hl, List.mem_cons]
    rintro (h | h)
    · exact dot_not_start hc h.symm
    · exact dot_not_ident (List.all_eq_true.mp hcs _ h) rfl

theorem mapM_parse_chars : ∀ (p : Path), (p.map Seg.chars).mapM Seg.parse = some p
  | [] => rfl
  | s :: p => by
    simp only [List.map_cons, List.mapM_cons, seg_parse_chars, mapM_parse_chars p]
    rfl

/-- **Every non-empty path reads back as itself.** -/
theorem parse?_wire {p : Path} (hp : p ≠ []) : Path.parse? p.wire = some p := by
  unfold Path.parse?
  have hsplit : (p.wire.toList.splitOn '.') = p.map Seg.chars := by
    unfold Path.wire
    rw [String.toList_ofList]
    apply List.splitOn_intercalate
    · intro l hl
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
      exact dot_not_mem_chars s
    · simpa using hp
  rw [hsplit, mapM_parse_chars]
  simp

/-- **Distinct paths have distinct wire names.** -/
theorem wire_injective {p q : Path} (hp : p ≠ []) (hq : q ≠ []) (h : p.wire = q.wire) : p = q := by
  have := parse?_wire hp
  rw [h, parse?_wire hq] at this
  exact (Option.some.inj this).symm

end Html.Form
