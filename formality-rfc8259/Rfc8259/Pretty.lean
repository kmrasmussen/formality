-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.ValueFastEq
public import Rfc8259.Lexical
public import Rfc8259.Value
public import Rfc8259.ValueFast
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq

public section

/-!
# RFC 8259 — `JsonValue` as text for a human: the pretty printer

`JsonValue.print` writes the compact text a machine reads. `pretty` writes the
text a person reads or reviews in a diff — a served `/openapi.json`, a
committed snapshot. A container that fits on its line (80 columns, counting
its indentation and its member name) is written on it, as
`{"a": 1, "b": [2, 3]}`; one that does not is broken, one member or item per
line, indented two spaces. Empty containers are `{}` / `[]`. It is a function
of the value, member order included, so a regenerated document differs from a
committed one exactly where the value does.

**The specification** (`flatText`, `prettyAt`, `pretty`) is the pretty
printer a downstream web framework first wrote for its documents, moved here
unchanged, so the bytes those documents are served and committed with are
this function's by construction. It is written to be read, and it is quadratic:
`prettyAt` computes the *whole* flat text of every container it meets to
decide whether that text fits, then — when it does not — recurses into the
children and does it again one level down. A value of size `n` and depth `k`
costs `O(n · k)`; on a served OpenAPI document it was measured 3.5× slower
than the linear printer below.

**What runs** is `Fast.pretty`: the same decisions, but the "does it fit?"
question is answered by `Fast.fitV`, which measures the flat text *only up to
the remaining width* and stops (`Option.bind` short-circuits at the first
`none`), and each string by its character count before its escaped width
(`String.length` is stored, so a string too long to fit is refused in `O(1)`).
The text is written into one accumulator. A container's check visits at most
`prettyWidth` columns' worth of its flat text, and each value is written once,
so the whole costs `O(n · prettyWidth)`: linear. `pretty_eq_fast` proves the two
equal for every value, and `@[csimp]` makes every call of `pretty` compile to
`Fast.pretty`.

The read-back law — `parse (pretty v) d = .ok v` within the depth bound — is
`Rfc8259/PrettyRoundTrip.lean`'s.
-/

namespace Rfc8259
open Parse
namespace JsonValue

/-! ## The specification -/

mutual
/-- `v` on one line, with a space after each `,` and `:`. -/
def flatText : JsonValue → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => printNumber n
  | .str s => printString s
  | .arr items => "[" ++ flatItems items ++ "]"
  | .obj ms => "{" ++ flatMembers ms ++ "}"
/-- Items on one line. -/
def flatItems : List JsonValue → String
  | [] => ""
  | [v] => flatText v
  | v :: vs => flatText v ++ ", " ++ flatItems vs
/-- Members on one line. -/
def flatMembers : List (String × JsonValue) → String
  | [] => ""
  | [(k, v)] => printString k ++ ": " ++ flatText v
  | (k, v) :: ms => printString k ++ ": " ++ flatText v ++ ", " ++ flatMembers ms
end

/-- The width a pretty line fits in. -/
def prettyWidth : Nat := 80

mutual
/-- `v` pretty at indentation `ind`, after `lead` characters already on its
line (its member name). -/
def prettyAt (ind : String) (lead : Nat) : JsonValue → String
  | .arr [] => "[]"
  | .obj [] => "{}"
  | .arr items =>
    let flat := flatText (.arr items)
    if ind.length + lead + flat.length ≤ prettyWidth then flat
    else "[\n" ++ prettyItems (ind ++ "  ") items ++ "\n" ++ ind ++ "]"
  | .obj ms =>
    let flat := flatText (.obj ms)
    if ind.length + lead + flat.length ≤ prettyWidth then flat
    else "{\n" ++ prettyMembers (ind ++ "  ") ms ++ "\n" ++ ind ++ "}"
  | v => flatText v
/-- The items of an array, one per line at `ind`. -/
def prettyItems (ind : String) : List JsonValue → String
  | [] => ""
  | [v] => ind ++ prettyAt ind 0 v
  | v :: vs => ind ++ prettyAt ind 0 v ++ ",\n" ++ prettyItems ind vs
/-- The members of an object, one per line at `ind`. -/
def prettyMembers (ind : String) : List (String × JsonValue) → String
  | [] => ""
  | [(k, v)] => ind ++ printString k ++ ": " ++ prettyAt ind ((printString k).length + 2) v
  | (k, v) :: ms =>
    ind ++ printString k ++ ": " ++ prettyAt ind ((printString k).length + 2) v ++ ",\n" ++
      prettyMembers ind ms
end

/-- **`v` as text for a human**: what fits on a line is on it. The
specification; compiled code runs `Fast.pretty` (`pretty_eq_fast`). -/
def pretty (v : JsonValue) : String := prettyAt "" 0 v

/-! ## The implementation that runs -/

namespace Fast

/-- `b - n` columns left after writing `n` of them, or `none` when `n` does not
fit in `b`. -/
@[inline] def fit (b n : Nat) : Option Nat := if n ≤ b then some (b - n) else none

/-- The width `escapeChar c` writes: one column for a character that needs no
escape, and the escape's own width otherwise (escapes are rare, so it is
computed from the escape). -/
@[inline] def escWidth (c : Char) : Nat := if needsEscape c then (escapeChar c).length else 1

/-- The width of `printString s`: the two quotes and each character's escape. -/
def strWidth (s : String) : Nat := s.foldl (fun n c => n + escWidth c) 2

/-- What is left of `b` after `printString s`. Every character writes at least
one column, so a string of more than `b - 2` characters cannot fit, and
`String.length` (stored, not counted) says so before any character is read. -/
@[inline] def fitStr (b : Nat) (s : String) : Option Nat :=
  if s.length + 2 ≤ b then fit b (strWidth s) else none

mutual
/-- **What is left of `b` after `flatText v`**, or `none` when it does not fit:
`fit b (flatText v).length` (`fitV_eq`), measured only until the budget runs
out. -/
def fitV : Nat → JsonValue → Option Nat
  | b, .null => fit b 4
  | b, .bool true => fit b 4
  | b, .bool false => fit b 5
  | b, .num n => fit b (printNumber n).length
  | b, .str s => fitStr b s
  | b, .arr items => ((fit b 1).bind (fitItems · items)).bind (fit · 1)
  | b, .obj ms => ((fit b 1).bind (fitMembers · ms)).bind (fit · 1)
/-- `flatItems`, measured. -/
def fitItems : Nat → List JsonValue → Option Nat
  | b, [] => some b
  | b, [v] => fitV b v
  | b, v :: vs => ((fitV b v).bind (fit · 2)).bind (fitItems · vs)
/-- `flatMembers`, measured. -/
def fitMembers : Nat → List (String × JsonValue) → Option Nat
  | b, [] => some b
  | b, [(k, v)] => ((fitStr b k).bind (fit · 2)).bind (fitV · v)
  | b, (k, v) :: ms =>
    ((((fitStr b k).bind (fit · 2)).bind (fitV · v)).bind (fit · 2)).bind (fitMembers · ms)
end

/-- Does `v`, written flat after `col` columns, end within `prettyWidth`? -/
@[inline] def fits (col : Nat) (v : JsonValue) : Bool :=
  col ≤ prettyWidth && (fitV (prettyWidth - col) v).isSome

mutual
/-- `flatText v`, appended to `acc`. -/
def emitFlat : JsonValue → String → String
  | .null, acc => acc ++ "null"
  | .bool true, acc => acc ++ "true"
  | .bool false, acc => acc ++ "false"
  | .num n, acc => acc ++ printNumber n
  | .str s, acc => emitString acc s
  | .arr items, acc => (emitFlatItems items (acc.push '[')).push ']'
  | .obj ms, acc => (emitFlatMembers ms (acc.push '{')).push '}'
/-- `flatItems`, appended. -/
def emitFlatItems : List JsonValue → String → String
  | [], acc => acc
  | [v], acc => emitFlat v acc
  | v :: vs, acc => emitFlatItems vs (emitFlat v acc ++ ", ")
/-- `flatMembers`, appended. -/
def emitFlatMembers : List (String × JsonValue) → String → String
  | [], acc => acc
  | [(k, v)], acc => emitFlat v (emitString acc k ++ ": ")
  | (k, v) :: ms, acc => emitFlatMembers ms (emitFlat v (emitString acc k ++ ": ") ++ ", ")
end

mutual
/-- `prettyAt ind lead v`, appended to `acc`. -/
def emitPretty (ind : String) (lead : Nat) : JsonValue → String → String
  | .arr [], acc => acc ++ "[]"
  | .obj [], acc => acc ++ "{}"
  | .arr (x :: xs), acc =>
    if fits (ind.length + lead) (.arr (x :: xs)) then emitFlat (.arr (x :: xs)) acc
    else ((emitPrettyItems (ind ++ "  ") (x :: xs) (acc ++ "[\n")).push '\n' ++ ind).push ']'
  | .obj (m :: ms), acc =>
    if fits (ind.length + lead) (.obj (m :: ms)) then emitFlat (.obj (m :: ms)) acc
    else ((emitPrettyMembers (ind ++ "  ") (m :: ms) (acc ++ "{\n")).push '\n' ++ ind).push '}'
  | .null, acc => emitFlat .null acc
  | .bool b, acc => emitFlat (.bool b) acc
  | .num n, acc => emitFlat (.num n) acc
  | .str s, acc => emitFlat (.str s) acc
/-- `prettyItems ind`, appended. -/
def emitPrettyItems (ind : String) : List JsonValue → String → String
  | [], acc => acc
  | [v], acc => emitPretty ind 0 v (acc ++ ind)
  | v :: vs, acc => emitPrettyItems ind vs (emitPretty ind 0 v (acc ++ ind) ++ ",\n")
/-- `prettyMembers ind`, appended. -/
def emitPrettyMembers (ind : String) : List (String × JsonValue) → String → String
  | [], acc => acc
  | [(k, v)], acc => emitPretty ind (strWidth k + 2) v (emitString (acc ++ ind) k ++ ": ")
  | (k, v) :: ms, acc =>
    emitPrettyMembers ind ms
      (emitPretty ind (strWidth k + 2) v (emitString (acc ++ ind) k ++ ": ") ++ ",\n")
end

/-- **`JsonValue.pretty`, linear** (`pretty_eq_fast`). -/
def pretty (v : JsonValue) : String := emitPretty "" 0 v ""

/-! ## The proof: the fast printer is the specification -/

theorem fit_bind (b m n : Nat) : (fit b m).bind (fit · n) = fit b (m + n) := by
  unfold fit
  by_cases h : m ≤ b
  · by_cases h' : n ≤ b - m
    · rw [ite_eq_left h, Option.bind_some, ite_eq_left h', ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_left h, Option.bind_some, ite_eq_right h', ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl

theorem escWidth_eq (c : Char) : escWidth c = (escapeChar c).length := by
  unfold escWidth
  cases h : needsEscape c
  · rw [escapeChar_of_not_needsEscape h]; simp [String.length_singleton]
  · rfl

theorem escapeChar_length_pos (c : Char) : 1 ≤ (escapeChar c).length := by
  rw [← escWidth_eq]
  unfold escWidth
  split
  · unfold escapeChar
    repeat' split
    all_goals (first | decide |
      (simp only [String.length_append]; exact Nat.le_add_right_of_le (by decide)) | simp)
  · exact Nat.le_refl 1

theorem foldl_escWidth (l : List Char) (n : Nat) :
    l.foldl (fun n c => n + escWidth c) n = n + (String.join (l.map escapeChar)).length := by
  induction l generalizing n with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, List.map_cons, String.join_cons, String.length_append, escWidth_eq]
    omega

/-- `strWidth` is the printed string's width. -/
theorem strWidth_eq (s : String) : strWidth s = (printString s).length := by
  unfold strWidth printString
  rw [String.foldl_eq_foldl_toList, foldl_escWidth]
  simp only [String.length_append, show "\"".length = 1 by decide]
  omega

/-- A printed string is at least its characters and its two quotes wide. -/
theorem length_le_printString (s : String) : s.length + 2 ≤ (printString s).length := by
  rw [← strWidth_eq]
  unfold strWidth
  rw [String.foldl_eq_foldl_toList, ← String.length_toList]
  generalize s.toList = l
  suffices h : ∀ n, n + l.length ≤ l.foldl (fun n c => n + escWidth c) n by
    have := h 2; omega
  induction l with
  | nil => intro n; simp
  | cons c l ih =>
    intro n
    rw [List.foldl_cons]
    have := ih (n + escWidth c)
    have hc : 1 ≤ escWidth c := by rw [escWidth_eq]; exact escapeChar_length_pos c
    simp only [List.length_cons]
    omega

theorem fitStr_eq (b : Nat) (s : String) : fitStr b s = fit b (printString s).length := by
  unfold fitStr
  split
  · rw [strWidth_eq]
  · unfold fit
    rw [ite_eq_right]
    have := length_le_printString s
    omega

mutual
/-- **`fitV` measures `flatText`**, cut off at the budget. -/
theorem fitV_eq : ∀ (b : Nat) (v : JsonValue), fitV b v = fit b (flatText v).length
  | b, .null => rfl
  | b, .bool true => rfl
  | b, .bool false => rfl
  | b, .num n => rfl
  | b, .str s => by rw [fitV, fitStr_eq, flatText]
  | b, .arr items => by
    rw [fitV, flatText]
    have : ∀ c, fitItems c items = fit c (flatItems items).length := fun c => fitItems_eq c items
    simp only [this, fit_bind, String.length_append]
    rfl
  | b, .obj ms => by
    rw [fitV, flatText]
    have : ∀ c, fitMembers c ms = fit c (flatMembers ms).length := fun c => fitMembers_eq c ms
    simp only [this, fit_bind, String.length_append]
    rfl
theorem fitItems_eq : ∀ (b : Nat) (items : List JsonValue),
    fitItems b items = fit b (flatItems items).length
  | b, [] => by rw [fitItems, flatItems]; unfold fit; simp
  | b, [v] => by rw [fitItems, flatItems, fitV_eq]
  | b, v :: w :: vs => by
    rw [fitItems, flatItems]
    have : ∀ c, fitItems c (w :: vs) = fit c (flatItems (w :: vs)).length :=
      fun c => fitItems_eq c (w :: vs)
    simp only [fitV_eq, this, fit_bind, String.length_append]
    rfl
    all_goals simp
theorem fitMembers_eq : ∀ (b : Nat) (ms : List (String × JsonValue)),
    fitMembers b ms = fit b (flatMembers ms).length
  | b, [] => by rw [fitMembers, flatMembers]; unfold fit; simp
  | b, [(k, v)] => by
    rw [fitMembers, flatMembers]
    have : ∀ c, fitV c v = fit c (flatText v).length := fun c => fitV_eq c v
    simp only [fitStr_eq, this, fit_bind, String.length_append]
    rfl
  | b, (k, v) :: m :: ms => by
    rw [fitMembers, flatMembers]
    have hv : ∀ c, fitV c v = fit c (flatText v).length := fun c => fitV_eq c v
    have hm : ∀ c, fitMembers c (m :: ms) = fit c (flatMembers (m :: ms)).length :=
      fun c => fitMembers_eq c (m :: ms)
    simp only [fitStr_eq, hv, hm, fit_bind, String.length_append]
    rfl
    all_goals simp
end

/-- **`fits` is the specification's test**: `ind.length + lead + flat.length ≤
prettyWidth`, decided without writing `flat`. -/
theorem fits_eq (col : Nat) (v : JsonValue) :
    fits col v = decide (col + (flatText v).length ≤ prettyWidth) := by
  unfold fits
  rw [fitV_eq]
  unfold fit
  by_cases h : (flatText v).length ≤ prettyWidth - col
  · rw [ite_eq_left h]
    by_cases hc : col ≤ prettyWidth
    · simp [hc]; omega
    · simp [hc]; omega
  · rw [ite_eq_right h]
    simp only [Option.isSome_none, Bool.and_false]
    symm; rw [decide_eq_false_iff_not]; omega

mutual
theorem emitFlat_eq : ∀ (v : JsonValue) (acc : String), emitFlat v acc = acc ++ flatText v
  | .null, _ => rfl
  | .bool true, _ => rfl
  | .bool false, _ => rfl
  | .num _, _ => rfl
  | .str s, acc => by rw [emitFlat, emitString_eq, flatText]
  | .arr items, acc => by
    rw [emitFlat, emitFlatItems_eq, flatText]
    simp only [String.push_eq_append, String.append_assoc]
    rfl
  | .obj ms, acc => by
    rw [emitFlat, emitFlatMembers_eq, flatText]
    simp only [String.push_eq_append, String.append_assoc]
    rfl
theorem emitFlatItems_eq : ∀ (items : List JsonValue) (acc : String),
    emitFlatItems items acc = acc ++ flatItems items
  | [], acc => by rw [emitFlatItems, flatItems, String.append_empty]
  | [v], acc => by rw [emitFlatItems, flatItems, emitFlat_eq]
  | v :: w :: vs, acc => by
    rw [emitFlatItems, flatItems, emitFlatItems_eq, emitFlat_eq]
    simp only [String.append_assoc]
    all_goals simp
theorem emitFlatMembers_eq : ∀ (ms : List (String × JsonValue)) (acc : String),
    emitFlatMembers ms acc = acc ++ flatMembers ms
  | [], acc => by rw [emitFlatMembers, flatMembers, String.append_empty]
  | [(k, v)], acc => by
    rw [emitFlatMembers, flatMembers, emitFlat_eq, emitString_eq]
    simp only [String.append_assoc]
  | (k, v) :: m :: ms, acc => by
    rw [emitFlatMembers, flatMembers, emitFlatMembers_eq, emitFlat_eq, emitString_eq]
    simp only [String.append_assoc]
    all_goals simp
end

mutual
/-- **The fast pretty printer writes the specification's text**, for every
indentation, lead and value. -/
theorem emitPretty_eq : ∀ (ind : String) (lead : Nat) (v : JsonValue) (acc : String),
    emitPretty ind lead v acc = acc ++ prettyAt ind lead v
  | _, _, .arr [], _ => rfl
  | _, _, .obj [], _ => rfl
  | ind, lead, .arr (x :: xs), acc => by
    rw [emitPretty, prettyAt, fits_eq]
    by_cases h : ind.length + lead + (flatText (.arr (x :: xs))).length ≤ prettyWidth
    · simp only [h, decide_true, ite_true, emitFlat_eq]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, emitPrettyItems_eq,
        String.push_eq_append, String.append_assoc]
      rfl
    all_goals simp
  | ind, lead, .obj (m :: ms), acc => by
    rw [emitPretty, prettyAt, fits_eq]
    by_cases h : ind.length + lead + (flatText (.obj (m :: ms))).length ≤ prettyWidth
    · simp only [h, decide_true, ite_true, emitFlat_eq]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, emitPrettyMembers_eq,
        String.push_eq_append, String.append_assoc]
      rfl
    all_goals simp
  | _, _, .null, acc => by rw [emitPretty, emitFlat_eq, prettyAt] <;> simp
  | _, _, .bool b, acc => by rw [emitPretty, emitFlat_eq]; cases b <;> rfl
  | _, _, .num n, acc => by rw [emitPretty, emitFlat_eq, prettyAt] <;> simp
  | _, _, .str s, acc => by rw [emitPretty, emitFlat_eq, prettyAt] <;> simp
theorem emitPrettyItems_eq : ∀ (ind : String) (items : List JsonValue) (acc : String),
    emitPrettyItems ind items acc = acc ++ prettyItems ind items
  | _, [], acc => by rw [emitPrettyItems, prettyItems, String.append_empty]
  | ind, [v], acc => by
    rw [emitPrettyItems, prettyItems, emitPretty_eq]
    simp only [String.append_assoc]
  | ind, v :: w :: vs, acc => by
    rw [emitPrettyItems, prettyItems, emitPrettyItems_eq, emitPretty_eq]
    simp only [String.append_assoc]
    all_goals simp
theorem emitPrettyMembers_eq : ∀ (ind : String) (ms : List (String × JsonValue)) (acc : String),
    emitPrettyMembers ind ms acc = acc ++ prettyMembers ind ms
  | _, [], acc => by rw [emitPrettyMembers, prettyMembers, String.append_empty]
  | ind, [(k, v)], acc => by
    rw [emitPrettyMembers, prettyMembers, emitPretty_eq, emitString_eq, strWidth_eq]
    simp only [String.append_assoc]
  | ind, (k, v) :: m :: ms, acc => by
    rw [emitPrettyMembers, prettyMembers, emitPrettyMembers_eq, emitPretty_eq, emitString_eq,
      strWidth_eq]
    simp only [String.append_assoc]
    all_goals simp
end

end Fast

/-- **The pretty printer that runs is the specification**, for every value. -/
@[csimp] theorem pretty_eq_fast : @pretty = @Fast.pretty := by
  funext v
  unfold pretty Fast.pretty
  rw [Fast.emitPretty_eq, String.empty_append]

end JsonValue
end Rfc8259
