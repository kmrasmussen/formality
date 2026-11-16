-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.ListJson
public import Rfc8259.LeanJson
-- So that `parseLean` below compiles against `JsonValue.Fast.parse`: a
-- `@[csimp]` replacement happens where the caller is compiled.
import Rfc8259.ValueFastEq
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.ListJson
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq

public section

/-!
# The `Lean.Json` view — where formality-rfc8259's values meet `Lean.Json`

`Lean.Json` is not meant for use outside Lean (Sebastian Ullrich, on the
upstream issue), and any module importing it at run time makes an executable
call `lean_initialize()` at start-up: ~75 MB of libLean linked, ~55 ms and
~57 MB RSS per start (measured on Lean 4.33). The stack's value is
`JsonValue` (`Rfc8259/Value.lean`); this module is the **transitional**
bridge for code that still consumes `Lean.Json`. Nothing in `Lexical`, `Value`, `ListJson` or the grammar
theory imports it.

What lives here, and nothing else:

* `JsonValue.toLean` and `ListJson.toJson`, the tree-map views;
* the lockstep theorems: `ListJson.parse_eq`
  (`Rfc8259.parse = (ListJson.parse ·).map ListJson.toJson`) and
  `JsonValue.toLean_parse` (`Rfc8259.parse = (JsonValue.parse ·).map
  JsonValue.toLean`) — so the tree-map view is *derived* from the list views
  by theorems, never computed beside them.

The `Lean.Json`-valued parser and printer themselves (`Rfc8259.parse`,
`print?`, `printD`, `Decimal.toLean`) are `LeanJson.lean`'s.

**The hub is `JsonValue` (since 2026-11-11).** The grammar
development (`Accept`, `Complete`, `Sound`) is stated over `JsonValue`'s
group and imports no `Lean*` module; `LeanGrammar.lean` derives
`Rfc8259.parse_ok_iff`, `parse_sound` and `parse_complete` for this view
through `toLean_parse`. Until then the grammar theory was written against the
`Lean.Json` group, and `ListJson`/`JsonValue` inherited it through `Sim` — so
a run-time module wanting a theorem about `JsonValue` imported this module.
-/

namespace Rfc8259
open Parse

open Lean (Json JsonNumber)
open Parse.Parser  -- scoped `>>==`, `*>>`, `<<*`, `<$$>`

/-! ## `ListJson`'s tree-map view, and the lockstep proof

`Sim f p q` (`Rfc8259/ListJson.lean`): on every cursor, `p`'s result is `q`'s
with `f` applied to the value — same cursor after, same error. Each combinator
preserves it, so the two mutual groups, built from the same combinators in the
same shape, simulate each other by induction on the depth. -/

namespace ListJson

/-! ## The tree-map view -/

mutual
/-- **The tree-map view of a value as written**: members folded into a
`TreeMap.Raw` by `insert` in document order (so a repeated name's last value
wins, exactly as `Rfc8259.parseObject` builds it), spellings dropped. -/
def toJson : ListJson → Json
  | .null => .null
  | .bool b => .bool b
  | .num n _ => .num n.toLean
  | .str s => .str s
  | .arr items => .arr (toJsonItems items).toArray
  | .obj ms => .obj ((toJsonMembers ms).foldl
      (fun m (kv : String × Json) => m.insert kv.1 kv.2) (∅ : Std.TreeMap.Raw String Json))

/-- `toJson` on each item. -/
def toJsonItems : List ListJson → List Json
  | [] => []
  | x :: xs => toJson x :: toJsonItems xs

/-- `toJson` on each member's value. -/
def toJsonMembers : List (String × ListJson) → List (String × Json)
  | [] => []
  | (k, v) :: ms => (k, toJson v) :: toJsonMembers ms
end

theorem toJsonItems_eq_map (xs : List ListJson) : toJsonItems xs = xs.map toJson := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toJsonItems, ih]

theorem toJsonMembers_eq_map (ms : List (String × ListJson)) :
    toJsonMembers ms = ms.map (fun kv => (kv.1, toJson kv.2)) := by
  induction ms with
  | nil => rfl
  | cons kv ms ih => obtain ⟨k, v⟩ := kv; simp [toJsonMembers, ih]


/-- A member with its value mapped to the tree-map view. -/
def toJsonMember (kv : String × ListJson) : String × Json := (kv.1, toJson kv.2)

theorem sim_literal : Sim toJson Rfc8259.literal literal :=
  sim_orElse (sim_map (sim_refl _) (fun _ => rfl))
    (sim_orElse (sim_map (sim_refl _) (fun _ => rfl)) (sim_map (sim_refl _) (fun _ => rfl)))

theorem toJson_arr (first : ListJson) (rest : Array ListJson) :
    Json.arr (#[toJson first] ++ rest.map toJson) = toJson (.arr (first :: rest.toList)) := by
  simp only [toJson, toJsonItems_eq_map]
  congr 1
  apply Array.ext'
  simp

theorem toJson_obj (first : String × ListJson) (rest : Array (String × ListJson)) :
    Json.obj ((#[toJsonMember first] ++ rest.map toJsonMember).foldl
        (fun m (kv : String × Json) => m.insert kv.1 kv.2) (∅ : Std.TreeMap.Raw String Json))
      = toJson (.obj (first :: rest.toList)) := by
  simp only [toJson, toJsonMembers_eq_map]
  congr 1
  rw [← Array.foldl_toList]
  simp [toJsonMember]
  rfl

/-- The value case at `d + 1`, from the containers at `d`. -/
theorem sim_parseValue_succ (d : Nat)
    (ha : Sim toJson (Rfc8259.parseArray d) (parseArray d))
    (ho : Sim toJson (Rfc8259.parseObject d) (parseObject d)) :
    Sim toJson (Rfc8259.parseValue (d + 1)) (parseValue (d + 1)) := by
  rw [Rfc8259.parseValue, parseValue]
  refine sim_label (sim_orElse (sim_weaken sim_literal) (sim_orElse ?_ (sim_orElse ?_
    (sim_orElse ha ho)))) _
  · exact sim_weaken (sim_map (sim_refl _) (fun _ => rfl))
  · exact sim_weaken (sim_map (sim_capture _) (fun _ => rfl))

/-- Everything at depth `d`, from the value case at `d`. -/
theorem sim_rest (d : Nat) (hv : Sim toJson (Rfc8259.parseValue d) (parseValue d)) :
    Sim toJson (Rfc8259.arrayTail d) (arrayTail d) ∧
    Sim toJsonMember (Rfc8259.member d) (member d) ∧
    Sim toJsonMember (Rfc8259.memberTail d) (memberTail d) ∧
    Sim toJson (Rfc8259.parseArray d) (parseArray d) ∧
    Sim toJson (Rfc8259.parseObject d) (parseObject d) := by
  have ht : Sim toJson (Rfc8259.arrayTail d) (arrayTail d) := by
    rw [Rfc8259.arrayTail, arrayTail]
    exact sim_cast (sim_seqRight hv) _ _
  have hm : Sim toJsonMember (Rfc8259.member d) (member d) := by
    rw [Rfc8259.member, member]
    refine sim_cast ?_ _ _
    refine sim_bind (sim_refl _) (fun k => ?_)
    refine sim_bind (sim_seqRight hv) (fun v => ?_)
    exact sim_pure rfl
  have hmt : Sim toJsonMember (Rfc8259.memberTail d) (memberTail d) := by
    rw [Rfc8259.memberTail, memberTail]
    exact sim_cast (sim_seqRight hm) _ _
  refine ⟨ht, hm, hmt, ?_, ?_⟩
  · rw [Rfc8259.parseArray, parseArray]
    refine sim_weaken (sim_seqRight (sim_orElse ?_ ?_))
    · exact sim_bind (sim_refl _) fun _ => sim_pure rfl
    · refine sim_bind hv (fun first => ?_)
      refine sim_bind (sim_seqRight (sim_many ht)) (fun rest => ?_)
      refine sim_bind (sim_seqRight (sim_refl _)) (fun _ => ?_)
      exact sim_pure (toJson_arr first rest)
  · rw [Rfc8259.parseObject, parseObject]
    refine sim_weaken (sim_seqRight (sim_orElse ?_ ?_))
    · exact sim_bind (sim_refl _) fun _ => sim_pure rfl
    · refine sim_bind hm (fun first => ?_)
      refine sim_bind (sim_seqRight (sim_many hmt)) (fun rest => ?_)
      refine sim_bind (sim_seqRight (sim_refl _)) (fun _ => ?_)
      exact sim_pure (toJson_obj first rest)

theorem sim_parseValue : ∀ d, Sim toJson (Rfc8259.parseValue d) (parseValue d)
  | 0 => by rw [Rfc8259.parseValue, parseValue]; exact sim_fail _
  | d + 1 =>
    have h := sim_rest d (sim_parseValue d)
    sim_parseValue_succ d h.2.2.2.1 h.2.2.2.2

/-- **The tree-map parser is the member-list parser followed by `toJson`**, on
every cursor and at every depth: same success, same value up to `toJson`, same
cursor after, same error. -/
theorem run_parseValue (d : Nat) (cur : Cursor) :
    (Rfc8259.parseValue d).run cur = mapResult toJson ((parseValue d).run cur) :=
  sim_parseValue d cur

/-- **The tree-map view is derived from the list view.** `Rfc8259.parse` —
the function every existing caller runs, unchanged — is `ListJson.parse`
followed by `toJson`: it succeeds on exactly the same texts, with the same
error where it fails. -/
theorem parse_eq (s : String) (d : Nat) : Rfc8259.parse s d = (parse s d).map toJson := by
  have hs : Sim toJson (ws *>> Rfc8259.parseValue d <<* ws) (ws *>> parseValue d <<* ws) :=
    sim_seqLeft (sim_seqRight (sim_parseValue d))
  exact Rfc8259.ListJson.parseCompleteStr_sim hs s

/-- Success transfers both ways, so every statement of the form "`parse s d`
succeeds iff …" is a statement about `ListJson.parse`. -/
theorem parse_ok_iff_rfc (s : String) (d : Nat) :
    (∃ v, parse s d = .ok v) ↔ (∃ j, Rfc8259.parse s d = .ok j) := by
  rw [parse_eq]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨toJson v, by rw [hv]; rfl⟩
  · rintro ⟨j, hj⟩
    cases h : parse s d with
    | ok v => exact ⟨v, rfl⟩
    | error e => rw [h] at hj; cases hj


end ListJson

/-! ## `JsonValue`'s tree-map view -/

namespace JsonValue

mutual
/-- **The `Lean.Json` a `JsonValue` stands for**: members folded into a
`TreeMap.Raw` by `insert` in document order (a repeated name's last value
wins, as `Rfc8259.parseObject` builds it), arrays as `Array`. Lossy on
objects — order and repeats are gone — which is why the stack's value is not
`Lean.Json`. A procedure, stated by its equations (`toLean_null`, …,
`toLean_obj`, `toLeanItems_*`, `toLeanMembers_*`, below). -/
def toLean : JsonValue → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n.toLean
  | .str s => .str s
  | .arr items => .arr (toLeanItems items).toArray
  | .obj ms => .obj ((toLeanMembers ms).foldl
      (fun m (kv : String × Json) => m.insert kv.1 kv.2) (∅ : Std.TreeMap.Raw String Json))

/-- `toLean` on each item. -/
def toLeanItems : List JsonValue → List Json
  | [] => []
  | x :: xs => toLean x :: toLeanItems xs

/-- `toLean` on each member's value. -/
def toLeanMembers : List (String × JsonValue) → List (String × Json)
  | [] => []
  | (k, v) :: ms => (k, toLean v) :: toLeanMembers ms
end

/-! `toLean`'s equations, one per constructor, each by `(rfl)`: what a proof
about bytes emitted through `Lean.Json` computes with. -/

theorem toLean_null : toLean .null = .null := (rfl)
theorem toLean_bool (b : Bool) : toLean (.bool b) = .bool b := (rfl)
theorem toLean_num (n : Decimal) : toLean (.num n) = .num n.toLean := (rfl)
theorem toLean_str (s : String) : toLean (.str s) = .str s := (rfl)
theorem toLean_arr (items : List JsonValue) :
    toLean (.arr items) = .arr (toLeanItems items).toArray := (rfl)
theorem toLean_obj (ms : List (String × JsonValue)) :
    toLean (.obj ms) = .obj ((toLeanMembers ms).foldl
      (fun m (kv : String × Json) => m.insert kv.1 kv.2) (∅ : Std.TreeMap.Raw String Json)) := (rfl)
theorem toLeanItems_nil : toLeanItems [] = [] := (rfl)
theorem toLeanItems_cons (x : JsonValue) (xs : List JsonValue) :
    toLeanItems (x :: xs) = toLean x :: toLeanItems xs := (rfl)
theorem toLeanMembers_nil : toLeanMembers [] = [] := (rfl)
theorem toLeanMembers_cons (k : String) (v : JsonValue) (ms : List (String × JsonValue)) :
    toLeanMembers ((k, v) :: ms) = (k, toLean v) :: toLeanMembers ms := (rfl)

mutual
/-- Forgetting the spelling, then the order: `toJson` factors through
`toValue`. -/
theorem toLean_toValue : ∀ v : ListJson, toLean v.toValue = v.toJson
  | .null => rfl
  | .bool _ => rfl
  | .num _ _ => rfl
  | .str _ => rfl
  | .arr items => by
      simp only [ListJson.toValue, ListJson.toJson, toLean]
      rw [toLeanItems_toValueItems items]
  | .obj ms => by
      simp only [ListJson.toValue, ListJson.toJson, toLean]
      rw [toLeanMembers_toValueMembers ms]

theorem toLeanItems_toValueItems : ∀ items : List ListJson,
    toLeanItems (ListJson.toValueItems items) = ListJson.toJsonItems items
  | [] => rfl
  | x :: xs => by
      simp only [ListJson.toValueItems, ListJson.toJsonItems, toLeanItems]
      rw [toLean_toValue x, toLeanItems_toValueItems xs]

theorem toLeanMembers_toValueMembers : ∀ ms : List (String × ListJson),
    toLeanMembers (ListJson.toValueMembers ms) = ListJson.toJsonMembers ms
  | [] => rfl
  | (k, v) :: ms => by
      simp only [ListJson.toValueMembers, ListJson.toJsonMembers, toLeanMembers]
      rw [toLean_toValue v, toLeanMembers_toValueMembers ms]
end

/-- **The `Lean.Json` parser is the `JsonValue` parser followed by
`toLean`**: same texts accepted, same errors, and the tree map is the one the
member list folds to. So `Rfc8259.parse`, which every unmigrated caller runs,
is a view of the stack's parser rather than a second one. -/
theorem toLean_parse (s : String) (d : Nat) :
    Rfc8259.parse s d = (JsonValue.parse s d).map toLean := by
  rw [ListJson.parse_eq, JsonValue.parse_eq_listJson]
  cases ListJson.parse s d with
  | ok v => exact congrArg Except.ok (toLean_toValue v).symm
  | error e => rfl

/-- `Rfc8259.parse` as what it is by `toLean_parse`: the `JsonValue` parser,
then `toLean`. The run-time form of the `Lean.Json` view, so that it runs
the fast parser. -/
def parseLean (s : String) (maxDepth : Nat := defaultMaxDepth) : Except Parse.Error Json :=
  (JsonValue.parse s maxDepth).map toLean

/-- **Every unmigrated `Rfc8259.parse` caller runs the fast parser.** The
compiler replaces `Rfc8259.parse` (its own combinator group, a specification)
with `parseLean`, whose `JsonValue.parse` is in turn replaced by
`JsonValue.Fast.parse` wherever `Rfc8259/ValueFastEq.lean` is imported (the
umbrella `Rfc8259` imports both). Both steps are theorems. -/
@[csimp] theorem parse_eq_parseLean : @Rfc8259.parse = @parseLean := by
  funext s d; exact toLean_parse s d

end JsonValue

end Rfc8259
