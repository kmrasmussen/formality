-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Keywords
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Opening every object of a schema

`Json.Schema.opened s` is `s` with every object open: each node that has an
`additionalProperties` gets `additionalProperties: true` (`{}`), at every
depth — through every keyword whose value is a schema, the ones `Schema.fold`
walks. A node without `additionalProperties` already admits every member, and
keeps not having one. A property NAMED `additionalProperties` is a name in a
`properties` list, not a keyword, and cannot be confused with one: the schema
is a structure, not a JSON object being rewritten.

`opened_open` is the statement: **no node of `opened s`, at any depth, refuses
an unmodelled member** (`closedAt`).

**What it is for.** A server that writes values of a closed schema publishes
the schema opened, so a client that cached it does not break when a later
release adds a member (an API-compatibility layer's publishing direction, where the
reasons are). That policy is the API layer's; the
operation on a schema is this package's, beside `Schema.fold`.

**What it does not say.** Under `not`, opening an object makes the `not`
refuse more, not less, so `opened` widens what a schema admits only where no
`not` (or `if`) encloses an object. No derived schema has either, so for every
schema `deriving HasSchema` publishes it only widens; the general statement
("every value `s` admits, `opened s` admits") is false and is not claimed.

Moved here from the web framework on 2026-11-19: it is a
function on `Json.Schema` with a theorem, and was in the framework only
because that is where it was first written.
-/

namespace Json.Schema

/-! ## The operation

`@[expose]`d: the equations ARE the specification — "every node, every
subschema keyword" is said by the body, as `fold`'s is. -/

mutual
/-- **Every object of the schema open**, at every depth. -/
@[expose] def opened (s : Schema) : Schema :=
  { s with
    additionalProperties := s.additionalProperties.map fun _ => {}
    properties := openedProps s.properties
    items := openedOpt s.items
    prefixItems := openedList s.prefixItems
    allOf := openedList s.allOf
    anyOf := openedList s.anyOf
    oneOf := openedList s.oneOf
    not := openedOpt s.not
    «if» := openedOpt s.«if»
    «then» := openedOpt s.«then»
    «else» := openedOpt s.«else» }
termination_by (sizeOf s, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := sizeOf_properties_lt s; omega)
    | (have := sizeOf_prefixItems_lt s; omega)
    | (have := sizeOf_allOf_lt s; omega)
    | (have := sizeOf_anyOf_lt s; omega)
    | (have := sizeOf_oneOf_lt s; omega)
    | (cases s; simp; omega)

/-- `opened` under an optional subschema. -/
@[expose] def openedOpt (o : Option Schema) : Option Schema :=
  match o with
  | some i => some (opened i)
  | none => none
termination_by (sizeOf o, 0)
decreasing_by all_goals simp_wf; omega

/-- `opened` over a `properties` list. -/
@[expose] def openedProps (ps : List (String × Schema)) : List (String × Schema) :=
  match ps with
  | [] => []
  | (n, s) :: rest => (n, opened s) :: openedProps rest
termination_by (sizeOf ps, 0)
decreasing_by all_goals simp_wf; omega

/-- `opened` over a list of schemas. -/
@[expose] def openedList (ss : List Schema) : List Schema :=
  match ss with
  | [] => []
  | s :: rest => opened s :: openedList rest
termination_by (sizeOf ss, 0)
decreasing_by all_goals simp_wf; omega
end

/-- A node that refuses an unmodelled member: its `additionalProperties` is
a schema other than `{}` (`false`, a derived type's closed world, among
them).

`@[expose]`d: a statement combinator, the property `opened_open` is stated
through. -/
@[expose] def closedAt (n : Schema) : List Unit :=
  match n.additionalProperties with
  | some a => if a.isEmpty then [] else [()]
  | none => []

/-! ## The theorem -/

mutual
/-- **An opened schema closes no object, anywhere** — no node of
`opened s`, at any depth, is `closedAt`. -/
theorem opened_open (s : Schema) : (opened s).fold closedAt = [] := by
  have hempty : Schema.fold closedAt ({} : Schema) = [] := by
    rw [Schema.fold]; simp [closedAt, Schema.foldList, Schema.foldOpt, Schema.foldProps]
  have hadd : closedAt (opened s) = [] ∧
      Schema.foldOpt closedAt (s.additionalProperties.map fun _ => ({} : Schema)) = [] := by
    rw [opened]
    cases s.additionalProperties <;> simp [closedAt, Schema.isEmpty_empty, Schema.foldOpt, hempty]
  rw [opened, Schema.fold]
  rw [opened] at hadd
  simp only [List.append_eq_nil_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hadd.1, openedList_open _⟩, openedOpt_open _⟩, openedProps_open _⟩, hadd.2⟩,
    openedList_open _⟩, openedList_open _⟩, openedList_open _⟩,
    openedOpt_open _⟩, openedOpt_open _⟩, openedOpt_open _⟩, openedOpt_open _⟩
termination_by (sizeOf s, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := sizeOf_properties_lt s; omega)
    | (have := sizeOf_prefixItems_lt s; omega)
    | (have := sizeOf_allOf_lt s; omega)
    | (have := sizeOf_anyOf_lt s; omega)
    | (have := sizeOf_oneOf_lt s; omega)
    | (cases s; simp; omega)

theorem openedOpt_open (o : Option Schema) : Schema.foldOpt closedAt (openedOpt o) = [] := by
  match o with
  | some i => rw [openedOpt, Schema.foldOpt, opened_open i]
  | none => rw [openedOpt, Schema.foldOpt]
termination_by (sizeOf o, 0)
decreasing_by all_goals simp_wf; omega

theorem openedProps_open (ps : List (String × Schema)) :
    Schema.foldProps closedAt (openedProps ps) = [] := by
  match ps with
  | [] => rw [openedProps, Schema.foldProps]
  | (n, s) :: rest =>
    rw [openedProps, Schema.foldProps, opened_open s, openedProps_open rest]; rfl
termination_by (sizeOf ps, 0)
decreasing_by all_goals simp_wf; omega

theorem openedList_open (ss : List Schema) :
    Schema.foldList closedAt (openedList ss) = [] := by
  match ss with
  | [] => rw [openedList, Schema.foldList]
  | s :: rest =>
    rw [openedList, Schema.foldList, opened_open s, openedList_open rest]; rfl
termination_by (sizeOf ss, 0)
decreasing_by all_goals simp_wf; omega
end

end Json.Schema
