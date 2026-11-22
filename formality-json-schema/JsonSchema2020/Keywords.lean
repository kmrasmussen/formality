-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Schema.lean`), Copyright (c) 2026
Predictable Machines, MIT licence (LICENSE-MIT). Moved from `Lean.Json` onto
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import Rfc8259.Value
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema` — a JSON Schema 2020-12, as a Lean value

**A schema is its keywords, each applied independently.** JSON Schema 2020-12
defines a schema's verdict as the conjunction of its keywords' (Core §7.1),
and each type-specific keyword "ignores" an instance of another type.
`Json.Schema` is that shape: one field per keyword, `type` a set of instance
types, and no field whose meaning depends on another. The validator
(`Json.Schema.validate`) applies every field; `Json.Schema.Valid` transcribes
the specification's keyword definitions, and `validate_ok_iff` says the two
agree.

Until 2026-11 the type was *kind-dispatched* (one `kind`, and only that
kind's keywords consulted): it could hold combinations its validator ignored
(a `string` with an `anyOf`) and could not hold `allOf` beside anything. That
type was the fork's; this one is 2020-12's.

## Absent and empty coincide

A list-valued keyword is a `List`, and `[]` is the keyword absent. For
`allOf`, `anyOf`, `oneOf` and `prefixItems` 2020-12 requires a non-empty
array (Core §10.2.1, §10.3.1.1), so "present and empty" — which the emitter
could once write, as `{"anyOf":[]}` — has **no inhabitant**. The boolean
schema `false` is `Schema.nothing`, `{"not": {}}` (Core §4.3.2), not an
`anyOf` of none. For `type`, `required`, `properties` and `dependentRequired`
the empty value means what absence means.

Each field is absent by default, so `{}` is the empty schema, `true`.
-/

namespace Json

open Rfc8259 (Decimal JsonValue)

/-- **2020-12's instance types** (Validation §6.1.1). -/
inductive Schema.InstanceType where
  | null | boolean | object | array | number | string | integer
  deriving Repr, DecidableEq, Inhabited

/-- The name 2020-12 spells the type with.

`@[expose]`d: RFC data — §6.1.1's seven names ARE the standard's normative
spelling, and clients decide facts over it. -/
@[expose] def Schema.InstanceType.name : Schema.InstanceType → String
  | .null => "null" | .boolean => "boolean" | .object => "object" | .array => "array"
  | .number => "number" | .string => "string" | .integer => "integer"

/-- **A JSON Schema 2020-12** — the keywords this package implements, each a
field, each applied independently (module docstring). -/
structure Schema where
  /-- `type` (Validation §6.1.1): one of these types; `[]` is absent. -/
  type : List Schema.InstanceType := []
  /-- `enum` (§6.1.2): equal (Core §4.2.2) to one of these values. -/
  enum : Option (List JsonValue) := none
  /-- `const` (§6.1.3): equal to this value. -/
  const : Option JsonValue := none
  /-- `multipleOf` (§6.2.1), strictly greater than 0; exact over decimals. -/
  multipleOf : Option Decimal := none
  /-- `maximum` (§6.2.2), inclusive. -/
  maximum : Option Decimal := none
  /-- `exclusiveMaximum` (§6.2.3). -/
  exclusiveMaximum : Option Decimal := none
  /-- `minimum` (§6.2.4), inclusive. -/
  minimum : Option Decimal := none
  /-- `exclusiveMinimum` (§6.2.5). -/
  exclusiveMinimum : Option Decimal := none
  /-- `maxLength` (§6.3.1): Unicode scalar values (`String.length`). -/
  maxLength : Option Nat := none
  /-- `minLength` (§6.3.2). -/
  minLength : Option Nat := none
  /-- `prefixItems` (Core §10.3.1.1): the n-th item against the n-th schema,
  for the items there are; `[]` is absent. -/
  prefixItems : List Schema := []
  /-- `items` (§10.3.1.2): every item after the `prefixItems`. -/
  items : Option Schema := none
  /-- `maxItems` (Validation §6.4.1). -/
  maxItems : Option Nat := none
  /-- `minItems` (§6.4.2). -/
  minItems : Option Nat := none
  /-- `properties` (Core §10.3.2.1): each named member, when present,
  against its schema. -/
  properties : List (String × Schema) := []
  /-- `additionalProperties` (§10.3.2.3): every member `properties` does not
  name, against this schema. `some Schema.nothing` is the closed world (a
  derived type's default); absent, every member is allowed. -/
  additionalProperties : Option Schema := none
  /-- `required` (Validation §6.5.3). -/
  required : List String := []
  /-- `maxProperties` (§6.5.1). -/
  maxProperties : Option Nat := none
  /-- `minProperties` (§6.5.2). -/
  minProperties : Option Nat := none
  /-- `dependentRequired` (§6.5.4). -/
  dependentRequired : List (String × List String) := []
  /-- `allOf` (Core §10.2.1.1): every one validates; `[]` is absent. -/
  allOf : List Schema := []
  /-- `anyOf` (§10.2.1.2): at least one validates; `[]` is absent — an
  `anyOf` of no alternative has no inhabitant. -/
  anyOf : List Schema := []
  /-- `oneOf` (§10.2.1.3): exactly one validates; `[]` is absent. -/
  oneOf : List Schema := []
  /-- `not` (§10.2.1.4): this one does not validate. -/
  not : Option Schema := none
  /-- `if` (§10.2.2.1). -/
  «if» : Option Schema := none
  /-- `then` (§10.2.2.2): applies when `if` validates. -/
  «then» : Option Schema := none
  /-- `else` (§10.2.2.3): applies when `if` does not. -/
  «else» : Option Schema := none
  /-- `description` (Validation §9.1): an annotation. -/
  description : Option String := none
  /-- The name under which this schema is hoisted to `$defs`, written as
  `{"$ref": "#/$defs/name"}` where it occurs. Serialisation only: the
  validator does not read it. -/
  refName : Option String := none
  -- Not `Repr`: Lean derives it for a nested structure as a `partial` def,
  -- an opaque constant in the trust surface.
  deriving Inhabited

namespace Schema

/-! ## Subschemas are smaller -/

theorem sizeOf_mem_lt {l : List Schema} {a : Schema} (h : a ∈ l) : sizeOf a < sizeOf l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem sizeOf_prop_lt {l : List (String × Schema)} {p : String × Schema} (h : p ∈ l) :
    sizeOf p.2 < sizeOf l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨n, s⟩ := p; simp; omega
    · have := ih h; simp; omega

theorem sizeOf_prefixItems_lt (s : Schema) : sizeOf s.prefixItems < sizeOf s := by
  cases s; simp; omega
theorem sizeOf_properties_lt (s : Schema) : sizeOf s.properties < sizeOf s := by
  cases s; simp; omega
theorem sizeOf_allOf_lt (s : Schema) : sizeOf s.allOf < sizeOf s := by
  cases s; simp; omega
theorem sizeOf_anyOf_lt (s : Schema) : sizeOf s.anyOf < sizeOf s := by
  cases s; simp; omega
theorem sizeOf_oneOf_lt (s : Schema) : sizeOf s.oneOf < sizeOf s := by
  cases s; simp; omega
theorem sizeOf_items_lt (s : Schema) {i : Schema} (h : s.items = some i) : sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega
theorem sizeOf_additional_lt (s : Schema) {i : Schema} (h : s.additionalProperties = some i) :
    sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega
theorem sizeOf_not_lt (s : Schema) {i : Schema} (h : s.not = some i) : sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega
theorem sizeOf_if_lt (s : Schema) {i : Schema} (h : s.«if» = some i) : sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega
theorem sizeOf_then_lt (s : Schema) {i : Schema} (h : s.«then» = some i) : sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega
theorem sizeOf_else_lt (s : Schema) {i : Schema} (h : s.«else» = some i) : sizeOf i < sizeOf s := by
  cases s; simp at h; subst h; simp; omega

/-! ## Constructors

Each `@[expose]`d: a record literal of the schema *value* — the document a
server publishes is exactly these fields — so a client reads a field off a
constructed schema (`nat_minimum`). A constructor computes nothing; hiding it
would hide the value. -/

/-- **The schema `false`**: no value validates (Core §4.3.2: "as if the
schema `{ "not": {} }`"). Written `false`, and `false` reads as it.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def nothing : Schema := { not := some {} }

/-- An object with these members, these of them required, **closed**
(`additionalProperties: false`).
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def object (props : List (String × Schema)) (req : List String := []) : Schema :=
  { type := [.object], properties := props, additionalProperties := some nothing, required := req }

/-- The same object, open (`additionalProperties: true`): what
`@[open_world]` derives.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def openObject (props : List (String × Schema)) (req : List String := []) : Schema :=
  { type := [.object], properties := props, additionalProperties := some {}, required := req }

/-- A string, optionally one of `enum`.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def string (desc : Option String := none) (enum : Option (List String) := none) : Schema :=
  { type := [.string], description := desc, enum := enum.map (·.map .str) }

/-- An integer (`1.0` is one, `1.5` is not), within the bounds.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def integer (min : Option Decimal := none) (max : Option Decimal := none) : Schema :=
  { type := [.integer], minimum := min, maximum := max }

/-- A number within the bounds.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def number (min : Option Decimal := none) (max : Option Decimal := none) : Schema :=
  { type := [.number], minimum := min, maximum := max }

/-- `true` or `false`.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def boolean : Schema := { type := [.boolean] }

/-- An array whose every item is an `itemSchema`.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def array (itemSchema : Schema) : Schema := { type := [.array], items := some itemSchema }

/-- `null`.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def null : Schema := { type := [.null] }

/-- At least one of `schemas`; of none, `nothing` (an `anyOf` of no
alternative has no inhabitant, and would admit what `false` admits). With
`refName`, hoisted to `$defs` (recursive types).
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def anyOfSchemas (schemas : List Schema) (refName : Option String := none) : Schema :=
  match schemas with
  | [] => { nothing with refName := refName }
  | s :: rest => { anyOf := s :: rest, refName := refName }

/-- Exactly one of `schemas` (`oneOf`); of none, `nothing`. No derived type
uses it.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def oneOfSchemas (schemas : List Schema) : Schema :=
  match schemas with
  | [] => nothing
  | s :: rest => { oneOf := s :: rest }

/-- Any JSON value (`{}`, `true`), or with `refName`, a reference to a
hoisted definition.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def any (refName : Option String := none) : Schema := { refName := refName }

/-- **A tuple of exactly these positions**: `schemas.length` items, the n-th
against `schemas[n]`. `prefixItems` alone constrains no length (Core
§10.3.1.1), so the arity is published as well: `minItems` = `maxItems` = the
length, and `items: false`.
`@[expose]`d: a record literal ("Constructors"). -/
@[expose] def tuple (schemas : List Schema) : Schema :=
  { type := [.array], prefixItems := schemas, items := some nothing,
    minItems := some schemas.length, maxItems := some schemas.length }

/-! ## The empty schema and `false`, recognised

`@[expose]`d: decidable specifications — the emitter writes `true` and
`false` through them. -/

/-- No keyword at all: the schema `{}` (`true`). -/
@[expose] def isEmpty (s : Schema) : Bool :=
  s.type.isEmpty && s.enum.isNone && s.const.isNone && s.multipleOf.isNone &&
  s.maximum.isNone && s.exclusiveMaximum.isNone && s.minimum.isNone &&
  s.exclusiveMinimum.isNone && s.maxLength.isNone && s.minLength.isNone &&
  s.prefixItems.isEmpty && s.items.isNone && s.maxItems.isNone && s.minItems.isNone &&
  s.properties.isEmpty && s.additionalProperties.isNone && s.required.isEmpty &&
  s.maxProperties.isNone && s.minProperties.isNone && s.dependentRequired.isEmpty &&
  s.allOf.isEmpty && s.anyOf.isEmpty && s.oneOf.isEmpty && s.not.isNone &&
  s.«if».isNone && s.«then».isNone && s.«else».isNone && s.description.isNone &&
  s.refName.isNone

/-- The schema `false`, exactly: `not` of the empty schema, and nothing else. -/
@[expose] def isNothing (s : Schema) : Bool :=
  match s.not with
  | some n => n.isEmpty && ({ s with not := none } : Schema).isEmpty
  | none => false

/-- The empty schema is `{}`. -/
theorem eq_of_isEmpty {s : Schema} (h : s.isEmpty = true) : s = {} := by
  cases s
  simp only [isEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩, h27⟩,
    h28⟩, h29⟩ := h
  subst_vars; rfl

theorem isEmpty_empty : ({} : Schema).isEmpty = true := rfl

/-- `false`, recognised, is `nothing`. -/
theorem eq_nothing_of_isNothing {s : Schema} (h : s.isNothing = true) : s = nothing := by
  unfold isNothing at h
  split at h
  · rename_i n hn
    simp only [Bool.and_eq_true] at h
    have h1 := eq_of_isEmpty h.1
    have h2 := eq_of_isEmpty h.2
    subst h1
    cases s
    simp only at hn h2
    subst hn
    simp only [mk.injEq] at h2
    simp_all [nothing]
  · cases h

theorem isNothing_nothing : nothing.isNothing = true := rfl

/-- **Does the schema say anything about objects?** — `type` names `object`,
or an object keyword is present. Only then is an object naming a member twice
refused: Core §4.2.3 leaves such a document's meaning undefined, and this
package refuses it rather than pick a reading (formality-json's
`json-unique-names`) — but `{}` (`true`) "always passes" (§4.3.2), and so
does a schema that constrains no object.

`@[expose]`d: a decidable specification `Valid` is stated through. -/
@[expose] def constrainsObjects (s : Schema) : Bool :=
  s.type.contains .object || !s.properties.isEmpty || s.additionalProperties.isSome ||
  !s.required.isEmpty || s.maxProperties.isSome || s.minProperties.isSome ||
  !s.dependentRequired.isEmpty

/-! ## Walking the tree

`fold`, `foldProps`, `foldList` and `foldOpt` are `@[expose]`d: a statement
combinator — "at every node of the tree" is said through `fold`, so its
equations are its meaning. -/

mutual
  /-- A fold over every schema in the tree: `f` at each node, then every
  subschema — `prefixItems`, `items`, `properties`, `additionalProperties`,
  `allOf`, `anyOf`, `oneOf`, `not`, `if`, `then`, `else`, in that order. -/
  @[expose] def fold {α : Type} (f : Schema → List α) (schema : Schema) : List α :=
    f schema ++ foldList f schema.prefixItems ++
      foldOpt f schema.items ++ foldProps f schema.properties ++
      foldOpt f schema.additionalProperties ++
      foldList f schema.allOf ++ foldList f schema.anyOf ++ foldList f schema.oneOf ++
      foldOpt f schema.not ++ foldOpt f schema.«if» ++ foldOpt f schema.«then» ++
      foldOpt f schema.«else»
  termination_by (sizeOf schema, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (have := sizeOf_prefixItems_lt schema; omega)
      | (have := sizeOf_properties_lt schema; omega)
      | (have := sizeOf_allOf_lt schema; omega)
      | (have := sizeOf_anyOf_lt schema; omega)
      | (have := sizeOf_oneOf_lt schema; omega)
      | (cases schema; simp; omega)

  /-- `fold` under an optional subschema. -/
  @[expose] def foldOpt {α : Type} (f : Schema → List α) (o : Option Schema) : List α :=
    match o with
    | some i => fold f i
    | none => []
  termination_by (sizeOf o, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `fold` over a `properties` list. -/
  @[expose] def foldProps {α : Type} (f : Schema → List α) (props : List (String × Schema)) : List α :=
    match props with
    | [] => []
    | (_, s) :: rest => fold f s ++ foldProps f rest
  termination_by (sizeOf props, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `fold` over a list of schemas. -/
  @[expose] def foldList {α : Type} (f : Schema → List α) (schemas : List Schema) : List α :=
    match schemas with
    | [] => []
    | s :: rest => fold f s ++ foldList f rest
  termination_by (sizeOf schemas, 0)
  decreasing_by all_goals simp_wf; omega
end

/-! ## Erasing the serialisation hints

`refName` is serialisation only: the validator does not read it. So erasing
it at every node leaves what the validator means unchanged, and is what the
emitter writes when the hints do not describe a coherent set of definitions
(`Json.Schema.refsCoherent`, `JsonSchema2020.Emit`). -/

mutual
  /-- The schema with `refName` erased at every node. -/
  def eraseRefs (s : Schema) : Schema :=
    { s with
      refName := none
      properties := eraseRefsProps s.properties
      items := eraseRefsOpt s.items
      prefixItems := eraseRefsList s.prefixItems
      additionalProperties := eraseRefsOpt s.additionalProperties
      allOf := eraseRefsList s.allOf
      anyOf := eraseRefsList s.anyOf
      oneOf := eraseRefsList s.oneOf
      not := eraseRefsOpt s.not
      «if» := eraseRefsOpt s.«if»
      «then» := eraseRefsOpt s.«then»
      «else» := eraseRefsOpt s.«else» }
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

  /-- `eraseRefs` under an optional subschema. -/
  def eraseRefsOpt (o : Option Schema) : Option Schema :=
    match o with
    | some i => some (eraseRefs i)
    | none => none
  termination_by (sizeOf o, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `eraseRefs` over a `properties` list. -/
  def eraseRefsProps (props : List (String × Schema)) : List (String × Schema) :=
    match props with
    | [] => []
    | (n, i) :: rest => (n, eraseRefs i) :: eraseRefsProps rest
  termination_by (sizeOf props, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `eraseRefs` over a list of schemas. -/
  def eraseRefsList (schemas : List Schema) : List Schema :=
    match schemas with
    | [] => []
    | i :: rest => eraseRefs i :: eraseRefsList rest
  termination_by (sizeOf schemas, 0)
  decreasing_by all_goals simp_wf; omega
end

theorem eraseRefsList_eq (l : List Schema) : eraseRefsList l = l.map eraseRefs := by
  induction l with
  | nil => rw [eraseRefsList]; rfl
  | cons x xs ih => rw [eraseRefsList, ih]; rfl

theorem eraseRefsOpt_eq (o : Option Schema) : eraseRefsOpt o = o.map eraseRefs := by
  cases o <;> rw [eraseRefsOpt] <;> rfl

theorem eraseRefsProps_eq (ps : List (String × Schema)) :
    eraseRefsProps ps = ps.map fun p => (p.1, eraseRefs p.2) := by
  induction ps with
  | nil => rw [eraseRefsProps]; rfl
  | cons p ps ih => obtain ⟨n, x⟩ := p; rw [eraseRefsProps, ih]; rfl

/-- A fold that is empty at every node without a `refName` is empty on an
erased schema. -/
theorem fold_eraseRefs {α : Type} (f : Schema → List α) (hf : ∀ n, n.refName = none → f n = []) :
    ∀ s : Schema, fold f (eraseRefs s) = [] := by
  suffices h : ∀ k (s : Schema), sizeOf s < k → fold f (eraseRefs s) = [] from
    fun s => h _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have L : ∀ l : List Schema, sizeOf l < sizeOf s → foldList f (l.map eraseRefs) = [] := by
      intro l hl
      induction l with
      | nil => rw [List.map_nil, foldList]
      | cons x xs ihl =>
        have hx : sizeOf x < sizeOf (x :: xs) := sizeOf_mem_lt List.mem_cons_self
        have hxs : sizeOf xs < sizeOf (x :: xs) := by simp; omega
        rw [List.map_cons, foldList, ih x (by omega), ihl (by omega)]; rfl
    have O : ∀ o : Option Schema, (∀ i, o = some i → sizeOf i < sizeOf s) →
        foldOpt f (o.map eraseRefs) = [] := by
      intro o ho
      cases o with
      | none => rw [Option.map_none, foldOpt]
      | some i => rw [Option.map_some, foldOpt]; exact ih i (by have := ho i rfl; omega)
    have P : ∀ ps : List (String × Schema), sizeOf ps < sizeOf s →
        foldProps f (ps.map fun p => (p.1, eraseRefs p.2)) = [] := by
      intro ps hps
      induction ps with
      | nil => rw [List.map_nil, foldProps]
      | cons p ps ihp =>
        obtain ⟨n, x⟩ := p
        have hx : sizeOf x < sizeOf ((n, x) :: ps) := by simp; omega
        have hps' : sizeOf ps < sizeOf ((n, x) :: ps) := by simp; omega
        rw [List.map_cons, foldProps, ih x (by omega), ihp (by omega)]; rfl
    have h0 : f (eraseRefs s) = [] := hf _ (by rw [eraseRefs])
    rw [fold, h0]
    rw [eraseRefs]
    dsimp only
    simp only [eraseRefsList_eq, eraseRefsOpt_eq, eraseRefsProps_eq]
    rw [L _ (sizeOf_prefixItems_lt s), O _ (fun _ h => sizeOf_items_lt s h),
      P _ (sizeOf_properties_lt s), O _ (fun _ h => sizeOf_additional_lt s h),
      L _ (sizeOf_allOf_lt s), L _ (sizeOf_anyOf_lt s), L _ (sizeOf_oneOf_lt s),
      O _ (fun _ h => sizeOf_not_lt s h), O _ (fun _ h => sizeOf_if_lt s h),
      O _ (fun _ h => sizeOf_then_lt s h), O _ (fun _ h => sizeOf_else_lt s h)]
    rfl

/-- Every `(refName, definition)` in the tree: a node with both a `refName`
and `anyOf` alternatives (a recursive type's union). -/
def refDefs (schema : Schema) : List (String × Schema) :=
  fold (fun s => match s.refName, s.anyOf with
    | some name, _ :: _ => [(name, s)]
    | _, _ => []) schema

/-- Every `refName` in the tree, definitions and references alike. -/
def refNames (schema : Schema) : List String :=
  fold (fun s => match s.refName with
    | some name => [name]
    | none => []) schema

/-- Every reference has a definition in the same tree (`refsResolved_iff`). -/
def refsResolved (schema : Schema) : Bool :=
  (refNames schema).all fun name => decide (name ∈ (refDefs schema).map Prod.fst)

/-- **Every reference resolves**: each `refName` in the tree is a key of the
hoisted `$defs`. -/
theorem refsResolved_iff (schema : Schema) :
    schema.refsResolved = true ↔
      ∀ name ∈ refNames schema, name ∈ (refDefs schema).map Prod.fst := by
  unfold refsResolved
  simp only [List.all_eq_true, decide_eq_true_eq]

end Schema

end Json
