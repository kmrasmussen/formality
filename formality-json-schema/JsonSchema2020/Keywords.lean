-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Schema.lean`), Copyright (c) 2026
Predictable Machines, MIT licence (LICENSE-MIT). Moved from `Lean.Json` onto
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import Rfc8259.Lexical
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema` — a JSON Schema, as a Lean value

The subset of JSON Schema 2020-12 the stack derives from its types and
validates against (README.md, "The dialect", has the keyword table). A schema
is a structure of keywords, not a JSON document: there is no way to write one
with a misspelt keyword or a keyword of the wrong type. `JsonSchema2020.Emit`
writes it as a 2020-12 document and `JsonSchema2020.Read` reads one, refusing
every keyword this structure has no field for, never ignoring it.

## What changed from the fork, in this file

* **`Kind.anyOf`, not `.oneOf`.** The fork validated "oneOf" as *any* branch
  matching (its own docstring said so) and published the keyword `oneOf`, whose
  2020-12 meaning is *exactly one*. For `Option Json.Raw` (`anyOf [{}, null]`)
  `null` matches both branches, so a standard validator refused what the
  server accepted. The keyword now names the rule that is enforced. A real
  `oneOf` (`Kind.oneOf`, exactly one) exists for schemas *received*; nothing
  derives it.
* **`additionalProperties`** is a field. The fork wrote `false` whenever
  `properties` was set, so an open-world opt-out had to be carried outside the
  schema (a marker string in `description`), there being no field for it
  upstream. Here it is the keyword itself, validated and published.
* **`Decimal`** (formality-rfc8259's exact number) replaces `Lean.JsonNumber`;
  the fields are the same, so every bound proof carried over by renaming.
-/

namespace Json

open Rfc8259 (Decimal)

/-- The instance type a schema constrains (2020-12 `"type"`), or a schema form
without one: `anyOf` (its alternatives are in `Schema.anyOf`) and `any` (no
constraint, the schema `{}`). -/
inductive Schema.Kind where
  | string | integer | number | boolean | array | object | anyOf | null | any
  /-- `oneOf` (2020-12 §10.2.1.3): exactly one alternative (`Schema.oneOf`).
  Never derived — the stack's own types mean `anyOf` — and read from a
  received schema. -/
  | oneOf
  deriving Repr, DecidableEq, Inhabited

/-- The value of 2020-12's keyword "type", for the kinds that have one.

`@[expose]`d: RFC data — 2020-12 §6.1.1's seven type names ARE the
standard's normative spelling, not an implementation of it; the reader's
`Kind.ofTypeName?_typeName?` and clients decide facts over it. -/
@[expose] def Schema.Kind.typeName? : Schema.Kind → Option String
  | .string  => some "string"
  | .integer => some "integer"
  | .number  => some "number"
  | .boolean => some "boolean"
  | .array   => some "array"
  | .object  => some "object"
  | .null    => some "null"
  | .anyOf | .oneOf | .any => none

/-- **A JSON Schema** (the 2020-12 subset of README.md, "The dialect").

Every field but `kind` is a keyword, absent by default. Which keywords mean
something for which kind is the validator's business (`Json.Schema.validate`);
an inapplicable keyword is ignored by validation, as 2020-12 ignores `minimum`
on a string. -/
structure Schema where
  /-- `"type"`, or the form `"anyOf"` / `{}`. -/
  kind : Schema.Kind
  /-- `properties`: the schema of each named member, in order. -/
  properties : Option (List (String × Schema)) := none
  /-- `additionalProperties`, as a boolean: may an object have a member that
  `properties` does not name? **`false` by default — the closed world**, which
  catches a misspelt member; `true` is the explicit, per-type opt-out
  (`@[open_world]`). Only consulted when `properties` is `some`. -/
  additionalProperties : Bool := false
  /-- `items`: the schema of every item (after the `prefixItems`). -/
  items : Option Schema := none
  /-- `prefixItems`: positional item schemas — the n-th item against the n-th schema. -/
  prefixItems : Option (List Schema) := none
  /-- `required`: member names an object must have. -/
  required : List String := []
  /-- `description`: prose, ignored by validation. -/
  description : Option String := none
  /-- `enum`, for strings only (the subset): the allowed values. -/
  enum : Option (List String) := none
  /-- `minimum` (inclusive). -/
  minimum : Option Decimal := none
  /-- `maximum` (inclusive). -/
  maximum : Option Decimal := none
  /-- `anyOf`: valid when at least one alternative is. -/
  anyOf : Option (List Schema) := none
  /-- `oneOf`: valid when exactly one alternative is (2020-12 §10.2.1.3).
  Consulted when `kind` is `.oneOf`; the emitter writes it last
  (`Keyword.emitOrder`), so no document emitted before it changed. -/
  oneOf : Option (List Schema) := none
  /-- `minLength`: a string has at least this many characters (Unicode
  scalar values, 2020-12 §6.3.2: "the number of characters … as defined by
  RFC 8259"; a Lean `String` holds scalar values, so `String.length`). -/
  minLength : Option Nat := none
  /-- `maxLength`: at most this many characters. -/
  maxLength : Option Nat := none
  /-- `minItems`: an array has at least this many items. -/
  minItems : Option Nat := none
  /-- `maxItems`: at most this many items. -/
  maxItems : Option Nat := none
  /-- The name under which this schema is hoisted to `$defs`, written as
  `{"$ref": "#/$defs/name"}` where it occurs. Serialisation only: the
  validator does not read it (`Schema.refsResolved_iff` says what is checked about it). -/
  refName : Option String := none
  -- Not `Repr`: Lean derives it for a nested structure as a `partial` def,
  -- an opaque constant in the trust surface (found by the trust-surface
  -- audit, 2026-11-12), and nothing needs it — a schema is read as its document,
  -- `toText`.
  deriving Inhabited

namespace Schema

theorem sizeOf_properties_lt (schema : Schema) (props : List (String × Schema))
    (h : schema.properties = some props) : sizeOf props < sizeOf schema := by
  cases schema with | mk => subst h; simp [Schema.mk.sizeOf_spec]; omega

theorem sizeOf_items_lt (schema : Schema) (itemSchema : Schema)
    (h : schema.items = some itemSchema) : sizeOf itemSchema < sizeOf schema := by
  cases schema with | mk => subst h; simp [Schema.mk.sizeOf_spec]; omega

theorem sizeOf_prefixItems_lt (schema : Schema) (schemas : List Schema)
    (h : schema.prefixItems = some schemas) : sizeOf schemas < sizeOf schema := by
  cases schema with | mk => subst h; simp [Schema.mk.sizeOf_spec]; omega

theorem sizeOf_anyOf_lt (schema : Schema) (schemas : List Schema)
    (h : schema.anyOf = some schemas) : sizeOf schemas < sizeOf schema := by
  cases schema with | mk => subst h; simp [Schema.mk.sizeOf_spec]; omega

theorem sizeOf_oneOf_lt (schema : Schema) (schemas : List Schema)
    (h : schema.oneOf = some schemas) : sizeOf schemas < sizeOf schema := by
  cases schema with | mk => subst h; simp [Schema.mk.sizeOf_spec]; omega

/-! ## Constructors

Each constructor is `@[expose]`d: it is a record literal of the schema
*value* — the document a server publishes is exactly these fields — so a
client may read a field off a constructed schema (`nat_minimum`:
`(schemaOf Nat).minimum = some ⟨0, 0⟩`), and a derived instance's schema is
compared with another by unfolding to the record. A constructor computes
nothing; hiding it would hide the value, not a procedure. -/

/-- An object with these members, these of them required, **closed**: a
member not named in `props` is refused.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def object (props : List (String × Schema)) (req : List String := []) : Schema :=
  { kind := .object, properties := some props, required := req }

/-- The same object, open: members not named in `props` are allowed (and
not validated): what `@[open_world]` derives.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def openObject (props : List (String × Schema)) (req : List String := []) : Schema :=
  { kind := .object, properties := some props, required := req, additionalProperties := true }

/-- A string, optionally one of `enum`.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def string (desc : Option String := none) (enum : Option (List String) := none) : Schema :=
  { kind := .string, description := desc, enum := enum }

/-- An integer (a number whose value is an integer: `1.0` is one, `1.5` is
not), within the bounds.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def integer (min : Option Decimal := none) (max : Option Decimal := none) : Schema :=
  { kind := .integer, minimum := min, maximum := max }

/-- A number within the bounds.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def number (min : Option Decimal := none) (max : Option Decimal := none) : Schema :=
  { kind := .number, minimum := min, maximum := max }

/-- `true` or `false`.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def boolean : Schema := { kind := .boolean }

/-- An array whose every item is an `itemSchema`.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def array (itemSchema : Schema) : Schema := { kind := .array, items := some itemSchema }

/-- `null`.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def null : Schema := { kind := .null }

/-- At least one of `schemas`. When `refName` is set it is hoisted to `$defs`
(recursive types).
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def anyOfSchemas (schemas : List Schema) (refName : Option String := none) : Schema :=
  { kind := .anyOf, anyOf := some schemas, refName := refName }

/-- Exactly one of `schemas` (2020-12 `oneOf`). No derived type uses it: a
derived union is `anyOf`, because `Option Json.Raw`'s `null` matches both of
its alternatives, and exactly-one would refuse `none`.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def oneOfSchemas (schemas : List Schema) : Schema :=
  { kind := .oneOf, oneOf := some schemas }

/-- Any JSON value (`{}`), or with `refName`, a reference to a hoisted
definition.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def any (refName : Option String := none) : Schema := { kind := .any, refName := refName }

/-- **The schema `false`**: no value validates (2020-12 §4.3.2). An `anyOf`
of no alternative — what the reader makes of the document `false`, and what
the emitter writes as `false` (an empty `anyOf` array is not a 2020-12
schema, §10.2.1.2).
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def nothing : Schema := anyOfSchemas []

/-- **A tuple of exactly these positions**: an array of `schemas.length`
items, the n-th validating against `schemas[n]`.

`prefixItems` alone does not say this: it checks the items that exist and
constrains neither end of the length (2020-12 §10.3.1.1). So the arity is
published as well, in keywords every 2020-12 validator reads: `minItems` and
`maxItems` equal to the length, and `items: false` (no item after the prefix;
`maxItems` already implies it, and a reader of the document need not work
that out). Until 2026-11 a tuple published `prefixItems` alone and relied on
this validator's reading of it as "at least this many", which no other
validator shares.
`@[expose]`d: a record literal of the schema value ("Constructors", above). -/
@[expose] def tuple (schemas : List Schema) : Schema :=
  { kind := .array, prefixItems := some schemas, items := some nothing,
    minItems := some schemas.length, maxItems := some schemas.length }

/-- **The node is an applicator of no alternative** — an `anyOf` or a `oneOf`
whose list is empty. No value validates against it
(`validateJson_isFalse`), so it is 2020-12's `false`, and the emitter writes
it as `false`: an empty `anyOf` or `oneOf` array is not a 2020-12 schema
(§10.2.1.2–3: "MUST be a non-empty array").

`@[expose]`d: a decidable specification — `validateJson_isFalse` and the
emitter's theorems are stated through it, so its body is its meaning, and a
client decides it on its own schema. -/
@[expose] def isFalse (s : Schema) : Bool :=
  match s.kind, s.anyOf, s.oneOf with
  | .anyOf, some [], _ => true
  | .oneOf, _, some [] => true
  | _, _, _ => false

/-! ## Walking the tree

`fold`, `foldProps` and `foldList` are `@[expose]`d: a statement combinator —
"at every node of the tree" is said through `fold`, so its equations are its
meaning, and a client proves such a statement by unfolding them (that no
node of an opened schema is closed, by `rw [Schema.fold]`). `refDefs`, `refNames` and `refsResolved` are procedures
built on it, hidden; `refsResolved_iff` says what `refsResolved` decides. -/

mutual
  /-- A fold over every schema in the tree: `f` at each node, then the
  `properties`, `items`, `prefixItems`, `anyOf` and `oneOf` subtrees, in that
  order. `@[expose]`d: a statement combinator ("Walking the tree"). -/
  @[expose] def fold {α : Type} (f : Schema → List α) (schema : Schema) : List α :=
    let self := f schema
    let fromProps := match _hp : schema.properties with
      | some props => foldProps f props
      | none => []
    let fromItems := match _hi : schema.items with
      | some itemSchema => fold f itemSchema
      | none => []
    let fromPrefixItems := match _hpi : schema.prefixItems with
      | some schemas => foldList f schemas
      | none => []
    let fromAnyOf := match _ho : schema.anyOf with
      | some schemas => foldList f schemas
      | none => []
    let fromOneOf := match _hx : schema.oneOf with
      | some schemas => foldList f schemas
      | none => []
    self ++ fromProps ++ fromItems ++ fromPrefixItems ++ fromAnyOf ++ fromOneOf
  termination_by sizeOf schema
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | exact sizeOf_properties_lt _ _ _hp
      | exact sizeOf_items_lt _ _ _hi
      | exact sizeOf_prefixItems_lt _ _ _hpi
      | exact sizeOf_anyOf_lt _ _ _ho
      | exact sizeOf_oneOf_lt _ _ _hx

  /-- `fold` over a `properties` list. `@[expose]`d with `fold`. -/
  @[expose] def foldProps {α : Type} (f : Schema → List α) (props : List (String × Schema)) : List α :=
    match props with
    | [] => []
    | (_, s) :: rest => fold f s ++ foldProps f rest
  termination_by sizeOf props
  decreasing_by all_goals simp_wf; omega

  /-- `fold` over a list of schemas. `@[expose]`d with `fold`. -/
  @[expose] def foldList {α : Type} (f : Schema → List α) (schemas : List Schema) : List α :=
    match schemas with
    | [] => []
    | s :: rest => fold f s ++ foldList f rest
  termination_by sizeOf schemas
  decreasing_by all_goals simp_wf; omega
end

/-- Every `(refName, definition)` in the tree: a definition is a node with both
a `refName` and `anyOf` alternatives (a recursive type's union). A reference
marker (`any (refName := some n)`) is not a definition. -/
def refDefs (schema : Schema) : List (String × Schema) :=
  fold (fun s => match s.refName, s.anyOf with
    | some name, some _ => [(name, s)]
    | _, _ => []) schema

/-- Every `refName` in the tree, definitions and references alike. -/
def refNames (schema : Schema) : List String :=
  fold (fun s => match s.refName with
    | some name => [name]
    | none => []) schema

/-- Every reference has a definition in the same tree, so the emitted
document's every `$ref` resolves inside its own `$defs` (`refsResolved_iff`). -/
def refsResolved (schema : Schema) : Bool :=
  (refNames schema).all fun name => decide (name ∈ (refDefs schema).map Prod.fst)

/-- **Every reference resolves**: when `refsResolved` holds, each `refName` in
the tree — each `$ref` the document (`Json.Schema.toValue`) contains — is a
key of the hoisted `$defs`. The specification of `refsResolved`, which with
`fold`, `refDefs` and `refNames` is a procedure and not exposed. -/
theorem refsResolved_iff (schema : Schema) :
    schema.refsResolved = true ↔
      ∀ name ∈ refNames schema, name ∈ (refDefs schema).map Prod.fst := by
  unfold refsResolved
  simp only [List.all_eq_true, decide_eq_true_eq]

end Schema

end Json
