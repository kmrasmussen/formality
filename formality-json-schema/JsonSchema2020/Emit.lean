-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Schema.lean`, the serializer, and
`JsonSchema/Correctness/Serialization.lean`), Copyright (c) 2026 Predictable
Machines, MIT licence (LICENSE-MIT). Emits formality-rfc8259's `JsonValue`; README.md,
"Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Vocabulary
public import Rfc8259.Value
public import Json.Error
-- RFC 6901 §6: a `$ref` is a pointer in a URI fragment.
public import Rfc6901
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Writing a schema as a 2020-12 document

`Schema.toValue` writes the keywords as a `JsonValue` object, in a fixed order
(`type`, `description`, `properties`, `additionalProperties`, `required`,
`items`, `prefixItems`, `enum`, `minimum`, `maximum`, `anyOf`, then the
bounds added with the reader, then `oneOf`, which only a schema built by
hand or read from a document carries). A node that admits nothing — an
`anyOf` or `oneOf` of no alternative (`Schema.isFalse`) — is written as the
boolean schema `false`, and a list of subschemas is written only when it is
non-empty (`schemaArray`): 2020-12 forbids an empty `prefixItems`, `anyOf` or
`oneOf` (`toValue_schemaArrays_nonempty`, `JsonSchema2020.ReadTheory`). Recursive
types' definitions are hoisted to a top-level `$defs`, and each occurrence is
`{"$ref": "#/$defs/Name"}`. No `$schema` is written: 2020-12 is the default
dialect where none is declared (MCP, "Schema dialect"), and the only one
emitted.

Changes from the fork: `additionalProperties` is the schema's own flag (the
fork always wrote `false`, so a client had to rewrite the emitted JSON after
the fact for an open type); `anyOf` is written as `anyOf` (the fork wrote `oneOf` for
what it validated as any-of); numbers are `Decimal`s.

The members are written by one function, `emitMembers`: each `Keyword` of
`Keyword.emitOrder` with a value (`keywordValue`) becomes one member, spelt
by `Keyword.name`. The reader (`JsonSchema2020.Read`) classifies a document's
members by the same `Keyword`, which is what makes `ofValue (toValue s) = .ok s`
(`JsonSchema2020.ReadTheory`) a lemma about one list rather than about two
spellings.

A `$ref` is a URI-reference (2020-12 §8.2.3.1), and `#/$defs/<name>` is the
RFC 6901 pointer `/$defs/<name>` in its URI fragment representation (RFC 6901
§6): the name escaped as a reference token (`~` as `~0`, `/` as `~1`), then
the pointer's UTF-8 octets percent-encoded wherever RFC 3986's `Rfc3986.Grammar.fragment` rule
does not admit the character (a space as `%20`, `%` as `%25`, a non-ASCII
letter as its octets). formality-rfc6901's `Rfc6901.Pointer.toFragment`
writes it, and the reader reads it back with `Rfc6901.Pointer.ofFragment`
(`refDefinition_refTarget`, `JsonSchema2020.ReadTheory`). The fork wrote the name
raw; until 2026-11 this package escaped it as a token but did not
percent-encode it, so a name holding a space or a non-ASCII letter produced a
`$ref` that is not a URI-reference at all.

`refsResolved_iff` (beside `refsResolved`, `JsonSchema2020.Keywords`) is the
fork's allRefsResolved: the decidable check that every `$ref` the document
will contain has its `$defs` entry.
-/

namespace Json.Schema

open Rfc8259 (JsonValue)

/-- A count (`minLength`, …) as a JSON number: the integer itself. -/
def natValue (n : Nat) : JsonValue := .num ⟨n, 0⟩

/-- A schema's subschemas, already written: the values of `properties`,
`items`, `prefixItems`, `anyOf` and `oneOf`. -/
structure Written where
  properties : Option (List (String × JsonValue)) := none
  items : Option JsonValue := none
  prefixItems : Option (List JsonValue) := none
  anyOf : Option (List JsonValue) := none
  oneOf : Option (List JsonValue) := none

/-- A list of subschemas as the value of `prefixItems`, `anyOf` or `oneOf`:
2020-12's `schemaArray` (core meta-schema, `minItems: 1`), so an empty list
writes no member. For `prefixItems` that is exact ("Omitting this keyword has
the same assertion behavior as an empty array", §10.3.1.1); for `anyOf` and
`oneOf` the node that holds an empty list as its applicator is written as
`false` instead (`Schema.isFalse`, `toValueCore`), and on a node of another
kind the validator does not read them. `schemaArray_ne_nil` is the rule. -/
def schemaArray : List JsonValue → Option JsonValue
  | [] => none
  | v :: vs => some (.arr (v :: vs))

/-- **What the emitter writes for a list of subschemas is a non-empty
array** — never `[]`, which 2020-12 forbids for `prefixItems` (§10.3.1.1),
`anyOf` (§10.2.1.2) and `oneOf` (§10.2.1.3). -/
theorem schemaArray_ne_nil {l : List JsonValue} {v : JsonValue} (h : schemaArray l = some v) :
    ∃ x xs, v = .arr (x :: xs) := by
  cases l with
  | nil => cases h
  | cons x xs => cases h; exact ⟨x, xs, rfl⟩

/-- **The value `schema` writes for keyword `k`**, `none` when it writes no
member for it. `w` holds the subschemas, written. Only the keywords of
`Keyword.emitOrder` have one. -/
def keywordValue (schema : Schema) (w : Written) : Keyword → Option JsonValue
  | .type => schema.kind.typeName?.map .str
  | .description => schema.description.map .str
  | .properties => w.properties.map .obj
  -- written with `properties`, never alone: the field is consulted only then
  | .additionalProperties => w.properties.map fun _ => .bool schema.additionalProperties
  | .required => if schema.required.isEmpty then none else some (.arr (schema.required.map .str))
  | .items => w.items
  | .prefixItems => w.prefixItems.bind schemaArray
  | .enum => schema.enum.map fun vals => .arr (vals.map .str)
  | .minimum => schema.minimum.map .num
  | .maximum => schema.maximum.map .num
  | .anyOf => w.anyOf.bind schemaArray
  | .oneOf => w.oneOf.bind schemaArray
  | .minLength => schema.minLength.map natValue
  | .maxLength => schema.maxLength.map natValue
  | .minItems => schema.minItems.map natValue
  | .maxItems => schema.maxItems.map natValue
  | _ => none

/-- **The members of a schema object**: one per keyword of `Keyword.emitOrder` that
has a value, in that order, named by `Keyword.name`. -/
def emitMembers (schema : Schema) (w : Written) : List (String × JsonValue) :=
  Keyword.emitOrder.filterMap fun k => (keywordValue schema w k).map (k.name, ·)

/-- The pointer to a hoisted definition: `/$defs/<name>`. -/
def refPointer (name : String) : Rfc6901.Pointer := ⟨[Keyword.defs.name, name]⟩

/-- `#/$defs/<name>`: the pointer to a hoisted definition, as a URI fragment
(RFC 6901 §6). -/
def refTarget (name : String) : String := "#" ++ (refPointer name).toFragment

/-- The `$ref` member pointing at a hoisted definition. -/
def refMember (name : String) : String × JsonValue := (Keyword.ref.name, .str (refTarget name))

mutual
  /-- The keywords of `schema`, with recursive definitions referenced, not
  inlined. Use `toValue`. -/
  def toValueCore (schema : Schema) : JsonValue :=
    match schema.refName with
    | some name => .obj [refMember name]
    | none =>
    -- an applicator of no alternative admits nothing: 2020-12's `false`
    if schema.isFalse then .bool false else
    .obj (emitMembers schema
      { properties := match _hp : schema.properties with
          | some props => some (toValueProps props)
          | none => none
        items := match _hi : schema.items with
          | some itemSchema => some (toValueCore itemSchema)
          | none => none
        prefixItems := match _hpi : schema.prefixItems with
          | some schemas => some (toValueList schemas)
          | none => none
        anyOf := match _ho : schema.anyOf with
          | some schemas => some (toValueList schemas)
          | none => none
        oneOf := match _hx : schema.oneOf with
          | some schemas => some (toValueList schemas)
          | none => none })
  termination_by sizeOf schema
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | exact Schema.sizeOf_properties_lt _ _ _hp
      | exact Schema.sizeOf_items_lt _ _ _hi
      | exact Schema.sizeOf_prefixItems_lt _ _ _hpi
      | exact Schema.sizeOf_anyOf_lt _ _ _ho
      | exact Schema.sizeOf_oneOf_lt _ _ _hx

  /-- `toValueCore` over `properties`. -/
  def toValueProps (props : List (String × Schema)) : List (String × JsonValue) :=
    match props with
    | [] => []
    | (name, s) :: rest => (name, toValueCore s) :: toValueProps rest
  termination_by sizeOf props
  decreasing_by all_goals simp_wf; omega

  /-- `toValueCore` over a list of schemas. -/
  def toValueList (schemas : List Schema) : List JsonValue :=
    match schemas with
    | [] => []
    | s :: rest => toValueCore s :: toValueList rest
  termination_by sizeOf schemas
  decreasing_by all_goals simp_wf; omega
end

/-- The first entry of each key, in order. -/
def dedupByKey {α : Type} (pairs : List (String × α)) : List (String × α) :=
  pairs.foldl (fun acc (k, v) =>
    if acc.any (fun (k', _) => k' == k) then acc else acc ++ [(k, v)]) []

/-- **The schema as a 2020-12 document.** Recursive definitions anywhere in the
tree are hoisted to a top-level `$defs`. -/
def toValue (schema : Schema) : JsonValue :=
  let defs := dedupByKey (Schema.refDefs schema)
  if defs.isEmpty then
    toValueCore schema
  else
    let defsValue := JsonValue.obj (defs.map fun (name, s) =>
      -- the definition's own body, not a reference to itself
      (name, toValueCore { s with refName := none }))
    match schema.refName with
    | some name => .obj [(Keyword.defs.name, defsValue), refMember name]
    | none =>
      match toValueCore schema with
      | .obj kvs => .obj ((Keyword.defs.name, defsValue) :: kvs)
      -- `false` (`Schema.isFalse`): the validator reads none of the node's
      -- subschemas, so no definition hoisted from them is needed
      | other => other

/-- The document as text: `toValue`, printed by formality-rfc8259's printer
(whose round trip is `JsonValue.parse_print`). A schema deeper than the
printer's depth bound (`defaultMaxDepth`, 512) prints as `null`. -/
def toText (schema : Schema) : String := (toValue schema).printD

end Json.Schema
