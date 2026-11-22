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
-- `jsonText`: `toText` prints at any depth, never `null`.
public import Rfc8259.JsonText
-- `import all`: `refsCoherent_of_fold` reasons about `refNames`, `refDefs` and
-- `refsResolved`, whose bodies a client does not see.
import all JsonSchema2020.Keywords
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
(`Keyword.emitOrder`: the order the package has always written, every
keyword added since written after the ones before it, so a document emitted
before an addition is unchanged byte for byte). The schema `false` (`Schema.nothing`,
recognised by `Schema.isNothing`) is written as the boolean schema `false`, and a list of subschemas is written only when it is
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

/-- A schema's subschemas, already written. -/
structure Written where
  properties : List (String × JsonValue) := []
  items : Option JsonValue := none
  prefixItems : List JsonValue := []
  additionalProperties : Option JsonValue := none
  allOf : List JsonValue := []
  anyOf : List JsonValue := []
  oneOf : List JsonValue := []
  not : Option JsonValue := none
  «if» : Option JsonValue := none
  «then» : Option JsonValue := none
  «else» : Option JsonValue := none

/-- A list of subschemas as the value of `prefixItems`, `allOf`, `anyOf` or
`oneOf`: 2020-12's `schemaArray` (core meta-schema, `minItems: 1`). The empty
list is the keyword absent (`JsonSchema2020.Keywords`, "Absent and empty
coincide"), so it writes no member. -/
def schemaArray : List JsonValue → Option JsonValue
  | [] => none
  | v :: vs => some (.arr (v :: vs))

/-- **What the emitter writes for a list of subschemas is a non-empty
array** — never `[]`, which 2020-12 forbids for `prefixItems` (§10.3.1.1),
`allOf`, `anyOf` and `oneOf` (§10.2.1). -/
theorem schemaArray_ne_nil {l : List JsonValue} {v : JsonValue} (h : schemaArray l = some v) :
    ∃ x xs, v = .arr (x :: xs) := by
  cases l with
  | nil => cases h
  | cons x xs => cases h; exact ⟨x, xs, rfl⟩

/-- `type`: one name, or an array of them. -/
def typeValue : List InstanceType → Option JsonValue
  | [] => none
  | [t] => some (.str t.name)
  | ts => some (.arr (ts.map (.str ·.name)))

/-- `dependentRequired`'s value: an object whose every member is an array of
names (Validation §6.5.4). -/
def dependentRequiredValue (deps : List (String × List String)) : JsonValue :=
  .obj (deps.map fun (k, fs) => (k, .arr (fs.map .str)))

/-- **The value `schema` writes for keyword `k`**, `none` when it writes no
member for it. `w` holds the subschemas, written. -/
def keywordValue (schema : Schema) (w : Written) : Keyword → Option JsonValue
  | .type => typeValue schema.type
  | .description => schema.description.map .str
  | .properties => if w.properties.isEmpty then none else some (.obj w.properties)
  | .additionalProperties => w.additionalProperties
  | .required => if schema.required.isEmpty then none else some (.arr (schema.required.map .str))
  | .items => w.items
  | .prefixItems => schemaArray w.prefixItems
  | .enum => schema.enum.map .arr
  | .const => schema.const
  | .minimum => schema.minimum.map .num
  | .maximum => schema.maximum.map .num
  | .anyOf => schemaArray w.anyOf
  | .oneOf => schemaArray w.oneOf
  | .allOf => schemaArray w.allOf
  | .not => w.not
  | .«if» => w.«if»
  | .«then» => w.«then»
  | .«else» => w.«else»
  | .minLength => schema.minLength.map natValue
  | .maxLength => schema.maxLength.map natValue
  | .minItems => schema.minItems.map natValue
  | .maxItems => schema.maxItems.map natValue
  | .multipleOf => schema.multipleOf.map .num
  | .exclusiveMinimum => schema.exclusiveMinimum.map .num
  | .exclusiveMaximum => schema.exclusiveMaximum.map .num
  | .minProperties => schema.minProperties.map natValue
  | .maxProperties => schema.maxProperties.map natValue
  | .dependentRequired =>
    if schema.dependentRequired.isEmpty then none
    else some (dependentRequiredValue schema.dependentRequired)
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
  inlined; `Schema.nothing` as `false`. Use `toValue`. -/
  def toValueCore (schema : Schema) : JsonValue :=
    match schema.refName with
    | some name => .obj [refMember name]
    | none =>
    if schema.isNothing then .bool false else
    .obj (emitMembers schema
      { properties := toValueProps schema.properties
        items := toValueBool schema.items
        prefixItems := toValueList schema.prefixItems
        additionalProperties := toValueBool schema.additionalProperties
        allOf := toValueList schema.allOf
        anyOf := toValueList schema.anyOf
        oneOf := toValueList schema.oneOf
        not := toValueOpt schema.not
        «if» := toValueOpt schema.«if»
        «then» := toValueOpt schema.«then»
        «else» := toValueOpt schema.«else» })
  termination_by (sizeOf schema, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (have := Schema.sizeOf_properties_lt schema; omega)
      | (have := Schema.sizeOf_prefixItems_lt schema; omega)
      | (have := Schema.sizeOf_allOf_lt schema; omega)
      | (have := Schema.sizeOf_anyOf_lt schema; omega)
      | (have := Schema.sizeOf_oneOf_lt schema; omega)
      | (cases schema; simp; omega)

  /-- An optional subschema, written. -/
  def toValueOpt (o : Option Schema) : Option JsonValue :=
    match o with
    | some s => some (toValueCore s)
    | none => none
  termination_by (sizeOf o, 0)
  decreasing_by all_goals simp_wf; omega

  /-- An optional subschema of `items` or `additionalProperties`, written,
  the empty schema as `true` (and `false` as `false`, by `toValueCore`): the
  form these two keywords are conventionally published in. -/
  def toValueBool (o : Option Schema) : Option JsonValue :=
    match o with
    | some s => some (if s.isEmpty then .bool true else toValueCore s)
    | none => none
  termination_by (sizeOf o, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `toValueCore` over `properties`. -/
  def toValueProps (props : List (String × Schema)) : List (String × JsonValue) :=
    match props with
    | [] => []
    | (name, s) :: rest => (name, toValueCore s) :: toValueProps rest
  termination_by (sizeOf props, 0)
  decreasing_by all_goals simp_wf; omega

  /-- `toValueCore` over a list of schemas. -/
  def toValueList (schemas : List Schema) : List JsonValue :=
    match schemas with
    | [] => []
    | s :: rest => toValueCore s :: toValueList rest
  termination_by (sizeOf schemas, 0)
  decreasing_by all_goals simp_wf; omega
end

/-- The first entry of each key, in order. -/
def dedupByKey {α : Type} (pairs : List (String × α)) : List (String × α) :=
  pairs.foldl (fun acc (k, v) =>
    if acc.any (fun (k', _) => k' == k) then acc else acc ++ [(k, v)]) []

/-- The schema written with its definitions hoisted: every node with a
`refName` written as a `$ref`, the first definition of each name under a
top-level `$defs`. Faithful exactly when the hints are coherent
(`refsCoherent`); `toValue` calls it only then. -/
def toValueHoisted (schema : Schema) : JsonValue :=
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
      -- `false`: no subschema of it is read, so no definition is needed
      | other => other

/-- Every definition in the tree, as `toValueHoisted` would write its body. -/
def defBodies (schema : Schema) : List (String × JsonValue) :=
  (Schema.refDefs schema).map fun (name, s) => (name, toValueCore { s with refName := none })

/-- A reference node — a `refName` and no `anyOf` — carries no other keyword:
the emitter writes it as `{"$ref": …}` alone, so any other keyword would be
dropped. -/
def refNodesBare (schema : Schema) : Bool :=
  (Schema.fold (fun n => match n.refName, n.anyOf with
    | some _, [] => [({ n with refName := none } : Schema).isEmpty]
    | _, _ => []) schema).all id

/-- **The `refName` hints describe one set of definitions**, so writing every
hinted node as a `$ref` keeps the schema's meaning:

* every reference has a definition (`refsResolved`) — else the document has
  a `$ref` that resolves to nothing (Core §8.2.3.1);
* every definition of a name writes the same body — else `$defs` keeps the
  first and a `$ref` meant for another applies the wrong schema;
* a reference node holds nothing but its name — else its keywords are
  dropped. -/
def refsCoherent (schema : Schema) : Bool :=
  schema.refsResolved && refNodesBare schema &&
    (defBodies schema).all fun (name, body) => (defBodies schema).lookup name == some body

/-- **The schema as a 2020-12 document.** Recursive definitions anywhere in the
tree are hoisted to a top-level `$defs` — when the `refName` hints are
coherent (`refsCoherent`). When they are not (a reference without a
definition, two different definitions under one name, a reference node with
keywords of its own) the hints are dropped (`Schema.eraseRefs`) and every
subschema is written in place: the document then says what `validate` checks,
which never reads a `refName`, rather than something else
(`toValue_hoists_coherent`). -/
def toValue (schema : Schema) : JsonValue :=
  toValueHoisted (if schema.refsCoherent then schema else schema.eraseRefs)

/-- A schema with no `refName` anywhere is coherent. -/
theorem refsCoherent_of_fold {s : Schema}
    (h : ∀ {α : Type} (f : Schema → List α), (∀ n, n.refName = none → f n = []) →
      Schema.fold f s = []) : s.refsCoherent = true := by
  have hn : Schema.refNames s = [] := h _ fun n hn => by simp [hn]
  have hd : Schema.refDefs s = [] := h _ fun n hn => by simp [hn]
  have hb : Schema.fold (fun n => match n.refName, n.anyOf with
      | some _, [] => [({ n with refName := none } : Schema).isEmpty]
      | _, _ => []) s = [] := h _ fun n hn => by simp [hn]
  simp [refsCoherent, Schema.refsResolved, refNodesBare, defBodies, hn, hd, hb]

/-- An erased schema is coherent. -/
theorem refsCoherent_eraseRefs (s : Schema) : s.eraseRefs.refsCoherent = true :=
  refsCoherent_of_fold fun f hf => Schema.fold_eraseRefs f hf s

/-- **Regression theorem: the emitter hoists only from coherent
hints.** Whatever `toValue` writes is `toValueHoisted` of a schema whose
references all resolve, whose definitions agree per name and whose reference
nodes are bare — never the first of two different definitions, never a
dangling `$ref`. -/
theorem toValue_hoists_coherent (s : Schema) :
    ∃ s', s'.refsCoherent = true ∧ toValue s = toValueHoisted s' := by
  unfold toValue
  split
  · exact ⟨s, by assumption, rfl⟩
  · exact ⟨s.eraseRefs, refsCoherent_eraseRefs s, rfl⟩

/-- The document as text: `toValue`, printed by formality-rfc8259's printer —
at the document's own depth when it nests deeper than the printer's default
bound (512), never as `null` (`Rfc8259.jsonText`). Our own
reader refuses a document that deep (`Bounds`), but it is still this schema's
text, and `null` is not a schema (Core §4.3.1). -/
def toText (schema : Schema) : String := Rfc8259.jsonText (toValue schema)

/-- **Regression theorem: `toText` is the printer's text** — at
the default bound or at the document's own depth, never a substitute. -/
theorem toText_printed (schema : Schema) :
    JsonValue.print? (JsonValue.depth (toValue schema)) (toValue schema) = some (toText schema) ∨
      JsonValue.print (toValue schema) = some (toText schema) :=
  Rfc8259.jsonText_print? _

end Json.Schema
