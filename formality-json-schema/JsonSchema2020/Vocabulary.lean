-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Keywords
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# The vocabulary: which 2020-12 keywords this package understands

`Json.Schema.Keyword` is the closed set of keyword names the emitter writes and
the reader reads. One inductive, so the emitter and the reader name a keyword
by the same constructor, and a keyword's spelling is written once
(`Keyword.name`): neither side looks a keyword up by a string literal.

Each keyword has a **role**, which is what the reader does with it:

* `core` — `$schema` (the dialect, root only), `$defs` and its older
  spelling `definitions` (root only), `$ref` (to `#/$defs/…` or
  `#/definitions/…`, resolved inside the document).
* `assertion` — validated: the keyword has a field of `Json.Schema` (or, for
  `const`, is read into one: `enum`) and `Json.Schema.validate` enforces it.
* `annotation` — 2020-12's meta-data vocabulary (§9: `title`, `description`,
  `default`, `deprecated`, `readOnly`, `writeOnly`, `examples`) and the core
  `$comment` (§8.3), the format-annotation vocabulary's `format` (§7.2.1)
  and the content vocabulary (Validation §8: `contentEncoding`,
  `contentMediaType`, `contentSchema`). They **assert nothing** in 2020-12 — "these keywords do
  not affect validation" (§9 preamble; §8.3: `$comment` "MUST NOT be used to
  convey … validation") — so accepting them changes no verdict. Their *values*
  are still checked against the meta-schema's types (a `title` is a string).

**A member name that is not a `Keyword` is one of two things**, and the reader
treats them oppositely:

* **Known, not implemented** (`unimplemented2020`): a keyword 2020-12 defines
  (`"pattern"`, `"allOf"`, `"if"`, `"$dynamicRef"`, …). We know what it means
  and cannot honour it, so a document holding one is **refused**
  (`ofValueWith_refuses_unimplemented`), never read as if it were absent:
  `{"type":"string","pattern":"^[a-z]+$"}` read without its `pattern` admits
  every string.
* **Unknown** (anything else: `"x-vendor"`, `"maxDepth"`): no 2020-12
  vocabulary defines it, so it asserts nothing in 2020-12 either, and the
  reader treats it **as an annotation**, as §6.5 says an implementation SHOULD
  ("treat keywords they do not support as annotations"). The document reads as
  it would without the member (`ofValueWith_unknown_annotation`).
-/

namespace Json.Schema

/-- **The keywords this package understands.** -/
inductive Keyword where
  -- core (2020-12 §8)
  | schema | defs | ref | comment
  -- assertions and applicators: validated
  | type | enum | const
  | properties | additionalProperties | required
  | items | prefixItems | anyOf | oneOf
  -- the applicators added with the 2020-12-shaped schema type
  | allOf | not | «if» | «then» | «else»
  | minimum | maximum
  | minLength | maxLength | minItems | maxItems
  -- Validation §6.2 and §6.5
  | multipleOf | exclusiveMinimum | exclusiveMaximum
  | minProperties | maxProperties | dependentRequired
  -- annotations (2020-12 §9, the meta-data vocabulary)
  | title | description | examples | default | deprecated | readOnly | writeOnly
  -- the format-annotation vocabulary (2020-12 §7.2.1): an annotation by default
  | format
  -- the content vocabulary (Validation §8): annotations, "They do not function
  -- as validation assertions"
  | contentEncoding | contentMediaType | contentSchema
  -- the default meta-schema's `definitions`, read as `$defs` (Validation
  -- Appendix A: "implementations SHOULD assume that \"$defs\" and
  -- \"definitions\" have the same behavior")
  | definitions
  deriving DecidableEq, Repr

namespace Keyword

/-- The keyword's spelling in a document. The only place it is written.

`@[expose]`d: RFC data — the spellings are 2020-12's normative keyword names,
and a client names a keyword through them (an OpenAPI generator, an MCP
client's schema writer: `Keyword.name` of `Keyword.properties`), deciding the
literal. -/
@[expose] def name : Keyword → String
  | schema => "$schema" | defs => "$defs" | ref => "$ref" | comment => "$comment"
  | type => "type" | enum => "enum" | const => "const"
  | properties => "properties" | additionalProperties => "additionalProperties"
  | required => "required"
  | items => "items" | prefixItems => "prefixItems" | anyOf => "anyOf"
  | oneOf => "oneOf"
  | allOf => "allOf" | not => "not" | «if» => "if" | «then» => "then" | «else» => "else"
  | minimum => "minimum" | maximum => "maximum"
  | minLength => "minLength" | maxLength => "maxLength"
  | minItems => "minItems" | maxItems => "maxItems"
  | multipleOf => "multipleOf" | exclusiveMinimum => "exclusiveMinimum"
  | exclusiveMaximum => "exclusiveMaximum" | minProperties => "minProperties"
  | maxProperties => "maxProperties" | dependentRequired => "dependentRequired"
  | title => "title" | description => "description" | examples => "examples"
  | default => "default" | deprecated => "deprecated"
  | readOnly => "readOnly" | writeOnly => "writeOnly"
  | format => "format"
  | contentEncoding => "contentEncoding" | contentMediaType => "contentMediaType"
  | contentSchema => "contentSchema"
  | definitions => "definitions"

/-- Every keyword, once. -/
def all : List Keyword :=
  [schema, defs, ref, comment, type, enum, const, properties, additionalProperties,
   required, items, prefixItems, anyOf, oneOf, allOf, not, «if», «then», «else», minimum,
   maximum, minLength, maxLength,
   minItems, maxItems, multipleOf, exclusiveMinimum, exclusiveMaximum, minProperties,
   maxProperties, dependentRequired, title, description, examples, default, deprecated,
   readOnly, writeOnly, format, contentEncoding, contentMediaType, contentSchema, definitions]

theorem mem_all (k : Keyword) : k ∈ all := by cases k <;> decide

/-- The spellings are distinct, so a name denotes at most one keyword. -/
theorem names_nodup : (all.map name).Nodup := by decide

/-- The keyword a member name denotes, if this package understands it. -/
def ofName? (n : String) : Option Keyword := all.find? (·.name == n)

/-- **A keyword's own name reads back as it.** -/
theorem ofName?_name (k : Keyword) : ofName? k.name = some k := by
  cases k <;> decide

/-- What `ofName?` returns is spelt as the name it was given. -/
theorem name_of_ofName? {n : String} {k : Keyword} (h : ofName? n = some k) : k.name = n := by
  have := List.find?_some h
  simpa using this

/-- What the reader does with a keyword (the module docstring). -/
inductive Role where
  | core | assertion | annotation
  deriving DecidableEq, Repr

/-- Each keyword's role. -/
def role : Keyword → Role
  | schema | defs | ref | definitions => .core
  | comment | title | description | examples | default | deprecated | readOnly
  | writeOnly | format | contentEncoding | contentMediaType | contentSchema => .annotation
  | _ => .assertion

/-- **The order the emitter writes a schema's keywords in** (`JsonSchema2020.Emit`): the
order the package has always written, with the length and item-count bounds,
added with the reader, then the numeric and object-count keywords, last — so
every document emitted before them is unchanged, byte for byte. -/
def emitOrder : List Keyword :=
  [type, description, properties, additionalProperties, required, items, prefixItems,
   enum, minimum, maximum, anyOf, minLength, maxLength, minItems, maxItems, oneOf,
   multipleOf, exclusiveMinimum, exclusiveMaximum, minProperties, maxProperties,
   dependentRequired, const, allOf, not, «if», «then», «else»]

theorem emitOrder_nodup : emitOrder.Nodup := by decide

end Keyword

/-- **The keywords 2020-12 defines that this package does not implement**: a
member of a schema object named by one is refused ("not implemented"), at
every schema position (`ofValueWith_refuses_unimplemented`). A name in
neither this list nor `Keyword` is unknown to 2020-12, and read as an
annotation (§6.5).

The list is every keyword of 2020-12's seven vocabularies (Core §8,
Applicator §10, Unevaluated §11; Validation §6, Format-Annotation §7.2.1,
Content §8, Meta-Data §9 of the validation document) that is not a `Keyword`,
and three more: `"dependencies"`, `"$recursiveAnchor"` and `"$recursiveRef"`.
No vocabulary defines those three; the 2020-12 dialect meta-schema
(`https://json-schema.org/draft/2020-12/schema`) still lists them as
deprecated properties, with their earlier drafts' meanings (`"dependencies"`
split into `"dependentSchemas"` and `"dependentRequired"`). A document
carrying one was written to the older meaning — `"dependencies"` is an
assertion there — so it is refused with them, never read as an annotation.
(The meta-schema's fourth, `"definitions"`, is a `Keyword`: read as `$defs`,
as Validation Appendix A recommends.)

`unimplemented2020_not_keyword`: no name here is a `Keyword`. -/
def unimplemented2020 : List String :=
  ["$id", "$anchor", "$dynamicRef", "$dynamicAnchor", "$vocabulary",
   "dependentSchemas",
   "propertyNames", "patternProperties", "contains",
   "unevaluatedItems", "unevaluatedProperties",
   "pattern", "uniqueItems", "maxContains", "minContains",
   -- the dialect meta-schema's deprecated properties (above)
   "dependencies", "$recursiveAnchor", "$recursiveRef"]

/-- No known-but-unimplemented name is a `Keyword`: the two lists are
disjoint, so a member name is a keyword, known and unimplemented, or unknown —
exactly one. -/
theorem unimplemented2020_not_keyword {n : String} (h : n ∈ unimplemented2020) :
    Keyword.ofName? n = none := by
  simp only [unimplemented2020, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> decide

theorem unimplemented2020_nodup : unimplemented2020.Nodup := by decide

namespace InstanceType

/-- The instance type a `type` name denotes (Validation §6.1.1's seven). -/
def ofName? : String → Option InstanceType
  | "string" => some .string
  | "integer" => some .integer
  | "number" => some .number
  | "boolean" => some .boolean
  | "array" => some .array
  | "object" => some .object
  | "null" => some .null
  | _ => none

/-- A type's name reads back as the type. -/
theorem ofName?_name (t : InstanceType) : ofName? t.name = some t := by
  cases t <;> rfl

end InstanceType

end Json.Schema
