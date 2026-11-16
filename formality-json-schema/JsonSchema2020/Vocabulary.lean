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
the reader accepts — and therefore the set it **refuses outside of**: a member
of a schema object whose name is not `Keyword.name k` for some `k : Keyword` is
refused by `Json.Schema.ofValue`, never ignored (`JsonSchema2020.ReadTheory`,
`ofValueWith_refuses_unknown`). One inductive, so the emitter and the reader name a
keyword by the same constructor, and a keyword's spelling is written once
(`Keyword.name`): neither side looks a keyword up by a string literal.

Each keyword has a **role**, which is what the reader does with it:

* `core` — `$schema` (the dialect, root only), `$defs` (root only), `$ref`
  (to `#/$defs/…`, resolved inside the document).
* `assertion` — validated: the keyword has a field of `Json.Schema` (or, for
  `const`, is read into one: `enum`) and `Json.Schema.validate` enforces it.
* `annotation` — 2020-12's meta-data vocabulary (§9: `title`, `description`,
  `default`, `deprecated`, `readOnly`, `writeOnly`, `examples`) and the core
  `$comment` (§8.3). They **assert nothing** in 2020-12 — "these keywords do
  not affect validation" (§9 preamble; §8.3: `$comment` "MUST NOT be used to
  convey … validation") — so accepting them changes no verdict. Their *values*
  are still checked against the meta-schema's types (a `title` is a string).

`unimplemented2020` lists the other 2020-12 keyword names, only to say *why*
one is refused: "not implemented" for a real keyword (`"pattern"`, `"allOf"`) and
"unknown" for a name 2020-12 does not define (`"definitions"`, `"x-foo"`).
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
  | minimum | maximum
  | minLength | maxLength | minItems | maxItems
  -- annotations (2020-12 §9, the meta-data vocabulary)
  | title | description | examples | default | deprecated | readOnly | writeOnly
  -- the format-annotation vocabulary (2020-12 §7.2.1): an annotation by default
  | format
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
  | minimum => "minimum" | maximum => "maximum"
  | minLength => "minLength" | maxLength => "maxLength"
  | minItems => "minItems" | maxItems => "maxItems"
  | title => "title" | description => "description" | examples => "examples"
  | default => "default" | deprecated => "deprecated"
  | readOnly => "readOnly" | writeOnly => "writeOnly"
  | format => "format"

/-- Every keyword, once. -/
def all : List Keyword :=
  [schema, defs, ref, comment, type, enum, const, properties, additionalProperties,
   required, items, prefixItems, anyOf, oneOf, minimum, maximum, minLength, maxLength,
   minItems, maxItems, title, description, examples, default, deprecated, readOnly,
   writeOnly, format]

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
  | schema | defs | ref => .core
  | comment | title | description | examples | default | deprecated | readOnly
  | writeOnly | format => .annotation
  | _ => .assertion

/-- **The order the emitter writes a schema's keywords in** (`JsonSchema2020.Emit`): the
order the package has always written, with the length and item-count bounds,
added with the reader, last — so every document emitted before them is
unchanged, byte for byte. -/
def emitOrder : List Keyword :=
  [type, description, properties, additionalProperties, required, items, prefixItems,
   enum, minimum, maximum, anyOf, minLength, maxLength, minItems, maxItems, oneOf]

theorem emitOrder_nodup : emitOrder.Nodup := by decide

end Keyword

/-- The 2020-12 keywords (core, applicator, unevaluated, validation,
format-annotation, content and meta-data vocabularies) that are **not** a
`Keyword`: refused as "not implemented", where a name outside 2020-12 is
refused as "unknown". Messages only — refusal does not depend on this list. -/
def unimplemented2020 : List String :=
  ["$id", "$anchor", "$dynamicRef", "$dynamicAnchor", "$vocabulary",
   "allOf", "not", "if", "then", "else", "dependentSchemas",
   "propertyNames", "patternProperties", "contains",
   "unevaluatedItems", "unevaluatedProperties",
   "multipleOf", "exclusiveMaximum", "exclusiveMinimum", "pattern", "uniqueItems",
   "maxContains", "minContains", "maxProperties", "minProperties", "dependentRequired",
   "contentEncoding", "contentMediaType", "contentSchema"]

namespace Kind

/-- The kind a `type` name denotes (2020-12 §6.1.1's seven). -/
def ofTypeName? : String → Option Schema.Kind
  | "string" => some .string
  | "integer" => some .integer
  | "number" => some .number
  | "boolean" => some .boolean
  | "array" => some .array
  | "object" => some .object
  | "null" => some .null
  | _ => none

/-- A `type` name the emitter writes reads back as its kind. -/
theorem ofTypeName?_typeName? {k : Schema.Kind} {t : String} (h : k.typeName? = some t) :
    ofTypeName? t = some k := by
  cases k <;> simp [Kind.typeName?] at h <;> subst h <;> rfl

/-- One kind per instance type, `integer` subsumed by `number`: what an
absent `type` admits, split so each part carries its own type's keywords. -/
def everyType : List Schema.Kind := [.string, .number, .boolean, .null, .array, .object]

end Kind

end Json.Schema
