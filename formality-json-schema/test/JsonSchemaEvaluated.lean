-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import JsonSchema2020
import Spec

-- PLAIN, not a `module`: these facts are the kernel EVALUATING the reader on
-- closed documents — leaf examples nothing cites — so they need its body and
-- the bodies it runs on, formality-parse's repeat detector among them, which no
-- client sees (README.md, "What is exposed, and why"). A plain file imports
-- every body; no module may import it, so it is a library of its own, built by
-- default, and `JsonSchemaTest` — whose derived instances must see only what a
-- client sees — does not import it. Nothing here runs: the run-time witness
-- (`#lean_free_at_runtime`) is `JsonSchemaTest`'s.

/-!
# The reader, evaluated by the kernel

`unimplementedKeywordSpec` and `unknownAnnotationSpec` (their counters'
verdicts are computed) and the reader's 2020-12 meanings, each a closed
document read by `decide`.
-/

open Json Json.Schema
open Rfc8259 (JsonValue Decimal)

namespace JsonSchemaTest

/-! ## The two kinds of name that are not a `Keyword`

A keyword 2020-12 defines and this package does not implement is refused
(`unimplementedKeywordSpec`); a name no 2020-12 vocabulary defines is an
annotation (`unknownAnnotationSpec`). Each property refutes the reader that
gets its case wrong in the plausible direction. -/

/-- A reader: a schema document to a schema. -/
abbrev Reader := JsonValue → Except SchemaError Schema

/-- An object schema naming a keyword 2020-12 defines and this package does
not implement is refused. -/
def RefusesUnimplemented (R : Reader) : Prop :=
  ∀ (ms : List (String × JsonValue)) (k : String) (x : JsonValue),
    (k, x) ∈ ms → k ∈ unimplemented2020 → ∃ e, R (.obj ms) = .error e

/-- **2020-12 §6.5's advice, applied to every name a partial validator does
not implement**: dropped ("SHOULD … treat as annotations"), and the rest read.
Right for a validator implementing the whole vocabulary; for this one, a
`pattern` it cannot check silently disappears. -/
def lenientReader : Reader := fun v =>
  match v with
  | .obj ms => ofValue (.obj (ms.filter fun (k, _) => (Keyword.ofName? k).isSome))
  | v => ofValue v

/-- A string schema with a `pattern`. -/
def patterned : List (String × JsonValue) := [("type", .str "string"), ("pattern", .str "^[a-z]+$")]

/-- The lenient reader reads it — as every string. Kernel-checked. -/
theorem lenient_reads_patterned : (lenientReader (.obj patterned)).toBool = true := by decide

/-- **"Refused, never ignored", with teeth**, for the keywords we know the
meaning of and cannot honour. -/
def unimplementedKeywordSpec : Formality.Spec Reader where
  prop := RefusesUnimplemented
  impl := ofValue
  satisfies := fun _ _ _ hm hu => ofValueWith_refuses_unimplemented {} (.root (.refl _)) hm hu
  counter := lenientReader
  rejects := fun h => by
    obtain ⟨e, he⟩ := h patterned "pattern" (.str "^[a-z]+$") (by decide) (by decide)
    have := lenient_reads_patterned
    rw [he] at this
    cases this

/-- A member no 2020-12 vocabulary defines changes nothing: the object reads
as it does without it (2020-12 §6.5). -/
def AnnotatesUnknown (R : Reader) : Prop :=
  ∀ (ms₁ ms₂ : List (String × JsonValue)) (n : String) (v : JsonValue),
    Keyword.ofName? n = none → n ∉ unimplemented2020 →
      R (.obj (ms₁ ++ (n, v) :: ms₂)) = R (.obj (ms₁ ++ ms₂))

/-- **The reader this package had until 2026-11**: every name that is not a
`Keyword` refuses the document, the unknown with the unimplemented — so a
tool schema carrying a vendor extension (`"x-vendor"`) was refused whole. -/
def strictReader : Reader := fun v =>
  match v with
  | .obj ms =>
    match ms.find? (fun (k, _) => (Keyword.ofName? k).isNone) with
    | some (k, _) => .error { reason := .unimplementedKeyword k }
    | none => ofValue v
  | v => ofValue v

/-- A string schema, and the same with a vendor extension. -/
def plainString : List (String × JsonValue) := [("type", .str "string")]

/-- The strict reader refuses the extension and reads the plain schema.
Kernel-checked. -/
theorem strict_refuses_vendor :
    (strictReader (.obj (plainString ++ [("x-vendor", .num ⟨1, 0⟩)]))).toBool = false ∧
      (strictReader (.obj (plainString ++ []))).toBool = true := by decide

/-- **"An unknown keyword is an annotation", with teeth**: the property
refutes the reader that refused every name it did not know. -/
def unknownAnnotationSpec : Formality.Spec Reader where
  prop := AnnotatesUnknown
  impl := ofValue
  satisfies := fun ms₁ ms₂ _ v hk hu => ofValueWith_unknown_annotation {} ms₁ ms₂ v hk hu
  counter := strictReader
  rejects := fun h => by
    have he := h plainString [] "x-vendor" (.num ⟨1, 0⟩) (by decide) (by decide)
    have := strict_refuses_vendor
    rw [he] at this
    simp at this

/-! ## The reader's 2020-12 meanings, kernel-checked -/

/-- **An absent `additionalProperties` is absent** — every member allowed
(Core §10.3.2.3), not the derived types' closed default: a reader taking a
derived type's default would refuse every member a received schema does not
name. -/
theorem read_absent_additionalProperties_open :
    (ofValue (.obj [("type", .str "object"), ("properties", .obj [])])).toOption.map
      (·.additionalProperties.isNone) = some true := by decide

/-- **`type` beside `anyOf` is read, both kept**: the schema type applies
every keyword (until 2026-11 the kind-dispatched type could hold only one,
and the reader refused the pair). -/
theorem read_type_anyOf_both :
    (ofValue (.obj [("type", .str "string"), ("anyOf", .arr [.obj [("minLength", .num ⟨1, 0⟩)]])])).toOption.map
      (fun s => (s.type, s.anyOf.length)) = some ([.string], 1) := by decide

/-- **`type: [string, null]` with a string `enum` reads as both, as written**:
`null` is of a listed type and is refused by the `enum` — independently, as
2020-12 applies them. -/
theorem read_typeArray_enum :
    ((ofValue (.obj [("type", .arr [.str "string", .str "null"]),
        ("enum", .arr [.str "a"])])).toOption.map fun s => (s.type, s.enum.map List.length)) =
      some ([.string, .null], some 1) := by decide

/-- **`false` reads as `Schema.nothing`** (`{"not": {}}`), which admits
nothing (`validateJson_nothing`); not as `{}`. -/
theorem read_false_nothing :
    (ofValue (.bool false)).toOption.map (·.isNothing) = some true := by decide

/-- **An unknown keyword is read past**: `{"type":"string","x-vendor":1}` reads
as a string schema — not refused (the reader until 2026-11), and not more. -/
theorem read_unknown_annotation_string :
    ((ofValue (.obj [("type", .str "string"), ("x-vendor", .num ⟨1, 0⟩)])).toOption.map
      fun s => (s.type, s.enum.isNone)) = some ([.string], true) := by decide

end JsonSchemaTest
