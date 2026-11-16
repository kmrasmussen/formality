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

`unknownKeywordSpec` (its counter's verdict is computed) and the reader's
2020-12 meanings, each a closed document read by `decide`.
-/

open Json Json.Schema
open Rfc8259 (JsonValue Decimal)

namespace JsonSchemaTest

/-! ## `unknownKeywordSpec` -/

/-- A reader: a schema document to a schema. -/
abbrev Reader := JsonValue → Except SchemaError Schema

/-- An object schema naming a member that is no keyword this package knows is
refused. -/
def RefusesUnknown (R : Reader) : Prop :=
  ∀ (ms : List (String × JsonValue)) (k : String) (x : JsonValue),
    (k, x) ∈ ms → Keyword.ofName? k = none → ∃ e, R (.obj ms) = .error e

/-- **2020-12 §6.5's advice, applied to a partial validator**: unknown keywords
are dropped ("SHOULD … treat as annotations"), and the rest read. Right for a
validator implementing the whole vocabulary; for this one, a `pattern` it
cannot check silently disappears. -/
def lenientReader : Reader := fun v =>
  match v with
  | .obj ms => ofValue (.obj (ms.filter fun (k, _) => (Keyword.ofName? k).isSome))
  | v => ofValue v

/-- A string schema with a `pattern`. -/
def patterned : List (String × JsonValue) := [("type", .str "string"), ("pattern", .str "^[a-z]+$")]

/-- The lenient reader reads it — as every string. Kernel-checked. -/
theorem lenient_reads_patterned : (lenientReader (.obj patterned)).toBool = true := by decide

/-- **"Refused, never ignored", with teeth.** -/
def unknownKeywordSpec : Formality.Spec Reader where
  prop := RefusesUnknown
  impl := ofValue
  satisfies := fun _ _ _ hm hu => ofValueWith_refuses_unknown {} (.root (.refl _)) hm hu
  counter := lenientReader
  rejects := fun h => by
    obtain ⟨e, he⟩ := h patterned "pattern" (.str "^[a-z]+$") (by decide) (by decide)
    have := lenient_reads_patterned
    rw [he] at this
    cases this

/-! ## The reader's 2020-12 meanings, kernel-checked -/

/-- **An absent `additionalProperties` is open** (2020-12 §10.3.2.3), not the
derived types' closed default: a reader taking `Schema`'s default would refuse
every member a received schema does not name. -/
theorem read_absent_additionalProperties_open :
    (ofValue (.obj [("type", .str "object"), ("properties", .obj [])])).toOption.map
      (·.additionalProperties) = some true := by decide

/-- **`Keyword.type` beside `Keyword.anyOf` is refused**: the validator's `string` branch never
looks at `anyOf`, so reading both would drop the `anyOf`. -/
theorem read_type_anyOf_refused :
    (ofValue (.obj [("type", .str "string"), ("anyOf", .arr [.obj [("minLength", .num ⟨1, 0⟩)]])])).toBool
      = false := by decide

/-- **`type: [string, null]` with a string `enum` reads as a string enum
alone** — no `null` alternative, which would admit `null` without the `enum`
(the validator's `string` branch refuses `null`). -/
theorem read_typeArray_enum_no_null :
    ((ofValue (.obj [("type", .arr [.str "string", .str "null"]),
        ("enum", .arr [.str "a"])])).toOption.map fun s => (s.kind, s.enum)) =
      some (.string, some ["a"]) := by decide

/-- **`false` reads as `anyOf []`**, which admits nothing (`validateAnyOf`'s
empty case); not as `{}`. -/
theorem read_false_nothing :
    ((ofValue (.bool false)).toOption.map fun s => (s.kind, s.anyOf.map List.length)) =
      some (.anyOf, some 0) := by decide

end JsonSchemaTest
