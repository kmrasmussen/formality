-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Correctness/Soundness.lean`),
Copyright (c) 2026 Predictable Machines, MIT licence (LICENSE-MIT). Restated over
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Validate
-- `import all`: the package's own proofs reason about the
-- validator's body, which no other package sees (README.md, "What is
-- exposed, and why").
import all JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Soundness: what makes a value validate

The direction a derived proof needs: from facts about a value's parts to
"the value validates". Each schema form has its lemma; an object's is
`validateJson_object_correct` (the three checks and the repeat refusal), and
`JsonSchema2020.Bridge` builds an object's from its members.

The fork stated these for `Lean.Json`; here they are over `JsonValue`, and the
integer and object lemmas carry the two new conditions (an integer's value is
integral; an object names each member once).
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- `null` validates against `null`. -/
theorem validateJson_null : validateJson Schema.null .null = .ok () := by
  simp [validateJson, Schema.null]

/-- A string in a string enum validates. -/
theorem validateJson_stringEnum_mem (vals : List String) (s : String) (h : s ∈ vals) :
    validateJson { kind := .string, enum := some vals } (.str s) = .ok () := by
  simp [validateJson, checkEnum, h]

/-- Any string validates against an unrestricted string schema. -/
theorem validateJson_string (s : String) :
    validateJson (Schema.string) (.str s) = .ok () := by
  simp [validateJson, checkEnum, Schema.string]

/-- Any boolean validates against `boolean`. -/
theorem validateJson_boolean (b : Bool) : validateJson Schema.boolean (.bool b) = .ok () := by
  simp [validateJson, Schema.boolean]

/-- Any integer validates against an unbounded `integer`. -/
theorem validateJson_integer (i : Int) :
    validateJson (Schema.integer) (.num ⟨i, 0⟩) = .ok () := by
  simp [validateJson, Schema.integer, validateRange]

/-- An integral number within range validates against a bounded `integer`. -/
theorem validateJson_integer_range (n : Decimal) (lo hi : Option Decimal) {i : Int}
    (hInt : integral? n = some i) (hRange : validateRange n lo hi = .ok ()) :
    validateJson (Schema.integer lo hi) (.num n) = .ok () := by
  simp [validateJson, Schema.integer, hInt, hRange]

/-- Any number validates against an unbounded `number`. -/
theorem validateJson_number (n : Decimal) : validateJson (Schema.number) (.num n) = .ok () := by
  simp [validateJson, Schema.number, validateRange]

/-- A number within range validates against a bounded `number`. -/
theorem validateJson_number_range (n : Decimal) (lo hi : Option Decimal)
    (hRange : validateRange n lo hi = .ok ()) :
    validateJson (Schema.number lo hi) (.num n) = .ok () := by
  simp [validateJson, Schema.number, hRange]

/-- An array validates when every item does. -/
theorem validateJson_array_correct (itemSchema : Schema) (items : List JsonValue)
    (hItems : validateArrayItems itemSchema items 0 = .ok ()) :
    validateJson (Schema.array itemSchema) (.arr items) = .ok () := by
  simp [validateJson, Schema.array, hItems]

/-- An object validates against `Schema.object` when it names each member
once, has the required members, names no member the schema does not, and
each named member validates. -/
theorem validateJson_object_correct (props : List (String × Schema)) (req : List String)
    (ms : Members) (hNodup : (names ms).Nodup)
    (hReq : checkRequired req ms = .ok ())
    (hUnk : checkUnknownFields ms props = .ok ())
    (hProps : validateProps props ms = .ok ()) :
    validateJson (Schema.object props req) (.obj ms) = .ok () := by
  have hRep : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr hNodup
  simp [validateJson, Schema.object, hRep, hReq, checkAdditional, hUnk, hProps]

/-- The same for an open object: the closed-world check is not made. -/
theorem validateJson_openObject_correct (props : List (String × Schema)) (req : List String)
    (ms : Members) (hNodup : (names ms).Nodup)
    (hReq : checkRequired req ms = .ok ())
    (hProps : validateProps props ms = .ok ()) :
    validateJson (Schema.openObject props req) (.obj ms) = .ok () := by
  have hRep : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr hNodup
  simp [validateJson, Schema.openObject, hRep, hReq, checkAdditional, hProps]

/-- If one alternative validates, `anyOf` does. -/
theorem validateAnyOf_mem (schemas : List Schema) (json : JsonValue) (s : Schema)
    (hMem : s ∈ schemas) (hOk : validateJson s json = .ok ()) :
    validateAnyOf schemas json = .ok () := by
  induction hMem with
  | head => simp [validateAnyOf, hOk]
  | tail _ _ ih => simp only [validateAnyOf]; split <;> simp_all

/-- `anyOf` validates through any alternative; `refName` is not read. -/
theorem validateJson_anyOf_correct (schemas : List Schema) (json : JsonValue) (s : Schema)
    (hMem : s ∈ schemas) (hOk : validateJson s json = .ok ()) (refName : Option String) :
    validateJson { kind := .anyOf, anyOf := some schemas, refName := refName } json = .ok () := by
  unfold validateJson
  exact validateAnyOf_mem schemas json s hMem hOk

/-- `{}` validates every value, whatever its `refName`. -/
@[simp] theorem validateJson_any (refName : Option String) (json : JsonValue) :
    validateJson (Schema.any (refName := refName)) json = .ok () := by
  simp only [Schema.any]; unfold validateJson; simp

/-- **`prefixItems`, as 2020-12 §10.3.1.1 defines it**: "Validation succeeds
if each element of the instance validates against the schema at the same
position, if any. This keyword does not constrain the length of the array."
Both directions, for every list of schemas and every list of items — longer,
shorter or as long. The regression theorem for the defect this package
carried until 2026-11 (an array shorter than the prefix refused, as
"too few items"): with that check back, `←` fails at `items = []`. -/
theorem validatePrefixItems_ok_iff (schemas : List Schema) (items : List JsonValue) (idx : Nat) :
    validatePrefixItems schemas items idx = .ok () ↔
      ∀ i (hs : i < schemas.length) (hv : i < items.length),
        validateJson schemas[i] items[i] = .ok () := by
  induction schemas generalizing items idx with
  | nil => simp [validatePrefixItems]
  | cons s ss ih =>
    cases items with
    | nil => simp [validatePrefixItems]
    | cons v vs =>
      simp only [validatePrefixItems]
      cases h : validateJson s v with
      | error e =>
        simp only [reduceCtorEq, false_iff, Classical.not_forall]
        exact ⟨0, by simp, by simp, by simp [h]⟩
      | ok u =>
        simp only
        rw [ih vs (idx + 1)]
        constructor
        · intro hall i hs hv
          cases i with
          | zero => simpa using h
          | succ j => simpa using hall j (by simpa using hs) (by simpa using hv)
        · intro hall i hs hv
          have := hall (i + 1) (by simpa using hs) (by simpa using hv)
          simpa using this

/-- **An array shorter than `prefixItems` validates against it** — the empty
array included, against any prefix: `prefixItems` "does not constrain the
length of the array" (2020-12 §10.3.1.1). The regression theorem, stated on
the validator's entry: `[]` against `{"prefixItems":[{"type":"string"}]}` was
refused here ("too few items") and is valid in every 2020-12 validator. -/
theorem validateJson_prefixItems_empty (schemas : List Schema) :
    validateJson { kind := .array, prefixItems := some schemas } (.arr []) = .ok () := by
  have hp : validatePrefixItems schemas [] 0 = .ok () :=
    (validatePrefixItems_ok_iff schemas [] 0).mpr fun _ _ hv => absurd hv (by simp)
  unfold validateJson; simp [hp]

/-- Positional items validate when each validates against its schema. -/
theorem validatePrefixItems_all (schemas : List Schema) (values : List JsonValue)
    (hLen : schemas.length ≤ values.length)
    (hValid : ∀ i (hi : i < schemas.length),
      validateJson schemas[i] (values[i]'(by omega)) = .ok ())
    (idx : Nat) :
    validatePrefixItems schemas values idx = .ok () :=
  (validatePrefixItems_ok_iff schemas values idx).mpr fun i hs _ => hValid i hs

/-- **A tuple validates an array of exactly its arity** whose every item
validates at its position (`Schema.tuple`: `prefixItems`, `items: false`,
`minItems` = `maxItems` = the length). -/
theorem validateJson_tuple (schemas : List Schema) (values : List JsonValue)
    (hLen : values.length = schemas.length)
    (hValid : ∀ i (hi : i < schemas.length),
      validateJson schemas[i] (values[i]'(by omega)) = .ok ()) :
    validateJson (Schema.tuple schemas) (.arr values) = .ok () := by
  have hPre := validatePrefixItems_all schemas values (by omega) hValid 0
  have hDrop : values.drop schemas.length = [] := by simp [← hLen]
  simp only [Schema.tuple]; unfold validateJson
  simp [hPre, hDrop, countWithin, hLen, validateArrayItems]

/-- A pair validates against a two-position tuple. -/
theorem validateJson_tuple_pair (s1 s2 : Schema) (v1 v2 : JsonValue)
    (h1 : validateJson s1 v1 = .ok ()) (h2 : validateJson s2 v2 = .ok ()) :
    validateJson (Schema.tuple [s1, s2]) (.arr [v1, v2]) = .ok () :=
  validateJson_tuple [s1, s2] [v1, v2] (by simp) fun i hi => by
    match i, hi with
    | 0, _ => simpa using h1
    | 1, _ => simpa using h2

/-- `{}` items: every list validates item by item. -/
@[simp] theorem validateArrayItems_any (refName : Option String) (items : List JsonValue)
    (idx : Nat) : validateArrayItems (Schema.any (refName := refName)) items idx = .ok () := by
  induction items generalizing idx with
  | nil => simp [validateArrayItems]
  | cons _ _ ih =>
    simp only [validateArrayItems, validateJson_any]
    exact ih (idx + 1)

/-- Items validate when each does. -/
theorem validateArrayItems_of_forall (itemSchema : Schema) (items : List JsonValue)
    (h : ∀ v ∈ items, validateJson itemSchema v = .ok ()) (idx : Nat) :
    validateArrayItems itemSchema items idx = .ok () := by
  induction items generalizing idx with
  | nil => simp [validateArrayItems]
  | cons x xs ih =>
    simp only [validateArrayItems, h x (List.Mem.head _)]
    exact ih (fun v hv => h v (List.Mem.tail _ hv)) (idx + 1)

end Json.Schema
