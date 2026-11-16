-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Correctness/Soundness.lean`),
Copyright (c) 2026 Predictable Machines, MIT licence (LICENSE-MIT). Restated over
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Semantics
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
"the value validates", one lemma per constructor of `Json.Schema`. Every one
is also a consequence of `validateJson_ok_iff` (`JsonSchema2020.Semantics`);
they are stated here in the form the deriving handler and the base instances
apply.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- The applicators of a schema that has none pass. -/
private theorem applicators_none (json : JsonValue) :
    validateAllOf [] json 0 = .ok () ∧ validateAnyOfKw [] json = .ok () ∧
      validateOneOfKw [] json = .ok () := by
  simp [validateAllOf, validateAnyOfKw, validateOneOfKw]

/-- `null` validates against `null`. -/
@[simp] theorem validateJson_null : validateJson Schema.null .null = .ok () := by
  simp [validateJson, Schema.null, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot, validateIf]

/-- Any string validates against `string`. -/
theorem validateJson_string (s : String) : validateJson Schema.string (.str s) = .ok () := by
  simp [validateJson, Schema.string, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validateString, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot,
    validateIf]

/-- Any string validates against `string` with a description. -/
theorem validateJson_string_desc (desc : Option String) (s : String) :
    validateJson (Schema.string desc) (.str s) = .ok () := by
  simp [validateJson, Schema.string, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validateString, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot,
    validateIf]

/-- A string in the enum validates against it. -/
theorem validateJson_stringEnum_mem {desc : Option String} (vals : List String) (s : String)
    (h : s ∈ vals) : validateJson (Schema.string desc (some vals)) (.str s) = .ok () := by
  have he : (vals.map JsonValue.str).any (jsonEq · (.str s)) = true := by
    rw [List.any_eq_true]
    exact ⟨.str s, List.mem_map.mpr ⟨s, h, rfl⟩, by simp [jsonEq]⟩
  simp [validateJson, Schema.string, both, checkType, typeMatches, checkEnum, he, checkConst,
    validateKind, validateString, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot,
    validateIf]

/-- Any boolean validates against `boolean`. -/
theorem validateJson_boolean (b : Bool) : validateJson Schema.boolean (.bool b) = .ok () := by
  simp [validateJson, Schema.boolean, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot, validateIf]

/-- An integral number within range validates against a bounded `integer`. -/
theorem validateJson_integer_range (n : Decimal) (lo hi : Option Decimal) {i : Int}
    (hInt : integral? n = some i) (hRange : validateRange n lo hi = .ok ()) :
    validateJson (Schema.integer lo hi) (.num n) = .ok () := by
  simp [validateJson, Schema.integer, both, checkType, typeMatches, hInt, checkEnum, checkConst,
    validateKind, validateNumber, hRange, validateExclusive, validateMultipleOf, validateAllOf,
    validateAnyOfKw, validateOneOfKw, validateNot, validateIf]

/-- Any integer validates against an unbounded `integer`. -/
theorem validateJson_integer (i : Int) :
    validateJson (Schema.integer) (.num ⟨i, 0⟩) = .ok () :=
  validateJson_integer_range _ none none (i := i) (by simp) (by simp [validateRange])

/-- A number within range validates against a bounded `number`. -/
theorem validateJson_number_range (n : Decimal) (lo hi : Option Decimal)
    (hRange : validateRange n lo hi = .ok ()) :
    validateJson (Schema.number lo hi) (.num n) = .ok () := by
  simp [validateJson, Schema.number, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validateNumber, hRange, validateExclusive, validateMultipleOf, validateAllOf,
    validateAnyOfKw, validateOneOfKw, validateNot, validateIf]

/-- Any number validates against an unbounded `number`. -/
theorem validateJson_number (n : Decimal) : validateJson (Schema.number) (.num n) = .ok () :=
  validateJson_number_range n none none (by simp [validateRange])

/-- Items validate when each does. -/
theorem validateArrayItems_of_forall (itemSchema : Schema) (items : List JsonValue)
    (h : ∀ v ∈ items, validateJson itemSchema v = .ok ()) (idx : Nat) :
    validateArrayItems itemSchema items idx = .ok () := by
  induction items generalizing idx with
  | nil => simp [validateArrayItems]
  | cons x xs ih =>
    rw [validateArrayItems]
    simp only [h x (List.Mem.head _)]
    exact ih (fun v hv => h v (List.Mem.tail _ hv)) (idx + 1)

/-- An array validates when every item does. -/
theorem validateJson_array_correct (itemSchema : Schema) (items : List JsonValue)
    (hItems : validateArrayItems itemSchema items 0 = .ok ()) :
    validateJson (Schema.array itemSchema) (.arr items) = .ok () := by
  simp [validateJson, Schema.array, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, validatePrefixItems, hItems, validateAllOf, validateAnyOfKw, validateOneOfKw,
    validateNot, validateIf]

/-- Every member `props` names: `additionalProperties` has nothing to check. -/
theorem validateAdditional_of_known (props : List (String × Schema)) (extra : Schema)
    (ms : Members) (h : ∀ k ∈ names ms, k ∈ props.map (·.1)) :
    validateAdditional props extra ms = .ok () := by
  induction ms with
  | nil => simp [validateAdditional]
  | cons m rest ih =>
    obtain ⟨k, v⟩ := m
    rw [validateAdditional]
    have hk : (props.map (·.1)).contains k = true := by simpa using h k (by simp [names])
    simp only [hk, ite_true]
    exact ih fun k' hk' => h k' (by simp only [names, List.map_cons, List.mem_cons]; exact Or.inr hk')

/-- An object validates against `Schema.object` when it names each member
once, has the required members, names no member the schema does not, and
each named member validates. -/
theorem validateJson_object_correct (props : List (String × Schema)) (req : List String)
    (ms : Members) (hNodup : (names ms).Nodup)
    (hReq : checkRequired req ms = .ok ())
    (hKeys : ∀ k ∈ names ms, k ∈ props.map (·.1))
    (hProps : validateProps props ms = .ok ()) :
    validateJson (Schema.object props req) (.obj ms) = .ok () := by
  have hRep : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr hNodup
  simp [validateJson, Schema.object, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, Schema.constrainsObjects, hRep, hReq, validateObjectCounts, checkDependentRequired,
    hProps, validateAdditional_of_known props _ ms hKeys, validateAllOf, validateAnyOfKw,
    validateOneOfKw, validateNot, validateIf]

/-- **`{}` validates every value**, whatever its `refName` (Core §4.3.2:
`true` "always passes validation"). -/
@[simp] theorem validateJson_any (refName : Option String) (json : JsonValue) :
    validateJson (Schema.any (refName := refName)) json = .ok () := by
  rw [validateJson_ok_iff, Valid.eq_def]
  cases json <;> simp [Schema.any, TypeOk, NumberOk, Schema.constrainsObjects, countWithin]

/-- Every member is allowed by `{}`. -/
private theorem validateAdditional_any (props : List (String × Schema)) (ms : Members) :
    validateAdditional props {} ms = .ok () := by
  induction ms with
  | nil => simp [validateAdditional]
  | cons m rest ih =>
    obtain ⟨k, v⟩ := m
    rw [validateAdditional]
    have hv : validateJson ({} : Schema) v = .ok () := validateJson_any none v
    split
    · exact ih
    · simp [hv, ih]

/-- The same for an open object: the closed-world check is not made. -/
theorem validateJson_openObject_correct (props : List (String × Schema)) (req : List String)
    (ms : Members) (hNodup : (names ms).Nodup)
    (hReq : checkRequired req ms = .ok ())
    (hProps : validateProps props ms = .ok ()) :
    validateJson (Schema.openObject props req) (.obj ms) = .ok () := by
  have hRep : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr hNodup
  simp [validateJson, Schema.openObject, both, checkType, typeMatches, checkEnum, checkConst,
    validateKind, Schema.constrainsObjects, hRep, hReq, validateObjectCounts, checkDependentRequired,
    hProps, validateAdditional_any, validateAllOf, validateAnyOfKw, validateOneOfKw, validateNot,
    validateIf]

/-- If one alternative validates, `anyOf` does. -/
theorem validateAnyOf_mem (schemas : List Schema) (json : JsonValue) (s : Schema)
    (hMem : s ∈ schemas) (hOk : validateJson s json = .ok ()) :
    validateAnyOf schemas json = .ok () := by
  induction hMem with
  | head => rw [validateAnyOf]; simp [hOk]
  | tail _ _ ih => rw [validateAnyOf]; split <;> simp_all

/-- `anyOf` validates through any alternative; `refName` is not read. -/
theorem validateJson_anyOf_correct (schemas : List Schema) (json : JsonValue) (s : Schema)
    (hMem : s ∈ schemas) (hOk : validateJson s json = .ok ()) (refName : Option String) :
    validateJson (Schema.anyOfSchemas schemas refName) json = .ok () := by
  cases schemas with
  | nil => cases hMem
  | cons a rest =>
    have hv := (validateJson_ok_iff s json).mp hOk
    rw [validateJson_ok_iff, Valid.eq_def]
    cases json <;> simp [Schema.anyOfSchemas, TypeOk, NumberOk, Schema.constrainsObjects,
      countWithin] <;>
    (rcases List.mem_cons.mp hMem with rfl | hm
     · exact Or.inl hv
     · exact Or.inr ⟨s, hm, hv⟩)

/-- **`prefixItems`, as 2020-12 §10.3.1.1 defines it**: "Validation succeeds
if each element of the instance validates against the schema at the same
position, if any. This keyword does not constrain the length of the array."
The regression theorem for the defect this package carried until 2026-11 (an
array shorter than the prefix refused, as "too few items"). -/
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
      rw [validatePrefixItems]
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
          | zero => cases u; simpa using h
          | succ j => simpa using hall j (by simpa using hs) (by simpa using hv)
        · intro hall i hs hv
          have := hall (i + 1) (by simpa using hs) (by simpa using hv)
          simpa using this

/-- **An array shorter than `prefixItems` validates against it** — `[]`
included, against any prefix (Core §10.3.1.1). -/
theorem validateJson_prefixItems_empty (schemas : List Schema) :
    validateJson { prefixItems := schemas } (.arr []) = .ok () := by
  have hp : validatePrefixItems schemas [] 0 = .ok () :=
    (validatePrefixItems_ok_iff schemas [] 0).mpr fun _ _ hv => absurd hv (by simp)
  rw [validateJson]
  simp [both, checkType, checkEnum, checkConst, validateKind, countWithin, hp, validateAllOf,
    validateAnyOfKw, validateOneOfKw, validateNot, validateIf]

/-- Positional items validate when each validates against its schema. -/
theorem validatePrefixItems_all (schemas : List Schema) (values : List JsonValue)
    (hValid : ∀ i (hi : i < schemas.length) (hv : i < values.length),
      validateJson schemas[i] values[i] = .ok ())
    (idx : Nat) :
    validatePrefixItems schemas values idx = .ok () :=
  (validatePrefixItems_ok_iff schemas values idx).mpr hValid

/-- `false` refuses every value. -/
theorem validateJson_nothing (json : JsonValue) : validateJson Schema.nothing json ≠ .ok () := by
  intro h
  rw [validateJson_ok_iff, Valid.eq_def] at h
  have hn := h.2.2.2.2.2.2.2.1 {} rfl
  exact hn ((validateJson_ok_iff _ _).mp (validateJson_any none json))

/-- **A tuple validates an array of exactly its arity** whose every item
validates at its position (`Schema.tuple`). -/
theorem validateJson_tuple (schemas : List Schema) (values : List JsonValue)
    (hLen : values.length = schemas.length)
    (hValid : ∀ i (hi : i < schemas.length),
      validateJson schemas[i] (values[i]'(by omega)) = .ok ()) :
    validateJson (Schema.tuple schemas) (.arr values) = .ok () := by
  have hPre := validatePrefixItems_all schemas values (fun i hi _ => hValid i hi) 0
  have hDrop : values.drop schemas.length = [] := by simp [← hLen]
  rw [validateJson]
  simp [Schema.tuple, both, checkType, typeMatches, checkEnum, checkConst, validateKind,
    countWithin, hLen, hPre, hDrop, validateArrayItems, validateAllOf, validateAnyOfKw,
    validateOneOfKw, validateNot, validateIf]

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
    (idx : Nat) : validateArrayItems (Schema.any (refName := refName)) items idx = .ok () :=
  validateArrayItems_of_forall _ items (fun v _ => validateJson_any refName v) idx

end Json.Schema
