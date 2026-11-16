-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Correctness/Completeness.lean`),
Copyright (c) 2026 Predictable Machines, MIT licence (LICENSE-MIT). Restated over
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Soundness
-- `import all`: the package's own proofs reason about the
-- validator's body, which no other package sees (README.md, "What is
-- exposed, and why").
import all JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Completeness: what a successful validation says

Every theorem here reads a fact off a success, through
`validateJson_ok_iff` (`JsonSchema2020.Semantics`): a value that validates is
`Valid`, and `Valid` is the specification's keywords, each holding. They are
stated for every schema where the old, kind-dispatched type needed a `kind`
hypothesis: a keyword holds whatever else the schema says.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- A value that validates is `Valid`. -/
theorem valid_of_ok {s : Schema} {v : JsonValue} (h : validateJson s v = .ok ()) : Valid s v :=
  (validateJson_ok_iff s v).mp h

/-- A value that is `Valid` validates. -/
theorem ok_of_valid {s : Schema} {v : JsonValue} (h : Valid s v) : validateJson s v = .ok () :=
  (validateJson_ok_iff s v).mpr h

/-- **`type` holds** of a value that validates. -/
theorem validateJson_type_complete {s : Schema} {v : JsonValue} (h : validateJson s v = .ok ()) :
    TypeOk s.type v := by
  have := valid_of_ok h; rw [Valid.eq_def] at this; exact this.1

private theorem typeOk_single {t : InstanceType} {v : JsonValue} (h : TypeOk [t] v) :
    typeMatches t v = true := by
  rcases h with h | ⟨t', ht, hm⟩
  · cases h
  · simp only [List.mem_singleton] at ht; subst ht; exact hm

/-- `null` validates only `null`. -/
theorem validateJson_null_complete (json : JsonValue) (h : validateJson Schema.null json = .ok ()) :
    json = .null := by
  have := typeOk_single (validateJson_type_complete h)
  cases json <;> simp_all [typeMatches]

/-- `string` validates only strings. -/
theorem validateJson_string_complete (json : JsonValue)
    (h : validateJson Schema.string json = .ok ()) : ∃ s, json = .str s := by
  have := typeOk_single (validateJson_type_complete h)
  cases json <;> simp_all [typeMatches]

/-- A string enum validates only its members. -/
theorem validateJson_stringEnum_complete (vals : List String) (json : JsonValue)
    (h : validateJson (Schema.string none (some vals)) json = .ok ()) :
    ∃ s, json = .str s ∧ s ∈ vals := by
  have hv := valid_of_ok h
  rw [Valid.eq_def] at hv
  have ht := typeOk_single hv.1
  cases json with
  | str s =>
  obtain ⟨e, he, heq⟩ := hv.2.1 _ rfl
  obtain ⟨t, htv, rfl⟩ := List.mem_map.mp he
  simp [jsonEq] at heq
  subst heq
  exact ⟨t, rfl, htv⟩
  | _ => simp [typeMatches] at ht

/-- `boolean` validates only booleans. -/
theorem validateJson_boolean_complete (json : JsonValue)
    (h : validateJson Schema.boolean json = .ok ()) : ∃ b, json = .bool b := by
  have := typeOk_single (validateJson_type_complete h)
  cases json <;> simp_all [typeMatches]

/-- An inclusive range, as `validateRange` checks it. -/
theorem validateRange_ok_iff (n : Decimal) (lo hi : Option Decimal) :
    validateRange n lo hi = .ok () ↔
      (lo.all fun l => !decimalLt n l) = true ∧ (hi.all fun h => !decimalLt h n) = true := by
  unfold validateRange; split <;> simp_all

/-- **The numeric keywords hold** of a number that validates — whatever else
the schema says. -/
theorem validateJson_number_keywords_complete {s : Schema} {n : Decimal}
    (h : validateJson s (.num n) = .ok ()) : NumberOk s n := by
  have := valid_of_ok h; rw [Valid.eq_def] at this; exact this.2.2.2.1

/-- **`integer` validates only integers**, in range: a number whose value
`integral?` (formality-json's integer decoders' own test) reads as an integer.
The fork accepted `1.5` here. -/
theorem validateJson_integer_complete (json : JsonValue) (lo hi : Option Decimal)
    (h : validateJson (Schema.integer lo hi) json = .ok ()) :
    ∃ n i, json = .num n ∧ integral? n = some i ∧ validateRange n lo hi = .ok () := by
  have ht := typeOk_single (validateJson_type_complete h)
  cases json with
  | num n =>
    have hn := validateJson_number_keywords_complete h
    simp only [typeMatches, Option.isSome_iff_exists] at ht
    obtain ⟨i, hi⟩ := ht
    refine ⟨n, i, rfl, hi, ?_⟩
    rw [validateRange_ok_iff]
    exact ⟨hn.1, hn.2.1⟩
  | _ => simp [typeMatches] at ht

/-- **`1.5` is not an integer** (Validation §6.1.1: "a number with a zero
fractional part"): the instance type `Valid` is stated through says so. The
regression theorem for the fork, which validated `1.5` as an integer. -/
theorem integer_not_fraction : typeMatches .integer (.num ⟨15, 1⟩) = false := by decide

/-- …and `1.0` is one. -/
theorem integer_zero_fraction : typeMatches .integer (.num ⟨10, 1⟩) = true := by decide

/-- `number` validates only numbers, in range. -/
theorem validateJson_number_complete (json : JsonValue) (lo hi : Option Decimal)
    (h : validateJson (Schema.number lo hi) json = .ok ()) :
    ∃ n, json = .num n ∧ validateRange n lo hi = .ok () := by
  have ht := typeOk_single (validateJson_type_complete h)
  cases json with
  | num n =>
    have hn := validateJson_number_keywords_complete h
    exact ⟨n, rfl, (validateRange_ok_iff _ _ _).mpr ⟨hn.1, hn.2.1⟩⟩
  | _ => simp [typeMatches] at ht

/-- **`multipleOf`, exactly** (Validation §6.2.1): over decimals `n = a / 10^e`
and `d = b / 10^f`, `n / d` is an integer exactly when `b·10^e` is non-zero
and divides `a·10^f`. -/
theorem isMultipleOf_iff (n d : Decimal) :
    isMultipleOf n d = true ↔
      d.mantissa * (10 : Int) ^ n.exponent ≠ 0 ∧
        d.mantissa * (10 : Int) ^ n.exponent ∣ n.mantissa * (10 : Int) ^ d.exponent := by
  simp [isMultipleOf, Int.dvd_iff_emod_eq_zero]

/-- `validateArrayItems` succeeded: every item validates. -/
theorem validateArrayItems_complete (itemSchema : Schema) (items : List JsonValue) (idx : Nat)
    (h : validateArrayItems itemSchema items idx = .ok ()) :
    ∀ v ∈ items, validateJson itemSchema v = .ok () := by
  induction items generalizing idx with
  | nil => simp
  | cons x xs ih =>
    rw [validateArrayItems] at h
    cases hx : validateJson itemSchema x with
    | error e => rw [hx] at h; cases h
    | ok u =>
      rw [hx] at h
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · cases u; exact hx
      · exact ih (idx + 1) h v hv

/-- The array keywords hold of an array that validates. -/
theorem validateJson_array_parts {s : Schema} {items : List JsonValue}
    (h : validateJson s (.arr items) = .ok ()) :
    countWithin items.length s.minItems s.maxItems = true ∧
      (∀ i (h1 : i < s.prefixItems.length) (h2 : i < items.length),
        Valid s.prefixItems[i] items[i]) ∧
      (∀ it, s.items = some it → ∀ x ∈ items.drop s.prefixItems.length, Valid it x) := by
  have := valid_of_ok h; rw [Valid.eq_def] at this; exact this.2.2.2.1

/-- An array schema validates only arrays whose items all validate. -/
theorem validateJson_array_complete (itemSchema : Schema) (json : JsonValue)
    (h : validateJson (Schema.array itemSchema) json = .ok ()) :
    ∃ items, json = .arr items ∧ validateArrayItems itemSchema items 0 = .ok () := by
  have ht := typeOk_single (validateJson_type_complete h)
  cases json with
  | arr items =>
    have hp := (validateJson_array_parts h).2.2 itemSchema rfl
    refine ⟨items, rfl, validateArrayItems_of_forall _ _ (fun v hv => ok_of_valid ?_) 0⟩
    exact hp v (by simpa [Schema.array] using hv)
  | _ => simp [typeMatches] at ht

/-- **`minItems`/`maxItems` are enforced**, whatever else the schema says. -/
theorem validateJson_array_count_complete {s : Schema} {items : List JsonValue}
    (h : validateJson s (.arr items) = .ok ()) :
    countWithin items.length s.minItems s.maxItems = true :=
  (validateJson_array_parts h).1

/-- **`minLength`/`maxLength` are enforced**, whatever else the schema says. -/
theorem validateJson_string_length_complete {s : Schema} {str : String}
    (h : validateJson s (.str str) = .ok ()) :
    countWithin str.length s.minLength s.maxLength = true := by
  have := valid_of_ok h; rw [Valid.eq_def] at this; exact this.2.2.2.1

/-- **A tuple states its arity**: a value that validates against
`Schema.tuple schemas` is an array of exactly `schemas.length` items, each
valid at its position. -/
theorem validateJson_tuple_complete (schemas : List Schema) (json : JsonValue)
    (h : validateJson (Schema.tuple schemas) json = .ok ()) :
    ∃ items, json = .arr items ∧ items.length = schemas.length ∧
      ∀ i (hs : i < schemas.length) (hv : i < items.length),
        validateJson schemas[i] items[i] = .ok () := by
  have ht := typeOk_single (validateJson_type_complete h)
  cases json with
  | arr items =>
    obtain ⟨hc, hp, -⟩ := validateJson_array_parts h
    simp only [countWithin, Schema.tuple, Option.all_some, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    exact ⟨items, rfl, by omega, fun i hs hv => ok_of_valid (hp i hs hv)⟩
  | _ => simp [typeMatches] at ht

/-- `Schema.object` validates only objects. -/
theorem validateJson_object_complete (props : List (String × Schema)) (req : List String)
    (json : JsonValue) (h : validateJson (Schema.object props req) json = .ok ()) :
    ∃ ms, json = .obj ms := by
  have ht := typeOk_single (validateJson_type_complete h)
  cases json with
  | obj ms => exact ⟨ms, rfl⟩
  | _ => simp [typeMatches] at ht

/-- **A schema whose `type` is `object` validates only objects** — open or
closed, whatever its properties. What refutes `{"type":"object"}` as the
schema of a type that may write an array or a scalar
(`JsonSchemaTest.boundedTruthSpec`). -/
theorem validateJson_type_object_complete {s : Schema} (hk : s.type = [.object])
    {json : JsonValue} (h : validateJson s json = .ok ()) : ∃ ms, json = .obj ms := by
  have ht := validateJson_type_complete h
  rw [hk] at ht
  have := typeOk_single ht
  cases json with
  | obj ms => exact ⟨ms, rfl⟩
  | _ => simp [typeMatches] at this

/-- **The object keywords, read back from a success** against a schema that
constrains objects. -/
theorem validateJson_object_parts {s : Schema} {ms : Members}
    (hc : s.constrainsObjects = true) (h : validateJson s (.obj ms) = .ok ()) :
    (names ms).Nodup ∧
      (∀ r ∈ s.required, (member? ms r).isSome) ∧
      countWithin ms.length s.minProperties s.maxProperties = true ∧
      (∀ d ∈ s.dependentRequired, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome) ∧
      (∀ p ∈ s.properties, ∀ x, member? ms p.1 = some x → Valid p.2 x) ∧
      (∀ a, s.additionalProperties = some a →
        ∀ m ∈ ms, m.1 ∉ s.properties.map (·.1) → Valid a m.2) := by
  have := valid_of_ok h; rw [Valid.eq_def] at this; exact this.2.2.2.1 hc

/-- **An object that validates names each member once** — against any schema
that constrains objects. `json-unique-names` at the schema layer: a document a
last-wins and a first-wins reader would read differently never passes. -/
theorem validateJson_object_nodup {s : Schema} {ms : Members}
    (hc : s.constrainsObjects = true) (h : validateJson s (.obj ms) = .ok ()) :
    (names ms).Nodup :=
  (validateJson_object_parts hc h).1

/-- `checkRequired` succeeded: every required name is a member. -/
theorem checkRequired_complete {req : List String} {ms : Members}
    (h : checkRequired req ms = .ok ()) : ∀ r ∈ req, ∃ v, member? ms r = some v := by
  intro r hr
  have := (checkRequired_ok_iff req ms).mp h r hr
  exact Option.isSome_iff_exists.mp this

/-- **Every required name is a member** of an object that validates. -/
theorem validateJson_object_required {s : Schema} {ms : Members}
    (hc : s.constrainsObjects = true) (h : validateJson s (.obj ms) = .ok ()) :
    ∀ r ∈ s.required, ∃ v, member? ms r = some v := fun r hr =>
  Option.isSome_iff_exists.mp ((validateJson_object_parts hc h).2.1 r hr)

/-- `false` holds of no value. -/
theorem not_valid_nothing (v : JsonValue) : ¬ Valid Schema.nothing v := fun hv =>
  validateJson_nothing v (ok_of_valid hv)

/-- **A closed object that validates names no member its `properties` does
not** (`additionalProperties: false`). -/
theorem validateJson_object_closed {s : Schema} {ms : Members}
    (hc : s.additionalProperties = some Schema.nothing) (h : validateJson s (.obj ms) = .ok ()) :
    ∀ n ∈ names ms, n ∈ s.properties.map (·.1) := by
  have hco : s.constrainsObjects = true := by simp [Schema.constrainsObjects, hc]
  have hadd := (validateJson_object_parts hco h).2.2.2.2.2 _ hc
  intro n hn
  obtain ⟨⟨n', x⟩, hm, rfl⟩ := List.mem_map.mp hn
  by_cases hno : n' ∈ s.properties.map (·.1)
  · exact hno
  · exact absurd (hadd (n', x) hm hno) (not_valid_nothing x)

/-- **`minProperties`, `maxProperties` and `dependentRequired` are
enforced**. -/
theorem validateJson_object_counts_complete {s : Schema} {ms : Members}
    (hc : s.constrainsObjects = true) (h : validateJson s (.obj ms) = .ok ()) :
    countWithin ms.length s.minProperties s.maxProperties = true ∧
      ∀ d ∈ s.dependentRequired, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome :=
  ⟨(validateJson_object_parts hc h).2.2.1, (validateJson_object_parts hc h).2.2.2.1⟩

/-- An `anyOf` that validates has an alternative that does. -/
theorem validateAnyOf_complete (schemas : List Schema) (json : JsonValue)
    (h : validateAnyOf schemas json = .ok ()) : ∃ s, s ∈ schemas ∧ validateJson s json = .ok () := by
  induction schemas with
  | nil => rw [validateAnyOf] at h; cases h
  | cons s rest ih =>
    rw [validateAnyOf] at h
    cases hv : validateJson s json with
    | ok u => cases u; exact ⟨s, .head .., hv⟩
    | error e =>
      rw [hv] at h
      obtain ⟨s', hs', hv'⟩ := ih h
      exact ⟨s', .tail s hs', hv'⟩

/-- **The applicators hold** of a value that validates: every `allOf`
alternative, some `anyOf` alternative, exactly one `oneOf` alternative, not
the `not`, and `then` or `else` as `if` decides. -/
theorem validateJson_applicators {s : Schema} {v : JsonValue} (h : validateJson s v = .ok ()) :
    (∀ a ∈ s.allOf, Valid a v) ∧ (s.anyOf ≠ [] → ∃ a, ∃ (_ : a ∈ s.anyOf), Valid a v) ∧
      (∀ n, s.not = some n → ¬ Valid n v) := by
  have := valid_of_ok h; rw [Valid.eq_def] at this
  exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.2.1⟩

/-- An `anyOf` schema that validates has an alternative that does. -/
theorem validateJson_anyOf_complete (schemas : List Schema) (refName : Option String)
    (json : JsonValue) (h : validateJson (Schema.anyOfSchemas schemas refName) json = .ok ()) :
    ∃ s, s ∈ schemas ∧ validateJson s json = .ok () := by
  cases schemas with
  | nil => exact absurd h (by simpa [Schema.anyOfSchemas] using validateJson_nothing' json refName)
  | cons a rest =>
    obtain ⟨-, hany, -⟩ := validateJson_applicators h
    obtain ⟨s, hs, hv⟩ := hany (by simp [Schema.anyOfSchemas])
    exact ⟨s, by simpa [Schema.anyOfSchemas] using hs, ok_of_valid hv⟩
where
  validateJson_nothing' (json : JsonValue) (refName : Option String) :
      validateJson { Schema.nothing with refName := refName } json ≠ .ok () := by
    intro h
    have := valid_of_ok h; rw [Valid.eq_def] at this
    exact this.2.2.2.2.2.2.2.1 {} rfl ((validateJson_ok_iff _ _).mp (validateJson_any none json))

/-- **A `oneOf` schema validates `json` exactly when one alternative does**
(Core §10.2.1.3). Both directions: neither a value two alternatives accept
(the fork's `oneOf`, validated as `anyOf`) nor a refusal of one exactly one
accepts. -/
theorem validateJson_oneOf_iff {schemas : List Schema} (hne : schemas ≠ []) (json : JsonValue) :
    validateJson (Schema.oneOfSchemas schemas) json = .ok () ↔
      schemas.countP (accepts · json) = 1 := by
  cases schemas with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rw [validateJson]
    simp only [Schema.oneOfSchemas, both_ok_iff, validateOneOfKw, validateOneOf_ok_iff]
    simp [checkType, checkEnum, checkConst, validateAllOf, validateAnyOfKw, validateNot, validateIf]
    cases json <;> simp [validateKind, validateNumber, validateRange, validateExclusive,
      validateMultipleOf, validateString, countWithin, validatePrefixItems, Schema.constrainsObjects,
      both]

end Json.Schema
