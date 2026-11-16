-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Correctness/Completeness.lean`),
Copyright (c) 2026 Predictable Machines, MIT licence (LICENSE-MIT). Restated over
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Validate
-- `validatePrefixItems_ok_iff`: a tuple's positions, read off its verdict.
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
# Completeness: what a successful validation says about the value

The other direction: if a value validates, it has the shape the schema
describes. The fork's eight lemmas, restated, and the rules this port added,
each the statement its mutant would violate:

* `validateJson_integer_complete` — an `integer` is a number **whose value is
  an integer** (`integral?`, formality-json's), in range;
* `validateJson_object_nodup` — **an object that validates names each member
  once**, whatever the object schema (`json-unique-names`);
* `validateJson_object_closed` — a closed object names no member its
  `properties` does not (`additionalProperties: false`);
* `validateJson_object_required` — every required name is a member;
* `validateJson_oneOf_iff` — a `oneOf` validates **exactly** when one
  alternative does, both directions.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- `null` validates only `null`. -/
theorem validateJson_null_complete (json : JsonValue)
    (h : validateJson Schema.null json = .ok ()) : json = .null := by
  cases json <;> simp_all [validateJson, Schema.null]

/-- A string schema validates only strings. -/
theorem validateJson_string_complete (json : JsonValue)
    (h : validateJson Schema.string json = .ok ()) : ∃ s, json = .str s := by
  cases json with
  | str s => exact ⟨s, rfl⟩
  | _ => simp [validateJson, Schema.string] at h

/-- A string enum validates only its members. -/
theorem validateJson_stringEnum_complete (vals : List String) (json : JsonValue)
    (h : validateJson { kind := .string, enum := some vals } json = .ok ()) :
    ∃ s, json = .str s ∧ s ∈ vals := by
  cases json with
  | str s =>
    simp only [validateJson, checkEnum] at h
    by_cases hm : vals.contains s = true
    · exact ⟨s, rfl, List.contains_iff_mem.mp hm⟩
    · have : s ∉ vals := fun hh => hm (List.contains_iff_mem.mpr hh)
      simp [this] at h
  | _ => simp [validateJson] at h

/-- `boolean` validates only booleans. -/
theorem validateJson_boolean_complete (json : JsonValue)
    (h : validateJson Schema.boolean json = .ok ()) : ∃ b, json = .bool b := by
  cases json with
  | bool b => exact ⟨b, rfl⟩
  | _ => simp [validateJson, Schema.boolean] at h

/-- **`integer` validates only integers**, in range: a number whose value
`integral?` (formality-json's integer decoders' own test) reads as an integer.
The fork accepted `1.5` here. -/
theorem validateJson_integer_complete (json : JsonValue) (lo hi : Option Decimal)
    (h : validateJson (Schema.integer lo hi) json = .ok ()) :
    ∃ n i, json = .num n ∧ integral? n = some i ∧ validateRange n lo hi = .ok () := by
  cases json with
  | num n =>
    simp only [validateJson, Schema.integer] at h
    cases hi : integral? n with
    | none => simp [hi] at h
    | some i => simp [hi] at h; exact ⟨n, i, rfl, hi, h⟩
  | _ => simp [validateJson, Schema.integer] at h

/-- `number` validates only numbers, in range. -/
theorem validateJson_number_complete (json : JsonValue) (lo hi : Option Decimal)
    (h : validateJson (Schema.number lo hi) json = .ok ()) :
    ∃ n, json = .num n ∧ validateRange n lo hi = .ok () := by
  cases json with
  | num n =>
    simp [validateJson, Schema.number] at h
    exact ⟨n, rfl, h⟩
  | _ => simp [validateJson, Schema.number] at h

/-- An array schema validates only arrays whose items all validate. -/
theorem validateJson_array_complete (itemSchema : Schema) (json : JsonValue)
    (h : validateJson (Schema.array itemSchema) json = .ok ()) :
    ∃ items, json = .arr items ∧ validateArrayItems itemSchema items 0 = .ok () := by
  cases json with
  | arr items =>
    simp [validateJson, Schema.array] at h
    exact ⟨items, rfl, h⟩
  | _ => simp [validateJson, Schema.array] at h

/-- Items that validate are each valid. -/
theorem validateArrayItems_complete (itemSchema : Schema) (items : List JsonValue) (idx : Nat)
    (h : validateArrayItems itemSchema items idx = .ok ()) :
    ∀ v ∈ items, validateJson itemSchema v = .ok () := by
  induction items generalizing idx with
  | nil => simp
  | cons x xs ih =>
    simp only [validateArrayItems] at h
    cases hx : validateJson itemSchema x with
    | error e => simp [hx] at h
    | ok u =>
      simp only [hx] at h
      intro v hv
      cases hv with
      | head => exact hx
      | tail _ hv => exact ih (idx + 1) h v hv

/-- An object schema validates only objects. -/
theorem validateJson_object_complete (props : List (String × Schema)) (req : List String)
    (json : JsonValue) (h : validateJson (Schema.object props req) json = .ok ()) :
    ∃ ms, json = .obj ms := by
  cases json with
  | obj ms => exact ⟨ms, rfl⟩
  | _ => simp [validateJson, Schema.object] at h

/-- **Any schema of kind `object` validates only objects** — open or closed,
whatever its properties (`validateJson_object_complete` is the closed
constructor's case). What refutes `{"type":"object"}` as the schema of a type
that may write an array or a scalar (`JsonSchemaTest.boundedTruthSpec`). -/
theorem validateJson_kind_object_complete {schema : Schema} (hk : schema.kind = .object)
    {json : JsonValue} (h : validateJson schema json = .ok ()) : ∃ ms, json = .obj ms := by
  cases json with
  | obj ms => exact ⟨ms, rfl⟩
  | _ => rw [validateJson] at h; simp [hk] at h

/-- The three object checks, read back from a successful validation of any
schema of kind `object`. -/
theorem validateJson_object_parts {schema : Schema} {ms : Members}
    (hk : schema.kind = .object) (h : validateJson schema (.obj ms) = .ok ()) :
    Parse.firstRepeated (names ms) = none ∧ checkRequired schema.required ms = .ok () ∧
      ∀ props, schema.properties = some props →
        checkAdditional schema.additionalProperties ms props = .ok () ∧
          validateProps props ms = .ok () := by
  rw [validateJson] at h
  simp only [hk] at h
  split at h
  · simp at h
  · rename_i hr
    refine ⟨hr, ?_⟩
    split at h
    · simp at h
    · rename_i hreq
      refine ⟨hreq, fun props hp => ?_⟩
      split at h
      · rename_i props' hp'
        rw [hp] at hp'; cases hp'
        split at h
        · simp at h
        · rename_i hadd; exact ⟨hadd, h⟩
      · rename_i hp'; rw [hp] at hp'; cases hp'

/-- **An object that validates names each member once** — against any schema
of kind `object`, open or closed. `json-unique-names` at the schema layer: a
document a last-wins and a first-wins reader would read differently never
passes. -/
theorem validateJson_object_nodup {schema : Schema} {ms : Members}
    (hk : schema.kind = .object) (h : validateJson schema (.obj ms) = .ok ()) :
    (names ms).Nodup :=
  (Parse.firstRepeated_eq_none_iff _).mp (validateJson_object_parts hk h).1

/-- `checkRequired` succeeded: every required name is a member. -/
theorem checkRequired_complete {req : List String} {ms : Members}
    (h : checkRequired req ms = .ok ()) : ∀ r ∈ req, ∃ v, member? ms r = some v := by
  induction req with
  | nil => simp
  | cons r rs ih =>
    simp only [checkRequired] at h
    cases hm : member? ms r with
    | none => simp [hm] at h
    | some v =>
      simp only [hm] at h
      intro r' hr'
      cases hr' with
      | head => exact ⟨v, hm⟩
      | tail _ hr' => exact ih h r' hr'

/-- **Every required name is a member** of an object that validates. -/
theorem validateJson_object_required {schema : Schema} {ms : Members}
    (hk : schema.kind = .object) (h : validateJson schema (.obj ms) = .ok ()) :
    ∀ r ∈ schema.required, ∃ v, member? ms r = some v :=
  checkRequired_complete (validateJson_object_parts hk h).2.1

/-- `checkUnknownFields` succeeded: every member is named in `props`. -/
theorem checkUnknownFields_complete {ms : Members} {props : List (String × Schema)}
    (h : checkUnknownFields ms props = .ok ()) : ∀ n ∈ names ms, n ∈ props.map (·.1) := by
  induction ms with
  | nil => simp [names]
  | cons m rest ih =>
    obtain ⟨k, v⟩ := m
    simp only [checkUnknownFields] at h
    cases hf : props.find? (fun (name, _) => name == k) with
    | none => simp [hf] at h
    | some p =>
      simp only [hf] at h
      intro n hn
      simp only [names, List.map_cons, List.mem_cons] at hn
      rcases hn with rfl | hn
      · have hp := List.mem_of_find?_eq_some hf
        have hk := List.find?_some hf
        simp only [beq_iff_eq] at hk
        exact List.mem_map.mpr ⟨p, hp, hk⟩
      · exact ih h n hn

/-- **A closed object that validates names no member its `properties` does
not** (`additionalProperties: false`). -/
theorem validateJson_object_closed {schema : Schema} {ms : Members}
    {props : List (String × Schema)}
    (hk : schema.kind = .object) (hp : schema.properties = some props)
    (hc : schema.additionalProperties = false)
    (h : validateJson schema (.obj ms) = .ok ()) :
    ∀ n ∈ names ms, n ∈ props.map (·.1) := by
  have := ((validateJson_object_parts hk h).2.2 props hp).1
  rw [hc] at this
  exact checkUnknownFields_complete this

/-- An `anyOf` that validates has an alternative that does. -/
theorem validateAnyOf_complete (schemas : List Schema) (json : JsonValue)
    (h : validateAnyOf schemas json = .ok ()) : ∃ s, s ∈ schemas ∧ validateJson s json = .ok () := by
  induction schemas with
  | nil => simp [validateAnyOf] at h
  | cons s rest ih =>
    unfold validateAnyOf at h
    by_cases hv : validateJson s json = .ok ()
    · exact ⟨s, .head .., hv⟩
    · have hRest : validateAnyOf rest json = .ok () := by
        revert h; cases hm : validateJson s json with
        | ok => exact absurd hm hv
        | error => simp
      obtain ⟨s', hs', hv'⟩ := ih hRest
      exact ⟨s', .tail s hs', hv'⟩

/-- An `anyOf` schema that validates has an alternative that does. -/
theorem validateJson_anyOf_complete (schemas : List Schema) (refName : Option String)
    (json : JsonValue)
    (h : validateJson { kind := .anyOf, anyOf := some schemas, refName := refName } json = .ok ()) :
    ∃ s, s ∈ schemas ∧ validateJson s json = .ok () := by
  unfold validateJson at h
  exact validateAnyOf_complete schemas json h

/-- **`minLength`/`maxLength` are enforced**: a string that validates against
a `string` schema has a length (in characters) within its bounds. -/
theorem validateJson_string_length_complete {s : Schema} (hk : s.kind = .string) {str : String}
    (h : validateJson s (.str str) = .ok ()) :
    countWithin str.length s.minLength s.maxLength = true := by
  rw [validateJson] at h
  simp only [hk] at h
  cases he : checkEnum s.enum str with
  | error e => rw [he] at h; cases h
  | ok u =>
    rw [he] at h
    simp only at h
    cases hc : countWithin str.length s.minLength s.maxLength with
    | true => rfl
    | false => simp [hc] at h

/-- **`minItems`/`maxItems` are enforced**: an array that validates against an
`array` schema has an item count within its bounds. -/
theorem validateJson_array_count_complete {s : Schema} (hk : s.kind = .array)
    {items : List JsonValue} (h : validateJson s (.arr items) = .ok ()) :
    countWithin items.length s.minItems s.maxItems = true := by
  rw [validateJson] at h
  simp only [hk] at h
  cases hc : countWithin items.length s.minItems s.maxItems with
  | true => rfl
  | false => simp [hc] at h

/-- **A tuple states its arity**: a value that validates against
`Schema.tuple schemas` is an array of exactly `schemas.length` items, each
valid against the schema at its position. What a derived `α × β` publishes
says "two items", and this is the theorem that the validator reads it so —
through `minItems`/`maxItems`, which every 2020-12 validator reads, not
through `prefixItems`, which constrains no length (`validatePrefixItems_ok_iff`). -/
theorem validateJson_tuple_complete (schemas : List Schema) (json : JsonValue)
    (h : validateJson (Schema.tuple schemas) json = .ok ()) :
    ∃ items, json = .arr items ∧ items.length = schemas.length ∧
      ∀ i (hs : i < schemas.length) (hv : i < items.length),
        validateJson schemas[i] items[i] = .ok () := by
  cases json with
  | arr items =>
    refine ⟨items, rfl, ?_, ?_⟩
    · have := validateJson_array_count_complete (s := Schema.tuple schemas) rfl h
      simp only [countWithin, Schema.tuple, Option.all_some, Bool.and_eq_true,
        decide_eq_true_eq] at this
      omega
    · cases hp : validatePrefixItems schemas items 0 with
      | ok u => exact (validatePrefixItems_ok_iff schemas items 0).mp hp
      | error e =>
        exfalso; revert h; unfold validateJson
        simp only [Schema.tuple, hp]
        split <;> simp
  | _ => simp [validateJson, Schema.tuple] at h

/-- **`false` admits nothing**: no value validates against an `anyOf` or a
`oneOf` of no alternative (`Schema.isFalse`), whatever else the node holds. So
writing such a node as the boolean schema `false` (`Json.Schema.toValueCore`)
says exactly what the validator does. -/
theorem validateJson_isFalse {s : Schema} (h : s.isFalse = true) (json : JsonValue) :
    validateJson s json ≠ .ok () := by
  intro hv
  rcases s with ⟨kind, properties, addl, items, prefixItems, required, description, enum, minimum,
    maximum, anyOf, oneOf, minLength, maxLength, minItems, maxItems, refName⟩
  cases kind <;> simp only [Schema.isFalse] at h <;> try (cases h)
  · cases anyOf with
    | none => cases h
    | some l =>
      cases l with
      | nil => rw [validateJson.eq_def] at hv; simp [validateAnyOf] at hv
      | cons => cases h
  · cases oneOf with
    | none => cases h
    | some l =>
      cases l with
      | nil => rw [validateJson.eq_def] at hv; simp [validateOneOf] at hv
      | cons => cases h

/-! ## `oneOf`: exactly one -/

/-- Does `json` validate against `s`?

`@[expose]`d: a decidable specification — `validateJson_oneOf_iff` counts the
alternatives through it, so its body (`validateJson s json = .ok ()`, as a
`Bool`) is its meaning, and a client turns a count back into verdicts by
unfolding it. -/
@[expose] def accepts (s : Schema) (json : JsonValue) : Bool :=
  match validateJson s json with
  | .ok () => true
  | .error _ => false

/-- **`validateOneOf` counts**: it accepts exactly when the alternatives that
validate, with the one already `found`, number one. -/
theorem validateOneOf_ok_iff (schemas : List Schema) (json : JsonValue) (idx : Nat)
    (found : Option Nat) :
    validateOneOf schemas json idx found = .ok () ↔
      (if found.isSome then 1 else 0) + schemas.countP (accepts · json) = 1 := by
  induction schemas generalizing idx found with
  | nil => cases found <;> simp [validateOneOf]
  | cons s rest ih =>
    rw [validateOneOf.eq_def]
    simp only
    cases hv : validateJson s json with
    | ok u =>
      have ha : accepts s json = true := by simp [accepts, hv]
      cases found with
      | some i => simp [ha]
      | none => simp only [ih, List.countP_cons, ha]; simp
    | error e =>
      have ha : accepts s json = false := by simp [accepts, hv]
      simp only [ih, List.countP_cons, ha]; simp

/-- **A `oneOf` schema validates `json` exactly when one alternative does**
(2020-12 §10.2.1.3: "valid against exactly one schema"). Both directions: the
validator neither admits a value two alternatives accept (the fork's
`oneOf`, validated as `anyOf`) nor refuses one exactly one accepts. -/
theorem validateJson_oneOf_iff {s : Schema} (hk : s.kind = .oneOf) {schemas : List Schema}
    (ho : s.oneOf = some schemas) (json : JsonValue) :
    validateJson s json = .ok () ↔ schemas.countP (accepts · json) = 1 := by
  obtain ⟨kind, properties, addl, items, prefixItems, required, description, enum, minimum,
    maximum, anyOf, oneOf, minLength, maxLength, minItems, maxItems, refName⟩ := s
  simp only at hk ho
  subst hk ho
  rw [validateJson.eq_def]
  simp only
  rw [validateOneOf_ok_iff]; simp

end Json.Schema
