-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Validate
-- `import all`: the equivalence reasons about the validator's body.
import all JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema.Valid` — what JSON Schema 2020-12 says validates

`Valid s v` transcribes the specification's definitions of the keywords this
package implements, one conjunct per keyword, each independent of the others
(Core §7.1, §10; Validation §6). It is a `Prop`, written as the standard is
written — "every", "at least one", "exactly one", "not" — not as a procedure.

**`validateJson_ok_iff`: `validateJson s v = .ok () ↔ Valid s v`**, for every
schema and every value. The validator decides exactly the specification:
nothing it accepts is invalid, nothing it refuses is valid.

What `Valid` takes as primitive, each a definition transcribing 2020-12's own
(and `@[expose]`d in `JsonSchema2020.Validate`): `typeMatches` (an instance
type, Core §4.2.1 and Validation §6.1.1: `integer` is a number with a zero
fractional part), `jsonEq` (instance equality, Core §4.2.2), `decimalLt` (the
order of numbers, over exact decimals), `isMultipleOf` (Validation §6.2.1),
and `countWithin` (a count between optional bounds).

The keyword `oneOf` counts with classical decidability: "exactly one" is the
number of alternatives that are `Valid` being one.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- `type` (Validation §6.1.1): absent, or the value is of one of the types. -/
@[expose] def TypeOk (ts : List InstanceType) (v : JsonValue) : Prop :=
  ts = [] ∨ ∃ t ∈ ts, typeMatches t v = true

/-- The numeric keywords (Validation §6.2): inclusive and exclusive bounds,
`multipleOf`. -/
@[expose] def NumberOk (s : Schema) (n : Decimal) : Prop :=
  (s.minimum.all fun lo => !decimalLt n lo) = true ∧
  (s.maximum.all fun hi => !decimalLt hi n) = true ∧
  (s.exclusiveMinimum.all (decimalLt · n)) = true ∧
  (s.exclusiveMaximum.all (decimalLt n ·)) = true ∧
  (s.multipleOf.all (isMultipleOf n)) = true

open Classical in
/-- **A value is valid against a schema**, as 2020-12 defines it: every
keyword holds (module docstring). -/
@[expose] noncomputable def Valid (s : Schema) (v : JsonValue) : Prop :=
  TypeOk s.type v ∧
  (∀ vals, s.enum = some vals → ∃ e ∈ vals, jsonEq e v = true) ∧
  (∀ c, s.const = some c → jsonEq c v = true) ∧
  (match v with
   | .num n => NumberOk s n
   | .str t => countWithin t.length s.minLength s.maxLength = true
   | .arr items =>
       countWithin items.length s.minItems s.maxItems = true ∧
       (∀ i (h1 : i < s.prefixItems.length) (h2 : i < items.length),
          Valid s.prefixItems[i] items[i]) ∧
       (∀ it, s.items = some it → ∀ x ∈ items.drop s.prefixItems.length, Valid it x)
   | .obj ms =>
       s.constrainsObjects = true →
       (names ms).Nodup ∧
       (∀ r ∈ s.required, (member? ms r).isSome) ∧
       countWithin ms.length s.minProperties s.maxProperties = true ∧
       (∀ d ∈ s.dependentRequired, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome) ∧
       (∀ p ∈ s.properties, ∀ x, member? ms p.1 = some x → Valid p.2 x) ∧
       (∀ a, s.additionalProperties = some a →
          ∀ m ∈ ms, m.1 ∉ s.properties.map (·.1) → Valid a m.2)
   | _ => True) ∧
  (∀ a ∈ s.allOf, Valid a v) ∧
  (s.anyOf ≠ [] → ∃ a, ∃ (_ : a ∈ s.anyOf), Valid a v) ∧
  (s.oneOf ≠ [] → (s.oneOf.attach.countP fun a => decide (Valid a.1 v)) = 1) ∧
  (∀ n, s.not = some n → ¬ Valid n v) ∧
  (∀ c, s.«if» = some c →
    (Valid c v → ∀ t, s.«then» = some t → Valid t v) ∧
    (¬ Valid c v → ∀ e, s.«else» = some e → Valid e v))
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_mem_lt (List.getElem_mem ‹_ < s.prefixItems.length›)
       have := Schema.sizeOf_prefixItems_lt s; omega)
    | (have := Schema.sizeOf_items_lt s ‹_›; omega)
    | (have := Schema.sizeOf_prop_lt ‹_ ∈ s.properties›
       have := Schema.sizeOf_properties_lt s; omega)
    | (have := Schema.sizeOf_additional_lt s ‹_›; omega)
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.allOf›; have := Schema.sizeOf_allOf_lt s; omega)
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.anyOf›; have := Schema.sizeOf_anyOf_lt s; omega)
    | (rename_i a; have := Schema.sizeOf_mem_lt a.2; have := Schema.sizeOf_oneOf_lt s; omega)
    | (have := Schema.sizeOf_not_lt s ‹_›; omega)
    | (have := Schema.sizeOf_if_lt s ‹_›; omega)
    | (have := Schema.sizeOf_then_lt s ‹_›; omega)
    | (have := Schema.sizeOf_else_lt s ‹_›; omega)

/-! ## The keywords, one at a time -/

theorem checkType_ok_iff (ts : List InstanceType) (v : JsonValue) :
    checkType ts v = .ok () ↔ TypeOk ts v := by
  unfold checkType TypeOk
  by_cases h : (ts.isEmpty || ts.any (typeMatches · v)) = true
  · simp only [h, ite_true, true_iff]
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at h
    exact h
  · simp only [h, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, not_or] at h
    constructor
    · intro he; split at he <;> (try split at he) <;> cases he
    · rintro (h1 | h2)
      · exact absurd h1 h.1
      · exact absurd h2 h.2

theorem checkEnum_ok_iff (e : Option (List JsonValue)) (v : JsonValue) :
    checkEnum e v = .ok () ↔ ∀ vals, e = some vals → ∃ x ∈ vals, jsonEq x v = true := by
  cases e with
  | none => simp [checkEnum]
  | some vals =>
    simp only [checkEnum, Option.some.injEq, forall_eq']
    split <;> rename_i h
    · simpa using h
    · simp only [List.any_eq_true, not_exists, not_and] at h
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      exact fun x hx => by simpa using h x hx

theorem checkConst_ok_iff (c : Option JsonValue) (v : JsonValue) :
    checkConst c v = .ok () ↔ ∀ x, c = some x → jsonEq x v = true := by
  cases c with
  | none => simp [checkConst]
  | some x =>
    simp only [checkConst, Option.some.injEq, forall_eq']
    split <;> rename_i h <;> simp [h]

theorem validateNumber_ok_iff (s : Schema) (n : Decimal) :
    validateNumber s n = .ok () ↔ NumberOk s n := by
  unfold validateNumber NumberOk
  simp only [both_ok_iff, validateRange, validateExclusive]
  cases hm : s.multipleOf with
  | none =>
    simp only [validateMultipleOf, Option.all_none, and_true]
    split <;> split <;> simp_all
  | some d =>
    simp only [validateMultipleOf, Option.all_some]
    split <;> split <;> split <;> simp_all

theorem validateString_ok_iff (s : Schema) (t : String) :
    validateString s t = .ok () ↔ countWithin t.length s.minLength s.maxLength = true := by
  unfold validateString; split <;> simp_all

theorem checkRequired_ok_iff (req : List String) (ms : Members) :
    checkRequired req ms = .ok () ↔ ∀ r ∈ req, (member? ms r).isSome := by
  induction req with
  | nil => simp [checkRequired]
  | cons r rest ih =>
    unfold checkRequired
    cases h : member? ms r with
    | none => simp [h]
    | some x => simp [h, ih]

theorem checkDependentRequired_ok_iff (ms : Members) (deps : List (String × List String)) :
    checkDependentRequired ms deps = .ok () ↔
      ∀ d ∈ deps, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome := by
  induction deps with
  | nil => simp [checkDependentRequired]
  | cons p rest ih =>
    obtain ⟨dep, fs⟩ := p
    unfold checkDependentRequired
    cases hd : member? ms dep with
    | none => simp [hd, ih]
    | some v =>
      simp only
      cases hf : fs.find? (fun f => (member? ms f).isNone) with
      | some f =>
        simp only [reduceCtorEq, false_iff]
        intro hall
        have hf' := List.find?_some hf
        have hm := List.mem_of_find?_eq_some hf
        have := hall (dep, fs) List.mem_cons_self (by simp [hd]) f hm
        simp_all
      | none =>
        simp only [ih, List.forall_mem_cons, hd, Option.isSome_some, forall_const]
        have hall : ∀ f ∈ fs, (member? ms f).isSome := fun f hf2 => by
          have := List.find?_eq_none.mp hf f hf2
          exact Option.isSome_iff_ne_none.mpr (by simpa using this)
        exact ⟨fun h => ⟨hall, h⟩, fun h => h.2⟩

theorem validateObjectCounts_ok_iff (s : Schema) (ms : Members) :
    validateObjectCounts s ms = .ok () ↔
      countWithin ms.length s.minProperties s.maxProperties = true ∧
      ∀ d ∈ s.dependentRequired, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome := by
  unfold validateObjectCounts
  rw [← checkDependentRequired_ok_iff]
  split <;> simp_all

/-! ## The subschema loops, given the equivalence for their subschemas -/

/-- The equivalence, assumed for a subschema. -/
abbrev Agrees (a : Schema) : Prop := ∀ v, validateJson a v = .ok () ↔ Valid a v

theorem validatePrefixItems_ok_iff' (schemas : List Schema) (items : List JsonValue) (idx : Nat)
    (ih : ∀ a ∈ schemas, Agrees a) :
    validatePrefixItems schemas items idx = .ok () ↔
      ∀ i (h1 : i < schemas.length) (h2 : i < items.length), Valid schemas[i] items[i] := by
  induction schemas generalizing items idx with
  | nil => simp [validatePrefixItems]
  | cons s ss ihl =>
    cases items with
    | nil => simp [validatePrefixItems]
    | cons x xs =>
      rw [validatePrefixItems]
      have hs := ih s List.mem_cons_self
      have hss : ∀ a ∈ ss, Agrees a := fun a ha => ih a (List.mem_cons_of_mem _ ha)
      cases h : validateJson s x with
      | error e =>
        simp only [reduceCtorEq, false_iff, Classical.not_forall]
        refine ⟨0, by simp, by simp, ?_⟩
        simp only [List.getElem_cons_zero]
        rw [← hs]; simp [h]
      | ok u =>
        simp only
        rw [ihl xs (idx + 1) hss]
        have hv : Valid s x := (hs x).mp (by cases u; exact h)
        constructor
        · intro hall i h1 h2
          cases i with
          | zero => simpa using hv
          | succ j => simpa using hall j (by simpa using h1) (by simpa using h2)
        · intro hall i h1 h2
          have := hall (i + 1) (by simpa using h1) (by simpa using h2)
          simpa using this

theorem validateArrayItems_ok_iff (it : Schema) (items : List JsonValue) (idx : Nat)
    (ih : Agrees it) :
    validateArrayItems it items idx = .ok () ↔ ∀ x ∈ items, Valid it x := by
  induction items generalizing idx with
  | nil => simp [validateArrayItems]
  | cons x xs ihl =>
    rw [validateArrayItems]
    cases h : validateJson it x with
    | error e =>
      simp only [reduceCtorEq, false_iff, List.forall_mem_cons, not_and]
      intro hv; rw [← ih] at hv; simp [h] at hv
    | ok u => cases u; simp [ihl, (ih x).mp h]

theorem validateProps_ok_iff (props : List (String × Schema)) (ms : Members)
    (ih : ∀ p ∈ props, Agrees p.2) :
    validateProps props ms = .ok () ↔
      ∀ p ∈ props, ∀ x, member? ms p.1 = some x → Valid p.2 x := by
  induction props with
  | nil => simp [validateProps]
  | cons p rest ihl =>
    obtain ⟨n, ps⟩ := p
    have hp := ih (n, ps) List.mem_cons_self
    have hrest : ∀ q ∈ rest, Agrees q.2 := fun q hq => ih q (List.mem_cons_of_mem _ hq)
    rw [validateProps]
    cases hm : member? ms n with
    | none => simp [hm, ihl hrest]
    | some x =>
      simp only
      cases h : validateJson ps x with
      | error e =>
        simp only [reduceCtorEq, false_iff, List.forall_mem_cons, not_and]
        intro hv; have := (hp x).mpr (hv x hm); simp [h] at this
      | ok u =>
        cases u
        simp only [ihl hrest, List.forall_mem_cons, hm, Option.some.injEq, forall_eq']
        exact ⟨fun h2 => ⟨(hp x).mp h, h2⟩, fun h2 => h2.2⟩

theorem validateAdditional_ok_iff (props : List (String × Schema)) (extra : Schema) (ms : Members)
    (ih : Agrees extra) :
    validateAdditional props extra ms = .ok () ↔
      ∀ m ∈ ms, m.1 ∉ props.map (·.1) → Valid extra m.2 := by
  induction ms with
  | nil => simp [validateAdditional]
  | cons m rest ihl =>
    obtain ⟨n, x⟩ := m
    rw [validateAdditional]
    by_cases hn : (props.map (·.1)).contains n = true
    · simp only [hn, ite_true, ihl, List.forall_mem_cons]
      have : n ∈ props.map (·.1) := by simpa using hn
      exact ⟨fun h => ⟨fun h2 => absurd this h2, h⟩, fun h => h.2⟩
    · simp only [hn, Bool.false_eq_true, ite_false]
      have hn' : n ∉ props.map (·.1) := by simpa using hn
      cases h : validateJson extra x with
      | error e =>
        simp only [List.forall_mem_cons]
        constructor
        · intro hc; split at hc <;> cases hc
        · intro hc; have := (ih x).mpr (hc.1 hn'); simp [h] at this
      | ok u => cases u; simp [ihl, (ih x).mp h]

theorem validateAllOf_ok_iff (l : List Schema) (v : JsonValue) (idx : Nat)
    (ih : ∀ a ∈ l, Agrees a) :
    validateAllOf l v idx = .ok () ↔ ∀ a ∈ l, Valid a v := by
  induction l generalizing idx with
  | nil => simp [validateAllOf]
  | cons a rest ihl =>
    rw [validateAllOf]
    have ha := ih a List.mem_cons_self
    have hr : ∀ b ∈ rest, Agrees b := fun b hb => ih b (List.mem_cons_of_mem _ hb)
    cases h : validateJson a v with
    | error e =>
      simp only [reduceCtorEq, false_iff, List.forall_mem_cons, not_and]
      intro hv; have := (ha v).mpr hv; simp [h] at this
    | ok u => cases u; simp [ihl _ hr, (ha v).mp h]

theorem validateAnyOf_ok_iff (l : List Schema) (v : JsonValue) (ih : ∀ a ∈ l, Agrees a) :
    validateAnyOf l v = .ok () ↔ ∃ a, ∃ (_ : a ∈ l), Valid a v := by
  induction l with
  | nil => simp [validateAnyOf]
  | cons a rest ihl =>
    rw [validateAnyOf]
    have ha := ih a List.mem_cons_self
    have hr : ∀ b ∈ rest, Agrees b := fun b hb => ih b (List.mem_cons_of_mem _ hb)
    cases h : validateJson a v with
    | ok u =>
      cases u
      simp only [true_iff]
      exact ⟨a, List.mem_cons_self, (ha v).mp h⟩
    | error e =>
      simp only [ihl hr]
      constructor
      · rintro ⟨b, hb, hv⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hv⟩
      · rintro ⟨b, hb, hv⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · have := (ha v).mpr hv; simp [h] at this
        · exact ⟨b, hb, hv⟩

/-- Does `json` validate against `s`?

`@[expose]`d: a decidable specification — `validateOneOf_ok_iff` counts the
alternatives through it. -/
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

open Classical in
theorem countP_accepts (l : List Schema) (v : JsonValue) (ih : ∀ a ∈ l, Agrees a) :
    l.countP (accepts · v) = (l.attach.countP fun a => decide (Valid a.1 v)) := by
  rw [List.countP_attach (p := fun a => decide (Valid a v))]
  apply List.countP_congr
  intro a ha
  have := ih a ha v
  simp only [accepts, decide_eq_true_eq]
  cases h : validateJson a v with
  | ok u => cases u; simp [this.mp h]
  | error e => simp only [Bool.false_eq_true, false_iff]; intro hv; have := this.mpr hv; simp [h] at this

/-! ## The keywords of the value's type, and the applicators -/

theorem validateKind_ok_iff (s : Schema) (v : JsonValue)
    (hPre : ∀ a ∈ s.prefixItems, Agrees a) (hIt : ∀ it, s.items = some it → Agrees it)
    (hProps : ∀ p ∈ s.properties, Agrees p.2)
    (hAdd : ∀ a, s.additionalProperties = some a → Agrees a) :
    validateKind s v = .ok () ↔
      (match v with
       | .num n => NumberOk s n
       | .str t => countWithin t.length s.minLength s.maxLength = true
       | .arr items =>
           countWithin items.length s.minItems s.maxItems = true ∧
           (∀ i (h1 : i < s.prefixItems.length) (h2 : i < items.length),
              Valid s.prefixItems[i] items[i]) ∧
           (∀ it, s.items = some it → ∀ x ∈ items.drop s.prefixItems.length, Valid it x)
       | .obj ms =>
           s.constrainsObjects = true →
           (names ms).Nodup ∧
           (∀ r ∈ s.required, (member? ms r).isSome) ∧
           countWithin ms.length s.minProperties s.maxProperties = true ∧
           (∀ d ∈ s.dependentRequired, (member? ms d.1).isSome → ∀ f ∈ d.2, (member? ms f).isSome) ∧
           (∀ p ∈ s.properties, ∀ x, member? ms p.1 = some x → Valid p.2 x) ∧
           (∀ a, s.additionalProperties = some a →
              ∀ m ∈ ms, m.1 ∉ s.properties.map (·.1) → Valid a m.2)
       | _ => True) := by
  unfold validateKind
  cases v with
  | num n => exact validateNumber_ok_iff s n
  | str t => exact validateString_ok_iff s t
  | null => simp
  | bool => simp
  | arr items =>
    simp only
    by_cases hc : countWithin items.length s.minItems s.maxItems = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false, true_and, both_ok_iff]
      refine and_congr (validatePrefixItems_ok_iff' _ _ _ hPre) ?_
      split
      · rename_i it hit
        rw [validateArrayItems_ok_iff _ _ _ (hIt it hit)]
        constructor
        · intro h it' hit'; rw [hit] at hit'; cases hit'; exact h
        · intro h; exact h it hit
      · rename_i hit
        simp [hit]
    · simp only [hc, Bool.not_false, ite_true, reduceCtorEq, false_iff, not_and]
      intro h; simp_all
  | obj ms =>
    simp only
    by_cases hco : s.constrainsObjects = true
    case neg => simp [hco]
    simp only [hco, Bool.not_true, Bool.false_eq_true, ite_false, forall_const]
    cases hr : Parse.firstRepeated (names ms) with
    | some k =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hn
      have := (Parse.firstRepeated_eq_none_iff _).mpr hn
      rw [hr] at this; cases this
    | none =>
      have hn := (Parse.firstRepeated_eq_none_iff _).mp hr
      simp only [both_ok_iff, checkRequired_ok_iff, validateObjectCounts_ok_iff, hn, true_and,
        and_assoc]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (validateProps_ok_iff _ _ hProps) ?_)))
      split
      · rename_i a ha
        rw [validateAdditional_ok_iff _ _ _ (hAdd a ha)]
        constructor
        · intro h a' ha'; rw [ha] at ha'; cases ha'; exact h
        · intro h; exact h a ha
      · rename_i ha
        simp [ha]

theorem validateAnyOfKw_ok_iff (l : List Schema) (v : JsonValue) (ih : ∀ a ∈ l, Agrees a) :
    validateAnyOfKw l v = .ok () ↔ (l ≠ [] → ∃ a, ∃ (_ : a ∈ l), Valid a v) := by
  unfold validateAnyOfKw
  split
  · simp
  · rename_i a rest
    rw [validateAnyOf_ok_iff _ _ ih]
    simp

open Classical in
theorem validateOneOfKw_ok_iff (l : List Schema) (v : JsonValue) (ih : ∀ a ∈ l, Agrees a) :
    validateOneOfKw l v = .ok () ↔
      (l ≠ [] → (l.attach.countP fun a => decide (Valid a.1 v)) = 1) := by
  unfold validateOneOfKw
  split
  · simp
  · rename_i a rest
    rw [validateOneOf_ok_iff, ← countP_accepts _ _ ih]
    simp

theorem validateNot_ok_iff (s : Schema) (v : JsonValue) (ih : ∀ n, s.not = some n → Agrees n) :
    validateNot s v = .ok () ↔ ∀ n, s.not = some n → ¬ Valid n v := by
  unfold validateNot
  split
  · rename_i n hn
    have hnv := ih n hn v
    constructor
    · intro hm n' hn'; rw [hn] at hn'; cases hn'
      intro hv; rw [← hnv] at hv; rw [hv] at hm; cases hm
    · intro h
      cases hr : validateJson n v with
      | ok u => cases u; exact absurd (hnv.mp hr) (h n hn)
      | error e => simp
  · rename_i hn; simp [hn]

theorem validateIf_ok_iff (s : Schema) (v : JsonValue)
    (ihc : ∀ c, s.«if» = some c → Agrees c) (iht : ∀ t, s.«then» = some t → Agrees t)
    (ihe : ∀ e, s.«else» = some e → Agrees e) :
    validateIf s v = .ok () ↔
      ∀ c, s.«if» = some c →
        (Valid c v → ∀ t, s.«then» = some t → Valid t v) ∧
        (¬ Valid c v → ∀ e, s.«else» = some e → Valid e v) := by
  unfold validateIf
  split
  · rename_i c hc
    have hcv := ihc c hc v
    have thenPart : ∀ (hok : validateJson c v = .ok ()),
        ((match _ht : s.«then» with
          | some t =>
            match validateJson t v with
            | .ok () => .ok ()
            | .error e => .error (.thenInvalid e)
          | none => .ok ()) : Except ValidationError Unit) = .ok () ↔
        ∀ t, s.«then» = some t → Valid t v := fun _ => by
      split
      · rename_i t ht
        have htv := iht t ht v
        constructor
        · intro hm t' ht'; rw [ht] at ht'; cases ht'
          split at hm
          · rename_i hr; exact htv.mp hr
          · cases hm
        · intro h; rw [htv.mpr (h t ht)]
      · rename_i ht; simp [ht]
    have elsePart :
        ((match _he : s.«else» with
          | some e =>
            match validateJson e v with
            | .ok () => .ok ()
            | .error err => .error (.elseInvalid err)
          | none => .ok ()) : Except ValidationError Unit) = .ok () ↔
        ∀ e, s.«else» = some e → Valid e v := by
      split
      · rename_i e he
        have hev := ihe e he v
        constructor
        · intro hm e' he'; rw [he] at he'; cases he'
          split at hm
          · rename_i hr; exact hev.mp hr
          · cases hm
        · intro h; rw [hev.mpr (h e he)]
      · rename_i he; simp [he]
    constructor
    · intro hm c' hc'
      rw [hc] at hc'; cases hc'
      cases hcr : validateJson c v with
      | ok u =>
        cases u
        rw [hcr] at hm
        exact ⟨fun _ => (thenPart hcr).mp hm, fun hn => absurd (hcv.mp hcr) hn⟩
      | error err =>
        rw [hcr] at hm
        exact ⟨fun hv => (by rw [← hcv, hcr] at hv; cases hv), fun _ => elsePart.mp hm⟩
    · intro h
      have ⟨hthen, helse⟩ := h c hc
      cases hcr : validateJson c v with
      | ok u => cases u; exact (thenPart hcr).mpr (hthen (hcv.mp hcr))
      | error err =>
        exact elsePart.mpr (helse fun hv => (by rw [← hcv, hcr] at hv; cases hv))
  · rename_i hc; simp [hc]

/-! ## The equivalence -/

/-- **The validator decides exactly what 2020-12 says**: for every schema
and every value, `validateJson s v` succeeds if and only if `Valid s v` —
every keyword, as the specification defines it, holds. -/
theorem validateJson_ok_iff (s : Schema) (v : JsonValue) :
    validateJson s v = .ok () ↔ Valid s v := by
  rw [validateJson.eq_def, Valid.eq_def]
  rw [both_ok_iff, both_ok_iff, both_ok_iff, both_ok_iff, both_ok_iff, both_ok_iff,
    both_ok_iff, both_ok_iff, checkType_ok_iff, checkEnum_ok_iff, checkConst_ok_iff,
    validateKind_ok_iff s v (fun a _ w => validateJson_ok_iff a w)
      (fun it _ w => validateJson_ok_iff it w) (fun p _ w => validateJson_ok_iff p.2 w)
      (fun a _ w => validateJson_ok_iff a w),
    validateAllOf_ok_iff _ _ _ (fun a _ w => validateJson_ok_iff a w),
    validateAnyOfKw_ok_iff _ _ (fun a _ w => validateJson_ok_iff a w),
    validateOneOfKw_ok_iff _ _ (fun a _ w => validateJson_ok_iff a w),
    validateNot_ok_iff _ _ (fun n _ w => validateJson_ok_iff n w),
    validateIf_ok_iff _ _ (fun c _ w => validateJson_ok_iff c w)
      (fun t _ w => validateJson_ok_iff t w) (fun e _ w => validateJson_ok_iff e w)]
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.prefixItems›
       have := Schema.sizeOf_prefixItems_lt s; omega)
    | (have := Schema.sizeOf_items_lt s ‹_›; omega)
    | (have := Schema.sizeOf_prop_lt ‹_ ∈ s.properties›
       have := Schema.sizeOf_properties_lt s; omega)
    | (have := Schema.sizeOf_additional_lt s ‹_›; omega)
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.allOf›; have := Schema.sizeOf_allOf_lt s; omega)
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.anyOf›; have := Schema.sizeOf_anyOf_lt s; omega)
    | (have := Schema.sizeOf_mem_lt ‹_ ∈ s.oneOf›; have := Schema.sizeOf_oneOf_lt s; omega)
    | (have := Schema.sizeOf_not_lt s ‹_›; omega)
    | (have := Schema.sizeOf_if_lt s ‹_›; omega)
    | (have := Schema.sizeOf_then_lt s ‹_›; omega)
    | (have := Schema.sizeOf_else_lt s ‹_›; omega)

/-- **`validate` is `Valid`**: the public entry point decides the
specification. -/
theorem validate_ok_iff (s : Schema) (v : JsonValue) : validate s v = .ok () ↔ Valid s v :=
  validateJson_ok_iff s v

end Json.Schema
