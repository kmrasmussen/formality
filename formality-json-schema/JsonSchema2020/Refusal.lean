-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Semantics
-- `import all`: the decision's proofs reason about the validator's body,
-- which no other package sees.
import all JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema.verdict` — valid, invalid, or refused

**The defect this module closes** (finding S1, found by the
differential farm). An instance object that names a member twice
(`{"a":1,"a":2}`) is refused by a schema that constrains objects (Kasper's decision of 2026-11-16,
"repeated member names"). The validator
`validateJson` has two outcomes, so the refusal was an *invalid* verdict — and
`not` turns invalid into valid:

```
{"not":{"type":"object"}}       {"a":1,"a":2}   VALID
{"not":{"required":["a"]}}      {"a":1,"a":2}   VALID
{"not":{"maxProperties":1}}     {"a":1,"a":2}   VALID
{"not":{"const":{"a":1}}}       {"a":1,"a":1}   VALID
```

The last is the same hazard through `const`, a keyword the decision's
`constrainsObjects` did not list: read last-wins (as jsonschema does) the
instance IS `{"a":1}`. A guard written as a negation was passed by repeating a
key. `anyOf`, `oneOf` and `if` read a refusal as a failure the same way.

## The design: refusal is decided first, and statically

A refusal is not a verdict about the instance; it is the validator declining
to give one. So it must not flow through the applicators as a Boolean. Three
outcomes (`Verdict`): `valid`, `invalid e`, `refused name`.

**When an instance is refused** (`Refused`, an inductive: each constructor a
rule). At some location of the instance holding an object with a repeated
name, *a subschema that applies there* constrains it:

* `object` — the subschema constrains objects (`constrainsObjects`: `type`
  lists `object`, or an object keyword is present) and the object at its
  location repeats a name: Kasper's 2026-11-16 decision, as it was;
* `compared` — the subschema has `enum` or `const` and the instance at its
  location holds an object repeating a name, at any depth: equality (Core
  §4.2.2) compares the whole value, so it constrains every object in it. This
  is the decision extended to the keywords it missed (the fourth line above);
* `prefixItem`, `item`, `property`, `additional`, `allOf`, `anyOf`, `oneOf`,
  `not`, `if`, `then`, `else` — the subschemas 2020-12 applies at a location
  (Core §10) carry the rule there. `then` and `else` are both included
  whatever `if` decides: the rule is about what the schema *says* at a
  location, not about which branch a two-valued evaluation took. This is the
  fail-closed reading, and it makes `Refused` independent of `Valid`.

**The verdict** (`verdict`): refused when `refusal?` — the decision of
`Refused` (`refusal?_isSome_iff`) — finds one; otherwise `validateJson`'s two
outcomes. Where nothing is refused, no applying subschema constrains a
repeated-name object, so `validateJson`'s own duplicate check never fires and
its `not` never sees a refusal.

What it buys, proved:

* `verdict_valid_iff` — **`verdict s v = .valid ↔ ¬ Refused s v ∧ Valid s v`**:
  acceptance is the specification's, and the specification refuses before it
  judges.
* `verdict_refused_iff` — refused exactly when `Refused`.
* `Refused.negation` — a negation refuses whatever its operand refuses, so
  **no `not` turns a refusal into acceptance**; `JsonSchemaTest.refusedNegationSpec`
  (`JsonSchemaEvaluated`) is the `Formality.Spec` whose counter is the
  validator before this module, rejected on the farm's repro.
* `not_refused_of_unique` — an instance with no repeated name anywhere is
  never refused: for such instances `verdict` is `validateJson`.

`validateJson` and `validateJson_ok_iff` are unchanged: the two-valued core
and its specification `Valid`. `validate` — the entry point every caller
runs — is now `verdict` read as an `Except` (a refusal is the error
`ValidationError.duplicateName`, as before); its specification is `validate_ok_iff`.
-/

namespace Json.Schema

open Rfc8259 (JsonValue)

/-! ## Repeated names, at any depth -/

/-- **`v` holds an object that names a member twice**, itself or at any
depth. -/
inductive RepeatsName : JsonValue → Prop
  /-- This object repeats a name. -/
  | here {ms : Members} : ¬ (names ms).Nodup → RepeatsName (.obj ms)
  /-- An item does. -/
  | item {items : List JsonValue} {x : JsonValue} : x ∈ items → RepeatsName x → RepeatsName (.arr items)
  /-- A member's value does. -/
  | member {ms : Members} {m : String × JsonValue} : m ∈ ms → RepeatsName m.2 →
      RepeatsName (.obj ms)

/-- A member's value is smaller than the member list. -/
theorem sizeOf_snd_lt_of_mem {ms : Members} {m : String × JsonValue} (h : m ∈ ms) :
    sizeOf m.2 < sizeOf ms := by
  obtain ⟨k, w⟩ := m
  have := List.sizeOf_lt_of_mem h
  simp at this ⊢; omega

/-- A repeated name in `v`, at any depth: the decision of `RepeatsName`
(`repeatedName?_isSome_iff`), and the name a refusal reports. -/
def repeatedName? : JsonValue → Option String
  | .obj ms => (Parse.firstRepeated (names ms)).or
      (ms.attach.findSome? fun m => repeatedName? m.1.2)
  | .arr items => items.attach.findSome? fun x => repeatedName? x.1
  | _ => none
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  · have := sizeOf_snd_lt_of_mem m.2; omega
  · have := List.sizeOf_lt_of_mem x.2; omega

theorem repeatedName?_isSome_iff : ∀ v : JsonValue, (repeatedName? v).isSome ↔ RepeatsName v
  | .obj ms => by
    rw [repeatedName?]
    simp only [Option.isSome_or, Bool.or_eq_true, List.findSome?_isSome_iff, List.mem_attach,
      true_and, Subtype.exists]
    have hfr : (Parse.firstRepeated (names ms)).isSome = true ↔ ¬ (names ms).Nodup := by
      rw [← Parse.firstRepeated_eq_none_iff]; cases Parse.firstRepeated (names ms) <;> simp
    rw [hfr]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact .here h
      · exact .member hm ((repeatedName?_isSome_iff m.2).1 h)
    · intro h
      cases h with
      | here h => exact Or.inl h
      | member hm h => exact Or.inr ⟨_, hm, (repeatedName?_isSome_iff _).2 h⟩
  | .arr items => by
    rw [repeatedName?]
    simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, h⟩; exact .item hx ((repeatedName?_isSome_iff x).1 h)
    · intro h
      cases h with
      | item hx h => exact ⟨_, hx, (repeatedName?_isSome_iff _).2 h⟩
  | .null => by simp [repeatedName?]; nofun
  | .bool _ => by simp [repeatedName?]; nofun
  | .num _ => by simp [repeatedName?]; nofun
  | .str _ => by simp [repeatedName?]; nofun
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := sizeOf_snd_lt_of_mem ‹_ ∈ ms›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ items›; omega)

/-! ## When an instance is refused -/

/-- **The instance is refused by the schema**: at some location holding an
object that repeats a name, a subschema applying there constrains it (module
docstring). Each constructor is one rule. -/
inductive Refused : Schema → JsonValue → Prop
  /-- A schema that constrains objects, at an object that repeats a name
  (Kasper's decision of 2026-11-16, "repeated member names"). -/
  | object {s : Schema} {ms : Members} :
      s.constrainsObjects = true → ¬ (names ms).Nodup → Refused s (.obj ms)
  /-- `enum`/`const` compare the whole value (Core §4.2.2), objects inside it
  included. -/
  | compared {s : Schema} {v : JsonValue} :
      (s.enum.isSome || s.const.isSome) = true → RepeatsName v → Refused s v
  /-- `prefixItems`: an item, against the schema at its position. -/
  | prefixItem {s : Schema} {items : List JsonValue} {p : Schema} {x : JsonValue} :
      (p, x) ∈ s.prefixItems.zip items → Refused p x → Refused s (.arr items)
  /-- `items`: an item after the prefix. -/
  | item {s : Schema} {items : List JsonValue} {it : Schema} {x : JsonValue} :
      s.items = some it → x ∈ items.drop s.prefixItems.length → Refused it x →
      Refused s (.arr items)
  /-- `properties`: a named member's value. -/
  | property {s : Schema} {ms : Members} {p : String × Schema} {x : JsonValue} :
      p ∈ s.properties → member? ms p.1 = some x → Refused p.2 x → Refused s (.obj ms)
  /-- `additionalProperties`: a member `properties` does not name. -/
  | additional {s : Schema} {ms : Members} {a : Schema} {m : String × JsonValue} :
      s.additionalProperties = some a → m ∈ ms → m.1 ∉ s.properties.map Prod.fst →
      Refused a m.2 → Refused s (.obj ms)
  | allOf {s : Schema} {v : JsonValue} {a : Schema} : a ∈ s.allOf → Refused a v → Refused s v
  | anyOf {s : Schema} {v : JsonValue} {a : Schema} : a ∈ s.anyOf → Refused a v → Refused s v
  | oneOf {s : Schema} {v : JsonValue} {a : Schema} : a ∈ s.oneOf → Refused a v → Refused s v
  /-- `not`: what the operand refuses, the negation refuses — never accepts. -/
  | not {s : Schema} {v : JsonValue} {n : Schema} : s.not = some n → Refused n v → Refused s v
  | «if» {s : Schema} {v : JsonValue} {c : Schema} : s.«if» = some c → Refused c v → Refused s v
  | «then» {s : Schema} {v : JsonValue} {t : Schema} : s.«then» = some t → Refused t v → Refused s v
  | «else» {s : Schema} {v : JsonValue} {e : Schema} : s.«else» = some e → Refused e v → Refused s v

/-- The schema `{ not := n }`. -/
@[expose] def negation (n : Schema) : Schema := { not := some n }

/-- **A negation never turns a refusal into anything else.** -/
theorem Refused.negation {n : Schema} {v : JsonValue} (h : Refused n v) :
    Refused (Json.Schema.negation n) v :=
  .not rfl h

/-- **The decision of `Refused`** (`refusal?_isSome_iff`), with the repeated
name it found. -/
def refusal? (s : Schema) (v : JsonValue) : Option String :=
  (if s.enum.isSome || s.const.isSome then repeatedName? v else none).or <|
  (match v with
   | .obj ms =>
     (if s.constrainsObjects then Parse.firstRepeated (names ms) else none).or <|
     (s.properties.attach.findSome? fun (p : {p // p ∈ s.properties}) =>
        (member? ms p.1.1).bind fun x => refusal? p.1.2 x).or <|
     (match _ha : s.additionalProperties with
      | some a => ms.findSome? fun (m : String × JsonValue) =>
          if m.1 ∈ s.properties.map Prod.fst then none else refusal? a m.2
      | none => none)
   | .arr items =>
     ((s.prefixItems.zip items).attach.findSome?
        fun (px : {q // q ∈ s.prefixItems.zip items}) => refusal? px.1.1 px.1.2).or <|
     (match _hi : s.items with
      | some it => (items.drop s.prefixItems.length).findSome? fun x => refusal? it x
      | none => none)
   | _ => none).or <|
  (s.allOf.attach.findSome? fun (a : {a // a ∈ s.allOf}) => refusal? a.1 v).or <|
  (s.anyOf.attach.findSome? fun (a : {a // a ∈ s.anyOf}) => refusal? a.1 v).or <|
  (s.oneOf.attach.findSome? fun (a : {a // a ∈ s.oneOf}) => refusal? a.1 v).or <|
  (match _hn : s.not with | some n => refusal? n v | none => none).or <|
  (match _hc : s.«if» with | some c => refusal? c v | none => none).or <|
  (match _ht : s.«then» with | some t => refusal? t v | none => none).or <|
  (match _he : s.«else» with | some e => refusal? e v | none => none)
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_prop_lt p.2; have := Schema.sizeOf_properties_lt s; omega)
    | (have := Schema.sizeOf_additional_lt s _ha; omega)
    | (have := Schema.sizeOf_mem_lt (List.of_mem_zip (show (px.1.1, px.1.2) ∈ _ from px.2)).1
       have := Schema.sizeOf_prefixItems_lt s; omega)
    | (have := Schema.sizeOf_items_lt s _hi; omega)
    | (have := Schema.sizeOf_mem_lt a.2; have := Schema.sizeOf_allOf_lt s; omega)
    | (have := Schema.sizeOf_mem_lt a.2; have := Schema.sizeOf_anyOf_lt s; omega)
    | (have := Schema.sizeOf_mem_lt a.2; have := Schema.sizeOf_oneOf_lt s; omega)
    | (have := Schema.sizeOf_not_lt s _hn; omega)
    | (have := Schema.sizeOf_if_lt s _hc; omega)
    | (have := Schema.sizeOf_then_lt s _ht; omega)
    | (have := Schema.sizeOf_else_lt s _he; omega)

/-- **`refusal?` decides `Refused`.** -/
theorem refusal?_isSome_iff (s : Schema) (v : JsonValue) :
    (refusal? s v).isSome ↔ Refused s v := by
  have ih : ∀ t, sizeOf t < sizeOf s → ∀ w, (refusal? t w).isSome ↔ Refused t w :=
    fun t _ w => refusal?_isSome_iff t w
  have hfr : ∀ ms : Members, (Parse.firstRepeated (names ms)).isSome = true ↔ ¬ (names ms).Nodup := by
    intro ms; rw [← Parse.firstRepeated_eq_none_iff]; cases Parse.firstRepeated (names ms) <;> simp
  rw [refusal?.eq_def]
  simp only [Option.isSome_or, Bool.or_eq_true]
  constructor
  · rintro (hc | hk | ha | hy | ho | hn | hi | ht | he)
    · split at hc
      · exact .compared (by simpa only [Bool.or_eq_true] using ‹_›) ((repeatedName?_isSome_iff v).1 hc)
      · simp at hc
    · split at hk
      · rename_i ms
        simp only [Option.isSome_or, Bool.or_eq_true, List.findSome?_isSome_iff, List.mem_attach,
          true_and, Subtype.exists] at hk
        rcases hk with h1 | ⟨p, hp, h2⟩ | h3
        · split at h1
          · exact .object ‹_› ((hfr ms).1 h1)
          · simp at h1
        · cases hx : member? ms p.1 with
          | none => simp [hx] at h2
          | some x =>
            simp only [hx, Option.bind_some] at h2
            exact .property hp hx ((ih _ (by have := Schema.sizeOf_prop_lt hp; have := Schema.sizeOf_properties_lt s; omega) x).1 h2)
        · split at h3
          · rename_i a hadd
            simp only [List.findSome?_isSome_iff] at h3
            obtain ⟨m, hm, h3⟩ := h3
            split at h3
            · simp at h3
            · exact .additional hadd hm ‹_›
                ((ih a (Schema.sizeOf_additional_lt s hadd) m.2).1 h3)
          · simp at h3
      · rename_i items
        simp only [Option.isSome_or, Bool.or_eq_true, List.findSome?_isSome_iff, List.mem_attach,
          true_and, Subtype.exists] at hk
        rcases hk with ⟨⟨p, x⟩, hpx, h1⟩ | h2
        · exact .prefixItem hpx ((ih p (by have := Schema.sizeOf_mem_lt (List.of_mem_zip hpx).1; have := Schema.sizeOf_prefixItems_lt s; omega) x).1 h1)
        · split at h2
          · rename_i it hit
            simp only [List.findSome?_isSome_iff] at h2
            obtain ⟨x, hx, h2⟩ := h2
            exact .item hit hx ((ih it (Schema.sizeOf_items_lt s hit) x).1 h2)
          · simp at h2
      · simp at hk
    · simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists] at ha
      obtain ⟨a, hm, h⟩ := ha
      exact .allOf hm ((ih a (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_allOf_lt s; omega) v).1 h)
    · simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists] at hy
      obtain ⟨a, hm, h⟩ := hy
      exact .anyOf hm ((ih a (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_anyOf_lt s; omega) v).1 h)
    · simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists] at ho
      obtain ⟨a, hm, h⟩ := ho
      exact .oneOf hm ((ih a (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_oneOf_lt s; omega) v).1 h)
    · split at hn
      · rename_i n hs; exact .not hs ((ih n (Schema.sizeOf_not_lt s hs) v).1 hn)
      · simp at hn
    · split at hi
      · rename_i c hs; exact .if hs ((ih c (Schema.sizeOf_if_lt s hs) v).1 hi)
      · simp at hi
    · split at ht
      · rename_i t hs; exact .then hs ((ih t (Schema.sizeOf_then_lt s hs) v).1 ht)
      · simp at ht
    · split at he
      · rename_i e hs; exact .else hs ((ih e (Schema.sizeOf_else_lt s hs) v).1 he)
      · simp at he
  · intro h
    cases h with
    | compared hc hr =>
      left; rw [ite_eq_left (by simpa only [Bool.or_eq_true] using hc)]; exact (repeatedName?_isSome_iff v).2 hr
    | object hc hd =>
      right; left
      simp only [Option.isSome_or, Bool.or_eq_true, hc, ite_true, (hfr _).2 hd, true_or]
    | property hp hx hr =>
      right; left
      simp only [Option.isSome_or, Bool.or_eq_true, List.findSome?_isSome_iff, List.mem_attach,
        true_and, Subtype.exists]
      refine Or.inr (Or.inl ⟨_, hp, ?_⟩)
      rw [hx, Option.bind_some]
      exact (ih _ (by have := Schema.sizeOf_prop_lt hp; have := Schema.sizeOf_properties_lt s; omega) _).2 hr
    | additional hadd hm hn hr =>
      right; left
      simp only [Option.isSome_or, Bool.or_eq_true]
      refine Or.inr (Or.inr ?_)
      split
      · rename_i a' hadd'
        rw [hadd] at hadd'; cases hadd'
        rw [List.findSome?_isSome_iff]
        refine ⟨_, hm, ?_⟩
        rw [ite_eq_right hn]
        exact (ih _ (Schema.sizeOf_additional_lt s hadd) _).2 hr
      · rename_i hnone; rw [hadd] at hnone; cases hnone
    | prefixItem hpx hr =>
      right; left
      simp only [Option.isSome_or, Bool.or_eq_true, List.findSome?_isSome_iff, List.mem_attach,
        true_and, Subtype.exists]
      exact Or.inl ⟨_, hpx, (ih _ (by have := Schema.sizeOf_mem_lt (List.of_mem_zip hpx).1; have := Schema.sizeOf_prefixItems_lt s; simp only at *; omega) _).2 hr⟩
    | item hit hx hr =>
      right; left
      simp only [Option.isSome_or, Bool.or_eq_true]
      refine Or.inr ?_
      split
      · rename_i it' hit'
        rw [hit] at hit'; cases hit'
        rw [List.findSome?_isSome_iff]
        exact ⟨_, hx, (ih _ (Schema.sizeOf_items_lt s hit) _).2 hr⟩
      · rename_i hnone; rw [hit] at hnone; cases hnone
    | allOf hm hr =>
      right; right; left
      simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists]
      exact ⟨_, hm, (ih _ (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_allOf_lt s; omega) _).2 hr⟩
    | anyOf hm hr =>
      right; right; right; left
      simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists]
      exact ⟨_, hm, (ih _ (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_anyOf_lt s; omega) _).2 hr⟩
    | oneOf hm hr =>
      right; right; right; right; left
      simp only [List.findSome?_isSome_iff, List.mem_attach, true_and, Subtype.exists]
      exact ⟨_, hm, (ih _ (by have := Schema.sizeOf_mem_lt hm; have := Schema.sizeOf_oneOf_lt s; omega) _).2 hr⟩
    | «not» hs hr =>
      right; right; right; right; right; left
      split
      · rename_i n' hs'; rw [hs] at hs'; cases hs'
        exact (ih _ (Schema.sizeOf_not_lt s hs) _).2 hr
      · rename_i hnone; rw [hs] at hnone; cases hnone
    | «if» hs hr =>
      right; right; right; right; right; right; left
      split
      · rename_i n' hs'; rw [hs] at hs'; cases hs'
        exact (ih _ (Schema.sizeOf_if_lt s hs) _).2 hr
      · rename_i hnone; rw [hs] at hnone; cases hnone
    | «then» hs hr =>
      right; right; right; right; right; right; right; left
      split
      · rename_i n' hs'; rw [hs] at hs'; cases hs'
        exact (ih _ (Schema.sizeOf_then_lt s hs) _).2 hr
      · rename_i hnone; rw [hs] at hnone; cases hnone
    | «else» hs hr =>
      right; right; right; right; right; right; right; right
      split
      · rename_i n' hs'; rw [hs] at hs'; cases hs'
        exact (ih _ (Schema.sizeOf_else_lt s hs) _).2 hr
      · rename_i hnone; rw [hs] at hnone; cases hnone
termination_by sizeOf s
decreasing_by assumption

/-! ## A refusal is about a repeated name -/

theorem mem_of_member? {ms : Members} {k : String} {x : JsonValue} (h : member? ms k = some x) :
    (k, x) ∈ ms := by
  unfold member? at h
  cases hf : ms.find? (·.1 == k) with
  | none => simp [hf] at h
  | some m =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hk := List.find?_some hf
    obtain ⟨k', x'⟩ := m
    simp only [beq_iff_eq] at hk h
    subst hk h; exact hm

/-- **Only an instance that repeats a name is ever refused.** -/
theorem Refused.repeatsName {s : Schema} {v : JsonValue} (h : Refused s v) : RepeatsName v := by
  induction h with
  | object _ hd => exact .here hd
  | compared _ hr => exact hr
  | prefixItem hpx _ ih => exact .item (List.of_mem_zip hpx).2 ih
  | item _ hx _ ih => exact .item (List.mem_of_mem_drop hx) ih
  | property _ hx _ ih => exact .member (mem_of_member? hx) ih
  | additional _ hm _ _ ih => exact .member hm ih
  | allOf _ _ ih => exact ih
  | anyOf _ _ ih => exact ih
  | oneOf _ _ ih => exact ih
  | «not» _ _ ih => exact ih
  | «if» _ _ ih => exact ih
  | «then» _ _ ih => exact ih
  | «else» _ _ ih => exact ih

/-- An instance that names every member once, at every depth, is never
refused. -/
theorem not_refused_of_unique {s : Schema} {v : JsonValue} (h : ¬ RepeatsName v) : ¬ Refused s v :=
  fun hr => h hr.repeatsName

/-! ## Three outcomes -/

/-- **What validation says**: the instance is valid, is invalid (the first
violation), or is refused — the validator declines to judge it, because an
object that repeats a name meets a subschema that constrains it (`Refused`).
A refusal is not a verdict about the instance, so nothing turns it into one:
there is no negation of `refused`. -/
inductive Verdict where
  | valid
  | invalid (error : ValidationError)
  | refused (name : String)

namespace Verdict

/-- Is the verdict `valid`? -/
@[expose] def isValid : Verdict → Bool
  | .valid => true
  | _ => false

/-- The repeated name a refusal reports, if the verdict is one. -/
@[expose] def refused? : Verdict → Option String
  | .refused k => some k
  | _ => none

@[simp] theorem refused?_refused (k : String) : (Verdict.refused k).refused? = some k := (rfl)
@[simp] theorem refused?_valid : Verdict.valid.refused? = none := (rfl)
@[simp] theorem refused?_invalid (e : ValidationError) : (Verdict.invalid e).refused? = none := (rfl)

end Verdict

/-- **Validate, with refusal.** First `refusal?` (refused, with the repeated
name), then `validateJson` (valid, or the first violation). -/
def verdict (s : Schema) (v : JsonValue) : Verdict :=
  match refusal? s v with
  | some k => .refused k
  | none =>
    match validateJson s v with
    | .ok () => .valid
    | .error e => .invalid e

/-- **Refused exactly when the specification refuses.** -/
theorem verdict_refused_iff (s : Schema) (v : JsonValue) :
    (∃ k, verdict s v = .refused k) ↔ Refused s v := by
  rw [← refusal?_isSome_iff]
  unfold verdict
  cases refusal? s v with
  | some k => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, iff_false, not_exists]
    intro k
    cases validateJson s v <;> simp

/-- **Valid exactly when the specification refuses nothing and the value is
`Valid`.** -/
theorem verdict_valid_iff (s : Schema) (v : JsonValue) :
    verdict s v = .valid ↔ ¬ Refused s v ∧ Valid s v := by
  rw [← refusal?_isSome_iff, ← validateJson_ok_iff]
  unfold verdict
  cases refusal? s v with
  | some k => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, true_and]
    cases validateJson s v with
    | ok u => cases u; simp
    | error e => simp

/-- **Invalid exactly when nothing is refused and the value is not `Valid`.** -/
theorem verdict_invalid_iff (s : Schema) (v : JsonValue) :
    (∃ e, verdict s v = .invalid e) ↔ ¬ Refused s v ∧ ¬ Valid s v := by
  rw [← refusal?_isSome_iff, ← validateJson_ok_iff]
  unfold verdict
  cases refusal? s v with
  | some k => simp
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, not_false_eq_true, true_and]
    cases validateJson s v with
    | ok u => cases u; simp
    | error e => simp

/-- **A negation refuses what its operand refuses**: `not` never turns a
refusal into acceptance (finding S1's repair, in one line). -/
theorem verdict_negation {n : Schema} {v : JsonValue} {k : String}
    (h : verdict n v = .refused k) : ∃ k', verdict (negation n) v = .refused k' :=
  (verdict_refused_iff _ _).2 ((verdict_refused_iff n v).1 ⟨k, h⟩).negation

/-- On an instance that names every member once, at every depth, the verdict
is `validateJson`'s. -/
theorem verdict_of_unique {s : Schema} {v : JsonValue} (h : ¬ RepeatsName v) :
    verdict s v = match validateJson s v with
      | .ok () => .valid
      | .error e => .invalid e := by
  have hn : refusal? s v = none := by
    cases e : refusal? s v with
    | none => rfl
    | some k =>
      exact absurd ((refusal?_isSome_iff s v).1 (by simp [e])) (not_refused_of_unique h)
  unfold verdict; rw [hn]; rfl

/-! ## `validate`: the verdict, for a caller that only accepts or rejects -/

/-- **Validate `v` against `schema`**: `.ok ()` when the verdict is valid;
otherwise the first violation, or — refused — `ValidationError.duplicateName` naming the
repeated member. The entry point for untrusted instances. -/
def validate (schema : Schema) (v : JsonValue) : Except ValidationError Unit :=
  match verdict schema v with
  | .valid => .ok ()
  | .invalid e => .error e
  | .refused k => .error (.duplicateName k)

/-- **`validate` accepts exactly what the specification accepts**: nothing
refused, and `Valid`. -/
theorem validate_ok_iff (s : Schema) (v : JsonValue) :
    validate s v = .ok () ↔ ¬ Refused s v ∧ Valid s v := by
  rw [← verdict_valid_iff]
  unfold validate
  cases verdict s v <;> simp

/-- What `validate` accepts, the two-valued core accepts. -/
theorem validateJson_of_validate {s : Schema} {v : JsonValue} (h : validate s v = .ok ()) :
    validateJson s v = .ok () :=
  (validateJson_ok_iff s v).2 ((validate_ok_iff s v).1 h).2

/-- On an instance with no repeated name, `validate` is `validateJson`. -/
theorem validate_of_unique {s : Schema} {v : JsonValue} (h : ¬ RepeatsName v) :
    validate s v = validateJson s v := by
  unfold validate; rw [verdict_of_unique h]
  cases validateJson s v with
  | ok u => cases u; rfl
  | error e => rfl

end Json.Schema
