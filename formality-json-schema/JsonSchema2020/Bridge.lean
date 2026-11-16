-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Correctness/Bridge.lean`),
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
# The bridge: an object validates when its members do

`validateJson_obj_object` is the fork's `JsonSchema.validateJson_mkObj_objectSchema`.
The fork's version went through `Lean.Json.mkObj`, a `TreeMap` built by
`Std.TreeMap.insertMany`, so it needed seven private lemmas about the tree's internals
(and named an internal Std API that "may break across Lean/Std updates"). An
object here is its member list, so the lemma is about the list.

`Fits` packages the four facts as one predicate built by three rules —
`Fits.nil`, `Fits.member`, `Fits.append` — and concluded by `Fits.validate`.
It is formality-json's `Agree` pattern: a derived structure's conformance
proof (`Json.Schema.Derive`) is these rules applied in field order, each side
condition (this field's name is not an earlier field's) closed by `decide`, so
the generated proof is the same lemmas every time.
-/

namespace Json.Schema

open Rfc8259 (JsonValue)

/-- A name has a member exactly when it is one of the names. -/
theorem member?_isSome_iff (ms : Members) (k : String) :
    (member? ms k).isSome ↔ k ∈ names ms := by
  induction ms with
  | nil => simp [member?, names]
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    rw [member?_cons]
    by_cases h : k' = k
    · subst h; simp [names]
    · simp only [h, ite_false, ih, names, List.map_cons, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h'); exact absurd rfl h; exact h'

theorem checkRequired_of_mem (req : List String) (ms : Members)
    (h : ∀ r ∈ req, r ∈ names ms) : checkRequired req ms = .ok () := by
  induction req with
  | nil => simp [checkRequired]
  | cons r rs ih =>
    have hs := (member?_isSome_iff ms r).mpr (h r (List.Mem.head _))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp only [checkRequired, hv]
    exact ih fun r' hr' => h r' (List.Mem.tail _ hr')

theorem checkUnknownFields_of_mem (ms : Members) (props : List (String × Schema))
    (h : ∀ k ∈ names ms, k ∈ props.map (·.1)) : checkUnknownFields ms props = .ok () := by
  induction ms with
  | nil => simp [checkUnknownFields]
  | cons m rest ih =>
    obtain ⟨k, v⟩ := m
    simp only [checkUnknownFields]
    have hk := h k (by simp [names])
    obtain ⟨⟨k', s⟩, hmem, hk'⟩ := List.mem_map.mp hk
    have hfind : (props.find? (fun (name, _) => name == k)).isSome := by
      rw [List.find?_isSome]; exact ⟨(k', s), hmem, by simpa using hk'⟩
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hfind
    rw [hval]
    exact ih fun k'' hk'' => h k'' (by simp only [names, List.map_cons, List.mem_cons]; exact Or.inr hk'')

theorem validateProps_of_valid (props : List (String × Schema)) (ms : Members)
    (h : ∀ name s, (name, s) ∈ props → ∀ v, member? ms name = some v →
      validateJson s v = .ok ()) : validateProps props ms = .ok () := by
  induction props with
  | nil => simp [validateProps]
  | cons p rest ih =>
    obtain ⟨name, s⟩ := p
    have ih' := ih fun n s' hm v hv => h n s' (List.Mem.tail _ hm) v hv
    simp only [validateProps]
    cases hm : member? ms name with
    | none => exact ih'
    | some v => simp only [h name s (List.Mem.head _) v hm, ih']

/-- **An object validates against `Schema.object props req`** when it names
each member once, has every required member, names nothing `props` does not,
and each named member validates. -/
theorem validateJson_obj_object (props : List (String × Schema)) (req : List String)
    (ms : Members) (hNodup : (names ms).Nodup) (hReq : ∀ r ∈ req, r ∈ names ms)
    (hKeys : ∀ k ∈ names ms, k ∈ props.map (·.1))
    (hValid : ∀ name s, (name, s) ∈ props → ∀ v, member? ms name = some v →
      validateJson s v = .ok ()) :
    validateJson (Schema.object props req) (.obj ms) = .ok () :=
  validateJson_object_correct props req ms hNodup (checkRequired_of_mem req ms hReq)
    (checkUnknownFields_of_mem ms props hKeys) (validateProps_of_valid props ms hValid)

/-! ## `Fits`: the four facts, built by rules -/

/-- `ms` fits the closed object `Schema.object props req`. -/
structure Fits (props : List (String × Schema)) (req : List String) (ms : Members) : Prop where
  /-- Each member is named once. -/
  nodup : (names ms).Nodup
  /-- Every required name is a member. -/
  required : ∀ r ∈ req, r ∈ names ms
  /-- Every member is a property. -/
  known : ∀ k ∈ names ms, k ∈ props.map (·.1)
  /-- Each property's member, when present, validates. -/
  valid : ∀ name s, (name, s) ∈ props → ∀ v, member? ms name = some v →
    validateJson s v = .ok ()

namespace Fits

/-- **The conclusion**: members that fit validate as an object. -/
theorem validate {props : List (String × Schema)} {req : List String} {ms : Members}
    (h : Fits props req ms) : validateJson (Schema.object props req) (.obj ms) = .ok () :=
  validateJson_obj_object props req ms h.nodup h.required h.known h.valid

/-- …and as the open object of the same properties. -/
theorem validateOpen {props : List (String × Schema)} {req : List String} {ms : Members}
    (h : Fits props req ms) : validateJson (Schema.openObject props req) (.obj ms) = .ok () :=
  validateJson_openObject_correct props req ms h.nodup (checkRequired_of_mem req ms h.required)
    (validateProps_of_valid props ms h.valid)

/-- No properties, no members. -/
theorem nil : Fits [] [] [] :=
  ⟨List.nodup_nil, by simp, by simp [names], by simp⟩

/-- The members a possibly absent value writes under `k`.

`@[expose]`d: `Fits.member` is stated through it, so its body is its
meaning — a client's member codec is related to it by unfolding
(`Fits.field`). -/
@[expose] def opt (k : String) : Option JsonValue → Members
  | none => []
  | some v => [(k, v)]

/-- **One property**: the member `k`, present (`some v`) or absent, fits the
property `(k, s)` when a present value validates against `s`; it is required
(`r`) only if it is always present. -/
theorem member (k : String) (s : Schema) (r : Bool) (mv : Option JsonValue)
    (hv : ∀ v, mv = some v → validateJson s v = .ok ())
    (hr : r = true → mv.isSome) :
    Fits [(k, s)] (if r then [k] else []) (opt k mv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases mv <;> simp [opt, names]
  · intro x hx
    cases r with
    | false => simp at hx
    | true =>
      simp only [ite_true, List.mem_singleton] at hx
      subst hx
      cases mv with
      | none => simp at hr
      | some v => simp [opt, names]
  · cases mv <;> simp [opt, names]
  · intro name s' hm v hv'
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    cases mv with
    | none => simp [opt, member?] at hv'
    | some w =>
      simp [opt, member?] at hv'
      subst hv'
      exact hv w rfl

/-- **Two groups of properties with disjoint names**: their members fit the
concatenation. -/
theorem append {p₁ p₂ : List (String × Schema)} {r₁ r₂ : List String} {m₁ m₂ : Members}
    (h₁ : Fits p₁ r₁ m₁) (h₂ : Fits p₂ r₂ m₂)
    (hd : ∀ k ∈ p₁.map (·.1), k ∉ p₂.map (·.1)) :
    Fits (p₁ ++ p₂) (r₁ ++ r₂) (m₁ ++ m₂) := by
  -- a name of `m₁` is not a name of `m₂`, and conversely
  have d₁ : ∀ k ∈ names m₁, k ∉ names m₂ := fun k hk hk₂ =>
    hd k (h₁.known k hk) (h₂.known k hk₂)
  have d₂ : ∀ k ∈ names m₂, k ∉ names m₁ := fun k hk hk₁ => d₁ k hk₁ hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [names, List.map_append]
    exact List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup, fun a ha b hb hab => by
      subst hab; exact d₁ a ha hb⟩
  · intro r hr
    simp only [names, List.map_append, List.mem_append]
    rcases List.mem_append.mp hr with hr | hr
    · exact Or.inl (h₁.required r hr)
    · exact Or.inr (h₂.required r hr)
  · intro k hk
    simp only [names, List.map_append, List.mem_append] at hk
    simp only [List.map_append, List.mem_append]
    rcases hk with hk | hk
    · exact Or.inl (h₁.known k hk)
    · exact Or.inr (h₂.known k hk)
  · intro name s hm v hv
    rw [member?_append] at hv
    rcases List.mem_append.mp hm with hm | hm
    · -- `name` is a property of the first group, so not a member of the second
      have hn₂ : name ∉ names m₂ := fun h =>
        hd name (List.mem_map.mpr ⟨(name, s), hm, rfl⟩) (h₂.known name h)
      rw [member?_eq_none hn₂, Option.or_none] at hv
      exact h₁.valid name s hm v hv
    · have hn₁ : name ∉ names m₁ := fun h =>
        hd name (h₁.known name h) (List.mem_map.mpr ⟨(name, s), hm, rfl⟩)
      rw [member?_eq_none hn₁, Option.none_or] at hv
      exact h₂.valid name s hm v hv

/-- `append`, its side condition stated over the two groups' **names as
literals**: `p.map (·.1) = ks` by `rfl`, then `∀ k ∈ ks₁, k ∉ ks₂` by `decide`
on strings alone. The deriving handler uses this form: the groups' schemas may
mention a type parameter's instances, and `decide` refuses a goal with free
variables even when it never inspects them. -/
theorem appendNamed {p₁ p₂ : List (String × Schema)} {r₁ r₂ : List String} {m₁ m₂ : Members}
    (ks₁ ks₂ : List String) (h₁ : Fits p₁ r₁ m₁) (h₂ : Fits p₂ r₂ m₂)
    (e₁ : p₁.map (·.1) = ks₁) (e₂ : p₂.map (·.1) = ks₂) (hd : ∀ k ∈ ks₁, k ∉ ks₂) :
    Fits (p₁ ++ p₂) (r₁ ++ r₂) (m₁ ++ m₂) :=
  append h₁ h₂ (by subst e₁ e₂; exact hd)

/-- **A tagged value** — `{"tag": v}`, a constructor with a payload in
`Lean.ToJson`'s form — validates against the one-property object requiring `tag`
when its payload validates. -/
theorem tagged (tag : String) (s : Schema) (v : JsonValue) (h : validateJson s v = .ok ()) :
    validateJson (Schema.object [(tag, s)] [tag]) (.obj [(tag, v)]) = .ok () :=
  (member tag s true (some v) (fun w hw => by cases hw; exact h) (fun _ => rfl)).validate

end Fits

end Json.Schema
