-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Compatible
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop

public section
@[expose] section

/-
  ApiCompat.Adapter — a breaking edge that old clients still cross.

  Slice 1 (`ApiCompat.Compatible`) made a breaking API change a refused build;
  the only way past the refusal was `update --break "<why>"`, which RETIRES the
  releases the change breaks. This module adds the other way: keep serving the
  old clients, through an **adapter** that rewrites what they send into what
  the new server accepts, and what the new server sends into what they accept.

  ```
  old client ──request──▶ up ──▶ new server        (Reader.server, or the query decoder)
  old client ◀──response── down ◀── new server     (Reader.client)
  ```

  ## An adapter is a program over JSON with a SHAPE, not an arbitrary function

  The request was for "total functions on `Json`". A bare
  `Json → Json` cannot be checked: whether it maps every old request into the
  new shape is a universally quantified statement about an opaque function,
  and the developer would have to prove it by hand, per adapter, through
  `Std.TreeMap.Raw`. So an adapter here is a small program (`Adapt`) with two
  meanings:

  * `Adapt.apply : Json → Json` — what it does to a value. Total, structural.
  * `Adapt.shapeOf : Shape → Shape` — what it does to a SHAPE: the shape of
    every value it can produce from a value of the input shape.

  and ONE theorem connecting them, for every adapter at once:

  ```
  shapeOf_emits : Emits s v → Emits (a.shapeOf s) (a.apply v)
  ```

  Then "an old request rewritten by `up` is accepted by the new server" is
  `compatible r (up.shapeOf old) new = true` — the slice-1 checker, already
  proved sound (`problems_sound`), run on the TRANSFORMED shape. An adapter is
  checked by the same machine that checks a compatible change, its failures are
  the same `Problem`s at the same JSON paths, and nobody writes a proof per
  adapter (`adapted_sound`).

  ## Acceptance is not enough: the adapter that invents a value

  The plausible wrong adapter for a renamed required field
  (`{listing}` → `{listingId}`) is not the one that DROPS it — the new server
  refuses that, and acceptance catches it (`Teeth.dropping_refused`). It is the
  one that DEFAULTS it: `listingId := ""`. Every request it produces is
  accepted (`Teeth.defaulting_accepted`); it is wrong all the same, because the
  old client's `listing` went nowhere. Acceptance is a property of the OUTPUT
  and cannot see what happened to the input.

  So an adapter's losses are part of its type and of its check:

  * a value the old side never sent is `FieldFrom.invent value why` — a reason is
    a constructor argument;
  * a field the old side sends and the adapter discards must be listed in the
    object's `dropped` with a reason;
  * an enumeration mapping that merges cases needs a reason (`Adapt.enum`'s
    second argument);

  and `Adapt.losses` computes every loss from the adapter AND the old shape.
  A loss with no reason — a source field neither carried nor declared dropped,
  a merge with no reason, a blank reason, a field name that does not exist —
  is `Loss.silent`, and a certified adapter has none. The spec that separates
  the right adapter from the defaulting one is `Teeth.adapterSpec`; what the
  check guarantees about behaviour is `accounted_carries`: every field the old
  shape declares is either declared dropped or CARRIED — present in the output
  under some name, as a function of the old value.

  What no check can see is whether a carried field went to the RIGHT name
  (`listing → listingId` versus `listing → ownerId`). That is meaning, and it
  is the developer's; the gate prints every adapter with its losses into the
  lineage, so it is at least reviewed.
-/

open Rfc8259 (JsonValue)

namespace ApiCompat

/-! ## Literals: what an adapter may invent -/

/-- A value an adapter supplies that the writer never sent. Scalars and the
empty array: enough for a default, and each has a shape (`Lit.shape`) that
admits exactly the value (`Lit.emits`). -/
inductive Lit where
  | null
  | bool (b : Bool)
  | str (s : String)
  | int (i : Int)
  | emptyArr
  deriving DecidableEq, Repr

def Lit.toJson : Lit → JsonValue
  | .null => .null
  | .bool b => .bool b
  | .str s => .str s
  | .int i => .num ⟨i, 0⟩
  | .emptyArr => .arr []

def Lit.shape : Lit → Shape
  | .null => .null
  | .bool _ => .bool
  | .str s => .str (some [s])
  | .int i => .int (some i) (some i)
  | .emptyArr => .arr (.oneOf .nil)

theorem Lit.emits (l : Lit) : Emits l.shape l.toJson := by
  cases l with
  | null => rfl
  | bool b => exact ⟨b, rfl⟩
  | str s => exact ⟨s, rfl, fun l h => by cases h; simp⟩
  | int i => exact ⟨⟨i, 0⟩, i, rfl, Json.integral?_int i, fun l h => by cases h; exact Int.le_refl _,
      fun h e => by cases e; exact Int.le_refl _⟩
  | emptyArr => exact ⟨[], rfl, fun x hx => by simp at hx⟩

/-! ## Adapters -/

mutual
/-- **An adapter**: a rewrite of a JSON value, with a meaning on shapes. -/
inductive Adapt where
  /-- Leave the value as it is. -/
  | keep
  /-- Rebuild an object: each target field from a `FieldFrom`. Fields of the old
  value that no target reads must be listed in `dropped`, each with the reason
  the information may be lost — otherwise the loss is silent and the adapter is
  refused (`Loss.silent`). -/
  | obj (targets : Targets) (dropped : List (String × String))
  /-- Adapt every item of an array. -/
  | arr (item : Adapt)
  /-- Rename string cases (first entry for a case wins; unlisted cases pass
  through). A mapping that MERGES cases loses information, and needs the
  reason in `merges`; one that is a bijection does not. -/
  | enum (map : List (String × String)) (merges : Option String)

/-- The target fields of a rebuilt object, in order. -/
inductive Targets where
  | nil
  | cons (name : String) (src : FieldFrom) (rest : Targets)

/-- Where a target field's value comes from. -/
inductive FieldFrom where
  /-- The old value's field `name`, adapted. Absent in the output when it is
  absent in the input. -/
  | field (name : String) (adapt : Adapt)
  /-- A value the old side never sent. Always present. The reason is part of
  the constructor: an invented value with no reason is not a value of this
  type (and a blank one is refused by `losses`). -/
  | invent (value : Lit) (why : String)
end

/-- Rename one string under an enumeration mapping. -/
def renameCase (m : List (String × String)) (s : String) : String := (m.lookup s).getD s

mutual
/-- **What an adapter does to a value.** Total: a value of the wrong kind for
the adapter (an object under `enum`, a string under `obj`) passes unchanged. -/
def Adapt.apply : Adapt → JsonValue → JsonValue
  | .keep, v => v
  | .obj ts _, v => match v with
    | .obj _ => .obj (ts.build v)
    | w => w
  | .arr a, v => match v with
    | .arr xs => .arr (xs.map a.apply)
    | w => w
  | .enum m _, v => match v with
    | .str s => .str (renameCase m s)
    | w => w

/-- The key/value pairs of a rebuilt object, from the old object `v`. -/
def Targets.build : Targets → JsonValue → List (String × JsonValue)
  | .nil, _ => []
  | .cons n (.field k a) rest, v =>
      (match field? v k with
       | some x => [(n, a.apply x)]
       | none => []) ++ rest.build v
  | .cons n (.invent l _) rest, v => (n, l.toJson) :: rest.build v
end

def Targets.toList : Targets → List (String × FieldFrom)
  | .nil => []
  | .cons n s rest => (n, s) :: rest.toList

def Targets.names (ts : Targets) : List String := ts.toList.map (·.1)

/-- The targets that read the old field `k`, with the adapter each applies. -/
def Targets.refs (ts : Targets) (k : String) : List (String × Adapt) :=
  ts.toList.filterMap fun
    | (n, .field k' a) => if k' = k then some (n, a) else none
    | (_, .invent _ _) => none

mutual
/-- **Well-formed**: every rebuilt object names each target field once. A
decidable side condition rather than a type, because the names are strings the
developer writes. -/
def Adapt.wf : Adapt → Bool
  | .keep => true
  | .obj ts _ => decide ts.names.Nodup && ts.wf
  | .arr a => a.wf
  | .enum _ _ => true

def Targets.wf : Targets → Bool
  | .nil => true
  | .cons _ (.field _ a) rest => a.wf && rest.wf
  | .cons _ (.invent _ _) rest => rest.wf
end

/-! ## What an adapter does to a shape -/

/-- The target fields that read an old field the old shape does not declare.
Under a closed shape they are always absent; under an open one anything may
arrive. `any`, optional, is right for both. -/
def Targets.undeclared (ts : Targets) (fs : Fields) : List (String × Bool × Shape) :=
  ts.toList.filterMap fun
    | (n, .field k _) => if fs.declares k then none else some (n, false, .any)
    | (_, .invent _ _) => none

/-- The invented target fields: always present, exactly the literal. -/
def Targets.invented (ts : Targets) : List (String × Bool × Shape) :=
  ts.toList.filterMap fun
    | (n, .invent l _) => some (n, true, l.shape)
    | (_, .field _ _) => none

mutual
/-- **What an adapter does to a shape**: the shape of every value `a.apply`
produces from a value of shape `s` (`shapeOf_emits`). Structural on the shape;
the adapter varies. -/
def Adapt.shapeOf (a : Adapt) : Shape → Shape
  | .any => .any
  | .null => .null
  | .bool => .bool
  | .num => .num
  | .str e => match a with
    | .enum m _ => .str (e.map (·.map (renameCase m)))
    | _ => .str e
  | .int lo hi => .int lo hi
  | .arr s => match a with
    | .arr b => .arr (b.shapeOf s)
    | _ => .arr s
  | .obj fs ex => match a with
    | .obj ts _ => .obj (Fields.ofList (Fields.adapted ts fs ++ ts.undeclared fs ++ ts.invented)) .closed
    | _ => .obj fs ex
  | .oneOf as => .oneOf (Alts.adapted a as)

/-- For each old field, the target fields that read it, with their shapes. -/
def Fields.adapted (ts : Targets) : Fields → List (String × Bool × Shape)
  | .nil => []
  | .cons k req s rest =>
      (ts.refs k).map (fun (n, b) => (n, req, b.shapeOf s)) ++ Fields.adapted ts rest

/-- Every alternative, adapted. -/
def Alts.adapted (a : Adapt) : Alts → Alts
  | .nil => .nil
  | .cons s rest => .cons (a.shapeOf s) (Alts.adapted a rest)
end

/-! ## The theorem: an adapter maps its input shape into its output shape

Objects are rebuilt from distinct names (`.obj (ts.build v)`), so a field of
the output is read off the member list by `field?_obj_of_mem`, and the output
names each member once — which `Accept` requires of an object, as every reader
of the stack's JSON does. That is why `apply` rebuilds an object rather than
editing it in place. (Over `Lean.Json` the rebuild went through `mkObj` and
`Std.TreeMap.Raw.ofList`'s lemmas.) -/

/-- The value one target field takes, given the old object. -/
def FieldFrom.out (v : JsonValue) : FieldFrom → Option JsonValue
  | .field k a => (field? v k).map a.apply
  | .invent l _ => some l.toJson

/-- A key of an object with distinct names reads back its value. -/
theorem field?_obj_of_mem : ∀ {l : List (String × JsonValue)}, (l.map Prod.fst).Nodup →
    ∀ {k : String} {v : JsonValue}, (k, v) ∈ l → field? (JsonValue.obj l) k = some v
  | [], _, _, _, h => by cases h
  | (k', v') :: rest, hd, k, v, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [field?, JsonValue.lookup_obj]
    · have hne : k' ≠ k := fun e => hd.1 ⟨(k, v), h, by simp [e]⟩
      have := field?_obj_of_mem hd.2 h
      simp only [field?, JsonValue.lookup_obj] at this ⊢
      simp [hne, this]

/-- ...and a key it does not name is absent. -/
theorem field?_obj_of_not_mem {l : List (String × JsonValue)} {k : String}
    (h : k ∉ l.map Prod.fst) : field? (JsonValue.obj l) k = none := by
  simp only [field?, JsonValue.lookup_obj, Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx he
  exact h (List.mem_map.mpr ⟨x, hx, by simpa using he⟩)

theorem Targets.build_eq (v : JsonValue) : ∀ (ts : Targets),
    ts.build v = ts.toList.filterMap (fun p => (p.2.out v).map (p.1, ·))
  | .nil => rfl
  | .cons n (.field k a) rest => by
    simp only [Targets.build, Targets.toList, List.filterMap_cons]
    rw [Targets.build_eq v rest]
    simp only [FieldFrom.out]
    cases field? v k <;> rfl
  | .cons n (.invent l _) rest => by
    simp only [Targets.build, Targets.toList, List.filterMap_cons]
    rw [Targets.build_eq v rest]; rfl

theorem Targets.build_keys (v : JsonValue) (ts : Targets) :
    ((ts.build v).map Prod.fst).Sublist ts.names := by
  rw [Targets.build_eq, Targets.names]
  induction ts.toList with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨n, src⟩ := p
    simp only [List.filterMap_cons, List.map_cons]
    cases src.out v with
    | none => exact ih.cons _
    | some y => exact ih.cons_cons _

theorem Targets.mem_build {v : JsonValue} {ts : Targets} {n : String} {y : JsonValue} :
    (n, y) ∈ ts.build v ↔ ∃ src, (n, src) ∈ ts.toList ∧ src.out v = some y := by
  rw [Targets.build_eq, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n', src⟩, hm, h⟩
    simp only at h
    cases ho : src.out v with
    | none => rw [ho] at h; cases h
    | some z => rw [ho] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨src, hm, ho⟩
  · rintro ⟨src, hm, h⟩; exact ⟨(n, src), hm, by simp [h]⟩

theorem FieldsAccept.ofList {r : Reader} {v : JsonValue} : ∀ {l : List (String × Bool × Shape)},
    (∀ e ∈ l, (e.2.1 = true → (field? v e.1).isSome = true) ∧
      (∀ x, field? v e.1 = some x → Accept r e.2.2 x)) →
    FieldsAccept r (Fields.ofList l) v
  | [], _ => trivial
  | (n, req, s) :: rest, h => by
    simp only [Fields.ofList, FieldsAccept]
    have h0 := h (n, req, s) (by simp)
    exact ⟨h0.1, h0.2, FieldsAccept.ofList fun e he => h e (by simp [he])⟩

theorem Fields.declares_ofList {l : List (String × Bool × Shape)} {k : String}
    (h : k ∈ l.map (·.1)) : (Fields.ofList l).declares k = true := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
    obtain ⟨n, req, s⟩ := e
    simp only [Fields.declares, Fields.ofList, Fields.find?]
    by_cases hn : n = k
    · simp [hn]
    · simp only [hn, ite_false]
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hn
      · exact ih h

theorem FieldsAccept.of_mem {r : Reader} {v : JsonValue} : ∀ {fs : Fields} {k : String} {req : Bool} {s : Shape},
    FieldsAccept r fs v → (k, req, s) ∈ fs.toList →
    (req = true → (field? v k).isSome = true) ∧ (∀ x, field? v k = some x → Accept r s x)
  | .nil, _, _, _, _, h => by simp [Fields.toList] at h
  | .cons n rq sh rest, k, req, s, hf, h => by
    simp only [FieldsAccept] at hf
    simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨hf.1, hf.2.1⟩
    · exact FieldsAccept.of_mem hf.2.2 h


theorem eq_of_nodup_keys {α β : Type} : ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
    ∀ {a : α} {b₁ b₂ : β}, (a, b₁) ∈ l → (a, b₂) ∈ l → b₁ = b₂
  | [], _, _, _, _, h, _ => by cases h
  | (a', b') :: rest, hd, a, b₁, b₂, h₁, h₂ => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    simp only [List.mem_cons, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨e, rfl⟩ | h₂
    · rfl
    · exact absurd ⟨_, h₂, rfl⟩ hd.1
    · subst e; exact absurd ⟨_, h₁, rfl⟩ hd.1
    · exact eq_of_nodup_keys hd.2 h₁ h₂

/-- A rebuilt object's field `n` is exactly what its source produces. -/
theorem field_build {v : JsonValue} {ts : Targets} (hnd : ts.names.Nodup) {n : String} {src : FieldFrom}
    (h : (n, src) ∈ ts.toList) : field? (JsonValue.obj (ts.build v)) n = src.out v := by
  have hkeys : ((ts.build v).map Prod.fst).Nodup := (Targets.build_keys v ts).nodup hnd
  cases ho : src.out v with
  | some y => exact field?_obj_of_mem hkeys (Targets.mem_build.mpr ⟨src, h, ho⟩)
  | none =>
    apply field?_obj_of_not_mem
    intro hm
    obtain ⟨⟨n', y⟩, hy, hn'⟩ := List.mem_map.mp hm
    simp only at hn'; subst hn'
    obtain ⟨src', hm', ho'⟩ := Targets.mem_build.mp hy
    have := eq_of_nodup_keys hnd h hm'
    subst this
    rw [ho] at ho'; cases ho'

theorem mem_refs {ts : Targets} {k n : String} {b : Adapt} :
    (n, b) ∈ ts.refs k ↔ (n, FieldFrom.field k b) ∈ ts.toList := by
  simp only [Targets.refs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n', src⟩, hm, h⟩
    cases src with
    | field k' a => simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact hm
    | invent _ _ => simp at h
  · intro h; exact ⟨_, h, by simp⟩

theorem Targets.wf_of_mem : ∀ {ts : Targets}, ts.wf = true →
    ∀ {n k : String} {b : Adapt}, (n, FieldFrom.field k b) ∈ ts.toList → b.wf = true
  | .nil, _, _, _, _, h => by cases h
  | .cons n' (.field k' a) rest, hw, n, k, b, h => by
    simp only [Targets.wf, Bool.and_eq_true] at hw
    simp only [Targets.toList, List.mem_cons, Prod.mk.injEq, FieldFrom.field.injEq] at h
    rcases h with ⟨_, _, rfl⟩ | h
    · exact hw.1
    · exact Targets.wf_of_mem hw.2 h
  | .cons n' (.invent _ _) rest, hw, n, k, b, h => by
    simp only [Targets.wf] at hw
    simp only [Targets.toList, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, h⟩ | h
    · cases h
    · exact Targets.wf_of_mem hw h

theorem Fields.find?_mem : ∀ {fs : Fields} {k : String} {req : Bool} {s : Shape},
    fs.find? k = some (req, s) → (k, req, s) ∈ fs.toList
  | .nil, _, _, _, h => by simp [Fields.find?] at h
  | .cons n r s' rest, k, req, s, h => by
    simp only [Fields.find?] at h
    simp only [Fields.toList, List.mem_cons]
    split at h
    · cases h; subst_vars; exact .inl rfl
    · exact .inr (Fields.find?_mem h)

theorem mem_adapted {ts : Targets} {e : String × Bool × Shape} : ∀ {fs : Fields},
    e ∈ Fields.adapted ts fs → ∃ k req s n b, (k, req, s) ∈ fs.toList ∧
      (n, FieldFrom.field k b) ∈ ts.toList ∧ e = (n, req, b.shapeOf s)
  | .nil, h => by simp [Fields.adapted] at h
  | .cons k req s rest, h => by
    simp only [Fields.adapted, List.mem_append, List.mem_map] at h
    rcases h with ⟨⟨n, b⟩, hr, rfl⟩ | h
    · exact ⟨k, req, s, n, b, by simp [Fields.toList], mem_refs.mp hr, rfl⟩
    · obtain ⟨k', req', s', n, b, h1, h2, h3⟩ := mem_adapted h
      exact ⟨k', req', s', n, b, by simp [Fields.toList, h1], h2, h3⟩

/-- The obj case of `shapeOf_emits`, given the claim for every field shape. -/
theorem obj_emits {fs : Fields} {ex : Extra} {ts : Targets} {ds : List (String × String)} {v : JsonValue}
    (hw : (Adapt.obj ts ds).wf = true)
    (ih : ∀ k req s, (k, req, s) ∈ fs.toList → ∀ (a : Adapt) (x : JsonValue), a.wf = true → Emits s x →
      Emits (a.shapeOf s) (a.apply x))
    (h : Emits (.obj fs ex) v) :
    Emits ((Adapt.obj ts ds).shapeOf (.obj fs ex)) ((Adapt.obj ts ds).apply v) := by
  simp only [Adapt.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hnd, htw⟩ := hw
  simp only [Emits, Accept] at h
  obtain ⟨⟨kvs, rfl, _⟩, hfa, hcl⟩ := h
  simp only [Adapt.shapeOf, Adapt.apply, Emits, Accept]
  refine ⟨⟨_, rfl, (Targets.build_keys _ ts).nodup hnd⟩, FieldsAccept.ofList ?_, ?_⟩
  · intro e he
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨k, req, s, n, b, hk, hn, rfl⟩ := mem_adapted he
      rw [field_build hnd hn]
      simp only [FieldFrom.out]
      have hfs := FieldsAccept.of_mem hfa hk
      refine ⟨fun hr => by simpa using hfs.1 hr, fun y hy => ?_⟩
      cases hx : field? (JsonValue.obj kvs) k with
      | none => rw [hx] at hy; cases hy
      | some x =>
        rw [hx] at hy; cases hy
        exact ih k req s hk b x (Targets.wf_of_mem htw hn) (hfs.2 x hx)
    · simp only [Targets.undeclared, List.mem_filterMap] at he
      obtain ⟨⟨n, src⟩, _, h⟩ := he
      cases src with
      | field k b =>
        simp at h; obtain ⟨_, rfl⟩ := h; exact ⟨by simp, fun _ _ => trivial⟩
      | invent _ _ => simp at h
    · simp only [Targets.invented, List.mem_filterMap] at he
      obtain ⟨⟨n, src⟩, hm, h⟩ := he
      cases src with
      | field _ _ => simp at h
      | invent l why =>
        simp at h; subst h
        rw [field_build hnd hm]
        exact ⟨fun _ => rfl, fun y hy => by cases hy; exact l.emits⟩
  · intro _ k x hx
    apply Fields.declares_ofList
    have hk : k ∈ (ts.build (JsonValue.obj kvs)).map Prod.fst := by
      by_cases hn : k ∈ (ts.build (JsonValue.obj kvs)).map Prod.fst
      · exact hn
      · rw [field?_obj_of_not_mem hn] at hx; cases hx
    obtain ⟨⟨k', y⟩, hy, hk'⟩ := List.mem_map.mp hk
    simp only at hk'; subst hk'
    obtain ⟨src, hm, _⟩ := Targets.mem_build.mp hy
    simp only [List.map_append, List.mem_append, List.mem_map]
    cases src with
    | invent l why =>
      refine .inr ⟨(k', true, l.shape), ?_, rfl⟩
      simp only [Targets.invented, List.mem_filterMap]
      exact ⟨_, hm, rfl⟩
    | field j b =>
      cases hd : fs.declares j with
      | false =>
        refine .inl (.inr ⟨(k', false, .any), ?_, rfl⟩)
        simp only [Targets.undeclared, List.mem_filterMap]
        exact ⟨_, hm, by simp [hd]⟩
      | true =>
        simp only [Fields.declares, Option.isSome_iff_exists] at hd
        obtain ⟨⟨req, s⟩, hf⟩ := hd
        refine .inl (.inl ⟨(k', req, b.shapeOf s), ?_, rfl⟩)
        exact adapted_mem (Fields.find?_mem hf) (mem_refs.mpr hm)
where
  adapted_mem {k req s n b} : ∀ {fs : Fields}, (k, req, s) ∈ fs.toList → (n, b) ∈ ts.refs k →
      (n, req, b.shapeOf s) ∈ Fields.adapted ts fs
    | .nil, h, _ => by cases h
    | .cons k' req' s' rest, h, hr => by
      simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
      simp only [Fields.adapted, List.mem_append, List.mem_map]
      rcases h with ⟨rfl, rfl, rfl⟩ | h
      · exact .inl ⟨(n, b), hr, rfl⟩
      · exact .inr (adapted_mem h hr)

mutual
/-- **The adapter theorem.** Whatever the adapter, a value of shape `s` is
rewritten into a value of shape `a.shapeOf s`. -/
theorem shapeOf_emits : ∀ (s : Shape) (a : Adapt) (v : JsonValue), a.wf = true → Emits s v →
    Emits (a.shapeOf s) (a.apply v)
  | .any, a, v, _, _ => by cases a <;> trivial
  | .null, a, v, _, h => by
    simp only [Emits, Accept] at h; subst h
    cases a <;> rfl
  | .bool, a, v, _, h => by
    obtain ⟨b, rfl⟩ := h
    cases a <;> exact ⟨b, rfl⟩
  | .num, a, v, _, h => by
    obtain ⟨n, rfl⟩ := h
    cases a <;> exact ⟨n, rfl⟩
  | .int lo hi, a, v, _, h => by
    obtain ⟨d, m, rfl, hi, hl, hh⟩ := h
    cases a <;> exact ⟨d, m, rfl, hi, hl, hh⟩
  | .str e, a, v, _, h => by
    obtain ⟨s, rfl, hs⟩ := h
    cases a with
    | enum m _ =>
      refine ⟨renameCase m s, rfl, fun l hl => ?_⟩
      cases e with
      | none => cases hl
      | some l' =>
        cases hl
        exact List.mem_map_of_mem (hs l' rfl)
    | _ => exact ⟨s, rfl, hs⟩
  | .arr s, a, v, hw, h => by
    obtain ⟨xs, rfl, hall⟩ := h
    cases a with
    | arr b =>
      refine ⟨xs.map b.apply, rfl, fun y hy => ?_⟩
      simp only [List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact shapeOf_emits s b x hw (hall x hx)
    | _ => exact ⟨xs, rfl, hall⟩
  | .obj fs ex, a, v, hw, h => by
    cases a with
    | obj ts ds => exact obj_emits hw (fields_emits fs) h
    | _ =>
      obtain ⟨⟨kvs, rfl, hn⟩, h2⟩ := h
      exact ⟨⟨kvs, rfl, hn⟩, h2⟩
  | .oneOf as, a, v, hw, h => alts_emits as a v hw h

theorem fields_emits : ∀ (fs : Fields) (k : String) (req : Bool) (s : Shape),
    (k, req, s) ∈ fs.toList → ∀ (a : Adapt) (x : JsonValue), a.wf = true → Emits s x →
      Emits (a.shapeOf s) (a.apply x)
  | .nil, _, _, _, h => by cases h
  | .cons k' req' s' rest, k, req, s, h => by
    simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩ | h
    · exact shapeOf_emits s
    · exact fields_emits rest k req s h

theorem alts_emits : ∀ (as : Alts) (a : Adapt) (v : JsonValue), a.wf = true →
    AltsAccept .server as v → AltsAccept .server (Alts.adapted a as) (a.apply v)
  | .nil, _, _, _, h => h.elim
  | .cons s rest, a, v, hw, h => by
    simp only [Alts.adapted, AltsAccept] at h ⊢
    rcases h with h | h
    · exact .inl (shapeOf_emits s a v hw h)
    · exact .inr (alts_emits rest a v hw h)
end

/-- **The adapter theorem, in the form the gate uses.** If the slice-1 checker
passes the ADAPTED shape against the reader's shape, every value the writer may
send is accepted by the reader after the rewrite.

* request: `r` is the new server's reader, `src` the old request shape, `tgt`
  the new one, `a` the `up` adapter;
* response: `r = .client`, `src` the new response shape, `tgt` the old one,
  `a` the `down` adapter. -/
theorem adapted_sound {r : Reader} {a : Adapt} {src tgt : Shape} (hw : a.wf = true)
    (h : compatible r (a.shapeOf src) tgt = true) {v : JsonValue} (hv : Emits src v) :
    Accept r tgt (a.apply v) :=
  compatible_sound h (shapeOf_emits src a v hw hv)

/-- **Adapters compose by composing their shapes.** Running `a` then `b`
produces a value of `b.shapeOf (a.shapeOf s)`, so a chain of adapters along a
path of releases is checked by running the checker ONCE on the composed
shape against the reader at the end of the path — never edge by edge, which is
unsound for responses (`Teeth.response_not_compose`). -/
theorem shapeOf_comp {a b : Adapt} (ha : a.wf = true) (hb : b.wf = true) {s : Shape} {v : JsonValue}
    (h : Emits s v) : Emits (b.shapeOf (a.shapeOf s)) (b.apply (a.apply v)) :=
  shapeOf_emits _ b _ hb (shapeOf_emits s a v ha h)

/-! ## Losses: visible, never silent -/
inductive LossKind where
  /-- A field the old side sends, discarded — declared, with its reason. -/
  | dropped (why : String)
  /-- A value the old side never sent — declared, with its reason. -/
  | invented (why : String)
  /-- Enumeration cases that become one — declared, with its reason. -/
  | merged (groups : List (List String)) (why : String)
  /-- SILENT: a field the old shape declares, neither carried nor declared
  dropped. -/
  | silentDrop
  /-- SILENT: a mapping that merges cases, with no reason. -/
  | silentMerge (groups : List (List String))
  /-- SILENT: a reason that is blank. -/
  | blankReason
  /-- SILENT: a target reads an old field the old shape does not declare —
  under a closed shape it is never there (a typo, usually). -/
  | dangling (name : String)
  /-- SILENT: a declared drop of a field that is not declared, or is carried. -/
  | danglingDrop (name : String)
  /-- SILENT: the old shape does not say what is there (`@[open_world]`, or a
  `Json` field), so a rebuild or rename would discard what the model cannot see. -/
  | opaque
  deriving DecidableEq, Repr

structure Loss where
  path : List Seg
  kind : LossKind
  deriving DecidableEq, Repr

def Loss.under (s : Seg) (l : Loss) : Loss := { l with path := s :: l.path }

/-- A loss nobody stated. A certified adapter has none. -/
def LossKind.silent : LossKind → Bool
  | .dropped _ | .invented _ | .merged _ _ => false
  | _ => true

def Loss.silent (l : Loss) : Bool := l.kind.silent

/-- Blank: empty or whitespace only. Over `toList` so that it reduces in the
kernel and a concrete adapter's losses are decided by `rfl`. -/
def isBlank (s : String) : Bool := s.toList.all Char.isWhitespace

/-- A reason, or the refusal of a blank one. -/
def reasoned (why : String) (k : String → LossKind) : LossKind :=
  if isBlank why then .blankReason else k why

/-- Cases of `cs` that `renameCase m` sends to one string, grouped. -/
def mergedGroups (m : List (String × String)) (cs : List String) : List (List String) :=
  let cs := cs.eraseDups
  let images := (cs.map (renameCase m)).eraseDups
  (images.map fun i => cs.filter (renameCase m · == i)).filter (·.length > 1)

/-- Does `renameCase m` merge two strings? Over ALL strings (an open string
field): injective iff the mapped cases' images are distinct and stay inside
the mapped cases (a case mapped onto an unmapped string collides with it). -/
def mergesAny (m : List (String × String)) : Bool :=
  let dom := (m.map (·.1)).eraseDups
  let img := dom.map (renameCase m)
  !(img.eraseDups.length == img.length && img.all dom.contains)

def enumLosses (m : List (String × String)) (merges : Option String) :
    Option (List String) → List Loss
  | some cs =>
    match mergedGroups m cs with
    | [] => []
    | gs => [⟨[], match merges with
                  | some why => reasoned why (.merged gs)
                  | none => .silentMerge gs⟩]
  | none =>
    if mergesAny m then
      [⟨[], match merges with
            | some why => reasoned why (.merged [(m.map (·.1)).eraseDups])
            | none => .silentMerge [(m.map (·.1)).eraseDups]⟩]
    else []

/-- The losses a target list declares by itself: inventions, and reads of
fields the old shape does not have. -/
def Targets.ownLosses (ts : Targets) (fs : Fields) : List Loss :=
  ts.toList.filterMap fun
    | (n, .invent _ why) => some ⟨[.field n], reasoned why .invented⟩
    | (n, .field k _) => if fs.declares k then none else some ⟨[.field n], .dangling k⟩

/-- Declared drops that name nothing droppable. -/
def dropLosses (ts : Targets) (ds : List (String × String)) (fs : Fields) : List Loss :=
  ds.filterMap fun (k, _) =>
    if fs.declares k && (ts.refs k).isEmpty then none else some ⟨[.field k], .danglingDrop k⟩

mutual
/-- **Every loss of `a` applied to values of shape `s`**, with the path in the
OLD value where it happens. Structural on the shape, like `shapeOf`. -/
def Adapt.losses (a : Adapt) : Shape → List Loss
  | .any => match a with
    | .keep => []
    | _ => [⟨[], .opaque⟩]
  | .str e => match a with
    | .enum m why => enumLosses m why e
    | _ => []
  | .arr s => match a with
    | .arr b => (b.losses s).map (·.under .item)
    | _ => []
  | .obj fs ex => match a with
    | .obj ts ds =>
        (if ex = .open then [⟨[], .opaque⟩] else []) ++
        Fields.losses ts ds fs ++ ts.ownLosses fs ++ dropLosses ts ds fs
    | _ => []
  | .oneOf as => Alts.losses a 0 as
  | _ => []

/-- Per old field: carried (and then whatever its adapters lose), declared
dropped, or silently dropped. -/
def Fields.losses (ts : Targets) (ds : List (String × String)) : Fields → List Loss
  | .nil => []
  | .cons k _ s rest =>
      (match ts.refs k with
       | [] => match ds.lookup k with
         | some why => [⟨[.field k], reasoned why .dropped⟩]
         | none => [⟨[.field k], .silentDrop⟩]
       | rs => rs.flatMap fun (_, b) => (b.losses s).map (·.under (.field k))) ++
      Fields.losses ts ds rest

def Alts.losses (a : Adapt) : Nat → Alts → List Loss
  | _, .nil => []
  | i, .cons s rest => (a.losses s).map (·.under (.alt i)) ++ Alts.losses a (i + 1) rest
end

/-- The per-field losses include each old field's own verdict. -/
theorem Fields.losses_mem {ts : Targets} {ds : List (String × String)} {k : String} {req : Bool} {s : Shape} :
    ∀ {fs : Fields}, (k, req, s) ∈ fs.toList → ts.refs k = [] → ds.lookup k = none →
      ⟨[.field k], .silentDrop⟩ ∈ Fields.losses ts ds fs
  | .nil, h, _, _ => by cases h
  | .cons k' req' s' rest, h, hr, hd => by
    simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
    simp only [Fields.losses, List.mem_append]
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · left; rw [hr]; simp only; rw [hd]; simp
    · right; exact Fields.losses_mem h hr hd

/-- **No silent drop.** If an object adapter has no silent loss, every field the
old shape declares is either declared dropped, with a reason, or CARRIED:
some target field of the output is exactly that field, adapted. -/
theorem accounted_carries {fs : Fields} {ex : Extra} {ts : Targets} {ds : List (String × String)}
    (hs : ((Adapt.obj ts ds).losses (.obj fs ex)).all (fun l => !l.silent) = true)
    (hnd : ts.names.Nodup) {k : String} {req : Bool} {s : Shape} (hk : (k, req, s) ∈ fs.toList) :
    (∃ why, ds.lookup k = some why) ∨
      ∃ n b, (n, FieldFrom.field k b) ∈ ts.toList ∧
        ∀ kvs, field? ((Adapt.obj ts ds).apply (.obj kvs)) n = (field? (.obj kvs) k).map b.apply := by
  cases hr : ts.refs k with
  | cons p _ =>
    obtain ⟨n, b⟩ := p
    have hm : (n, b) ∈ ts.refs k := by rw [hr]; simp
    refine .inr ⟨n, b, mem_refs.mp hm, fun kvs => ?_⟩
    simp only [Adapt.apply]
    exact field_build hnd (mem_refs.mp hm)
  | nil =>
    cases hd : ds.lookup k with
    | some why => exact .inl ⟨why, rfl⟩
    | none =>
      have := Fields.losses_mem (ts := ts) hk hr hd
      simp only [Adapt.losses, List.all_eq_true, List.mem_append] at hs
      have := hs _ (.inl (.inl (.inr this)))
      simp [Loss.silent, LossKind.silent] at this

/-! ## The certified adapter -/

/-- **A certified adapter** from a writer of `src` to reader `r` of `tgt`:
well-formed, passed by the checker on the adapted shape, and losing nothing
silently. Every field is a DECIDED fact, so the gate builds one with
`Certified.check` or not at all — "the gate accepted this adapter" and "the
theorem covers it" are one fact, as they are for a compatible change. -/
structure Certified (r : Reader) (src tgt : Shape) where
  adapt : Adapt
  wf : adapt.wf = true
  fits : compatible r (adapt.shapeOf src) tgt = true
  accounted : (adapt.losses src).all (fun l => !l.silent) = true

/-- What a certified adapter guarantees. -/
theorem Certified.sound {r : Reader} {src tgt : Shape} (c : Certified r src tgt) {v : JsonValue}
    (hv : Emits src v) : Accept r tgt (c.adapt.apply v) :=
  adapted_sound c.wf c.fits hv

/-- Why an adapter was not certified: it names a target twice, or the checker
finds problems in the adapted shape, or it loses something silently — both
lists, so one run reports everything wrong with it. -/
inductive AdapterRefusal where
  | malformed
  | refused (problems : List Problem) (silent : List Loss)
  deriving Repr

/-- Certify an adapter, or say why not. -/
def Certified.check (r : Reader) (src tgt : Shape) (a : Adapt) : Except AdapterRefusal (Certified r src tgt) :=
  if hw : a.wf = true then
    if hf : compatible r (a.shapeOf src) tgt = true then
      if ha : (a.losses src).all (fun l => !l.silent) = true then
        .ok ⟨a, hw, hf, ha⟩
      else .error (.refused [] ((a.losses src).filter (·.silent)))
    else .error (.refused (problemsFor r (a.shapeOf src) tgt) ((a.losses src).filter (·.silent)))
  else .error .malformed

/-- **One endpoint between two releases.** `up` takes an old client's request
to the new server's, `down` the new server's response to the old client's. -/
structure Adapter (reqReader : Reader) (oldReq newReq oldResp newResp : Shape) where
  up : Certified reqReader oldReq newReq
  down : Certified .client newResp oldResp

/-- An old request rewritten by `up` is accepted by the new server. -/
theorem Adapter.request_accepted {rr : Reader} {oq nq op np : Shape} (A : Adapter rr oq nq op np)
    {v : JsonValue} (hv : Emits oq v) : Accept rr nq (A.up.adapt.apply v) :=
  A.up.sound hv

/-- A new response rewritten by `down` is accepted by the old client. -/
theorem Adapter.response_accepted {rr : Reader} {oq nq op np : Shape} (A : Adapter rr oq nq op np)
    {w : JsonValue} (hw : Emits np w) : Accept .client op (A.down.adapt.apply w) :=
  A.down.sound hw

/-! ## Teeth: acceptance alone cannot reject the defaulting adapter -/
namespace Teeth

/-- Old request: `{"listing": string}`. -/
def oldTicket : Shape := .obj (.cons "listing" true (.str none) .nil) .closed
/-- New request: `{"listingId": string}` — the field renamed. -/
def newTicket : Shape := .obj (.cons "listingId" true (.str none) .nil) .closed

/-- The right adapter: `listingId` IS the old `listing`. -/
def renamed : Adapt := .obj (.cons "listingId" (.field "listing" .keep) .nil) []

/-- **The plausible wrong adapter**: it produces the new shape by DEFAULTING
the field the new server requires, and says why — so far as it goes — but the
old client's `listing` goes nowhere. -/
def defaulting : Adapt :=
  .obj (.cons "listingId" (.invent (.str "") "old clients do not send a listing id") .nil) []

/-- The other wrong adapter: it drops the old field (declared, with a reason)
and supplies nothing. -/
def dropping : Adapt := .obj .nil [("listing", "the new server does not need it")]

/-- A correct adapter for an edge: well-formed, every old request it rewrites is
accepted by the new server, and it loses nothing silently. -/
def Correct (old new : Shape) (a : Adapt) : Prop :=
  a.wf = true ∧ (∀ v, Emits old v → Accept .server new (a.apply v)) ∧
    (a.losses old).all (fun l => !l.silent) = true

/-- Acceptance alone has no teeth against `defaulting`: every request it
rewrites IS accepted by the new server. -/
theorem defaulting_accepted : ∀ v, Emits oldTicket v → Accept .server newTicket (defaulting.apply v) :=
  fun _ hv => adapted_sound (by rfl) (by rfl) hv

/-- ...but it drops the old `listing` without saying so. -/
theorem defaulting_silent :
    (defaulting.losses oldTicket) = [⟨[.field "listing"], .silentDrop⟩, ⟨[.field "listingId"],
      .invented "old clients do not send a listing id"⟩] := by rfl

/-- `{"listing": "x"}`. -/
def ticketX : JsonValue := single "listing" (.str "x")

theorem ticketX_old : Emits oldTicket ticketX := by
  simp only [Emits, Accept, oldTicket, FieldsAccept, Extra.refuses, ticketX]
  refine ⟨⟨_, rfl, by decide⟩, ⟨fun _ => by rw [single_field]; rfl, fun x hx => ?_, trivial⟩, ?_⟩
  · rw [single_field] at hx; simp at hx; subst hx
    exact ⟨"x", rfl, fun l hl => by cases hl⟩
  · intro _ k x hx
    rw [single_field] at hx
    by_cases hk : "listing" = k
    · subst hk; rfl
    · simp [hk] at hx

/-- Acceptance does catch `dropping`: the new server requires `listingId`. -/
theorem dropping_refused : ¬ ∀ v, Emits oldTicket v → Accept .server newTicket (dropping.apply v) := by
  intro h
  have := h ticketX ticketX_old
  simp only [Accept, newTicket, FieldsAccept] at this
  have h1 := this.2.1.1 trivial
  simp only [dropping, ticketX, single, Adapt.apply, Targets.build] at h1
  rw [field?_obj_of_not_mem (by simp)] at h1
  cases h1

/-- **The spec.** `Correct` separates the renaming adapter from the defaulting
one — which acceptance alone cannot (`defaulting_accepted`). -/
def adapterSpec : Formality.Spec Adapt where
  prop := Correct oldTicket newTicket
  impl := renamed
  satisfies := ⟨rfl, fun _ hv => adapted_sound (by rfl) (by rfl) hv, by rfl⟩
  counter := defaulting
  rejects := fun ⟨_, _, h⟩ => by rw [show defaulting.losses oldTicket = _ from defaulting_silent] at h; cases h

end Teeth

end ApiCompat
