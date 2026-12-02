-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Rar

public section
@[expose] section

/-!
# `Authz.Rar.Sum` — one authorization server, two applications' RAR types

An authorization server has ONE grant table, so it decodes, orders, renders and
narrows `authorization_details` at ONE registry (`Registry D`). An AS that
issues tokens for two resource servers whose applications each register RAR
types — the first application's `/mcp` beside another app's, the shape of a
shared authorization server (composed 2026-10-20) — therefore
needs a registry for both. `Registry.sum R₁ R₂ hdisj : Registry (D₁ ⊕ D₂)` is
that registry, and this module proves it adds nothing and loses nothing:

| question | the sum's answer | proved |
|---|---|---|
| which `type`s | `R₁.types ++ R₂.types`, **disjoint** (an argument: a sum without the proof does not elaborate) | `sum_supportedTypes` |
| decoding an entry | dispatched by `type` to the registry that owns it | `decodeEntry_sum_inl/inr` (each app's decoding is kept), `decodeEntry_sum_ok_inl/inr` (nothing else is accepted) |
| a stored row under a retired spelling | resolved to the type that replaced it, in the app that recorded it | `sum_decodeStoredEntry_renamed_inl/inr` |
| its JSON | the owner's bytes | `sum_encode_inl/inr` (`rfl`) |
| attenuation | the owner's order; no entry of one app is below one of the other | `sum_le_inl/inr`, `sum_not_le_inl_inr/inr_inl`, `allLe_map_inl/inr` |
| the consent screen | the owner's clauses, tagged; lossless | `ofClauses_render` (a field, so `render_injective` holds for the sum) |
| narrowing | a narrowing names the app it is for; a mismatched one keeps the entry | `narrow_le` (a field); `sum_narrow_inl/inr` |
| the narrowing control | not here: the consent page's form is the consent layer's (`Consent.Offer.sum`), so this model is presentation-free | `Consent.sum_form_inl/inr`, `liftLeft/Right_closed` |
| budget (D3) | the owner's `admitsUsed` | `rfl` |
| scope-implied entries | the one app that implies one; **none when both do** | `sum_implied_*` |

Two choices, each stated where it is made:

* **Disjoint types are required, not assumed.** Were a `type` registered by
  both, the dispatch would hand every such entry to `R₁`, and `R₂`'s app would
  enforce entries its own decoder never checked. The sum takes the proof
  (`decide`s for literal type lists), so that composition cannot be built.
* **The narrowing is tagged, not a product** (the 2026-10-20 design note said
  "the product of narrowings"). The AS reads one narrowing per ENTRY, from that
  entry's own form part (`Consent.narrowingsForm`), so a narrowing only ever
  meets the app it came from; a product would need each side's `keep` to be
  recognisable to read one back (decidable equality on every app's
  `Narrowing`), for no behaviour the tag does not already give. A tag that does
  not match the entry narrows nothing — never widens.

`Registry.sum` composes: `(R₁.sum R₂ h).sum R₃ h'` hosts three.
-/

namespace Authz.Rar

open Jose (JsonValue)

namespace Registry

variable {D₁ D₂ : Type} (R₁ : Registry D₁) (R₂ : Registry D₂)

/-- **Two registries' `type`s are disjoint** — the argument `sum` requires. -/
def Disjoint : Prop := ∀ t ∈ R₁.types, t ∉ R₂.types

instance : Decidable (Disjoint R₁ R₂) := by unfold Disjoint; infer_instance

/-- **No side's retired spelling is the other side's current or retired one** —
the other argument `sum` requires, for the STORED decoder. Were `t` a spelling
`R₁` retired and also a `type` of `R₂`, the composed decoder would hand `R₂`'s
rows to `R₁`'s decoder: a grant of one app authorized as the other's. (Within
one registry `renameTo?` refuses to rewrite a current type, so that confusion
cannot arise; across the sum it can, and this rules it out.) -/
def RenamesApart : Prop :=
  (∀ p ∈ R₁.renames, p.1 ∉ R₂.types ∧ ∀ q ∈ R₂.renames, q.1 ≠ p.1) ∧
    (∀ q ∈ R₂.renames, q.1 ∉ R₁.types)

instance : Decidable (RenamesApart R₁ R₂) := by unfold RenamesApart; infer_instance

/-! ## The pieces -/

/-- The order of the sum: each app's own, and nothing across. -/
def sumOrder : Order (D₁ ⊕ D₂) where
  Le
    | .inl a, .inl b => R₁.order.Le a b
    | .inr a, .inr b => R₂.order.Le a b
    | _, _ => False
  dec
    | .inl _, .inl _ => inferInstance
    | .inr _, .inr _ => inferInstance
    | .inl _, .inr _ => instDecidableFalse
    | .inr _, .inl _ => instDecidableFalse
  refl
    | .inl a => R₁.order.refl a
    | .inr a => R₂.order.refl a
  trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> first | exact R₁.order.trans hab hbc | exact R₂.order.trans hab hbc | exact hab.elim | exact hbc.elim

/-- Decode members as the registry that owns `t`. -/
def sumDecodeMembers (t : String) (fields : List (String × JsonValue)) : Except RarError (D₁ ⊕ D₂) :=
  if t ∈ R₁.types then Sum.inl <$> R₁.decodeMembers t fields
  else Sum.inr <$> R₂.decodeMembers t fields

/-- Read a screen back: all left clauses are `R₁`'s screen, all right ones
`R₂`'s. The empty screen is `R₁`'s reading of `[]` if it has one, else `R₂`'s
— which `sum` is only given when at most one side reads `[]` (`ScreensApart`). -/
def sumOfClauses : List (R₁.Clause ⊕ R₂.Clause) → Option (D₁ ⊕ D₂)
  | [] => match R₁.ofClauses [] with
    | some d => some (.inl d)
    | Option.none => (R₂.ofClauses []).map .inr
  | cs@(.inl _ :: _) => (cs.mapM Sum.getLeft?).bind fun l => (R₁.ofClauses l).map .inl
  | cs@(.inr _ :: _) => (cs.mapM Sum.getRight?).bind fun l => (R₂.ofClauses l).map .inr

/-- **At most one side reads the empty screen.** Every registry whose entries
show at least one clause satisfies its half by `rfl` (`ofClauses [] = none`).
Without it, an entry of each app rendering to nothing would show the user the
same (empty) screen — so the sum could not be lossless. -/
def ScreensApart : Prop := R₁.ofClauses [] = Option.none ∨ R₂.ofClauses [] = Option.none

theorem mapM_getLeft_map {α β : Type} : ∀ (l : List α), (l.map (@Sum.inl α β)).mapM Sum.getLeft? = some l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_getLeft_map l]

theorem mapM_getRight_map {α β : Type} : ∀ (l : List β), (l.map (@Sum.inr α β)).mapM Sum.getRight? = some l
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_getRight_map l]

theorem sumOfClauses_inl (a : D₁) : sumOfClauses R₁ R₂ ((R₁.render a).map .inl) = some (.inl a) := by
  have hr := R₁.ofClauses_render a
  generalize R₁.render a = l at hr ⊢
  cases l with
  | nil => simp [sumOfClauses, hr]
  | cons c cs =>
    simp only [List.map_cons, sumOfClauses]
    rw [← List.map_cons, mapM_getLeft_map]
    simp [hr]

theorem sumOfClauses_inr (hs : ScreensApart R₁ R₂) (b : D₂) :
    sumOfClauses R₁ R₂ ((R₂.render b).map .inr) = some (.inr b) := by
  have hr := R₂.ofClauses_render b
  generalize R₂.render b = l at hr ⊢
  cases l with
  | nil =>
    have h1 : R₁.ofClauses [] = Option.none := by
      rcases hs with h1 | h1
      · exact h1
      · rw [h1] at hr; cases hr
    simp [sumOfClauses, h1, hr]
  | cons c cs =>
    simp only [List.map_cons, sumOfClauses]
    rw [← List.map_cons, mapM_getRight_map]
    simp [hr]

/-- The narrowing of the sum: `none` keeps, or one app's narrowing. -/
abbrev SumNarrowing := Option (R₁.Narrowing ⊕ R₂.Narrowing)

/-- Apply a tagged narrowing; a tag that is not the entry's app narrows
nothing. -/
def sumNarrow : SumNarrowing R₁ R₂ → D₁ ⊕ D₂ → D₁ ⊕ D₂
  | some (.inl n), .inl d => .inl (R₁.narrow n d)
  | some (.inr n), .inr d => .inr (R₂.narrow n d)
  | _, d => d

/-- The entry a scope implies: the one app that implies one. **None when both
do** — implying an entry is granting authority on the user's behalf, and with
two candidates the platform would be choosing one app's budget for the other's
scope; implying nothing is every app's default (`Registry.implied`). -/
def sumImplied (s : Oauth.ScopeToken) (r : String) : Option (D₁ ⊕ D₂) :=
  match R₁.implied s r, R₂.implied s r with
  | some d, Option.none => some (.inl d)
  | Option.none, some e => some (.inr e)
  | _, _ => Option.none

/-- `<$>` into a sum, in `Except`: the image is a left value exactly when
the value is. -/
theorem map_inl_eq_ok {ε α β : Type} (x : Except ε α) (y : α ⊕ β) :
    (Sum.inl <$> x : Except ε (α ⊕ β)) = .ok y ↔ ∃ a, x = .ok a ∧ y = .inl a := by
  cases x <;> simp [Functor.map, Except.map, eq_comm]

theorem map_inr_eq_ok {ε α β : Type} (x : Except ε β) (y : α ⊕ β) :
    (Sum.inr <$> x : Except ε (α ⊕ β)) = .ok y ↔ ∃ b, x = .ok b ∧ y = .inr b := by
  cases x <;> simp [Functor.map, Except.map, eq_comm]

theorem sumDecodeMembers_left {t : String} (ht : t ∈ R₁.types) (fs : List (String × JsonValue)) :
    sumDecodeMembers R₁ R₂ t fs = Sum.inl <$> R₁.decodeMembers t fs := by
  simp [sumDecodeMembers, ht]

theorem sumDecodeMembers_right {t : String} (ht : t ∉ R₁.types) (fs : List (String × JsonValue)) :
    sumDecodeMembers R₁ R₂ t fs = Sum.inr <$> R₂.decodeMembers t fs := by
  simp [sumDecodeMembers, ht]

/-! ## The sum -/

/-- **One registry for two applications' RAR types.** Requires their `type`s
to be disjoint, at most one of them to read the empty screen, and no side's
retired spellings to collide with the other's names; all three are
`decide`/`rfl` for every registry in this tree. -/
def sum (_hdisj : Disjoint R₁ R₂) (hs : ScreensApart R₁ R₂) (_hr : RenamesApart R₁ R₂) :
    Registry (D₁ ⊕ D₂) where
  types := R₁.types ++ R₂.types
  typeOf
    | .inl d => R₁.typeOf d
    | .inr d => R₂.typeOf d
  typeOf_mem
    | .inl d => List.mem_append_left _ (R₁.typeOf_mem d)
    | .inr d => List.mem_append_right _ (R₂.typeOf_mem d)
  renames := R₁.renames ++ R₂.renames
  decodeMembers := sumDecodeMembers R₁ R₂
  decodeMembers_typeOf t ht fs d h := by
    by_cases h1 : t ∈ R₁.types
    · rw [sumDecodeMembers_left R₁ R₂ h1, map_inl_eq_ok] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact R₁.decodeMembers_typeOf t h1 fs a ha
    · have h2 : t ∈ R₂.types := (List.mem_append.mp ht).resolve_left h1
      rw [sumDecodeMembers_right R₁ R₂ h1, map_inr_eq_ok] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact R₂.decodeMembers_typeOf t h2 fs b hb
  encode
    | .inl d => R₁.encode d
    | .inr d => R₂.encode d
  locations
    | .inl d => R₁.locations d
    | .inr d => R₂.locations d
  order := sumOrder R₁ R₂
  Clause := R₁.Clause ⊕ R₂.Clause
  render
    | .inl a => (R₁.render a).map .inl
    | .inr b => (R₂.render b).map .inr
  ofClauses := sumOfClauses R₁ R₂
  ofClauses_render
    | .inl a => sumOfClauses_inl R₁ R₂ a
    | .inr b => sumOfClauses_inr R₁ R₂ hs b
  describe
    | .inl c => R₁.describe c
    | .inr c => R₂.describe c
  Narrowing := SumNarrowing R₁ R₂
  keep := Option.none
  narrow := sumNarrow R₁ R₂
  narrow_le n d := by
    match n, d with
    | some (.inl n), .inl d => exact R₁.narrow_le n d
    | some (.inr n), .inr d => exact R₂.narrow_le n d
    | some (.inl _), .inr d => exact R₂.order.refl d
    | some (.inr _), .inl d => exact R₁.order.refl d
    | Option.none, .inl d => exact R₁.order.refl d
    | Option.none, .inr d => exact R₂.order.refl d
  narrow_keep d := by cases d <;> rfl
  admitsUsed
    | .inl d => R₁.admitsUsed d
    | .inr d => R₂.admitsUsed d
  implied := sumImplied R₁ R₂

variable {R₁ R₂} {hdisj : Disjoint R₁ R₂} {hs : ScreensApart R₁ R₂} {hr : RenamesApart R₁ R₂}

/-! ## What the sum keeps of each app -/

/-- Both metadata documents of a composed AS list exactly the two apps' types. -/
theorem sum_supportedTypes : (R₁.sum R₂ hdisj hs hr).supportedTypes = R₁.supportedTypes ++ R₂.supportedTypes := rfl

/-! ### The stored surface: each app's spellings, and nothing else -/

/-- **The composed registry reads each app's spellings**: every type and
retired spelling its own registry reads, the sum reads. -/
theorem sum_storedTypes_reads_inl : R₁.storedTypes ⊆ (R₁.sum R₂ hdisj hs hr).storedTypes := by
  intro t h
  simp only [Registry.storedTypes, Registry.sum, List.mem_append, List.mem_map] at h ⊢
  rcases h with h | ⟨a, ha, ht⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨a, Or.inl ha, ht⟩

theorem sum_storedTypes_reads_inr : R₂.storedTypes ⊆ (R₁.sum R₂ hdisj hs hr).storedTypes := by
  intro t h
  simp only [Registry.storedTypes, Registry.sum, List.mem_append, List.mem_map] at h ⊢
  rcases h with h | ⟨a, ha, ht⟩
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨a, Or.inr ha, ht⟩

/-- **…and nothing else**: the composed registry reads no spelling neither app
reads. (The list ORDER differs from the apps' concatenation; only membership is
the row surface's fact.) -/
theorem sum_storedTypes_reads : (R₁.sum R₂ hdisj hs hr).storedTypes ⊆
    R₁.storedTypes ++ R₂.storedTypes := by
  intro t h
  simp only [Registry.storedTypes, Registry.sum, List.mem_append, List.mem_map] at h ⊢
  rcases h with (h | h) | ⟨a, ha, ht⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · rcases ha with ha | ha
    · exact Or.inl (Or.inr ⟨a, ha, ht⟩)
    · exact Or.inr (Or.inr ⟨a, ha, ht⟩)

/-! ### A retired spelling in the sum: resolved by the app that recorded it -/

/-- **The first app's retired spelling resolves to its own replacement.** The
`RenamesApart` argument is what keeps the second app's names out of the way. -/
theorem sum_renameTo?_left {t c : String} (h : R₁.renameTo? t = some c) :
    (R₁.sum R₂ hdisj hs hr).renameTo? t = some c := by
  obtain ⟨p, hmem, hold, _⟩ := R₁.renameTo?_recorded h
  refine Registry.renameTo?_eq_some_of (R := R₁.sum R₂ hdisj hs hr) ?_ ?_ ?_
  · intro hc
    rcases List.mem_append.mp hc with h₁ | h₂
    · exact R₁.renameTo?_not_mem h h₁
    · exact (hr.1 p hmem).1 (hold ▸ h₂)
  · exact List.mem_append_left _ (R₁.renameTo?_mem_types h)
  · change List.find? (fun p => p.fst == t) (R₁.renames ++ R₂.renames) = some (t, c)
    rw [List.find?_append, R₁.renameTo?_find h]; simp

/-- The second app's retired spelling resolves to its own replacement. -/
theorem sum_renameTo?_right {t c : String} (h : R₂.renameTo? t = some c) :
    (R₁.sum R₂ hdisj hs hr).renameTo? t = some c := by
  obtain ⟨q, hmem, hold, _⟩ := R₂.renameTo?_recorded h
  have hnone : R₁.renames.find? (fun p => p.1 == t) = Option.none := by
    rw [List.find?_eq_none]
    intro p hp hpt
    have hpt' : p.1 = t := by simpa [beq_iff_eq] using hpt
    have hq : t ≠ p.1 := by
      have := (hr.1 p hp).2 q hmem
      rwa [hold] at this
    exact hq hpt'.symm
  refine Registry.renameTo?_eq_some_of (R := R₁.sum R₂ hdisj hs hr) ?_ ?_ ?_
  · intro hc
    rcases List.mem_append.mp hc with h₁ | h₂
    · exact hr.2 q hmem (hold ▸ h₁)
    · exact R₂.renameTo?_not_mem h h₂
  · exact List.mem_append_right _ (R₂.renameTo?_mem_types h)
  · change List.find? (fun p => p.fst == t) (R₁.renames ++ R₂.renames) = some (t, c)
    rw [List.find?_append, hnone, R₂.renameTo?_find h]; simp

/-- **A composed registry reads a retired spelling of the first app as the type
that replaced it** — a composed deployment's stored grants survive a rename. -/
theorem sum_decodeStoredEntry_renamed_inl {t c : String} (rest : List (String × JsonValue))
    (h : R₁.renameTo? t = some c)
    (h1 : (JsonValue.obj (("type", .str t) :: rest)).countKey "type" ≤ 1) :
    (R₁.sum R₂ hdisj hs hr).decodeStoredEntry (.obj (("type", .str t) :: rest)) =
      (R₁.sum R₂ hdisj hs hr).decodeMembers c (("type", .str t) :: rest) :=
  Registry.decodeStoredEntry_renamed (R := R₁.sum R₂ hdisj hs hr) rest
    (sum_renameTo?_left h) h1

/-- …for the second app. -/
theorem sum_decodeStoredEntry_renamed_inr {t c : String} (rest : List (String × JsonValue))
    (h : R₂.renameTo? t = some c)
    (h1 : (JsonValue.obj (("type", .str t) :: rest)).countKey "type" ≤ 1) :
    (R₁.sum R₂ hdisj hs hr).decodeStoredEntry (.obj (("type", .str t) :: rest)) =
      (R₁.sum R₂ hdisj hs hr).decodeMembers c (("type", .str t) :: rest) :=
  Registry.decodeStoredEntry_renamed (R := R₁.sum R₂ hdisj hs hr) rest
    (sum_renameTo?_right h) h1

/-- **An entry is stored, issued and introspected as its own app writes it** —
composing registries changes no byte of an app's entries. -/
theorem sum_encode_inl (d : D₁) : (R₁.sum R₂ hdisj hs hr).encode (.inl d) = R₁.encode d := rfl
theorem sum_encode_inr (d : D₂) : (R₁.sum R₂ hdisj hs hr).encode (.inr d) = R₂.encode d := rfl

theorem sum_le_inl (a b : D₁) : (R₁.sum R₂ hdisj hs hr).order.Le (.inl a) (.inl b) ↔ R₁.order.Le a b := Iff.rfl
theorem sum_le_inr (a b : D₂) : (R₁.sum R₂ hdisj hs hr).order.Le (.inr a) (.inr b) ↔ R₂.order.Le a b := Iff.rfl

/-- **No entry of one app attenuates to one of the other**: delegation cannot
turn one application's budget into authority at another app. -/
theorem sum_not_le_inl_inr (a : D₁) (b : D₂) : ¬ (R₁.sum R₂ hdisj hs hr).order.Le (.inl a) (.inr b) := id
theorem sum_not_le_inr_inl (a : D₂) (b : D₁) : ¬ (R₁.sum R₂ hdisj hs hr).order.Le (.inr a) (.inl b) := id

/-- A grant of one app's entries attenuates in the sum exactly as in the app. -/
theorem allLe_map_inl : ∀ (ds es : List D₁),
    (R₁.sum R₂ hdisj hs hr).order.AllLe (ds.map .inl) (es.map .inl) ↔ R₁.order.AllLe ds es
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | _ :: ds, _ :: es => by
    simp only [List.map_cons, Order.AllLe]
    exact and_congr Iff.rfl (allLe_map_inl ds es)

theorem allLe_map_inr : ∀ (ds es : List D₂),
    (R₁.sum R₂ hdisj hs hr).order.AllLe (ds.map .inr) (es.map .inr) ↔ R₂.order.AllLe ds es
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | _ :: ds, _ :: es => by
    simp only [List.map_cons, Order.AllLe]
    exact and_congr Iff.rfl (allLe_map_inr ds es)

theorem sum_narrow_inl (n : R₁.Narrowing) (d : D₁) :
    (R₁.sum R₂ hdisj hs hr).narrow (some (.inl n)) (.inl d) = .inl (R₁.narrow n d) := rfl
theorem sum_narrow_inr (n : R₂.Narrowing) (d : D₂) :
    (R₁.sum R₂ hdisj hs hr).narrow (some (.inr n)) (.inr d) = .inr (R₂.narrow n d) := rfl

theorem sum_admitsUsed_inl (d : D₁) (u : Nat) : (R₁.sum R₂ hdisj hs hr).admitsUsed (.inl d) u = R₁.admitsUsed d u := rfl
theorem sum_admitsUsed_inr (d : D₂) (u : Nat) : (R₁.sum R₂ hdisj hs hr).admitsUsed (.inr d) u = R₂.admitsUsed d u := rfl

/-- Two apps implying an entry for the same scope at the same resource imply
nothing. -/
theorem sum_implied_both {s : Oauth.ScopeToken} {r : String} {a : D₁} {b : D₂}
    (h₁ : R₁.implied s r = some a) (h₂ : R₂.implied s r = some b) :
    (R₁.sum R₂ hdisj hs hr).implied s r = Option.none := by
  show sumImplied R₁ R₂ s r = Option.none
  simp [sumImplied, h₁, h₂]

theorem sum_implied_inl {s : Oauth.ScopeToken} {r : String} {a : D₁}
    (h₁ : R₁.implied s r = some a) (h₂ : R₂.implied s r = Option.none) :
    (R₁.sum R₂ hdisj hs hr).implied s r = some (.inl a) := by
  show sumImplied R₁ R₂ s r = _
  simp [sumImplied, h₁, h₂]

theorem sum_implied_inr {s : Oauth.ScopeToken} {r : String} {b : D₂}
    (h₁ : R₁.implied s r = Option.none) (h₂ : R₂.implied s r = some b) :
    (R₁.sum R₂ hdisj hs hr).implied s r = some (.inr b) := by
  show sumImplied R₁ R₂ s r = _
  simp [sumImplied, h₁, h₂]

/-! ## Decoding: each app's entries, and nothing else -/

/-- The common head of `decodeEntry`: an object, its `type` given once. -/
private theorem decodeEntry_eq {D : Type} (R : Registry D) (fields : List (String × JsonValue)) (t : String)
    (ht : (JsonValue.obj fields).lookup "type" >>= JsonValue.asString? = some t) :
    R.decodeEntry (.obj fields) =
      if t ∉ R.types then .error (.unknownType t)
      else if (JsonValue.obj fields).countKey "type" > 1 then .error (.repeatedMember "type")
      else R.decodeMembers t fields := by
  simp only [decodeEntry, ht]

/-- **Each app's decoding is kept**: an entry the first app decodes, the sum
decodes to the same entry. -/
theorem decodeEntry_sum_inl {v : JsonValue} {d : D₁} (h : R₁.decodeEntry v = .ok d) :
    (R₁.sum R₂ hdisj hs hr).decodeEntry v = .ok (.inl d) := by
  obtain ⟨fields, rfl, ht⟩ := R₁.decodeEntry_typeOf h
  have hm : R₁.typeOf d ∈ R₁.types := R₁.typeOf_mem d
  have hm' : R₁.typeOf d ∈ R₁.types ++ R₂.types := List.mem_append_left _ hm
  rw [decodeEntry_eq _ fields _ ht] at h ⊢
  rw [ite_eq_right (fun h => h hm)] at h
  change (if _ ∉ R₁.types ++ R₂.types then _ else _) = _
  rw [ite_eq_right (fun h => h hm')]
  by_cases hc : (JsonValue.obj fields).countKey "type" > 1
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢
    show sumDecodeMembers R₁ R₂ _ fields = _
    rw [sumDecodeMembers_left R₁ R₂ hm, h]; rfl

/-- **Each app's decoding is kept**, for the second app: its types are not the
first's (`Disjoint`), so the dispatch reaches it. -/
theorem decodeEntry_sum_inr {v : JsonValue} {d : D₂} (h : R₂.decodeEntry v = .ok d) :
    (R₁.sum R₂ hdisj hs hr).decodeEntry v = .ok (.inr d) := by
  obtain ⟨fields, rfl, ht⟩ := R₂.decodeEntry_typeOf h
  have hm : R₂.typeOf d ∈ R₂.types := R₂.typeOf_mem d
  have hn : R₂.typeOf d ∉ R₁.types := fun h1 => hdisj _ h1 hm
  have hm' : R₂.typeOf d ∈ R₁.types ++ R₂.types := List.mem_append_right _ hm
  rw [decodeEntry_eq _ fields _ ht] at h ⊢
  rw [ite_eq_right (fun h => h hm)] at h
  change (if _ ∉ R₁.types ++ R₂.types then _ else _) = _
  rw [ite_eq_right (fun h => h hm')]
  by_cases hc : (JsonValue.obj fields).countKey "type" > 1
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢
    show sumDecodeMembers R₁ R₂ _ fields = _
    rw [sumDecodeMembers_right R₁ R₂ hn, h]; rfl

/-- **Nothing else is accepted**: an entry the sum decodes as the first app's,
the first app decodes. -/
theorem decodeEntry_sum_ok_inl {v : JsonValue} {d : D₁}
    (h : (R₁.sum R₂ hdisj hs hr).decodeEntry v = .ok (.inl d)) : R₁.decodeEntry v = .ok d := by
  obtain ⟨fields, rfl, ht⟩ := (R₁.sum R₂ hdisj hs hr).decodeEntry_typeOf h
  change _ = some (R₁.typeOf d) at ht
  have hm : R₁.typeOf d ∈ R₁.types := R₁.typeOf_mem d
  have hm' : R₁.typeOf d ∈ R₁.types ++ R₂.types := List.mem_append_left _ hm
  rw [decodeEntry_eq _ fields _ ht] at h ⊢
  change (if R₁.typeOf d ∉ R₁.types ++ R₂.types then _ else _) = _ at h
  rw [ite_eq_right (fun h => h hm')] at h
  rw [ite_eq_right (fun h => h hm)]
  by_cases hc : (JsonValue.obj fields).countKey "type" > 1
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢
    change sumDecodeMembers R₁ R₂ _ fields = _ at h
    rw [sumDecodeMembers_left R₁ R₂ hm, map_inl_eq_ok] at h
    obtain ⟨a, ha, he⟩ := h
    cases he; exact ha

theorem decodeEntry_sum_ok_inr {v : JsonValue} {d : D₂}
    (h : (R₁.sum R₂ hdisj hs hr).decodeEntry v = .ok (.inr d)) : R₂.decodeEntry v = .ok d := by
  obtain ⟨fields, rfl, ht⟩ := (R₁.sum R₂ hdisj hs hr).decodeEntry_typeOf h
  change _ = some (R₂.typeOf d) at ht
  have hm : R₂.typeOf d ∈ R₂.types := R₂.typeOf_mem d
  have hn : R₂.typeOf d ∉ R₁.types := fun h1 => hdisj _ h1 hm
  have hm' : R₂.typeOf d ∈ R₁.types ++ R₂.types := List.mem_append_right _ hm
  rw [decodeEntry_eq _ fields _ ht] at h ⊢
  change (if R₂.typeOf d ∉ R₁.types ++ R₂.types then _ else _) = _ at h
  rw [ite_eq_right (fun h => h hm')] at h
  rw [ite_eq_right (fun h => h hm)]
  by_cases hc : (JsonValue.obj fields).countKey "type" > 1
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h ⊢
    change sumDecodeMembers R₁ R₂ _ fields = _ at h
    rw [sumDecodeMembers_right R₁ R₂ hn, map_inr_eq_ok] at h
    obtain ⟨b, hb, he⟩ := h
    cases he; exact hb

/-! ## Teeth: why `Disjoint` is an argument -/

/-- What the sum's decoder would be without disjointness: a dispatch that
owes each entry to whichever registry lists its `type` first. The property it
fails is the one `decodeEntry_sum_inr` states — the second app's entries reach
the second app's decoder. -/
def KeepsSecond (dec : String → List (String × JsonValue) → Except RarError (D₁ ⊕ D₂)) : Prop :=
  ∀ t ∈ R₂.types, ∀ fs d, R₂.decodeMembers t fs = .ok d → dec t fs = .ok (.inr d)

theorem sumDecodeMembers_keepsSecond (R₁ : Registry D₁) (R₂ : Registry D₂) (hdisj : Disjoint R₁ R₂) : KeepsSecond (R₂ := R₂) (sumDecodeMembers R₁ R₂) := by
  intro t ht fs d h
  have hn : t ∉ R₁.types := fun h1 => hdisj _ h1 ht
  rw [sumDecodeMembers_right R₁ R₂ hn, h]; rfl

end Registry

end Authz.Rar
