-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section

/-! **Exposed bodies**: `Subsumes`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Footprint` — the set algebra of an effect index, for ANY vocabulary

`CapSet` (`Effects.Cap`) is a footprint over the OS capability vocabulary
`Cap`. The authorization layer needs the same algebra over a DIFFERENT
vocabulary: an application's effect kinds (`readListing`, `send`, `writeCard`),
where an operation's type names the kinds its code may perform (2026-10-18).
Rather
than a second copy of "a list read as a set, ordered by membership", the order
theory lives here once, over any `κ` with decidable equality, and `CapSet` is
its instance at `Cap`.

The representation choices are `CapSet`'s, and its notes on them apply
unchanged: a list (readable in a signature), ordered by MEMBERSHIP (insensitive
to order and duplicates, so no normalisation pass), with a `Decidable` instance
so a proof obligation `Subsumes s t` on closed sets is `by decide`.
-/

namespace Effects

/-- A footprint: the effect kinds a computation may use, at most. -/
abbrev Footprint (κ : Type) := List κ

namespace Footprint

variable {κ : Type}

/-- Union. Not deduplicating — membership is all any statement reads. -/
def union (s t : Footprint κ) : Footprint κ := s ++ t

/-- `Subsumes s t` — every kind `s` may use, `t` permits. The subtyping
relation of any footprint-indexed discipline: a computation at `s` may be used
where one at `t` is wanted exactly when `Subsumes s t`. -/
@[expose] def Subsumes (s t : Footprint κ) : Prop := ∀ c ∈ s, c ∈ t

instance [DecidableEq κ] (s t : Footprint κ) : Decidable (Subsumes s t) :=
  decidable_of_iff (List.all s (fun c => List.contains t c) = true) (by
    simp [Subsumes, List.contains_eq_mem])

namespace Subsumes

theorem refl (s : Footprint κ) : Subsumes s s := fun _ h => h

theorem trans {s t u : Footprint κ} (h₁ : Subsumes s t) (h₂ : Subsumes t u) :
    Subsumes s u := fun c hc => h₂ c (h₁ c hc)

theorem empty (t : Footprint κ) : Subsumes [] t := fun _ h => absurd h (by simp)

theorem left_union (s t : Footprint κ) : Subsumes s (union s t) := fun c hc => by
  simp [union]; exact Or.inl hc

theorem right_union (s t : Footprint κ) : Subsumes t (union s t) := fun c hc => by
  simp [union]; exact Or.inr hc

theorem union_least {s t u : Footprint κ} (h₁ : Subsumes s u) (h₂ : Subsumes t u) :
    Subsumes (union s t) u := fun c hc => by
  simp [union] at hc
  exact hc.elim (h₁ c) (h₂ c)

/-- Weakening never drops a kind: what `s` may do, `t` may do. -/
theorem mem {s t : Footprint κ} (h : Subsumes s t) {c : κ} (hc : c ∈ s) : c ∈ t := h c hc

end Subsumes

end Footprint

end Effects
