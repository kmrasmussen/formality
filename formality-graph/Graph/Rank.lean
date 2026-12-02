-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Basic

public section
@[expose] section

/-!
# `Graph.Rank` — a rank certificate, and the decisions it makes complete

## Acyclicity needs a witness, not a search

"There is no cycle" is a statement about every path in the graph, so no single
run of a search proves it. What does prove it is a **rank**: a number per node
that strictly decreases along every edge (`Ranked`). A cycle would need a
number smaller than itself (`Ranked.acyclic`). This is the device
a project-tracking graph uses (`acyclic_of_rank`), stated here once over an
arbitrary node type so the next application does not prove it a fourth time.

## And the rank makes the bounded searches COMPLETE

`reachF n a b` explores at most `n` steps. It is always SOUND — a `true` is a
real path (`reachF_sound`) — but a bounded search is only COMPLETE if the
bound is big enough, and "big enough" is exactly where a hand-written search
goes wrong (a fuel of `nodes.length` is enough for simple paths; is the author
sure the search only follows simple paths?). Under a rank the answer is
mechanical: every edge lowers the rank, so from `a` no path has more than
`r a` edges, and fuel `r a + 1` finds every one (`reachF_complete`).

The same argument bounds `pathF` (which returns the path, for error messages)
and `depthF` (the longest chain of dependencies below a node — a node's
"level" in an outline).

## Cost, stated

`reachF` and `pathF` explore every path from `a` up to the bound — no visited
set. That is linear on a tree and exponential on a lattice of diamonds. They
are the SPECIFICATION a memoised search would be proved against; at the sizes
this tree holds (a flashcard deck, a migration plan, a service stack) they are
also fast enough to run, and the cost is stated above rather than discovered by
the first big input.
-/

namespace Graph
namespace Digraph

universe u
variable {α : Type u} [DecidableEq α]

/-! ## Ranks -/

/-- `r` strictly decreases along every edge of `g`. -/
def Ranked (g : Digraph α) (r : α → Nat) : Prop := ∀ a b, b ∈ g.out a → r b < r a

theorem Ranked.reach_le {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) {a b : α}
    (h : Reach g a b) : r b ≤ r a := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hp _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hr _ _ hp))

/-- **A rank certificate proves acyclicity.** -/
theorem Ranked.acyclic {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) : Acyclic g :=
  fun a b hab hba => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hr a b hab) (hr.reach_le hba))

/-- A rank survives removing edges. -/
theorem Ranked.mono {g g' : Digraph α} {r : α → Nat} (hr : g.Ranked r)
    (hsub : ∀ x y, y ∈ g'.out x → y ∈ g.out x) : g'.Ranked r :=
  fun a b h => hr a b (hsub a b h)

/-! ## Deciding reachability -/

/-- Does `a` reach `b` within `n` steps? -/
def reachF (g : Digraph α) : Nat → α → α → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b => decide (a = b) || (g.out a).any (fun c => reachF g n c b)

/-- **Sound for every bound**: a `true` is a genuine dependency. -/
theorem reachF_sound {g : Digraph α} {n : Nat} {a b : α} (h : reachF g n a b = true) :
    Reach g a b := by
  induction n generalizing a with
  | zero =>
    simp only [reachF, decide_eq_true_eq] at h
    exact h ▸ .refl a
  | succ n ih =>
    simp only [reachF, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨c, hc, hcb⟩
    · exact h ▸ .refl a
    · exact .step hc (ih hcb)

/-- **Complete once the bound exceeds the rank.** -/
theorem reachF_complete {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) {a b : α}
    (h : Reach g a b) : ∀ n, r a < n → reachF g n a b = true := by
  induction h with
  | refl a =>
    intro n _
    cases n <;> simp [reachF]
  | @step x y z hxy _ ih =>
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ m =>
      have hy : r y < m := Nat.lt_of_lt_of_le (hr x y hxy) (Nat.le_of_lt_succ hn)
      simp only [reachF, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨y, hxy, ih m hy⟩

/-- Under a rank, the bounded search with bound `r a + 1` decides `Reach`. -/
theorem reachF_iff {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) {a b : α} :
    reachF g (r a + 1) a b = true ↔ Reach g a b :=
  ⟨reachF_sound, fun h => reachF_complete hr h _ (Nat.lt_succ_self _)⟩

/-! ## The path itself -/

/-- A path from `a` to `b` of at most `n` edges, if there is one: the first
found, depth first in `out` order. -/
def pathF (g : Digraph α) : Nat → α → α → Option (List α)
  | 0, a, b => if a = b then some [a] else none
  | n + 1, a, b =>
    if a = b then some [a]
    else (g.out a).findSome? (fun c => (pathF g n c b).map (a :: ·))

/-- **Every path reported is a walk of the graph** — so a cycle named in an
error message is a cycle that exists. -/
theorem pathF_walk {g : Digraph α} {n : Nat} {a b : α} {p : List α}
    (h : pathF g n a b = some p) : Walk g a b p := by
  induction n generalizing a p with
  | zero =>
    simp only [pathF] at h
    split at h
    · rename_i hab; cases h; exact hab ▸ .single a
    · cases h
  | succ n ih =>
    simp only [pathF] at h
    split at h
    · rename_i hab; cases h; exact hab ▸ .single a
    · obtain ⟨c, hc, hcp⟩ := List.exists_of_findSome?_eq_some h
      cases hq : pathF g n c b with
      | none => rw [hq] at hcp; cases hcp
      | some q =>
        rw [hq] at hcp
        cases hcp
        exact .cons hc (ih hq)

/-- `pathF` finds a path exactly when `reachF` says there is one. -/
theorem pathF_isSome {g : Digraph α} {n : Nat} {a b : α} :
    (pathF g n a b).isSome = reachF g n a b := by
  induction n generalizing a with
  | zero =>
    simp only [pathF, reachF]
    by_cases h : a = b <;> simp [h]
  | succ n ih =>
    simp only [pathF, reachF]
    by_cases h : a = b
    · simp [h]
    · simp only [h, ite_false, decide_false, Bool.false_or]
      rw [Bool.eq_iff_iff, List.findSome?_isSome_iff, List.any_eq_true]
      constructor
      · rintro ⟨c, hc, hs⟩
        refine ⟨c, hc, ?_⟩
        rw [← ih]
        cases hq : pathF g n c b with
        | none => rw [hq] at hs; cases hs
        | some _ => rfl
      · rintro ⟨c, hc, hr⟩
        refine ⟨c, hc, ?_⟩
        rw [← ih] at hr
        cases hq : pathF g n c b with
        | none => rw [hq] at hr; cases hr
        | some _ => rfl

/-! ## Depth: the longest chain of dependencies below a node -/

/-- The largest element, or `0`. -/
def maxOf : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxOf xs)

theorem le_maxOf {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ maxOf l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons y ys ih =>
    simp only [maxOf]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxOf_eq_zero_iff {l : List Nat} : maxOf l = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp [maxOf]
  | cons y ys ih => simp [maxOf, Nat.max_eq_zero_iff, ih]

/-- The number of edges on the longest path down from `a`, within `n` steps. -/
def depthF (g : Digraph α) : Nat → α → Nat
  | 0, _ => 0
  | n + 1, a => maxOf ((g.out a).map fun c => depthF g n c + 1)

/-- **The bound does not matter once it exceeds the rank.** -/
theorem depthF_fuel {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) :
    ∀ n m a, r a < n → r a < m → depthF g n a = depthF g m a := by
  intro n
  induction n with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m a hn hm
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      simp only [depthF]
      congr 1
      apply List.map_congr_left
      intro c hc
      have hca := hr a c hc
      rw [ih m c (by omega) (by omega)]

/-- **A dependency sits strictly lower than what depends on it.** -/
theorem depthF_lt {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) {a b : α}
    (h : b ∈ g.out a) : depthF g (r b + 1) b < depthF g (r a + 1) a := by
  have hba := hr a b h
  show depthF g (r b + 1) b < maxOf ((g.out a).map fun c => depthF g (r a) c + 1)
  have hmem : depthF g (r a) b + 1 ∈ (g.out a).map fun c => depthF g (r a) c + 1 :=
    List.mem_map.mpr ⟨b, h, rfl⟩
  have := le_maxOf hmem
  rw [depthF_fuel hr (r a) (r b + 1) b hba (Nat.lt_succ_self _)] at this
  omega

/-- **Depth zero means no dependencies**: the roots of an outline. -/
theorem depthF_eq_zero_iff {g : Digraph α} {n : Nat} {a : α} :
    depthF g (n + 1) a = 0 ↔ g.out a = [] := by
  simp only [depthF, maxOf_eq_zero_iff, List.mem_map]
  constructor
  · intro h
    cases hout : g.out a with
    | nil => rfl
    | cons c cs =>
      have := h (depthF g n c + 1) ⟨c, by simp [hout], rfl⟩
      omega
  · intro h x ⟨c, hc, _⟩
    rw [h] at hc
    exact absurd hc List.not_mem_nil

end Digraph
end Graph
