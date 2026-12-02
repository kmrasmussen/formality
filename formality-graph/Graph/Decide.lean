-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Rank

public section
@[expose] section

/-!
# `Graph.Decide` — reachability decided on ANY finite digraph, cycles included

`Graph.Rank` decides `Reach` under a rank certificate, which only an acyclic
graph has. Some relations a package wants decided are not acyclic and need not
be: a **preorder given by generators** (an application's scope hierarchy, where
two scopes may imply each other) is the reflexive-transitive closure of a
finite edge list, cycles allowed. This module decides `Reach` for every finite
`Digraph`, with no certificate.

## Why the bound `nodes.length` is enough — the argument, not a hope

`reachF n` is complete for paths of at most `n` edges. A path may be long, but
**every path can be shortened to one without a repeated node**
(`Reach.exists_nodup_walk`: if the start reappears later on the path, cut
the loop). Every node of a walk except its last is the source of an edge, so
it is listed (`Walk.subset_nodes`); a walk without repeats therefore has at
most `nodes.length + 1` nodes, i.e. at most `nodes.length` edges
(`List.Nodup.length_le_of_subset`). So `reachF g g.nodes.length` decides
`Reach g` exactly (`reaches_iff`).

## Cost, stated

`reachF` keeps no visited set: it explores every walk up to the bound, which
is exponential in the bound on a graph with many diamonds or cycles. That is
fine for what this exists for — a scope vocabulary of a handful of tokens —
and wrong for a 500-card deck. So `reaches` is a plain function and NOT a
`Decidable (Reach g a b)` instance: an instance would silently compete with
`Dag`'s rank-bounded one wherever a `Dag`'s graph is asked about.

## Building a digraph from its edges

`ofPairs es` is the digraph whose edges are exactly the pairs in `es`
(`mem_out_ofPairs`) — the natural shape for "generators" — and
`Reach.least_ofPairs` says its reachability is the LEAST reflexive, transitive
relation containing them: the reflexive-transitive closure, characterised.
-/

namespace Graph

universe u
variable {α : Type u} [DecidableEq α]

/-! ## Walks without repeats -/

namespace Walk

variable {g : Digraph α}

/-- From any node on a walk, the rest of the walk is a walk to the same end. -/
theorem suffix_from {y c : α} {p : List α} (h : Walk g y c p) {a : α} (ha : a ∈ p) :
    ∃ q, Walk g a c q ∧ q <:+ p := by
  induction h with
  | single x =>
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨[a], .single a, List.suffix_refl _⟩
  | @cons x z c p hxz hw ih =>
    rcases List.mem_cons.mp ha with rfl | hp
    · exact ⟨a :: p, .cons hxz hw, List.suffix_refl _⟩
    · obtain ⟨q, hq, hs⟩ := ih hp
      exact ⟨q, hq, hs.trans (List.suffix_cons x p)⟩

/-- **Every node of a walk is its last node or a listed node**: each other
node is the source of an edge, and only listed nodes have out-edges. -/
theorem subset_nodes {a c : α} {p : List α} (h : Walk g a c p) : p ⊆ c :: g.nodes := by
  induction h with
  | single x =>
    intro y hy
    rw [List.mem_singleton] at hy
    exact hy ▸ List.mem_cons_self
  | cons hxz _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact List.mem_cons_of_mem _ (Digraph.mem_nodes_of_out hxz)
    · exact ih hy

/-- A walk is never empty. -/
theorem ne_nil {a c : α} {p : List α} (h : Walk g a c p) : p ≠ [] := by
  cases h <;> simp

/-- **A walk of `k + 1` nodes is found by `reachF` with any bound `≥ k`.** -/
theorem reachF {a b : α} {p : List α} (h : Walk g a b p) :
    ∀ n, p.length ≤ n + 1 → Digraph.reachF g n a b = true := by
  induction h with
  | single x => intro n _; cases n <;> simp [Digraph.reachF]
  | @cons x y c p hxy hw ih =>
    intro n hn
    cases n with
    | zero =>
      have : p.length = 0 := by simp only [List.length_cons] at hn; omega
      exact absurd (List.length_eq_zero_iff.mp this) hw.ne_nil
    | succ m =>
      simp only [Digraph.reachF, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨y, hxy, ih m (by simp only [List.length_cons] at hn; omega)⟩

end Walk

/-- **Every dependency has a walk without a repeated node** — cut the loop
whenever the start reappears. -/
theorem Reach.exists_nodup_walk {g : Digraph α} {a b : α} (h : Reach g a b) :
    ∃ p, Walk g a b p ∧ p.Nodup := by
  induction h with
  | refl a => exact ⟨[a], .single a, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
  | @step x y z hxy _ ih =>
    obtain ⟨p, hp, hnd⟩ := ih
    by_cases hx : x ∈ p
    · obtain ⟨q, hq, hs⟩ := hp.suffix_from hx
      exact ⟨q, hq, hs.sublist.nodup hnd⟩
    · exact ⟨x :: p, .cons hxy hp, List.nodup_cons.mpr ⟨hx, hnd⟩⟩

namespace Digraph

/-! ## The decision -/

/-- **Does `a` reach `b`?** — on any finite digraph, acyclic or not. See the
module docstring for why the bound suffices and what it costs. -/
def reaches (g : Digraph α) (a b : α) : Bool := reachF g g.nodes.length a b

/-- **`reaches` decides `Reach`**, with no rank and no acyclicity. -/
theorem reaches_iff (g : Digraph α) {a b : α} : g.reaches a b = true ↔ Reach g a b := by
  refine ⟨reachF_sound, fun h => ?_⟩
  obtain ⟨p, hp, hnd⟩ := h.exists_nodup_walk
  have hle := hnd.length_le_of_subset hp.subset_nodes
  exact hp.reachF _ (by simpa using hle)

/-- `Reach g a b`, decided by `reaches`. A definition, not an instance — see
the module docstring. -/
def decReach (g : Digraph α) (a b : α) : Decidable (Reach g a b) :=
  decidable_of_iff _ (g.reaches_iff)

/-! ## A digraph from its edges -/

/-- **The digraph whose edges are exactly `es`** (`mem_out_ofPairs`). Each
source is listed once. -/
def ofPairs (es : List (α × α)) : Digraph α :=
  ⟨(es.map Prod.fst).eraseDups.map fun a => (a, (es.filter fun e => decide (e.1 = a)).map Prod.snd)⟩

theorem nodes_ofPairs (es : List (α × α)) : (ofPairs es).nodes = (es.map Prod.fst).eraseDups :=
  keys_map_self _ _

/-- **The edges are the pairs.** -/
theorem mem_out_ofPairs {es : List (α × α)} {a b : α} : b ∈ (ofPairs es).out a ↔ (a, b) ∈ es := by
  unfold out ofPairs
  rw [assoc_map_self]
  split
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hm, rfl⟩, rfl⟩; exact hm
    · intro hm; exact ⟨(a, b), ⟨hm, rfl⟩, rfl⟩
  · rename_i hn
    simp only [List.not_mem_nil, false_iff]
    intro hm
    exact hn (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(a, b), hm, rfl⟩))

end Digraph

namespace Reach

open Digraph

/-- **Reachability in `ofPairs es` is the reflexive-transitive closure of
`es`**: it contains every pair (`Reach.one`), is reflexive and transitive
(`Reach.refl`, `Reach.trans`), and is contained in EVERY reflexive, transitive
relation that contains the pairs. -/
theorem least_ofPairs {es : List (α × α)} {R : α → α → Prop} (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hgen : ∀ e ∈ es, R e.1 e.2) {a b : α}
    (h : Reach (ofPairs es) a b) : R a b := by
  induction h with
  | refl a => exact hrefl a
  | step hp _ ih => exact htrans _ _ _ (hgen _ (mem_out_ofPairs.mp hp)) ih

/-- A reachability in `ofPairs es` between different nodes starts and ends at
nodes some pair mentions. -/
theorem ends_ofPairs {es : List (α × α)} {a b : α} (h : Reach (ofPairs es) a b) :
    a = b ∨ ((∃ e ∈ es, e.1 = a) ∧ ∃ e ∈ es, e.2 = b) := by
  induction h with
  | refl a => exact .inl rfl
  | @step x y z hp _ ih =>
    have hxy := mem_out_ofPairs.mp hp
    refine .inr ⟨⟨_, hxy, rfl⟩, ?_⟩
    rcases ih with rfl | ⟨_, h⟩
    · exact ⟨_, hxy, rfl⟩
    · exact h

/-- With no pairs, a node reaches only itself. -/
theorem ofPairs_nil {a b : α} (h : Reach (ofPairs ([] : List (α × α))) a b) : a = b := by
  rcases h.ends_ofPairs with h | ⟨⟨_, he, _⟩, _⟩
  · exact h
  · cases he

end Reach

end Graph
