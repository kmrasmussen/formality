-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Basic

public section
@[expose] section

/-!
# `Graph.Edge` — adding and removing one edge, and exactly when a cycle appears

## The theorem this module exists for

```
acyclic_addEdge_iff (hg : Acyclic g) (ha : a ∈ g.nodes) :
    Acyclic (g.addEdge a b) ↔ ¬ Reach g b a
```

**Adding `a → b` to an acyclic graph keeps it acyclic exactly when `b` does not
already depend on `a`.** Both directions matter, and each rules out a real
implementation:

* `→` (the edge is REFUSED when it must be): a checker that tests only for a
  self-loop, or only for the direct back-edge `b → a`, accepts `c → a` on the
  chain `a → b → c` and closes a three-node cycle. That is the shortcut someone
  takes under deadline, and `Graph.Spec.cycleCheckSpec` exhibits it and rejects
  it.
* `←` (the edge is ACCEPTED when it may be): a checker that refuses whenever
  `a` and `b` are merely CONNECTED — in either direction — is safe and wrong: it
  forbids `a → c` on the chain `a → b → c`, a redundant but harmless edge, and
  forbids every diamond. "Refuses too much" is the failure mode a safety theorem
  alone never notices, so the iff states both.

The case `a = b` needs no special handling: `Reach g a a` holds by `refl`, so a
self-loop is refused by the same rule.

## The one lemma doing the work

`Reach.of_addEdge`: a path in `g + (a → b)` either avoids the new edge (a path
in `g`), or uses it — and then it goes from its start to `a` in `g`, crosses,
and continues from `b` in `g`. Every direction of the iff is a two-line
consequence.
-/

namespace Graph
namespace Digraph

universe u
variable {α : Type u} [DecidableEq α]

/-! ## Dependency lists -/

/-- Add `b` to a dependency list, once. -/
def insertDep (b : α) (ps : List α) : List α := if b ∈ ps then ps else ps ++ [b]

theorem mem_insertDep {b x : α} {ps : List α} : x ∈ insertDep b ps ↔ x ∈ ps ∨ x = b := by
  unfold insertDep
  split
  · rename_i h
    exact ⟨Or.inl, fun hx => hx.elim id (fun e => e ▸ h)⟩
  · simp

/-! ## Adding an edge -/

/-- Add the edge `a → b` ("`a` depends on `b`"). A no-op when `a` is not
listed: an edge must start at a node the graph has — `Dag.addEdge` refuses
that case by name rather than relying on this. -/
def addEdge (g : Digraph α) (a b : α) : Digraph α :=
  ⟨g.edges.map fun e => (e.1, if e.1 = a then insertDep b e.2 else e.2)⟩

omit [DecidableEq α] in
/-- Adding an edge never adds or removes a node. -/
theorem keys_map_snd (f : α → List α → List α) (l : List (α × List α)) :
    keys (l.map fun e => (e.1, f e.1 e.2)) = keys l := by
  simp [keys]

@[simp] theorem nodes_addEdge (g : Digraph α) (a b : α) : (g.addEdge a b).nodes = g.nodes :=
  keys_map_snd (fun k v => if k = a then insertDep b v else v) g.edges

theorem out_addEdge (g : Digraph α) (a b x : α) :
    (g.addEdge a b).out x
      = if x ∈ g.nodes then (if x = a then insertDep b (g.out x) else g.out x) else [] := by
  exact assoc_map_snd (fun k v => if k = a then insertDep b v else v) g.edges [] x

/-- **What the new graph's edges are**, without a hypothesis: an edge of
`g + (a → b)` is an edge of `g`, or it is the new one. -/
theorem mem_out_addEdge_imp {g : Digraph α} {a b x y : α}
    (h : y ∈ (g.addEdge a b).out x) : y ∈ g.out x ∨ (x = a ∧ y = b) := by
  rw [out_addEdge] at h
  split at h
  · split at h
    · rename_i _ hxa
      rcases mem_insertDep.mp h with h | h
      · exact .inl h
      · exact .inr ⟨hxa, h⟩
    · exact .inl h
  · exact absurd h List.not_mem_nil

/-- And exactly: when `a` is listed, the new edges are the old ones plus `a → b`. -/
theorem mem_out_addEdge {g : Digraph α} {a b x y : α} (ha : a ∈ g.nodes) :
    y ∈ (g.addEdge a b).out x ↔ y ∈ g.out x ∨ (x = a ∧ y = b) := by
  refine ⟨mem_out_addEdge_imp, fun h => ?_⟩
  rw [out_addEdge]
  rcases h with h | ⟨hxa, hyb⟩
  · have hx := mem_nodes_of_out h
    simp only [hx, ite_true]
    split
    · exact mem_insertDep.mpr (.inl h)
    · exact h
  · subst hxa; subst hyb
    simp only [ha, ite_true]
    exact mem_insertDep.mpr (.inr rfl)

/-- Every old edge survives. -/
theorem out_sub_addEdge (g : Digraph α) (a b : α) :
    ∀ x y, y ∈ g.out x → y ∈ (g.addEdge a b).out x := by
  intro x y h
  rw [out_addEdge, ite_eq_left (mem_nodes_of_out h)]
  split
  · exact mem_insertDep.mpr (.inl h)
  · exact h

/-- Closure is kept when the new edge points at a listed node. -/
theorem closed_addEdge {g : Digraph α} {a b : α} (hc : g.Closed) (hb : b ∈ g.nodes) :
    (g.addEdge a b).Closed := by
  intro x y h
  rw [nodes_addEdge]
  rcases mem_out_addEdge_imp h with h | ⟨_, hy⟩
  · exact hc x y h
  · exact hy ▸ hb

/-! ## Paths in the bigger graph -/

/-- **A path in `g + (a → b)` either is a path in `g`, or crosses the new edge
once**: it reaches `a` in `g`, and continues from `b` in `g`. -/
theorem Reach.of_addEdge {g : Digraph α} {a b x y : α}
    (h : Reach (g.addEdge a b) x y) : Reach g x y ∨ (Reach g x a ∧ Reach g b y) := by
  induction h with
  | refl _ => exact .inl (.refl _)
  | @step u v w huv _ ih =>
    rcases mem_out_addEdge_imp huv with hold | ⟨hua, hvb⟩
    · rcases ih with ih | ⟨hva, hbw⟩
      · exact .inl (.step hold ih)
      · exact .inr ⟨.step hold hva, hbw⟩
    · subst hua; subst hvb
      rcases ih with ih | ⟨_, hbw⟩
      · exact .inr ⟨.refl _, ih⟩
      · exact .inr ⟨.refl _, hbw⟩

/-- **Adding `a → b` to an acyclic graph keeps it acyclic exactly when `b` does
not already depend on `a`.** See the module header for why both directions are
stated. -/
theorem acyclic_addEdge_iff {g : Digraph α} {a b : α} (hg : Acyclic g) (ha : a ∈ g.nodes) :
    Acyclic (g.addEdge a b) ↔ ¬ Reach g b a := by
  constructor
  · -- If `b` already reaches `a`, the new edge closes a cycle.
    intro hac hba
    have hnew : b ∈ (g.addEdge a b).out a := (mem_out_addEdge ha).mpr (.inr ⟨rfl, rfl⟩)
    exact hac a b hnew (hba.mono (out_sub_addEdge g a b))
  · -- Otherwise every edge of the new graph is still not followed back.
    intro hnot u v huv hvu
    rcases Reach.of_addEdge hvu with hvu' | ⟨hva, hbu⟩
    · rcases mem_out_addEdge_imp huv with hold | ⟨hua, hvb⟩
      · exact hg u v hold hvu'
      · subst hua; subst hvb; exact hnot hvu'
    · rcases mem_out_addEdge_imp huv with hold | ⟨hua, hvb⟩
      · -- b ⇝ u → v ⇝ a, all in g: b already reached a.
        exact hnot (hbu.trans (Reach.step hold hva))
      · subst hua; subst hvb; exact hnot hva

/-! ## Removing an edge -/

/-- Remove the edge `a → b`, if present. -/
def removeEdge (g : Digraph α) (a b : α) : Digraph α :=
  ⟨g.edges.map fun e => (e.1, if e.1 = a then e.2.filter (fun y => y ≠ b) else e.2)⟩

@[simp] theorem nodes_removeEdge (g : Digraph α) (a b : α) : (g.removeEdge a b).nodes = g.nodes :=
  keys_map_snd (fun k v => if k = a then v.filter (fun y => y ≠ b) else v) g.edges

theorem mem_out_removeEdge {g : Digraph α} {a b x y : α} :
    y ∈ (g.removeEdge a b).out x ↔ y ∈ g.out x ∧ ¬ (x = a ∧ y = b) := by
  have := assoc_map_snd (fun k v => if k = a then v.filter (fun y => y ≠ b) else v) g.edges [] x
  unfold removeEdge out
  rw [this]
  by_cases hx : x ∈ keys g.edges
  · simp only [hx, ite_true]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]
  · simp only [hx, ite_false]
    have : assoc g.edges [] x = [] := assoc_of_not_mem hx
    simp [this]

/-- Removing an edge removes no dependency that did not use it — and in
particular adds none, so it can never create a cycle. -/
theorem out_removeEdge_sub (g : Digraph α) (a b : α) :
    ∀ x y, y ∈ (g.removeEdge a b).out x → y ∈ g.out x :=
  fun _ _ h => (mem_out_removeEdge.mp h).1

theorem acyclic_removeEdge {g : Digraph α} (hg : Acyclic g) (a b : α) :
    Acyclic (g.removeEdge a b) := by
  intro u v huv hvu
  exact hg u v (out_removeEdge_sub g a b u v huv) (hvu.mono (out_removeEdge_sub g a b))

theorem closed_removeEdge {g : Digraph α} (hc : g.Closed) (a b : α) :
    (g.removeEdge a b).Closed := by
  intro x y h
  rw [nodes_removeEdge]
  exact hc x y (out_removeEdge_sub g a b x y h)

end Digraph
end Graph
