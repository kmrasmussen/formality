-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Basic

public section
@[expose] section

/-!
# `Graph.Walk` — a fuelled breadth-first walk over a held graph

The abstract counterpart of a git implementation's own `walkCommits`, moved
here so that it is generic: nothing in it knows about commits.

What is proved is modest and stated so: the walk never forgets what it visited
(`walkAux_extends`) and, from a listed node of a closed graph, never leaves the
graph (`walk_mem_nodes`). It is NOT proved to report every reachable node —
for that, `Graph.Partial.close` over `g.toPartial` is sound AND complete
(`close_complete`), and is what a differential check should compare against.
-/

namespace Graph
namespace Digraph

universe u
variable {α : Type u} [DecidableEq α]

/-- Breadth-first walk with an explicit step budget. Total by structural
recursion on `fuel`; `visited` is in discovery order, and a node already
visited is skipped, which is what stops a cyclic graph from revisiting
forever. -/
def walkAux (g : Digraph α) : Nat → List α → List α → List α
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, a :: rest, visited =>
    if a ∈ visited then
      walkAux g fuel rest visited
    else
      walkAux g fuel (rest ++ g.out a) (visited ++ [a])

/-- Walk from `root` with a budget. -/
def walk (g : Digraph α) (root : α) (fuel : Nat) : List α :=
  g.walkAux fuel [root] []

/-- The walk never forgets: whatever was already visited stays, in order. -/
theorem walkAux_extends (g : Digraph α) (fuel : Nat) (q v : List α) :
    ∃ suffix, g.walkAux fuel q v = v ++ suffix := by
  induction fuel generalizing q v with
  | zero => exact ⟨[], by simp [walkAux]⟩
  | succ n ih =>
    match q with
    | [] => exact ⟨[], by simp [walkAux]⟩
    | a :: rest =>
      simp only [walkAux]
      split
      · exact ih rest v
      · obtain ⟨suf, hsuf⟩ := ih (rest ++ g.out a) (v ++ [a])
        exact ⟨a :: suf, by rw [hsuf]; simp⟩

/-- **The walk stays inside a closed graph.** Everything reported, starting
from a listed node, is listed. -/
theorem walk_mem_nodes (g : Digraph α) (hc : g.Closed) (root : α)
    (hroot : root ∈ g.nodes) (fuel : Nat) :
    ∀ a ∈ g.walk root fuel, a ∈ g.nodes := by
  have gen : ∀ (f : Nat) (q v : List α),
      (∀ x ∈ q, x ∈ g.nodes) → (∀ x ∈ v, x ∈ g.nodes) →
      ∀ x ∈ g.walkAux f q v, x ∈ g.nodes := by
    intro f
    induction f with
    | zero => intro q v _ hv x hx; exact hv x (by simpa [walkAux] using hx)
    | succ n ih =>
      intro q v hq hv x hx
      match q with
      | [] => exact hv x (by simpa [walkAux] using hx)
      | a :: rest =>
        simp only [walkAux] at hx
        split at hx
        · exact ih rest v (fun y hy => hq y (by simp [hy])) hv x hx
        · refine ih (rest ++ g.out a) (v ++ [a]) ?_ ?_ x hx
          · intro y hy
            rcases List.mem_append.mp hy with h | h
            · exact hq y (by simp [h])
            · exact hc a y h
          · intro y hy
            rcases List.mem_append.mp hy with h | h
            · exact hv y h
            · simp only [List.mem_singleton] at h
              exact h ▸ hq a (by simp)
  refine gen fuel [root] [] (fun x hx => ?_) (by simp)
  rw [List.mem_singleton] at hx
  exact hx ▸ hroot

end Digraph
end Graph
