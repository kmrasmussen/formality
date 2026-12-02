-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Rank
public import Graph.Edge

public section
@[expose] section

/-!
# `Graph.Dag` — a graph whose acyclicity is a field

## Acyclic by construction, not by convention

`Dag α` is a `Digraph` together with a **rank certificate** (`ranked`): a
number per node that strictly decreases along every edge. `Ranked.acyclic`
turns that into `Acyclic`. So a value of type `Dag α` IS a proof that its graph
has no cycle — however it was built, by whoever. There is no `isAcyclic` flag
to forget to check and no code path that observes a cyclic `Dag`: such a value
does not type-check.

The two other invariants are the ones every client needs and none should have
to re-check: **closure** (every dependency is a node of the graph — no dangling
edge) and **no duplicate nodes**.

## The operations, and what each promises

| operation | refuses when | theorem |
|---|---|---|
| `addNode d a deps` | `a` exists; a dependency does not | `addNode_ok_iff`, `out_addNode` |
| `addEdge d a b` | an endpoint is unknown; **`b` already depends on `a`** | `addEdge_ok_iff`, `graph_addEdge` |
| `removeEdge d a b` | never — removing an edge cannot create a cycle | `graph_removeEdge` |

`addEdge` is the interesting one. It refuses exactly when the edge would close
a cycle (`Digraph.acyclic_addEdge_iff` is the graph fact; `addEdge_ok_iff` is
this function meeting it), and the refusal CARRIES the cycle — `cycle_walk`
proves it is a real one. Accepting it needs a new rank certificate, and it is
built explicitly (`shiftRank`): every node that depends on `a` moves up by
`rank b + 1`, which lifts `a` above `b` and keeps every old edge decreasing.
No search, no re-sort, and no case where a correct edge is refused because a
heuristic gave up.

## The rank is a TABLE, on purpose

`rankTable : List (α × Nat)`, not `rank : α → Nat`. Each `addEdge` derives the
new rank from the old one AND from reachability in the old graph; as a closure
that would capture the whole history, and evaluating a rank after a thousand
edits would replay a thousand graphs. The table is materialised at each step,
so the cost of an operation does not depend on how the `Dag` was built.
-/

namespace Graph

universe u

open Digraph

/-- A finite directed graph with no cycles, no dangling edges and no duplicate
nodes — each a field, so every value satisfies all three. -/
structure Dag (α : Type u) [DecidableEq α] where
  graph : Digraph α
  /-- The rank certificate, one entry per node, in node order. -/
  rankTable : List (α × Nat)
  keys_eq : keys rankTable = graph.nodes
  /-- Every edge strictly lowers the rank — hence no cycle (`Dag.acyclic`). -/
  ranked : graph.Ranked (assoc rankTable 0)
  /-- Every dependency is a node of the graph. -/
  closed : graph.Closed
  /-- No node is listed twice. -/
  nodup : graph.nodes.Nodup

namespace Dag

variable {α : Type u} [DecidableEq α]

/-! ## Reading a DAG -/

/-- The nodes, in the order they were added. -/
def nodes (d : Dag α) : List α := d.graph.nodes

/-- What `a` depends on, directly. -/
def out (d : Dag α) (a : α) : List α := d.graph.out a

/-- The rank certificate at `a`. An implementation detail that bounds every
search; not a meaningful quantity (see `depth` for that). -/
def rank (d : Dag α) (a : α) : Nat := assoc d.rankTable 0 a

/-- Is `a` a node? -/
def contains (d : Dag α) (a : α) : Bool := decide (a ∈ d.nodes)

/-- Is `a → b` an edge? -/
def hasEdge (d : Dag α) (a b : α) : Bool := decide (b ∈ d.out a)

/-- **Every `Dag` is acyclic.** -/
theorem acyclic (d : Dag α) : Acyclic d.graph := d.ranked.acyclic

/-- The empty DAG. -/
def empty : Dag α where
  graph := Digraph.empty
  rankTable := []
  keys_eq := rfl
  ranked := fun _ _ h => by simp at h
  closed := fun _ _ h => by simp at h
  nodup := List.nodup_nil

instance : Inhabited (Dag α) := ⟨empty⟩

/-! ## Reachability, decided -/

/-- Does `a` depend on `b`, directly or through others? -/
def reaches (d : Dag α) (a b : α) : Bool := reachF d.graph (d.rank a + 1) a b

/-- **Sound and complete**: `reaches` decides `Reach`. -/
theorem reaches_iff (d : Dag α) {a b : α} : d.reaches a b = true ↔ Reach d.graph a b :=
  reachF_iff d.ranked

instance (d : Dag α) (a b : α) : Decidable (Reach d.graph a b) :=
  decidable_of_iff _ (d.reaches_iff)

/-- A path from `a` to `b`, if `a` depends on `b`. -/
def path? (d : Dag α) (a b : α) : Option (List α) := pathF d.graph (d.rank a + 1) a b

theorem path?_walk (d : Dag α) {a b : α} {p : List α} (h : d.path? a b = some p) :
    Walk d.graph a b p := pathF_walk h

theorem path?_isSome_iff (d : Dag α) {a b : α} :
    (d.path? a b).isSome = true ↔ Reach d.graph a b := by
  unfold path?
  rw [pathF_isSome]
  exact d.reaches_iff

/-- Everything `a` depends on, transitively, excluding `a` — in node order. -/
def dependencies (d : Dag α) (a : α) : List α :=
  d.nodes.filter fun y => decide (y ≠ a) && d.reaches a y

/-- Everything that depends on `a`, transitively, excluding `a` — in node order. -/
def dependents (d : Dag α) (a : α) : List α :=
  d.nodes.filter fun y => decide (y ≠ a) && d.reaches y a

theorem mem_dependencies (d : Dag α) {a y : α} :
    y ∈ d.dependencies a ↔ y ≠ a ∧ Reach d.graph a y := by
  unfold dependencies
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, d.reaches_iff]
  constructor
  · rintro ⟨_, hne, hr⟩; exact ⟨hne, hr⟩
  · rintro ⟨hne, hr⟩
    refine ⟨?_, hne, hr⟩
    rcases hr.mem_nodes d.closed with h | h
    · exact absurd h hne
    · exact h

theorem mem_dependents (d : Dag α) {a y : α} :
    y ∈ d.dependents a ↔ y ≠ a ∧ Reach d.graph y a := by
  unfold dependents
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, d.reaches_iff]
  constructor
  · rintro ⟨_, hne, hr⟩; exact ⟨hne, hr⟩
  · rintro ⟨hne, hr⟩
    exact ⟨hr.source_mem hne, hne, hr⟩

/-! ## Depth — a node's level -/

/-- The length of the longest chain of dependencies below `a`: `0` for a node
that depends on nothing. -/
def depth (d : Dag α) (a : α) : Nat := depthF d.graph (d.rank a + 1) a

/-- **A dependency is at a strictly lower level than what depends on it** — so
an outline listed level by level shows every dependency before its dependents. -/
theorem depth_lt (d : Dag α) {a b : α} (h : b ∈ d.out a) : d.depth b < d.depth a :=
  depthF_lt d.ranked h

theorem depth_eq_zero_iff (d : Dag α) {a : α} : d.depth a = 0 ↔ d.out a = [] :=
  depthF_eq_zero_iff

/-- The nodes at each level, lowest first, empty levels omitted. -/
def levels (d : Dag α) : List (Nat × List α) :=
  let top := maxOf (d.nodes.map d.depth)
  ((List.range (top + 1)).map fun k => (k, d.nodes.filter fun a => d.depth a == k)).filter
    fun (_, as) => !as.isEmpty

/-! ## Adding a node -/

/-- Why a node was not added. -/
inductive NodeError (α : Type u) where
  /-- The node already exists. -/
  | duplicate (a : α)
  /-- It names a dependency that is not a node. -/
  | unknownDependency (a b : α)
  deriving Repr, DecidableEq

/-- The new node's rank: one above every dependency. -/
private def newRank (d : Dag α) (deps : List α) : Nat := maxOf (deps.map d.rank) + 1

private theorem nodes_append_fresh (d : Dag α) (a : α) (ds : List α) :
    (Digraph.mk (d.graph.edges ++ [(a, ds)])).nodes = d.nodes ++ [a] := by
  simp [Digraph.nodes, nodes]

private theorem out_append_fresh (d : Dag α) (a : α) (ds : List α) (x : α) :
    (Digraph.mk (d.graph.edges ++ [(a, ds)])).out x
      = if x ∈ d.nodes then d.out x else if a = x then ds else [] := by
  simp only [Digraph.out]
  rw [assoc_append_fresh]
  rfl

/-- Build the DAG with `a` added, given the facts that make it valid. -/
private def addNodeValid (d : Dag α) (a : α) (deps : List α)
    (ha : a ∉ d.nodes) (hdeps : ∀ b ∈ deps, b ∈ d.nodes) : Dag α where
  graph := ⟨d.graph.edges ++ [(a, deps.eraseDups)]⟩
  rankTable := d.rankTable ++ [(a, newRank d deps)]
  keys_eq := by
    rw [keys_append, d.keys_eq, nodes_append_fresh]; rfl
  ranked := by
    intro x y hy
    rw [out_append_fresh] at hy
    have hrank : ∀ z, assoc (d.rankTable ++ [(a, newRank d deps)]) 0 z
        = if z ∈ d.nodes then d.rank z else if a = z then newRank d deps else 0 := by
      intro z
      rw [assoc_append_fresh, d.keys_eq]; rfl
    by_cases hx : x ∈ d.nodes
    · simp only [hx, ite_true] at hy
      have hyn : y ∈ d.nodes := d.closed x y hy
      rw [hrank, hrank, ite_eq_left hyn, ite_eq_left hx]
      exact d.ranked x y hy
    · simp only [hx, ite_false] at hy
      by_cases hax : a = x
      · subst hax
        simp only [ite_true] at hy
        have hyd : y ∈ deps := List.mem_eraseDups.mp hy
        have hyn : y ∈ d.nodes := hdeps y hyd
        rw [hrank, hrank, ite_eq_left hyn, ite_eq_right hx, ite_eq_left rfl]
        have := le_maxOf (List.mem_map.mpr ⟨y, hyd, rfl⟩ : d.rank y ∈ deps.map d.rank)
        simp only [newRank]
        omega
      · simp only [hax, ite_false] at hy
        exact absurd hy List.not_mem_nil
  closed := by
    intro x y hy
    rw [nodes_append_fresh, List.mem_append]
    rw [out_append_fresh] at hy
    by_cases hx : x ∈ d.nodes
    · simp only [hx, ite_true] at hy
      exact .inl (d.closed x y hy)
    · simp only [hx, ite_false] at hy
      by_cases hax : a = x
      · simp only [hax, ite_true] at hy
        exact .inl (hdeps y (List.mem_eraseDups.mp hy))
      · simp only [hax, ite_false] at hy
        exact absurd hy List.not_mem_nil
  nodup := by
    rw [nodes_append_fresh, List.nodup_append]
    refine ⟨d.nodup, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact fun h => ha (h ▸ hx)

/-- Add node `a`, depending on `deps`. Refused if `a` exists or a dependency
does not — by name, the first offender. -/
@[no_expose] def addNode (d : Dag α) (a : α) (deps : List α) : Except (NodeError α) (Dag α) :=
  if ha : a ∈ d.nodes then .error (.duplicate a)
  else
    match hf : deps.find? (fun b => !decide (b ∈ d.nodes)) with
    | some b => .error (.unknownDependency a b)
    | none =>
      .ok (addNodeValid d a deps ha (by
        intro b hb
        have := List.find?_eq_none.mp hf b hb
        simpa using this))

/-- **`addNode` succeeds exactly when the node is new and its dependencies
exist.** -/
theorem addNode_ok_iff (d : Dag α) (a : α) (deps : List α) :
    (∃ d', d.addNode a deps = .ok d') ↔ a ∉ d.nodes ∧ ∀ b ∈ deps, b ∈ d.nodes := by
  unfold addNode
  by_cases ha : a ∈ d.nodes
  · rw [dite_eq_left ha]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨h, _⟩; exact absurd ha h
  · rw [dite_eq_right ha]
    split
    · rename_i b hf
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, hall⟩
        have hb := List.find?_some hf
        have hmem := List.mem_of_find?_eq_some hf
        have : b ∈ d.nodes := hall b hmem
        simp [this] at hb
    · rename_i hf
      constructor
      · intro _
        refine ⟨ha, fun b hb => ?_⟩
        have := List.find?_eq_none.mp hf b hb
        simpa using this
      · intro _; exact ⟨_, rfl⟩

/-- What an accepted node depends on is exactly what was asked (once each),
and every other node's dependencies are unchanged. -/
theorem out_addNode {d d' : Dag α} {a : α} {deps : List α} (h : d.addNode a deps = .ok d')
    (x y : α) : y ∈ d'.out x ↔ (y ∈ d.out x ∨ (x = a ∧ y ∈ deps)) := by
  unfold addNode at h
  by_cases ha : a ∈ d.nodes
  · rw [dite_eq_left ha] at h; cases h
  · rw [dite_eq_right ha] at h
    split at h
    · cases h
    · cases h
      show y ∈ (Digraph.mk (d.graph.edges ++ [(a, deps.eraseDups)])).out x ↔ _
      rw [out_append_fresh]
      by_cases hx : x ∈ d.nodes
      · rw [ite_eq_left hx]
        constructor
        · exact .inl
        · rintro (h | ⟨hxa, _⟩)
          · exact h
          · exact absurd (hxa ▸ hx) ha
      · rw [ite_eq_right hx]
        have hnil : d.out x = [] := assoc_of_not_mem hx
        rw [hnil]
        by_cases hax : a = x
        · rw [ite_eq_left hax, List.mem_eraseDups]
          constructor
          · intro h; exact .inr ⟨hax.symm, h⟩
          · rintro (h | ⟨_, h⟩)
            · exact absurd h List.not_mem_nil
            · exact h
        · rw [ite_eq_right hax]
          constructor
          · intro h; exact absurd h List.not_mem_nil
          · rintro (h | ⟨hxa, _⟩)
            · exact absurd h List.not_mem_nil
            · exact absurd hxa.symm hax

/-- **The accepted graph is the old one with the node appended** (its
dependencies deduplicated). Added for `Graph.Load`. -/
theorem graph_addNode {d d' : Dag α} {a : α} {deps : List α} (h : d.addNode a deps = .ok d') :
    d'.graph = ⟨d.graph.edges ++ [(a, deps.eraseDups)]⟩ := by
  unfold addNode at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem nodes_addNode {d d' : Dag α} {a : α} {deps : List α} (h : d.addNode a deps = .ok d') :
    d'.nodes = d.nodes ++ [a] := by
  unfold addNode at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact nodes_append_fresh d a _

/-! ## Adding an edge -/

/-- Why an edge was not added. -/
inductive EdgeError (α : Type u) where
  /-- An endpoint is not a node. -/
  | unknownNode (a : α)
  /-- **The edge would close a cycle.** The list is that cycle, starting and
  ending at the edge's source: `a → b → … → a`. -/
  | cycle (path : List α)
  deriving Repr, DecidableEq

/-- The rank after adding `a → b` where `b` does not reach `a`: everything that
depends on `a` moves up by `rank b + 1`. -/
private def shiftedTable (d : Dag α) (a b : α) : List (α × Nat) :=
  d.nodes.map fun x => (x, d.rank x + if d.reaches x a then d.rank b + 1 else 0)

private theorem assoc_shifted (d : Dag α) (a b x : α) (hx : x ∈ d.nodes) :
    assoc (shiftedTable d a b) 0 x = d.rank x + if d.reaches x a then d.rank b + 1 else 0 := by
  unfold shiftedTable
  rw [assoc_map_self, ite_eq_left hx]

/-- Build the DAG with `a → b` added, given that it closes no cycle. -/
private def addEdgeValid (d : Dag α) (a b : α) (ha : a ∈ d.nodes) (hb : b ∈ d.nodes)
    (hno : ¬ Reach d.graph b a) : Dag α where
  graph := d.graph.addEdge a b
  rankTable := shiftedTable d a b
  keys_eq := by
    show keys (d.nodes.map _) = (d.graph.addEdge a b).nodes
    rw [keys_map_self, nodes_addEdge]; rfl
  ranked := by
    intro x y hy
    have hxn : x ∈ d.nodes := by
      have := mem_nodes_of_out hy; rwa [nodes_addEdge] at this
    have hyn : y ∈ d.nodes := by
      have := closed_addEdge d.closed hb x y hy; rwa [nodes_addEdge] at this
    rw [assoc_shifted d a b x hxn, assoc_shifted d a b y hyn]
    rcases mem_out_addEdge_imp hy with hold | ⟨hxa, hyb⟩
    · have hlt : d.rank y < d.rank x := d.ranked x y hold
      by_cases hya : d.reaches y a = true
      · have hxa' : d.reaches x a = true :=
          d.reaches_iff.mpr (.step hold (d.reaches_iff.mp hya))
        simp only [hya, hxa', ite_true]
        omega
      · simp only [Bool.not_eq_true] at hya
        simp only [hya, Bool.false_eq_true, ite_false]
        split <;> omega
    · subst hxa; subst hyb
      have hba : d.reaches y x = false := by
        cases h : d.reaches y x
        · rfl
        · exact absurd (d.reaches_iff.mp h) hno
      have haa : d.reaches x x = true := d.reaches_iff.mpr (.refl x)
      simp only [hba, haa, Bool.false_eq_true, ite_false, ite_true]
      omega
  closed := closed_addEdge d.closed hb
  nodup := by
    show (d.graph.addEdge a b).nodes.Nodup
    rw [nodes_addEdge]; exact d.nodup

/-- Add the edge `a → b` ("`a` depends on `b`"). Refused if an endpoint is
unknown, or if `b` already depends on `a` — with the cycle the edge would
close. Adding an edge that is already there succeeds and changes nothing. -/
@[no_expose] def addEdge (d : Dag α) (a b : α) : Except (EdgeError α) (Dag α) :=
  if ha : a ∈ d.nodes then
    if hb : b ∈ d.nodes then
      match hp : d.path? b a with
      | some p => .error (.cycle (a :: p))
      | none =>
        .ok (addEdgeValid d a b ha hb (by
          intro hr
          have := (d.path?_isSome_iff).mpr hr
          rw [hp] at this
          cases this))
    else .error (.unknownNode b)
  else .error (.unknownNode a)

/-- **`addEdge` succeeds exactly when both endpoints exist and `b` does not
already depend on `a`** — the condition `Digraph.acyclic_addEdge_iff` says is
necessary and sufficient. It is never stricter (a valid edge refused) and never
looser (a cycle let through, which the type would not allow anyway). -/
theorem addEdge_ok_iff (d : Dag α) (a b : α) :
    (∃ d', d.addEdge a b = .ok d') ↔ a ∈ d.nodes ∧ b ∈ d.nodes ∧ ¬ Reach d.graph b a := by
  unfold addEdge
  by_cases ha : a ∈ d.nodes
  · rw [dite_eq_left ha]
    by_cases hb : b ∈ d.nodes
    · rw [dite_eq_left hb]
      split
      · rename_i p hp
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro ⟨_, _, hno⟩
          have : (d.path? b a).isSome = true := by rw [hp]; rfl
          exact absurd ((d.path?_isSome_iff).mp this) hno
      · rename_i hp
        constructor
        · intro _
          refine ⟨ha, hb, fun hr => ?_⟩
          have := (d.path?_isSome_iff).mpr hr
          rw [hp] at this
          cases this
        · intro _; exact ⟨_, rfl⟩
    · rw [dite_eq_right hb]
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, h, _⟩; exact absurd h hb
  · rw [dite_eq_right ha]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨h, _⟩; exact absurd h ha

/-- **The accepted graph is exactly the old one plus the edge** — not some
other acyclic graph that a looser implementation might return (dropping the
edge, say, would also be acyclic). -/
theorem graph_addEdge {d d' : Dag α} {a b : α} (h : d.addEdge a b = .ok d') :
    d'.graph = d.graph.addEdge a b := by
  unfold addEdge at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h
  · cases h

/-- **A refusal names a real cycle**: the reported path starts at `a`, steps to
`b` by the proposed edge, and walks back to `a` in the existing graph. A
refusal can never cite a cycle that is not there. -/
theorem cycle_walk {d : Dag α} {a b : α} {p : List α}
    (h : d.addEdge a b = .error (.cycle p)) :
    ∃ q, p = a :: q ∧ Walk d.graph b a q := by
  unfold addEdge at h
  split at h
  · split at h
    · split at h
      · rename_i q hq
        cases h
        exact ⟨q, rfl, d.path?_walk hq⟩
      · cases h
    · cases h
  · cases h

/-! ## Removing an edge -/

/-- Remove the edge `a → b` if it is there. Always succeeds: a subgraph of an
acyclic graph is acyclic, and the old rank certificate still works. -/
def removeEdge (d : Dag α) (a b : α) : Dag α where
  graph := d.graph.removeEdge a b
  rankTable := d.rankTable
  keys_eq := by rw [nodes_removeEdge]; exact d.keys_eq
  ranked := d.ranked.mono (out_removeEdge_sub d.graph a b)
  closed := closed_removeEdge d.closed a b
  nodup := by rw [nodes_removeEdge]; exact d.nodup

theorem graph_removeEdge (d : Dag α) (a b : α) :
    (d.removeEdge a b).graph = d.graph.removeEdge a b := rfl

/-! ## Loading from storage

Rows read back from a database are untrusted: they may name an unknown node,
repeat one, or — if two writers raced — contain a cycle. `ofLists` rebuilds the
DAG through the SAME two operations every write goes through, so what is
loaded satisfies exactly what was enforced on the way in, and a corrupted
store is refused with the first offending row named. -/

/-- Why stored rows do not form a DAG. -/
inductive LoadError (α : Type u) where
  | node (e : NodeError α)
  | edge (from_ to_ : α) (e : EdgeError α)
  deriving Repr, DecidableEq

/-- Every node first (with no edges), then every edge. -/
def ofLists (nodes : List α) (edges : List (α × α)) : Except (LoadError α) (Dag α) := do
  let d ← nodes.foldlM (fun d a => (d.addNode a []).mapError .node) empty
  edges.foldlM (fun d (a, b) => (d.addEdge a b).mapError (.edge a b)) d

end Dag

end Graph
