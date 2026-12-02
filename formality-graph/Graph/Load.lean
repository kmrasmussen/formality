-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Dag
public import Graph.Partial
import Std.Data.HashSet.Lemmas

public section
@[expose] section

/-!
# `Graph.Load` — building and querying a `Dag` in linear-ish time

## Why

`Dag.ofLists` adds the nodes, then the edges one at a time, through `addEdge`.
That keeps every intermediate value a `Dag`, but each `addEdge` searches for a
cycle (`path?`) and re-ranks every node (`shiftedTable`: one unmemoised
`reaches` per node), so a load costs O(E · V · paths). On a 477-card,
720-edge prerequisite deck that was **~7 s on a loaded machine**, and every
catalogue load paid it.

`Dag.dependencies` / `dependents` filter every node by one `reaches` each, at
~100 ms on the same deck.

## What

* `Dag.ofListsFast` builds the graph directly (`graphOfLists`), computes
  ranks with one memoised longest-path pass, **checks** the certificate (ranks
  fall along every edge, targets listed, nodes distinct, endpoints known) and,
  if the check passes, returns the `Dag`. If the check fails, it returns
  **`ofLists`' own answer**, so a refusal is the same refusal, naming the same
  offending row and the same cycle.
* `Dag.dependenciesFast` is one closure (`Partial.close`, a hash-set walk)
  instead of a `reaches` per node. It falls back to `dependencies` if the
  closure did not complete within its budget.

## What is proved

* **`ofListsFast_graph`**: `(ofListsFast ns es).map graph = (ofLists ns es).map graph`.
  The two refuse exactly the same inputs with exactly the same error, and
  accept with the same graph. The work is `ofLists_ok_of_acyclic`: an
  acyclic final graph means no prefix of the edge list closed a cycle.
* **Every query of a `Dag` depends only on its graph** (`SameGraph`):
  `reaches`, `path?`, `depth`, `levels`, `dependencies`, `dependents`, `out`,
  `nodes`, `contains` and `hasEdge`. So a caller switching from `ofLists` to
  `ofListsFast` loses no theorem about any of them.
* **`dependenciesFast_eq`**: the same list as `dependencies`, in the same
  order.

## What differs, on purpose

**`rank`.** It is a certificate, not an answer. `ofLists`' ranks are whatever
the edge-by-edge shifting left behind. `ofListsFast`'s ranks are longest-path
depths. Both satisfy `Ranked`, and no query above depends on which one is
used. That independence is the content of the `SameGraph` theorems, via
`depthF_fuel` and `pathF_fuel`.
-/

namespace Graph

universe u

variable {α : Type u} [DecidableEq α]

/-! ## Two lemmas the queries need -/

theorem List.findSome?_congr_mem {β γ : Type _} {l : List β} {f g : β → Option γ}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

namespace Digraph

/-- **`pathF`'s answer does not depend on the bound once it exceeds the
rank** — the analogue of `depthF_fuel`. -/
theorem pathF_fuel {g : Digraph α} {r : α → Nat} (hr : g.Ranked r) :
    ∀ n m a b, r a < n → r a < m → pathF g n a b = pathF g m a b := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro m a b hn hm
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      simp only [pathF]
      split
      · rfl
      · apply List.findSome?_congr_mem
        intro c hc
        have hca := hr a c hc
        rw [ih m c b (by omega) (by omega)]

/-- The out-edges only grow under `addEdge`. -/
theorem out_addEdge_mono {g : Digraph α} {a b x y : α} (h : y ∈ g.out x) :
    y ∈ (g.addEdge a b).out x := by
  rw [out_addEdge, ite_eq_left (mem_nodes_of_out h)]
  split
  · exact mem_insertDep.mpr (.inl h)
  · exact h

/-- Adding the edges of a list, one after another. -/
def addEdges (g : Digraph α) (es : List (α × α)) : Digraph α :=
  es.foldl (fun g e => g.addEdge e.1 e.2) g

theorem out_addEdges_mono {g : Digraph α} {es : List (α × α)} {x y : α} (h : y ∈ g.out x) :
    y ∈ (g.addEdges es).out x := by
  induction es generalizing g with
  | nil => exact h
  | cons e es ih => exact ih (out_addEdge_mono h)

@[simp] theorem nodes_addEdges (g : Digraph α) (es : List (α × α)) : (g.addEdges es).nodes = g.nodes := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih => simp only [addEdges, List.foldl_cons] at *; rw [ih, nodes_addEdge]

theorem Reach.mono {g g' : Digraph α} (hsub : ∀ x y, y ∈ g.out x → y ∈ g'.out x) {a b : α}
    (h : Reach g a b) : Reach g' a b := by
  induction h with
  | refl _ => exact .refl _
  | step hp _ ih => exact .step (hsub _ _ hp) ih

/-- A member of an association-list lookup comes from an entry for that key. -/
theorem mem_assoc_nil {l : List (α × List α)} {a b : α} (h : b ∈ assoc l [] a) :
    ∃ e ∈ l, e.1 = a ∧ b ∈ e.2 := by
  unfold assoc at h
  split at h
  · rename_i e he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, h⟩
  · exact absurd h List.not_mem_nil

end Digraph

open Digraph

namespace Dag

/-! ## The graph, built directly -/

/-- The graph `ofLists nodes edges` builds: every node with no edges, then
every edge added. -/
def graphOfLists (nodes : List α) (edges : List (α × α)) : Digraph α :=
  (Digraph.mk (nodes.map fun x => (x, []))).addEdges edges

@[simp] theorem nodes_graphOfLists (nodes : List α) (edges : List (α × α)) :
    (graphOfLists nodes edges).nodes = nodes := by
  show ((Digraph.mk (nodes.map fun x => (x, []))).addEdges edges).nodes = nodes
  rw [nodes_addEdges]
  exact keys_map_self (fun _ => ([] : List α)) nodes

/-! ## `ofLists`, characterised -/

/-- The node phase of `ofLists` succeeds on distinct nodes, appending each. -/
theorem nodesPhase_ok (ns : List α) (d : Dag α) (h : (d.nodes ++ ns).Nodup) :
    ∃ d', ns.foldlM (fun d a => (d.addNode a []).mapError LoadError.node) d = .ok d' ∧
      d'.graph = ⟨d.graph.edges ++ ns.map fun x => (x, [])⟩ := by
  induction ns generalizing d with
  | nil => exact ⟨d, rfl, by simp⟩
  | cons a ns ih =>
    have ha : a ∉ d.nodes := fun hm => (List.nodup_append.mp h).2.2 a hm a (List.mem_cons_self ..) rfl
    obtain ⟨d₁, h₁⟩ := (d.addNode_ok_iff a []).mpr ⟨ha, fun _ hb => absurd hb List.not_mem_nil⟩
    have hn₁ := nodes_addNode h₁
    have hg₁ := graph_addNode h₁
    obtain ⟨d', h', hg'⟩ := ih d₁ (by rw [hn₁]; simpa using h)
    refine ⟨d', ?_, ?_⟩
    · simp only [List.foldlM_cons, h₁, Except.mapError]
      exact h'
    · rw [hg', hg₁]; simp

/-- **The edge phase of `ofLists` succeeds when the final graph is acyclic**
and every endpoint is a node: an edge refused by `addEdge` would close a cycle
in the current graph, which is a subgraph of the final one. -/
theorem edgesPhase_ok (es : List (α × α)) (d : Dag α)
    (hends : ∀ e ∈ es, e.1 ∈ d.nodes ∧ e.2 ∈ d.nodes) (hac : Acyclic (d.graph.addEdges es)) :
    ∃ d', es.foldlM (fun d (e : α × α) => (d.addEdge e.1 e.2).mapError (LoadError.edge e.1 e.2)) d = .ok d' ∧
      d'.graph = d.graph.addEdges es := by
  induction es generalizing d with
  | nil => exact ⟨d, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨ha, hb⟩ := hends e (List.mem_cons_self ..)
    have hno : ¬ Reach d.graph e.2 e.1 := by
      intro hr
      have hsub : ∀ x y, y ∈ d.graph.out x → y ∈ (d.graph.addEdges (e :: es)).out x :=
        fun _ _ h => out_addEdges_mono (es := e :: es) h
      have hedge : e.2 ∈ (d.graph.addEdges (e :: es)).out e.1 :=
        out_addEdges_mono (g := d.graph.addEdge e.1 e.2) (es := es)
          ((mem_out_addEdge ha).mpr (.inr ⟨rfl, rfl⟩))
      exact hac e.1 e.2 hedge (Reach.mono hsub hr)
    obtain ⟨d₁, h₁⟩ := (d.addEdge_ok_iff e.1 e.2).mpr ⟨ha, hb, hno⟩
    have hg₁ := graph_addEdge h₁
    have hn₁ : d₁.nodes = d.nodes := by
      show d₁.graph.nodes = d.graph.nodes
      rw [hg₁, nodes_addEdge]
    obtain ⟨d', h', hg'⟩ := ih d₁ (fun x hx => hn₁ ▸ hends x (List.mem_cons_of_mem _ hx))
      (by rw [hg₁]; exact hac)
    refine ⟨d', ?_, ?_⟩
    · simp only [List.foldlM_cons, h₁, Except.mapError]
      exact h'
    · rw [hg', hg₁]; rfl

/-- **`ofLists` accepts a valid input, with exactly `graphOfLists`.** -/
theorem ofLists_ok_of_acyclic (ns : List α) (es : List (α × α)) (hn : ns.Nodup)
    (hends : ∀ e ∈ es, e.1 ∈ ns ∧ e.2 ∈ ns) (hac : Acyclic (graphOfLists ns es)) :
    ∃ d, ofLists ns es = .ok d ∧ d.graph = graphOfLists ns es := by
  obtain ⟨d₀, h₀, hg₀⟩ := nodesPhase_ok ns empty (by rw [show (empty : Dag α).nodes = [] from rfl]; simpa using hn)
  have hn₀ : d₀.nodes = ns := by
    show d₀.graph.nodes = ns
    rw [hg₀]; exact keys_map_self (fun _ => ([] : List α)) ns
  have hg₀' : d₀.graph = Digraph.mk (ns.map fun x => (x, [])) := by rw [hg₀]; rfl
  obtain ⟨d, h, hg⟩ := edgesPhase_ok es d₀ (fun e he => hn₀ ▸ hends e he)
    (by rw [hg₀']; exact hac)
  refine ⟨d, ?_, by rw [hg, hg₀']; rfl⟩
  unfold ofLists
  simp only [bind, Except.bind, h₀]
  exact h

/-! ## The certificate, computed and checked -/

/-- Longest path down from `a`, memoised. `fuel` bounds the recursion depth;
on an acyclic graph of `n` nodes, `n + 1` is enough. On a cyclic one the
answer is garbage, and the check below rejects it. Not trusted: nothing is
proved about it. -/
def depthMemo [Hashable α] (adj : Std.HashMap α (List α)) :
    Nat → α → Std.HashMap α Nat → Nat × Std.HashMap α Nat
  | 0, _, memo => (0, memo)
  | fuel + 1, a, memo =>
    match memo[a]? with
    | some v => (v, memo)
    | none =>
      let (v, memo) := (adj.getD a []).foldl (init := (0, memo)) fun (acc, memo) b =>
        let (vb, memo) := depthMemo adj fuel b memo
        (max acc (vb + 1), memo)
      (v, memo.insert a v)

/-- Candidate ranks: every node's longest-path depth. -/
def candidateRanks [Hashable α] (g : Digraph α) : List (α × Nat) :=
  let adj : Std.HashMap α (List α) := Std.HashMap.ofList g.edges
  let fuel := g.nodes.length + 1
  let memo := g.nodes.foldl (init := ∅) fun memo a => (depthMemo adj fuel a memo).2
  g.nodes.map fun x => (x, memo.getD x 0)

/-- Every edge lowers `r`. -/
def rankCheck (g : Digraph α) (r : α → Nat) : Bool :=
  g.edges.all fun e => e.2.all fun b => decide (r b < r e.1)

/-- Every edge's target is listed. -/
def closedCheck (g : Digraph α) : Bool :=
  g.edges.all fun e => e.2.all fun b => decide (b ∈ g.nodes)

theorem rankCheck_sound {g : Digraph α} {r : α → Nat} (h : rankCheck g r = true) : g.Ranked r := by
  intro a b hb
  obtain ⟨e, he, hea, hbe⟩ := mem_assoc_nil hb
  have := List.all_eq_true.mp h e he
  have := List.all_eq_true.mp this b hbe
  simpa [hea] using this

theorem closedCheck_sound {g : Digraph α} (h : closedCheck g = true) : g.Closed := by
  intro a b hb
  obtain ⟨e, he, _, hbe⟩ := mem_assoc_nil hb
  have := List.all_eq_true.mp h e he
  simpa using List.all_eq_true.mp this b hbe

/-- Every edge's endpoints are among `ns`. -/
def endpointsCheck (ns : List α) (es : List (α × α)) : Bool :=
  es.all fun e => decide (e.1 ∈ ns) && decide (e.2 ∈ ns)

theorem endpointsCheck_sound {ns : List α} {es : List (α × α)} (h : endpointsCheck ns es = true) :
    ∀ e ∈ es, e.1 ∈ ns ∧ e.2 ∈ ns := by
  intro e he
  simpa using List.all_eq_true.mp h e he

/-- **The `Dag` of `ns` and `es`, if the computed certificate checks** —
`none` if anything fails (a duplicate node, an unknown endpoint, a cycle). -/
def certify [Hashable α] (ns : List α) (es : List (α × α)) : Option (Dag α) :=
  let g := graphOfLists ns es
  let tbl := candidateRanks g
  if hn : g.nodes.Nodup then
    if endpointsCheck ns es = true then
      if hc : closedCheck g = true then
        if hr : rankCheck g (assoc tbl 0) = true then
          some { graph := g, rankTable := tbl
                 keys_eq := keys_map_self _ _
                 ranked := rankCheck_sound hr
                 closed := closedCheck_sound hc
                 nodup := hn }
        else none
      else none
    else none
  else none

theorem certify_spec [Hashable α] {ns : List α} {es : List (α × α)} {d : Dag α}
    (h : certify ns es = some d) :
    d.graph = graphOfLists ns es ∧ ns.Nodup ∧ (∀ e ∈ es, e.1 ∈ ns ∧ e.2 ∈ ns) := by
  unfold certify at h
  simp only at h
  split at h
  · rename_i hn
    split at h
    · rename_i he
      split at h
      · split at h
        · cases h
          exact ⟨rfl, by simpa using hn, endpointsCheck_sound he⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## The fast builder -/

/-- **`ofLists`, fast.** The checked certificate when it checks; otherwise
`ofLists` itself, so every refusal is `ofLists`' refusal. -/
def ofListsFast [Hashable α] (ns : List α) (es : List (α × α)) : Except (LoadError α) (Dag α) :=
  match certify ns es with
  | some d => .ok d
  | none => ofLists ns es

/-- **`ofListsFast` and `ofLists` agree**: the same refusals with the same
errors, and on acceptance the same graph. -/
theorem ofListsFast_graph [Hashable α] (ns : List α) (es : List (α × α)) :
    (ofListsFast ns es).map Dag.graph = (ofLists ns es).map Dag.graph := by
  unfold ofListsFast
  split
  · rename_i d hd
    obtain ⟨hg, hn, hends⟩ := certify_spec hd
    obtain ⟨d', h', hg'⟩ := ofLists_ok_of_acyclic ns es hn hends (hg ▸ d.acyclic)
    rw [h']
    simp only [Except.map, hg, hg']
  · rfl

/-! ## Every query depends only on the graph -/

/-- Two `Dag`s over the same graph — whatever their rank certificates. -/
def SameGraph (d d' : Dag α) : Prop := d.graph = d'.graph

section SameGraph
variable {d d' : Dag α} (h : SameGraph d d')
include h

theorem SameGraph.nodes : d.nodes = d'.nodes := by unfold Dag.nodes; rw [h]
theorem SameGraph.out (a : α) : d.out a = d'.out a := by unfold Dag.out; rw [h]
theorem SameGraph.contains (a : α) : d.contains a = d'.contains a := by unfold Dag.contains; rw [h.nodes]
theorem SameGraph.hasEdge (a b : α) : d.hasEdge a b = d'.hasEdge a b := by unfold Dag.hasEdge; rw [h.out]

theorem SameGraph.reaches (a b : α) : d.reaches a b = d'.reaches a b := by
  rw [Bool.eq_iff_iff, d.reaches_iff, d'.reaches_iff, h]

/-- A rank of the shared graph that dominates both certificates. -/
private theorem sumRanked : d.graph.Ranked (fun x => d.rank x + d'.rank x) := by
  intro a b hb
  have h₁ := d.ranked a b hb
  have h₂ := d'.ranked a b (h ▸ hb)
  show d.rank b + d'.rank b < d.rank a + d'.rank a
  unfold Dag.rank; omega

theorem SameGraph.depth (a : α) : d.depth a = d'.depth a := by
  unfold Dag.depth
  rw [depthF_fuel d.ranked (d.rank a + 1) (d.rank a + d'.rank a + 1) a (by unfold Dag.rank; omega) (by unfold Dag.rank; omega),
      h, depthF_fuel d'.ranked (d'.rank a + 1) (d.rank a + d'.rank a + 1) a (by unfold Dag.rank; omega) (by unfold Dag.rank; omega)]

theorem SameGraph.path? (a b : α) : d.path? a b = d'.path? a b := by
  unfold Dag.path?
  rw [pathF_fuel d.ranked (d.rank a + 1) (d.rank a + d'.rank a + 1) a b (by unfold Dag.rank; omega) (by unfold Dag.rank; omega),
      h, pathF_fuel d'.ranked (d'.rank a + 1) (d.rank a + d'.rank a + 1) a b (by unfold Dag.rank; omega) (by unfold Dag.rank; omega)]

theorem SameGraph.levels : d.levels = d'.levels := by
  unfold Dag.levels
  have hd : d.depth = d'.depth := funext h.depth
  rw [h.nodes, hd]

theorem SameGraph.dependencies (a : α) : d.dependencies a = d'.dependencies a := by
  unfold Dag.dependencies
  have hr : d.reaches = d'.reaches := funext fun x => funext fun y => h.reaches x y
  rw [h.nodes, hr]

theorem SameGraph.dependents (a : α) : d.dependents a = d'.dependents a := by
  unfold Dag.dependents
  have hr : d.reaches = d'.reaches := funext fun x => funext fun y => h.reaches x y
  rw [h.nodes, hr]

end SameGraph

/-- **What callers use**: a `Dag` from `ofListsFast` has an `ofLists` twin
over the same graph, so every `SameGraph` theorem applies; and a refusal is
`ofLists`' refusal. -/
theorem ofListsFast_ok [Hashable α] {ns : List α} {es : List (α × α)} {d : Dag α}
    (h : ofListsFast ns es = .ok d) : ∃ d', ofLists ns es = .ok d' ∧ SameGraph d d' := by
  have := ofListsFast_graph ns es
  rw [h] at this
  cases h' : ofLists ns es with
  | error e => rw [h'] at this; cases this
  | ok d' =>
    rw [h'] at this
    exact ⟨d', rfl, by simpa [Except.map, SameGraph] using this⟩

theorem ofListsFast_error [Hashable α] {ns : List α} {es : List (α × α)} {e : LoadError α} :
    ofListsFast ns es = .error e ↔ ofLists ns es = .error e := by
  have := ofListsFast_graph ns es
  constructor
  · intro h
    rw [h] at this
    cases h' : ofLists ns es with
    | error e' => rw [h'] at this; simp [Except.map] at this; rw [this]
    | ok _ => rw [h'] at this; cases this
  · intro h
    rw [h] at this
    cases h' : ofListsFast ns es with
    | error e' => rw [h'] at this; simp [Except.map] at this; rw [this]
    | ok _ => rw [h'] at this; cases this

/-! ## Dependencies in one walk -/

/-- A step budget that every closure from one root fits in: one step per
queue entry, and the queue only ever receives a node's out-list. -/
def closureFuel (d : Dag α) : Nat :=
  d.graph.edges.foldl (fun n e => n + e.2.length + 1) 1

/-- **`dependencies`, in one closure** instead of one search per node. Falls
back to `dependencies` if the walk ran out of budget (it does not, for
`closureFuel`; the fallback is what makes that unnecessary to prove). -/
def dependenciesFast [Hashable α] (d : Dag α) (a : α) : List α :=
  let c := Partial.close d.graph.toPartial [a] d.closureFuel
  if c.complete then d.nodes.filter fun y => decide (y ≠ a) && c.seen.contains y
  else d.dependencies a

/-- **The same list as `dependencies`, in the same order.** -/
theorem dependenciesFast_eq [Hashable α] [LawfulHashable α] (d : Dag α) (a : α) :
    d.dependenciesFast a = d.dependencies a := by
  unfold dependenciesFast
  simp only
  split
  · rename_i hc
    unfold dependencies
    apply List.filter_congr
    intro y _
    congr 1
    rw [Bool.eq_iff_iff, ← Std.HashSet.mem_iff_contains,
        Partial.mem_close_iff _ a _ hc, reach_toPartial_iff, ← d.reaches_iff]
  · rfl

end Dag

end Graph
