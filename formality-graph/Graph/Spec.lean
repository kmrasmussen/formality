-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Dag
public import Graph.Partial
public import Spec
import Std.Data.HashSet.Lemmas

public section
@[expose] section

/-!
# `Graph.Spec` — the cycle check, and the two ways to get it wrong

`Dag.addEdge` cannot RETURN a cyclic graph — the type has no such value. What
can still be wrong is the decision INSIDE it: whether to accept. Both of the
plausible wrong decisions are written below as `Formality.Spec` counters, and
each is rejected by a three-node chain.

| spec | property | counter (the mistake someone makes) |
|---|---|---|
| `refusesCyclesSpec` | an accepted edge leaves the graph acyclic | check only the self-loop and the DIRECT back-edge |
| `acceptsSafeEdgesSpec` | an edge that leaves the graph acyclic is accepted | refuse whenever the endpoints are CONNECTED, either way |
| `unknownIsNotNoSpec` | a "no" about a partial graph holds in every extension of it | "not in the closure" read as "no", ignoring whether the closure met an unknown node |

The first is the shortcut under deadline: it catches `a → a` and `a → b` with
`b → a`, which is every cycle anyone tests with by hand, and lets `c → a`
through on `a → b → c`. The second is the over-cautious fix for the first: it
is safe, and it forbids every redundant edge and every diamond — for a skill
tree, "PKCE requires both the authorization code flow and SHA-256" next to a
path that already implies one of them.

Together they pin the decision to `Digraph.acyclic_addEdge_iff`'s condition
from both sides, which is what `Dag.addEdge_ok_iff` states about the real
function.
-/

namespace Graph

open Digraph

/-- A decision procedure for "may `a → b` be added to `d`?". -/
abbrev EdgeCheck := Dag Nat → Nat → Nat → Bool

/-- The decision `Dag.addEdge` makes. -/
def realCheck : EdgeCheck := fun d a b => !d.reaches b a

/-! ## The example: the chain `1 → 2 → 3` ("1 needs 2, 2 needs 3") -/

/-- `1 → 2 → 3`, written out with its rank certificate. -/
def chain3 : Dag Nat where
  graph := ⟨[(3, []), (2, [3]), (1, [2])]⟩
  rankTable := [(3, 0), (2, 1), (1, 2)]
  keys_eq := rfl
  ranked := by
    intro a b h
    simp only [Digraph.out, assoc_cons, assoc_nil] at h
    split at h
    · exact absurd h List.not_mem_nil
    · split at h
      · rename_i h2; subst h2
        rw [List.mem_singleton] at h; subst h; decide
      · split at h
        · rename_i h1; subst h1
          rw [List.mem_singleton] at h; subst h; decide
        · exact absurd h List.not_mem_nil
  closed := by
    intro a b h
    simp only [Digraph.out, assoc_cons, assoc_nil] at h
    split at h
    · exact absurd h List.not_mem_nil
    · split at h
      · rw [List.mem_singleton] at h; subst h; decide
      · split at h
        · rw [List.mem_singleton] at h; subst h; decide
        · exact absurd h List.not_mem_nil
  nodup := by decide

/-- Adding `3 → 1` to the chain closes the cycle `1 → 2 → 3 → 1`. -/
theorem chain3_close_not_acyclic : ¬ Acyclic (chain3.graph.addEdge 3 1) := by
  intro hac
  have e31 : 1 ∈ (chain3.graph.addEdge 3 1).out 3 := by decide
  have e12 : 2 ∈ (chain3.graph.addEdge 3 1).out 1 := by decide
  have e23 : 3 ∈ (chain3.graph.addEdge 3 1).out 2 := by decide
  exact hac 3 1 e31 (.step e12 (.step e23 (.refl 3)))

/-- Adding the redundant `1 → 3` to the chain is harmless. -/
theorem chain3_shortcut_acyclic : Acyclic (chain3.graph.addEdge 1 3) := by
  have h3 : ¬ Reach chain3.graph 3 1 := by
    intro hr
    have := chain3.ranked.reach_le hr
    revert this; decide
  exact (acyclic_addEdge_iff chain3.acyclic (by decide)).mpr h3

/-! ## Refusing every cycle -/

/-- **Sound**: whenever the check accepts an edge out of an existing node, the
graph with that edge is acyclic. -/
def RefusesCycles (check : EdgeCheck) : Prop :=
  ∀ (d : Dag Nat) a b, a ∈ d.nodes → check d a b = true → Acyclic (d.graph.addEdge a b)

/-- **The plausible wrong check**: no self-loop, no direct back-edge. -/
def directOnly : EdgeCheck := fun d a b => decide (a ≠ b) && !d.hasEdge b a

def refusesCyclesSpec : Formality.Spec EdgeCheck where
  prop := RefusesCycles
  impl := realCheck
  satisfies := by
    intro d a b ha h
    refine (acyclic_addEdge_iff d.acyclic ha).mpr fun hr => ?_
    have : d.reaches b a = true := d.reaches_iff.mpr hr
    simp [realCheck, this] at h
  counter := directOnly
  rejects := by
    intro h
    exact chain3_close_not_acyclic (h chain3 3 1 (by decide) (by decide))

/-! ## Accepting every safe edge -/

/-- **Complete**: an edge between existing nodes that leaves the graph acyclic
is accepted. -/
def AcceptsSafeEdges (check : EdgeCheck) : Prop :=
  ∀ (d : Dag Nat) a b, a ∈ d.nodes → Acyclic (d.graph.addEdge a b) → check d a b = true

/-- **The over-cautious check**: refuse if the endpoints are connected at all. -/
def refuseConnected : EdgeCheck := fun d a b => !(d.reaches b a || d.reaches a b)

def acceptsSafeEdgesSpec : Formality.Spec EdgeCheck where
  prop := AcceptsSafeEdges
  impl := realCheck
  satisfies := by
    intro d a b ha hac
    have hno := (acyclic_addEdge_iff d.acyclic ha).mp hac
    cases h : d.reaches b a
    · simp [realCheck, h]
    · exact absurd (d.reaches_iff.mp h) hno
  counter := refuseConnected
  rejects := by
    intro h
    have := h chain3 1 3 (by decide) chain3_shortcut_acyclic
    revert this; decide

/-! ## A partial graph: "I could not look" is not "no"

The third plausible mistake is on `Graph.Partial`, and it is the one a
shallow clone punishes: close over what can be read, and answer "no" for
whatever is not in the closure. On a commit whose parents are unknown it
reports "not an ancestor" for a commit the full history reaches — for
a development dashboard, "not merged, keep the worktree" is the safe direction,
but the same answer in an issue tracker's close guard is "in flight", and for
any caller asking "may I delete this?" the inverted question is the dangerous
one. -/

/-- A decision procedure for "does `a` reach `b`?" on a partial graph. -/
abbrev ReachCheck := (Nat → Option (List Nat)) → Nat → Nat → Option Bool

/-- **A "no" is a statement about every extension**: the real graph, of which
the queried one is what could be read. -/
def NoMeansNoEverywhere (check : ReachCheck) : Prop :=
  ∀ next a b, check next a b = some false →
    ∀ q, Partial.Extends next q → ¬ Partial.Reach q a b

/-- **The shortcut**: not in the closure means no. -/
def notSeenMeansNo : ReachCheck := fun next a b =>
  some ((Partial.close next [a] 100).seen.contains b)

/-- The extension in which the shortcut's "no" is false: `0 → 1`, where the
queried graph could not read `0` at all. -/
def readOnlyNothing : Nat → Option (List Nat) := fun _ => none
def zeroToOne : Nat → Option (List Nat) := fun n => if n = 0 then some [1] else some []

theorem notSeenMeansNo_says_no : notSeenMeansNo readOnlyNothing 0 1 = some false := by
  simp [notSeenMeansNo, Partial.close, Partial.closeAux, readOnlyNothing]

def unknownIsNotNoSpec : Formality.Spec ReachCheck where
  prop := NoMeansNoEverywhere
  impl := fun next a b => (Partial.decideReach next a b 100).toOption
  satisfies := by
    intro next a b h q hq hr
    dsimp only at h
    cases hv : Partial.decideReach next a b 100 with
    | reaches _ => rw [hv] at h; simp [Partial.Verdict.toOption] at h
    | unreachable hno => exact hno q hq hr
    | unknown _ => rw [hv] at h; simp [Partial.Verdict.toOption] at h
  counter := notSeenMeansNo
  rejects := by
    intro h
    exact h readOnlyNothing 0 1 notSeenMeansNo_says_no zeroToOne
      (fun _ _ hp => by simp [readOnlyNothing] at hp)
      (Partial.Reach.one (ps := [1]) (by simp [zeroToOne]) (by simp))

end Graph
