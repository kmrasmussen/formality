-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
/-!
# `Graph.Basic` — a finite directed graph, reachability, acyclicity

## The convention every client reads the arrow by

An edge `a → b` means **`a` depends on `b`**. That is the one reading every DAG
in this tree already uses, under four different names:

| the DAG | node | `a → b` reads |
|---|---|---|
| a commit history | commit | `b` is a parent of `a` |
| a module graph | module | `a` imports `b` |
| a migration plan | step | `b` is a parent of `a` (must run first) |
| a prerequisite graph | card | `b` is a prerequisite of `a` |

So `out a` is "what `a` needs", and `Reach g a b` is "`a` needs `b`, possibly
through others". Writing the convention down once, here, is the point: the
same theorem about "adding an edge" must not be re-derived with the arrow
reversed in each application.

## The representation, and why it is a list

`Digraph α` is an association list `List (α × List α)`, the same shape as the
`Dag` a git commit graph uses, so that the two can be related by `rfl` rather
than by a translation. A list rather than a `Std.HashMap`: the proofs are about
membership and reachability, and a list's `∈` is directly inductive, while a
hash map's needs reasoning about buckets. The cost is linear lookup, which is
stated rather than hidden — the graphs this tree holds have tens to hundreds of
nodes (a deck, a plan, a stack, a package's import graph), not millions.

`Digraph` itself does NOT promise acyclicity. That is `Graph.Dag`'s job, and it
carries the promise as a field. This module is the vocabulary both are stated
in.
-/

namespace Graph

universe u v

/-! ## Association lists

The one lookup everything else is built on, stated once with the lemmas the
rest of the package needs. `find?` with `decide (e.1 = a)` rather than a `BEq`
instance, so that every lemma here is about `=`, and no `LawfulBEq` argument
is ever needed. -/

section Assoc

variable {α : Type u} {β : Type v} [DecidableEq α]

/-- The value stored under `a`, the FIRST one if there are several, or `d`. -/
def assoc (l : List (α × β)) (d : β) (a : α) : β :=
  match l.find? (fun e => decide (e.1 = a)) with
  | some e => e.2
  | none => d

/-- The keys of an association list. -/
def keys (l : List (α × β)) : List α := l.map Prod.fst

@[simp] theorem assoc_nil (d : β) (a : α) : assoc ([] : List (α × β)) d a = d := rfl

theorem assoc_cons (k : α) (x : β) (l : List (α × β)) (d : β) (a : α) :
    assoc ((k, x) :: l) d a = if k = a then x else assoc l d a := by
  unfold assoc
  by_cases h : k = a <;> simp [List.find?, h]

omit [DecidableEq α] in
@[simp] theorem keys_nil : keys ([] : List (α × β)) = [] := rfl
omit [DecidableEq α] in
@[simp] theorem keys_cons (e : α × β) (l : List (α × β)) : keys (e :: l) = e.1 :: keys l := rfl
omit [DecidableEq α] in
@[simp] theorem keys_append (l₁ l₂ : List (α × β)) : keys (l₁ ++ l₂) = keys l₁ ++ keys l₂ := by
  simp [keys]

/-- A key that is absent has the default. -/
theorem assoc_of_not_mem {l : List (α × β)} {d : β} {a : α} (h : a ∉ keys l) :
    assoc l d a = d := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨k, x⟩ := e
    rw [assoc_cons]
    have hk : k ≠ a := fun hk => h (by simp [hk])
    simp only [hk, ite_false]
    exact ih (fun ht => h (by simp [ht]))

/-- Rewriting the VALUES of an association list, keeping its keys, rewrites
what `assoc` returns — for keys that are present. -/
theorem assoc_map_snd (f : α → β → β) (l : List (α × β)) (d : β) (a : α) :
    assoc (l.map fun e => (e.1, f e.1 e.2)) d a
      = if a ∈ keys l then f a (assoc l d a) else d := by
  induction l with
  | nil => simp
  | cons e t ih =>
    obtain ⟨k, x⟩ := e
    simp only [List.map_cons, assoc_cons, keys_cons, List.mem_cons]
    by_cases hk : k = a
    · subst hk; simp
    · simp only [hk, ite_false, ih]
      have hiff : (a = k ∨ a ∈ keys t) ↔ a ∈ keys t :=
        ⟨fun h => h.resolve_left (fun h' => hk h'.symm), Or.inr⟩
      simp only [hiff]

/-- A table built by mapping a function over a key list returns that function,
for keys in the list. -/
theorem assoc_map_self (f : α → β) (l : List α) (d : β) (a : α) :
    assoc (l.map fun x => (x, f x)) d a = if a ∈ l then f a else d := by
  induction l with
  | nil => simp
  | cons k t ih =>
    simp only [List.map_cons, assoc_cons, List.mem_cons]
    by_cases hk : k = a
    · subst hk; simp
    · simp only [hk, ite_false, ih]
      have hiff : (a = k ∨ a ∈ t) ↔ a ∈ t :=
        ⟨fun h => h.resolve_left (fun h' => hk h'.symm), Or.inr⟩
      simp only [hiff]

omit [DecidableEq α] in
/-- The keys of a table built from a key list are that list. -/
theorem keys_map_self (f : α → β) (l : List α) : keys (l.map fun x => (x, f x)) = l := by
  induction l with
  | nil => rfl
  | cons k t ih => simp only [List.map_cons, keys_cons, ih]

/-- Appending an entry under a FRESH key changes nothing for the old keys and
answers that entry for the new one. -/
theorem assoc_append_fresh (l : List (α × β)) (k : α) (x : β) (d : β) (a : α) :
    assoc (l ++ [(k, x)]) d a
      = if a ∈ keys l then assoc l d a else if k = a then x else d := by
  induction l with
  | nil => simp [assoc_cons]
  | cons e t ih =>
    obtain ⟨k', x'⟩ := e
    simp only [List.cons_append, assoc_cons, keys_cons, List.mem_cons]
    by_cases hk : k' = a
    · subst hk; simp
    · simp only [hk, ite_false, ih]
      have : (a = k' ∨ a ∈ keys t) ↔ a ∈ keys t :=
        ⟨fun h => h.resolve_left (fun h' => hk h'.symm), Or.inr⟩
      simp only [this]

end Assoc

/-! ## Digraphs -/

/-- A finite directed graph: each node with the nodes it points at.

An edge `a → b` reads "`a` depends on `b`" — see the module header. A node
absent from `edges` has no out-edges; whether every node an edge points at is
itself listed is the separate property `Closed`. -/
structure Digraph (α : Type u) where
  edges : List (α × List α)
  deriving Repr

namespace Digraph

variable {α : Type u} [DecidableEq α]

/-- The nodes listed in the graph. -/
def nodes (g : Digraph α) : List α := keys g.edges

/-- What `a` points at (depends on). `[]` for a node that is not listed —
which is why `Closed` matters: without it, "no dependencies" and "not here"
look the same. -/
def out (g : Digraph α) (a : α) : List α := assoc g.edges [] a

/-- **Referential closure**: every node an edge points at is listed. -/
def Closed (g : Digraph α) : Prop := ∀ a b, b ∈ g.out a → b ∈ g.nodes

/-- The empty graph. -/
def empty : Digraph α := ⟨[]⟩

@[simp] theorem out_empty (a : α) : (empty : Digraph α).out a = [] := rfl
omit [DecidableEq α] in
@[simp] theorem nodes_empty : (empty : Digraph α).nodes = [] := rfl

/-- A node with an out-edge is listed. The out-edges of an unlisted node are
`[]` by definition, so a dependency always STARTS at a listed node. -/
theorem mem_nodes_of_out {g : Digraph α} {a b : α} (h : b ∈ g.out a) : a ∈ g.nodes := by
  refine Classical.byContradiction fun hn => ?_
  have : g.out a = [] := assoc_of_not_mem hn
  rw [this] at h
  exact List.not_mem_nil h

end Digraph

/-! ## Reachability -/

/-- `Reach g a b`: `a` depends on `b`, through zero or more edges.

Inductive rather than "a bounded walk finds it", so that induction on a
reachability proof is available — which is what every theorem below uses — and
so that the decision procedures in `Graph.Rank` are judged AGAINST this
definition rather than being the definition. -/
inductive Reach {α : Type u} [DecidableEq α] (g : Digraph α) : α → α → Prop where
  | refl (a : α) : Reach g a a
  | step {a b c : α} : b ∈ g.out a → Reach g b c → Reach g a c

/-- A graph is acyclic when no edge `a → b` can be followed back from `b` to
`a`. Equivalently: no node reaches itself by a NON-EMPTY path. -/
def Acyclic {α : Type u} [DecidableEq α] (g : Digraph α) : Prop :=
  ∀ a b, b ∈ g.out a → ¬ Reach g b a

namespace Reach

variable {α : Type u} [DecidableEq α] {g : Digraph α}

theorem trans {a b c : α} (h₁ : Reach g a b) (h₂ : Reach g b c) : Reach g a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp _ ih => exact Reach.step hp (ih h₂)

/-- One edge is reachability. -/
theorem one {a b : α} (h : b ∈ g.out a) : Reach g a b := .step h (.refl b)

/-- Extend a path by one edge at its far end. -/
theorem tail {a b c : α} (h : Reach g a b) (hc : c ∈ g.out b) : Reach g a c :=
  h.trans (one hc)

/-- **What a dependency lands on is listed** in a closed graph — or it is the
starting node itself. -/
theorem mem_nodes {a b : α} (hc : g.Closed) (h : Reach g a b) : b = a ∨ b ∈ g.nodes := by
  induction h with
  | refl _ => exact .inl rfl
  | @step x y z hxy _ ih =>
    rcases ih with h | h
    · exact .inr (h ▸ hc x y hxy)
    · exact .inr h

/-- **Referential closure is preserved by reachability**: from a listed node
of a closed graph, everything reachable is listed — which is why a walk over a
closed store never meets a missing node. It is the lemma a commit graph's own
walk relies on. -/
theorem closed {a b : α} (hc : g.Closed) (ha : a ∈ g.nodes) (h : Reach g a b) :
    b ∈ g.nodes := by
  rcases h.mem_nodes hc with h | h
  · exact h ▸ ha
  · exact h

/-- A node that depends on something else is listed (it has an out-edge). -/
theorem source_mem {a b : α} (h : Reach g a b) (hne : a ≠ b) : a ∈ g.nodes := by
  cases h with
  | refl _ => exact absurd rfl hne
  | step hp _ => exact Digraph.mem_nodes_of_out hp

/-- Reachability only grows when edges are added: if every edge of `g` is an
edge of `g'`, every dependency in `g` is one in `g'`. -/
theorem mono {g' : Digraph α} (hsub : ∀ x y, y ∈ g.out x → y ∈ g'.out x)
    {a b : α} (h : Reach g a b) : Reach g' a b := by
  induction h with
  | refl _ => exact .refl _
  | step hp _ ih => exact .step (hsub _ _ hp) ih

end Reach

/-- Acyclicity, restated: nothing reaches itself through an edge. -/
theorem Acyclic.irrefl {α : Type u} [DecidableEq α] {g : Digraph α} (h : Acyclic g) {a : α} :
    a ∉ g.out a := fun ha => h a a ha (.refl a)

/-- Under acyclicity, reachability is antisymmetric — a genuine partial order,
which is what makes "`b` must come before `a`" an ordering rather than merely a
relation. -/
theorem Reach.antisymm {α : Type u} [DecidableEq α] {g : Digraph α} (hac : Acyclic g)
    {a b : α} (hab : Reach g a b) (hba : Reach g b a) : a = b := by
  cases hab with
  | refl _ => rfl
  | step hp hrest => exact absurd (hrest.trans hba) (hac _ _ hp)

/-! ## Walks — reachability with the path written down

A `Reach` proof says THAT `a` depends on `b`. A `Walk` carries the nodes, which
is what an error message needs: "this edge would close the cycle
`a → b → c → a`" is a refusal a person — or an LLM calling a tool — can act on.
`Walk.reach` says every walk is a genuine dependency, so a reported cycle is
never invented. -/

/-- `Walk g a c p`: `p` is the list of nodes of a path from `a` to `c`,
starting with `a` and ending with `c`, each step an edge. -/
inductive Walk {α : Type u} [DecidableEq α] (g : Digraph α) : α → α → List α → Prop where
  | single (a : α) : Walk g a a [a]
  | cons {a b c : α} {p : List α} : b ∈ g.out a → Walk g b c p → Walk g a c (a :: p)

namespace Walk

variable {α : Type u} [DecidableEq α] {g : Digraph α}

/-- A walk is a dependency. -/
theorem reach {a c : α} {p : List α} (h : Walk g a c p) : Reach g a c := by
  induction h with
  | single a => exact .refl a
  | cons hb _ ih => exact .step hb ih

/-- A walk starts where it says. -/
theorem head {a c : α} {p : List α} (h : Walk g a c p) : p.head? = some a := by
  cases h <;> rfl

end Walk

end Graph
