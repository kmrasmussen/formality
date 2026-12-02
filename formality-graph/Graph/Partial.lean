-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Rank
public import Std.Data.HashSet.Basic
import Std.Data.HashSet.Lemmas

public section
@[expose] section

/-!
# `Graph.Partial` — a graph you query one node at a time, which may answer "unknown"

## The shape, and why it is not `Digraph`

`Digraph` is a graph you HOLD: every node and edge is in a list. Two clients in
this tree have a graph they can only QUERY:

* A commit graph reads a commit's parents off disk. The commit may be missing
  (a shallow clone, a broken store) or unparseable. That is not "no parents" —
  a root commit has no parents — it is "I could not look".
* An issue tracker has an array of issues indexed by `Fin n`; its requirement
  edges are a function, and rebuilding an association list to ask about it
  would state a fact about a copy rather than about the array.

So the shape here is a successor function `next : α → Option (List α)`:
`some ps` — these are the out-edges (`some []`: none); `none` — unknown.
The arrow convention is `Graph.Basic`'s: `b ∈ ps` with `next a = some ps`
means "`a` depends on `b`" (a commit on its parent, an issue on a blocker).

## Unknown is a value; answers are stable under more knowledge

`Extends p q` — `q` answers wherever `p` does, with the same answer. `q` is the
real repository; `p` is what this clone could read. Then:

* **a positive answer survives every extension** (`Reach.extend`);
* **a negative answer is only ever given from a COMPLETE closure**, and a
  complete closure is complete for every extension (`close_complete_extends`):
  every node it saw had KNOWN out-edges, and an extension cannot change a known
  answer. So `Verdict.unreachable` carries `∀ q, Extends p q → ¬ Reach q a b`
  — a statement about the real graph, not about what happened to be readable.

That is how this module serves partial graphs without weakening anything
proved about total ones: `Digraph`'s theorems are untouched, and the two
shapes meet in `Digraph.toPartial` with `reach_toPartial_iff` (unconditional).

## Budget

`close` is structural on an explicit budget. Running out is reported
(`Closure.leftover ≠ []`) and makes the closure incomplete; no theorem depends
on the budget being sufficient, so a wrong budget yields `unknown`, never a
wrong answer.
-/

namespace Graph
namespace Partial

universe u
variable {α : Type u}

/-! ## Reachability over known edges -/

/-- `Reach next a b`: `a` depends on `b`, following only edges `next` KNOWS.
A node whose successors are `none` has no out-edges in this relation — which is
why a closure that met one refuses to call itself complete. -/
inductive Reach (next : α → Option (List α)) : α → α → Prop where
  | refl (a : α) : Reach next a a
  | step {a b c : α} {ps : List α} :
      next a = some ps → b ∈ ps → Reach next b c → Reach next a c

theorem Reach.trans {next : α → Option (List α)} {a b c : α}
    (h₁ : Reach next a b) (h₂ : Reach next b c) : Reach next a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hp hb _ ih => exact Reach.step hp hb (ih h₂)

/-- One known edge is reachability. -/
theorem Reach.one {next : α → Option (List α)} {a b : α} {ps : List α}
    (hp : next a = some ps) (hb : b ∈ ps) : Reach next a b :=
  .step hp hb (.refl b)

/-- A proper path leaves through a known successor. -/
theorem Reach.exists_step {next : α → Option (List α)} {a b : α}
    (h : Reach next a b) (hne : a ≠ b) :
    ∃ ps c, next a = some ps ∧ c ∈ ps ∧ Reach next c b := by
  cases h with
  | refl => exact absurd rfl hne
  | step hp hc hr => exact ⟨_, _, hp, hc, hr⟩

/-! ## The information order -/

/-- `q` knows at least what `p` knows, and agrees with it there. -/
def Extends (p q : α → Option (List α)) : Prop :=
  ∀ a ps, p a = some ps → q a = some ps

theorem Extends.refl (p : α → Option (List α)) : Extends p p := fun _ _ h => h

theorem Extends.trans {p q r : α → Option (List α)} (h₁ : Extends p q) (h₂ : Extends q r) :
    Extends p r := fun a ps h => h₂ a ps (h₁ a ps h)

/-- **Positive answers are monotone**: a path over known edges is a path in
every extension. -/
theorem Reach.extend {p q : α → Option (List α)} (hpq : Extends p q) {a b : α}
    (h : Reach p a b) : Reach q a b := by
  induction h with
  | refl _ => exact .refl _
  | step hp hb _ ih => exact .step (hpq _ _ hp) hb ih

/-- A total successor function: every node's out-edges are known. -/
def ofFn (f : α → List α) : α → Option (List α) := fun a => some (f a)

/-- A total function extends only to itself. -/
theorem extends_ofFn {f : α → List α} {q : α → Option (List α)}
    (h : Extends (ofFn f) q) : q = ofFn f :=
  funext fun a => h a (f a) rfl

/-! ## Acyclicity and rank certificates -/

/-- No known edge `a → b` can be followed back from `b` to `a`. On a partial
graph this is a statement about KNOWN edges: it is a hypothesis wherever
acyclicity rests on something Lean cannot see (git: SHA-1), and a theorem
wherever a rank is checked (`Ranked.acyclic`). -/
def Acyclic (next : α → Option (List α)) : Prop :=
  ∀ a ps b, next a = some ps → b ∈ ps → ¬ Reach next b a

/-- `r` strictly decreases along every known edge. -/
def Ranked (next : α → Option (List α)) (r : α → Nat) : Prop :=
  ∀ a ps b, next a = some ps → b ∈ ps → r b < r a

theorem Ranked.reach_le {next : α → Option (List α)} {r : α → Nat} (hr : Ranked next r)
    {a b : α} (h : Reach next a b) : r b ≤ r a := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hp hb _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hr _ _ _ hp hb))

/-- **A rank certificate proves acyclicity** — the device an issue graph turns
a runtime check into a theorem with. -/
theorem Ranked.acyclic {next : α → Option (List α)} {r : α → Nat} (hr : Ranked next r) :
    Acyclic next :=
  fun a _ b hp hb hba => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hr a _ b hp hb) (hr.reach_le hba))

/-- Under acyclicity reachability is antisymmetric — a partial order. -/
theorem Reach.antisymm {next : α → Option (List α)} (hac : Acyclic next) {a b : α}
    (hab : Reach next a b) (hba : Reach next b a) : a = b := by
  cases hab with
  | refl _ => rfl
  | step hp hb hrest => exact absurd (hrest.trans hba) (hac _ _ _ hp hb)

/-- Acyclicity forbids a self-loop. -/
theorem Acyclic.irrefl {next : α → Option (List α)} (hac : Acyclic next) {a : α}
    {ps : List α} (hp : next a = some ps) : a ∉ ps :=
  fun ha => hac a ps a hp ha (.refl a)

/-! ## The closure -/

section Closure
variable [BEq α] [Hashable α] [LawfulBEq α]

/-- What `close` returns. `seen` is every node reached; the other two fields
record why the answer may be partial. -/
structure Closure (α : Type u) [BEq α] [Hashable α] where
  seen : Std.HashSet α
  /-- A reached node whose successors were unknown (`next x = none`). -/
  metUnknown : Bool
  /-- The work queue left when the budget ran out; `[]` if it did not. -/
  leftover : List α

/-- A closure is complete when nothing stopped it early. -/
def Closure.complete (c : Closure α) : Bool := !c.metUnknown && c.leftover.isEmpty

/-- Depth-first closure with a step budget. Structural on `fuel`; each step
pops one queue entry and a node already seen is skipped, so the work is bounded
by edges plus roots. Running out is REPORTED (`leftover ≠ []`). -/
def closeAux (next : α → Option (List α)) :
    Nat → List α → Std.HashSet α → Bool → Closure α
  | 0, q, seen, miss => ⟨seen, miss, q⟩
  | _ + 1, [], seen, miss => ⟨seen, miss, []⟩
  | fuel + 1, a :: rest, seen, miss =>
    if seen.contains a then closeAux next fuel rest seen miss
    else match next a with
      | none => closeAux next fuel rest (seen.insert a) true
      | some ps => closeAux next fuel (ps ++ rest) (seen.insert a) miss

/-- Everything reachable from `roots`, within `fuel` steps. -/
def close (next : α → Option (List α)) (roots : List α) (fuel : Nat) : Closure α :=
  closeAux next fuel roots ∅ false

/-! ### Soundness: everything reported is reachable -/

private def AllReach (next : α → Option (List α)) (roots : List α) (P : α → Prop) : Prop :=
  ∀ x, P x → ∃ r ∈ roots, Reach next r x

private theorem closeAux_sound (next : α → Option (List α)) (roots : List α) :
    ∀ (fuel : Nat) (q : List α) (seen : Std.HashSet α) (miss : Bool),
      AllReach next roots (· ∈ q) → AllReach next roots (· ∈ seen) →
      AllReach next roots (· ∈ (closeAux next fuel q seen miss).seen) := by
  intro fuel
  induction fuel with
  | zero => intro q seen miss _ hs; simpa [closeAux] using hs
  | succ n ih =>
    intro q seen miss hq hs
    match q with
    | [] => simpa [closeAux] using hs
    | a :: rest =>
      have hrest : AllReach next roots (· ∈ rest) :=
        fun x hx => hq x (List.mem_cons_of_mem a hx)
      have ha : ∃ r ∈ roots, Reach next r a := hq a List.mem_cons_self
      have hins : AllReach next roots (· ∈ seen.insert a) := by
        intro x hx
        rcases Std.HashSet.mem_insert.mp hx with h | h
        · have : a = x := by simpa using h
          exact this ▸ ha
        · exact hs x h
      simp only [closeAux]
      split
      · exact ih rest seen miss hrest hs
      · split
        · exact ih rest (seen.insert a) true hrest hins
        · rename_i ps hps
          refine ih (ps ++ rest) (seen.insert a) miss ?_ hins
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · obtain ⟨r, hr, hra⟩ := ha
            exact ⟨r, hr, Reach.trans hra (Reach.one hps h)⟩
          · exact hrest x h

/-- **Soundness.** Every node `close` reports is reachable from some root. -/
theorem close_sound (next : α → Option (List α)) (roots : List α) (fuel : Nat)
    {x : α} (hx : x ∈ (close next roots fuel).seen) :
    ∃ r ∈ roots, Reach next r x :=
  closeAux_sound next roots fuel roots ∅ false
    (fun x hx => ⟨x, hx, Reach.refl x⟩) (fun _ h => absurd h Std.HashSet.not_mem_empty) x hx

/-! ### Completeness: if it says it finished, nothing reachable was missed —
in this graph or in any extension of it -/

/-- The completeness invariant. Every seen node either had unknown successors
(and then `miss` is set) or has every successor seen or still queued; every
root is seen or queued. -/
private structure Inv (next : α → Option (List α)) (roots q : List α)
    (seen : Std.HashSet α) (miss : Bool) : Prop where
  roots_in : ∀ r ∈ roots, r ∈ seen ∨ r ∈ q
  edges : ∀ y ∈ seen, ∀ ps, next y = some ps → ∀ p ∈ ps, p ∈ seen ∨ p ∈ q
  unknown : ∀ y ∈ seen, next y = none → miss = true

private theorem closeAux_inv (next : α → Option (List α)) (roots : List α) :
    ∀ (fuel : Nat) (q : List α) (seen : Std.HashSet α) (miss : Bool),
      Inv next roots q seen miss →
      let c := closeAux next fuel q seen miss
      Inv next roots c.leftover c.seen c.metUnknown := by
  intro fuel
  induction fuel with
  | zero => intro q seen miss h; simpa [closeAux] using h
  | succ n ih =>
    intro q seen miss h
    match q with
    | [] => simpa [closeAux] using h
    | a :: rest =>
      simp only [closeAux]
      split
      · -- `a` already seen: dropping it from the queue loses nothing
        rename_i hseen
        have haS : a ∈ seen := Std.HashSet.mem_iff_contains.mpr hseen
        refine ih rest seen miss ⟨?_, ?_, h.unknown⟩
        · intro r hr
          rcases h.roots_in r hr with h1 | h1
          · exact .inl h1
          · rcases List.mem_cons.mp h1 with h2 | h2
            · exact .inl (h2 ▸ haS)
            · exact .inr h2
        · intro y hy ps hps p hp
          rcases h.edges y hy ps hps p hp with h1 | h1
          · exact .inl h1
          · rcases List.mem_cons.mp h1 with h2 | h2
            · exact .inl (h2 ▸ haS)
            · exact .inr h2
      · have memIns : ∀ {x}, x ∈ seen.insert a ↔ a = x ∨ x ∈ seen := by
          intro x; rw [Std.HashSet.mem_insert]; simp
        split
        · -- unknown successors: seen, and `miss` is now set
          rename_i hnone
          refine ih rest (seen.insert a) true ⟨?_, ?_, fun _ _ _ => rfl⟩
          · intro r hr
            rcases h.roots_in r hr with h1 | h1
            · exact .inl (memIns.mpr (.inr h1))
            · rcases List.mem_cons.mp h1 with h2 | h2
              · exact .inl (memIns.mpr (.inl h2.symm))
              · exact .inr h2
          · intro y hy ps hps p hp
            rcases memIns.mp hy with h1 | h1
            · subst h1; rw [hnone] at hps; cases hps
            · rcases h.edges y h1 ps hps p hp with h2 | h2
              · exact .inl (memIns.mpr (.inr h2))
              · rcases List.mem_cons.mp h2 with h3 | h3
                · exact .inl (memIns.mpr (.inl h3.symm))
                · exact .inr h3
        · rename_i ps' hsome
          refine ih (ps' ++ rest) (seen.insert a) miss ⟨?_, ?_, ?_⟩
          · intro r hr
            rcases h.roots_in r hr with h1 | h1
            · exact .inl (memIns.mpr (.inr h1))
            · rcases List.mem_cons.mp h1 with h2 | h2
              · exact .inl (memIns.mpr (.inl h2.symm))
              · exact .inr (List.mem_append_right _ h2)
          · intro y hy ps hps p hp
            rcases memIns.mp hy with h1 | h1
            · subst h1
              rw [hsome] at hps; cases hps
              exact .inr (List.mem_append_left _ hp)
            · rcases h.edges y h1 ps hps p hp with h2 | h2
              · exact .inl (memIns.mpr (.inr h2))
              · rcases List.mem_cons.mp h2 with h3 | h3
                · exact .inl (memIns.mpr (.inl h3.symm))
                · exact .inr (List.mem_append_right _ h3)
          · intro y hy hnone
            rcases memIns.mp hy with h1 | h1
            · subst h1; rw [hsome] at hnone; cases hnone
            · exact h.unknown y h1 hnone

/-- **Completeness, for every extension.** When `close` reports itself
complete, every node reachable from a root — in `next` OR IN ANY GRAPH THAT
EXTENDS IT — is in `seen`. A complete closure saw only nodes with known
successors, and an extension cannot change a known answer.

This is the theorem that makes a negative answer about a partially-read graph
a statement about the real one. -/
theorem close_complete_extends (next : α → Option (List α)) (roots : List α) (fuel : Nat)
    (hc : (close next roots fuel).complete = true)
    {q : α → Option (List α)} (hext : Extends next q)
    {r x : α} (hr : r ∈ roots) (hx : Reach q r x) :
    x ∈ (close next roots fuel).seen := by
  have inv := closeAux_inv next roots fuel roots ∅ false
    ⟨fun r hr => .inr hr, fun _ h => absurd h Std.HashSet.not_mem_empty,
     fun _ h => absurd h Std.HashSet.not_mem_empty⟩
  simp only at inv
  unfold close at hc ⊢
  generalize closeAux next fuel roots ∅ false = c at inv hc
  have hleft : c.leftover = [] := by
    simp [Closure.complete] at hc; exact hc.2
  have hmiss : c.metUnknown = false := by
    simp [Closure.complete] at hc; exact hc.1
  rw [hleft] at inv
  have closed : ∀ y, y ∈ c.seen → ∀ z, Reach q y z → z ∈ c.seen := by
    intro y hy z hyz
    induction hyz with
    | refl _ => exact hy
    | @step a b _ qs hq hb _ ih =>
      cases hn : next a with
      | none => exact absurd (inv.unknown a hy hn) (by rw [hmiss]; decide)
      | some ps =>
        have : qs = ps := by rw [hext a ps hn] at hq; exact (Option.some.inj hq).symm
        subst this
        rcases inv.edges a hy qs hn b hb with h | h
        · exact ih h
        · cases h
  rcases inv.roots_in r hr with h | h
  · exact closed r h x hx
  · cases h

/-- **Completeness.** When `close` reports itself complete, every node
reachable from a root is in `seen`. -/
theorem close_complete (next : α → Option (List α)) (roots : List α) (fuel : Nat)
    (hc : (close next roots fuel).complete = true)
    {r x : α} (hr : r ∈ roots) (hx : Reach next r x) :
    x ∈ (close next roots fuel).seen :=
  close_complete_extends next roots fuel hc (Extends.refl next) hr hx

/-- Membership in a complete closure from one root is exactly reachability. -/
theorem mem_close_iff (next : α → Option (List α)) (root : α) (fuel : Nat)
    (hc : (close next [root] fuel).complete = true) (x : α) :
    x ∈ (close next [root] fuel).seen ↔ Reach next root x := by
  constructor
  · intro h
    obtain ⟨r, hr, hrx⟩ := close_sound next [root] fuel h
    simp at hr; exact hr ▸ hrx
  · exact close_complete next [root] fuel hc (List.mem_singleton_self _)

omit [LawfulBEq α] in
/-- Over a total successor function a closure never meets an unknown node: its
only possible incompleteness is the budget. -/
theorem close_ofFn_metUnknown (f : α → List α) (roots : List α) (fuel : Nat) :
    (close (ofFn f) roots fuel).metUnknown = false := by
  suffices h : ∀ fuel q seen, (closeAux (ofFn f) fuel q seen false).metUnknown = false from
    h fuel roots ∅
  intro fuel
  induction fuel with
  | zero => intro q seen; rfl
  | succ n ih =>
    intro q seen
    match q with
    | [] => rfl
    | a :: rest =>
      simp only [closeAux]
      split
      · exact ih rest seen
      · exact ih (f a ++ rest) (seen.insert a)

/-! ## Reachability, decided, with evidence -/

/-- The answer to "does `a` reach `b`?". The definite answers carry their
proofs, and the negative one is about EVERY extension of the graph — so it can
only be produced from a complete closure. There is no constructor for "no, as
far as I could see". -/
inductive Verdict (next : α → Option (List α)) (a b : α) where
  | reaches (h : Reach next a b)
  | unreachable (h : ∀ q, Extends next q → ¬ Reach q a b)
  | unknown (why : String)

/-- The answer, forgetting the evidence; `none` for `unknown`. -/
def Verdict.toOption {next : α → Option (List α)} {a b : α} :
    Verdict next a b → Option Bool
  | .reaches _ => some true
  | .unreachable _ => some false
  | .unknown _ => none

/-- Why a closure is incomplete, in words. -/
def Closure.why (c : Closure α) : String :=
  if c.metUnknown then "a node's successors are unknown"
  else "the step budget ran out"

/-- Decide `Reach next a b` by closing over `a`. -/
def decideReach (next : α → Option (List α)) (a b : α) (fuel : Nat) : Verdict next a b :=
  let c := close next [a] fuel
  if hmem : b ∈ c.seen then
    .reaches (by
      obtain ⟨r, hr, h⟩ := close_sound next [a] fuel hmem
      simp at hr; exact hr ▸ h)
  else if hc : c.complete = true then
    .unreachable fun _ hq h => hmem (close_complete_extends next [a] fuel hc hq
      (List.mem_singleton_self a) h)
  else .unknown c.why

end Closure

end Partial

/-! ## The bridge: a held graph as a queried one -/

namespace Digraph

universe u
variable {α : Type u} [DecidableEq α]

/-- A `Digraph` as a successor function: a listed node's out-edges are known,
an unlisted node is unknown. -/
def toPartial (g : Digraph α) : α → Option (List α) :=
  fun a => if a ∈ g.nodes then some (g.out a) else none

/-- **The two reachabilities agree, unconditionally.** An unlisted node has no
out-edges in either (`[]` in `Digraph`, `none` here), so no closure or
listed-start hypothesis is needed. -/
theorem reach_toPartial_iff (g : Digraph α) {a b : α} :
    Partial.Reach g.toPartial a b ↔ Reach g a b := by
  constructor
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hp hb _ ih =>
      unfold toPartial at hp
      split at hp
      · cases hp; exact .step hb ih
      · cases hp
  · intro h
    induction h with
    | refl _ => exact .refl _
    | step hp _ ih =>
      exact .step (by unfold toPartial; rw [ite_eq_left (mem_nodes_of_out hp)]) hp ih

theorem acyclic_toPartial_iff (g : Digraph α) : Partial.Acyclic g.toPartial ↔ Acyclic g := by
  constructor
  · intro h a b hb hba
    exact h a (g.out a) b (by unfold toPartial; rw [ite_eq_left (mem_nodes_of_out hb)]) hb
      ((reach_toPartial_iff g).mpr hba)
  · intro h a ps b hp hb hba
    unfold toPartial at hp
    split at hp
    · cases hp; exact h a b hb ((reach_toPartial_iff g).mp hba)
    · cases hp

theorem ranked_toPartial_iff (g : Digraph α) (r : α → Nat) :
    Partial.Ranked g.toPartial r ↔ g.Ranked r := by
  constructor
  · intro h a b hb
    exact h a (g.out a) b (by unfold toPartial; rw [ite_eq_left (mem_nodes_of_out hb)]) hb
  · intro h a ps b hp hb
    unfold toPartial at hp
    split at hp
    · cases hp; exact h a b hb
    · cases hp

end Digraph

end Graph
