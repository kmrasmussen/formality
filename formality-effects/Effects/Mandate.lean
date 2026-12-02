-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Program
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Program

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `Program.events`, `Program.OpRuns`;
`Mandate.Over.allowAll`, `.denyAll`, `.all`, `.count`, `.atMost`, `.and`,
`.comap`, `.noAfter`, `.Narrows`, `.admit`, `.Admission.Exact`;
`OpMandate.kinds`, `.count`, `.atMost`, `.Respects`, `.RespectsTraces`;
`Mandate.ofOps`, `.toOps`, `.allowAll`, `.denyAll`, `.kinds`, `.atMost`,
`.and`, `.noWriteAfterReadOf`, `.Narrows`, `.IgnoresAnswers`, `.admit`,
`.Admission.Exact`, `.Respects`, `.RespectsTraces`. Each is a specification
(Prop) or a mandate, whose body IS its statement: a client decides
`(atMost k n).allows t` by unfolding it. -/

/-!
# `Effects.Mandate` — what a run may do, as a decidable safety property of its history

A footprint (`Effects.Footprint`) says which KINDS of operation a program may
perform. A mandate says which RUNS it may perform: a predicate on the run's
history. "Only reads" is a footprint; "at most three payments" is not, because
it is about how many times, which only the whole run can answer.

## The history is a list of EVENTS — an operation with the answer it got

A contract that depends on the world — "may read the documents of folder 12",
"never write after reading something of organisation B", an information-flow
label — needs the facts the system SAW, not only the requests it made. So the
history is `List (Event σ)`, an `Event` being an operation together with its
answer, and `Mandate σ` is a predicate on that. The answer-blind mandates of
the first slice (`OpMandate σ`, over `List σ.Op`) are the event mandates that
ignore answers: `ofOps` embeds them, `ofOps_ignoresAnswers` says the image
ignores answers, and `ignoresAnswers_iff_ofOps` says it is ALL of them.
`Example.no_op_mandate_separates` is why the change was needed: no op-only
mandate forbids writing after reading org B's document while permitting it
after reading org A's.

## The design, in four decisions

* **A mandate is a `Prop` with its decision procedure beside it**, not a `Bool`
  function. The meaning of a mandate is its statement; the procedure is correct
  by its type (`Decidable`).
* **A mandate is prefix-closed**: a safety property. Once a run is out of
  bounds, every extension of it is too. This is what makes it checkable LIVE,
  one step at a time: `monitor_eq` says the incremental check agrees with the
  whole-run check, and its proof is where prefix-closure is used.
* **A mandate allows the empty run.** With it, `denyAll` is the bottom of
  `Narrows` and `allowAll` the top.
* **A mandate judges an operation BEFORE its answer** (`Mandate.permits`,
  `allows_snoc`). An enforcement point must decide whether to perform an
  operation without knowing what it will return; so whether an extension of a
  permitted run is permitted may depend on the run so far — answers included —
  and on the new operation, never on the new operation's own answer
  (`answer_cannot_refuse`). A predicate such as "every read returns at most 5"
  constrains the world, not the agent: no enforcement point can prevent its
  violation, and it is not a mandate. `admit_audit` is the payoff: the check
  made before the answer is the check an auditor makes after it.

The letter-generic core (`Mandate.Over α`: decidable, prefix-closed, allows
`[]`, over runs of any `α`) carries the lattice, the after-the-fact admission
and its monitor ONCE; the op-only mandates are `Mandate.Over σ.Op`, and an
event mandate is a `Mandate.Over (Event σ)` with its before-the-answer check.

## Programs respect a mandate on every PATH, not every answer function

`Program.events answer` answers each operation with ONE value per operation,
fixed for the whole run. A real environment answers the same operation
differently over time (a clock, a coin), so the histories of all answer
functions miss runs: `Example.traces_miss_a_run`. So `Respects` is stated over
`Program.Runs` — every prefix of every path through the program, with any
answer at every step, recorded in the history — and the per-answer-function
form (`RespectsTraces`) is its corollary, never its definition.

## The honest wall

* **Safety only.** A mandate says what must never happen, not what must
  happen: liveness ("finish the report") is not prefix-closed and is not
  covered. A bounded obligation ("within T") is safety once time is in the
  history, except for a run that stops early, which only an end-of-run check
  sees.
* **The vocabulary is the signature's.** A mandate sees an operation, its
  arguments and its answer. "Spend at most $5" needs an operation carrying the
  amount.
* **Admission is at the action's own world, and that is the host's to
  ensure.** `noWriteAfterReadOf` judges a write on the answers recorded so
  far. That those answers still describe the world when the write commits
  (time-of-check to time-of-use) is not a property of a history: the host must
  read the facts and perform the action in one atomic step, so that the state
  the decision was made on is the state the action commits on. A host that
  answers an earlier read from one snapshot and commits the write against a
  later one makes every theorem here true of a history that never happened.
* **`Narrows` is not decidable in general**; the fragment's lemmas give
  decidable sufficient conditions.
-/

namespace Effects

universe u v

/-- **An event**: an operation together with the answer it got. -/
structure Event (σ : Sig.{u}) : Type u where
  /-- What was asked. -/
  op : σ.Op
  /-- What the world answered. -/
  ret : σ.Ret op

/-- **A world that keeps its own history**: `M`'s state, and the kind of every
operation it has answered, in order. Stepping it steps `M` and appends the
kind — so the history is written by the world as it is acted on, never by
whoever acts on it. A property stated over it is a property of what was DONE:
the ground truth a self-kept record (an MCP server's ledger, `Mcp.Mandated`) is
checked against, rather than the record against itself.

Kinds, not `Event`s: a `Model`'s state is in `Type`, and an event of a
signature at universe `u` is in `Type u`. A kind is what the mandate fragment's
vocabulary reads (`Effects.agentVocab`), so nothing it can say is lost. -/
@[expose] def Model.traced {σ : Sig.{u}} (M : Model σ) : Model σ where
  State := M.State × List σ.Kind
  step o s := ((M.step o s.1).1, ((M.step o s.1).2, s.2 ++ [σ.kind o]))

/-! ## The letter-generic core -/

/-- **A mandate over runs of `α`**: a decidable, prefix-closed predicate on
runs, allowing the empty one. At `α := σ.Op` this is the first slice's
answer-blind mandate (`OpMandate`); at `α := Event σ` it is the after-the-fact
part of an event mandate (`Mandate.toOver`). -/
structure Mandate.Over (α : Type u) : Type u where
  /-- The runs the mandate permits — the specification. -/
  allows : List α → Prop
  /-- Its decision procedure. -/
  [dec : DecidablePred allows]
  /-- Doing nothing is permitted. -/
  allows_nil : allows []
  /-- **Safety**: a run out of bounds stays out; equivalently, every prefix of
  a permitted run is permitted. -/
  prefixClosed : ∀ t s, allows (t ++ s) → allows t

attribute [instance] Mandate.Over.dec

namespace Mandate.Over

variable {α : Type u} {β : Type v}

/-- A permitted run's prefixes are permitted. -/
theorem allows_of_prefix (m : Over α) {t t' : List α} (hp : t <+: t')
    (h : m.allows t') : m.allows t := by
  obtain ⟨s, rfl⟩ := hp
  exact m.prefixClosed t s h

/-- **Out stays out**: no extension of a refused run is permitted. -/
theorem out_stays_out (m : Over α) {t : List α} (h : ¬ m.allows t) (s : List α) :
    ¬ m.allows (t ++ s) := fun h' => h (m.prefixClosed t s h')

/-! ### The fragment -/

/-- Every run. -/
@[expose] def allowAll : Over α where
  allows _ := True
  allows_nil := trivial
  prefixClosed _ _ _ := trivial

/-- **Default deny**: only the empty run. -/
@[expose] def denyAll : Over α where
  allows t := t = []
  dec t := decidable_of_iff (t.isEmpty = true) List.isEmpty_iff
  allows_nil := rfl
  prefixClosed _ _ h := (List.append_eq_nil_iff.mp h).1

/-- **Every step satisfies `p`** — a footprint, at `p := (kind · ∈ ε)`. -/
@[expose] def all (p : α → Prop) [DecidablePred p] : Over α where
  allows t := ∀ a ∈ t, p a
  allows_nil := by simp
  prefixClosed t s h a ha := h a (List.mem_append_left s ha)

/-- How many steps of a run satisfy `p`. -/
@[expose] def count (p : α → Prop) [DecidablePred p] (t : List α) : Nat :=
  t.countP (fun a => decide (p a))

theorem count_append (p : α → Prop) [DecidablePred p] (t s : List α) :
    count p (t ++ s) = count p t + count p s := List.countP_append ..

/-- **A budget**: at most `n` steps satisfying `p`. -/
@[expose] def atMost (p : α → Prop) [DecidablePred p] (n : Nat) : Over α where
  allows t := count p t ≤ n
  allows_nil := by simp [count]
  prefixClosed t s h := by rw [count_append] at h; omega

/-- **Both**: the conjunction of two mandates. -/
@[expose] def and (m₁ m₂ : Over α) : Over α where
  allows t := m₁.allows t ∧ m₂.allows t
  allows_nil := ⟨m₁.allows_nil, m₂.allows_nil⟩
  prefixClosed t s h := ⟨m₁.prefixClosed t s h.1, m₂.prefixClosed t s h.2⟩

/-- **Read a mandate through a map of steps**: `comap f m` permits a run iff
`m` permits its image. `Mandate.ofOps` is `comap Event.op`. -/
@[expose] def comap (f : β → α) (m : Over α) : Over β where
  allows t := m.allows (t.map f)
  allows_nil := m.allows_nil
  prefixClosed t s h := m.prefixClosed (t.map f) (s.map f) (by simpa using h)

/-- **No `q` after a `p`**: once a step satisfying `p` has happened, no step
satisfying `q` may follow. The step at position `i` is judged on the steps
strictly before it. The seed of information-flow labels: `p` taints, `q` is a
sink. -/
@[expose] def noAfter (p q : α → Prop) [DecidablePred p] [DecidablePred q] : Over α where
  allows t := ∀ i (h : i < t.length), (∃ b ∈ t.take i, p b) → ¬ q t[i]
  allows_nil := by simp
  prefixClosed t s h i hi := by
    have := h i (by simp; omega)
    rwa [List.take_append_of_le_length (by omega), List.getElem_append_left hi] at this

/-- `noAfter`, one step at a time: the new step is judged on the run before it. -/
theorem noAfter_snoc (p q : α → Prop) [DecidablePred p] [DecidablePred q] (t : List α) (a : α) :
    (noAfter p q).allows (t ++ [a]) ↔ (noAfter p q).allows t ∧ ((∃ b ∈ t, p b) → ¬ q a) := by
  refine ⟨fun h => ⟨(noAfter p q).prefixClosed t [a] h, fun hp => ?_⟩, fun ⟨ht, ha⟩ i hi => ?_⟩
  · simpa using h t.length (by simp) (by simpa using hp)
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < t.length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
      exact ht i hlt
    · have hi' : i = t.length := by omega
      subst hi'
      simpa using ha

/-! ### Narrowing — delegation only shrinks what may be done -/

/-- `Narrows m₁ m₂`: every run `m₁` permits, `m₂` permits. A sub-agent given
`m₁` by a holder of `m₂` can do nothing its parent could not. Not decidable in
general (it quantifies over all runs); for the fragment, the lemmas below
reduce it to decidable side conditions. -/
@[expose] def Narrows (m₁ m₂ : Over α) : Prop := ∀ t, m₁.allows t → m₂.allows t

variable {m m₁ m₂ m₃ : Over α}

/-- **The headline**: a run admitted by the narrower mandate is admitted by the
wider. -/
theorem Narrows.allows (h : Narrows m₁ m₂) {t : List α} (ht : m₁.allows t) : m₂.allows t :=
  h t ht

@[refl] theorem Narrows.refl (m : Over α) : Narrows m m := fun _ h => h

theorem Narrows.trans (h₁ : Narrows m₁ m₂) (h₂ : Narrows m₂ m₃) : Narrows m₁ m₃ :=
  fun t h => h₂ t (h₁ t h)

/-- Default deny is the bottom: it narrows every mandate. -/
theorem denyAll_narrows (m : Over α) : Narrows denyAll m := by
  intro t (h : t = [])
  subst h
  exact m.allows_nil

/-- `allowAll` is the top. -/
theorem narrows_allowAll (m : Over α) : Narrows m allowAll := fun _ _ => trivial

theorem and_narrows_left (m₁ m₂ : Over α) : Narrows (m₁.and m₂) m₁ := fun _ h => h.1

theorem and_narrows_right (m₁ m₂ : Over α) : Narrows (m₁.and m₂) m₂ := fun _ h => h.2

/-- `and` is the greatest lower bound: narrowing both is narrowing their
conjunction. So "the child's mandate is the parent's AND something" is always
a delegation. -/
theorem narrows_and (h₁ : Narrows m m₁) (h₂ : Narrows m m₂) : Narrows m (m₁.and m₂) :=
  fun t h => ⟨h₁ t h, h₂ t h⟩

/-- A stronger per-step condition is a narrower mandate. -/
theorem all_narrows {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a → q a) : Narrows (all p) (all q) := fun _ ht a ha => h a (ht a ha)

/-- A smaller budget is a narrower mandate. -/
theorem atMost_narrows {p : α → Prop} [DecidablePred p] {n n' : Nat} (h : n ≤ n') :
    Narrows (atMost p n) (atMost p n') := fun _ ht => Nat.le_trans ht h

/-- Reading through a map preserves narrowing. -/
theorem comap_narrows (f : β → α) (h : Narrows m₁ m₂) : Narrows (m₁.comap f) (m₂.comap f) :=
  fun t ht => h (t.map f) ht

/-- More taint, or more sinks, is a narrower mandate. -/
theorem noAfter_narrows {p p' q q' : α → Prop} [DecidablePred p] [DecidablePred p']
    [DecidablePred q] [DecidablePred q'] (hp : ∀ a, p' a → p a) (hq : ∀ a, q' a → q a) :
    Narrows (noAfter p q) (noAfter p' q') := by
  intro t ht i hi ⟨b, hb, hpb⟩ hq'
  exact ht i hi ⟨b, hb, hp b hpb⟩ (hq _ hq')

/-! ### Admission with the step known — the audit -/

/-- **Admit one step**: extend the run by `a` iff the mandate still holds of
the WHOLE extended run. For an event mandate this is the after-the-fact form
(the answer is part of `a`); the enforcement point's form, before the answer,
is `Mandate.admit`, and `Mandate.admit_audit` says they agree. -/
@[expose] def admit (m : Over α) (t : List α) (a : α) : Option (List α) :=
  if m.allows (t ++ [a]) then some (t ++ [a]) else none

theorem admit_eq (m : Over α) (t : List α) (a : α) :
    m.admit t a = if m.allows (t ++ [a]) then some (t ++ [a]) else none := rfl

/-- **Sound**: an admitted run is the old run plus `a`, and the mandate holds of it. -/
theorem admit_sound {t t' : List α} {a : α} (h : m.admit t a = some t') :
    t' = t ++ [a] ∧ m.allows t' := by
  unfold admit at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-- **Complete**: a step the mandate permits is admitted. -/
theorem admit_complete {t : List α} {a : α} (h : m.allows (t ++ [a])) :
    m.admit t a = some (t ++ [a]) := by
  simp [admit, h]

/-- Refused exactly when the extended run is out of bounds. -/
theorem admit_eq_none {t : List α} {a : α} :
    m.admit t a = none ↔ ¬ m.allows (t ++ [a]) := by
  unfold admit; split <;> simp_all

/-- **The monitor**: admit a sequence of steps one at a time, from run `t`. -/
def monitorFrom (m : Over α) (t : List α) : List α → Option (List α)
  | [] => some t
  | a :: as => (m.admit t a).bind fun t' => m.monitorFrom t' as

/-- The monitor from the empty run. -/
def monitor (m : Over α) (as : List α) : Option (List α) := m.monitorFrom [] as

/-- From a permitted run, the step-by-step monitor answers exactly what the
whole-run check answers. The refusing case is where `prefixClosed` is used. -/
theorem monitorFrom_eq (m : Over α) {t : List α} (ht : m.allows t) (as : List α) :
    m.monitorFrom t as = if m.allows (t ++ as) then some (t ++ as) else none := by
  induction as generalizing t with
  | nil => simp [monitorFrom, ht]
  | cons a as ih =>
    by_cases h : m.allows (t ++ [a])
    · simp only [monitorFrom, admit_complete h, Option.bind_some, ih h, List.append_assoc,
        List.singleton_append]
    · have hout : ¬ m.allows (t ++ a :: as) := by
        have := m.out_stays_out h as
        simpa using this
      simp only [monitorFrom, admit_eq_none.mpr h, Option.bind_none, hout, ite_false]

/-- **The live check is the offline check**: monitoring a run step by step
admits it iff the mandate allows it as a whole. -/
theorem monitor_eq (m : Over α) (as : List α) :
    m.monitor as = if m.allows as then some as else none := by
  simpa [monitor] using m.monitorFrom_eq m.allows_nil as

/-- An admission step, for every mandate over `α`. -/
abbrev Admission (α : Type u) : Type u := Over α → List α → α → Option (List α)

/-- **Exact admission**: what it admits is the run plus the step, and the
mandate holds of that (sound); what the mandate permits, it admits (complete). -/
@[expose] def Admission.Exact (adm : Admission α) : Prop :=
  ∀ m t a, (∀ t', adm m t a = some t' → t' = t ++ [a] ∧ m.allows t') ∧
    (m.allows (t ++ [a]) → adm m t a = some (t ++ [a]))

/-- **The plausible mistake**: judge the new step on its own. On a footprint
(`all`) this is indistinguishable from `admit` — such a mandate cares only
about each step — so a test suite of footprints passes it. On a budget it lets
the run exceed the budget, one permitted step at a time. -/
def admitNewOnly : Admission α := fun m t a =>
  if m.allows [a] then some (t ++ [a]) else none

/-- **`Formality.Spec`**: admission is exact; the counter that checks only the
new step is refused by a budget of one, at any `α` with an inhabitant. -/
def admitSpec (a : α) : Formality.Spec (Admission α) where
  prop := Admission.Exact
  impl := admit
  satisfies _ _ _ := ⟨fun _ h => admit_sound h, admit_complete⟩
  counter := admitNewOnly
  rejects hs := by
    -- Budget one; one `a` already done; the counter admits a second.
    have h := (hs (atMost (fun _ => True) 1) [a] a).1 ([a] ++ [a])
      (by simp [admitNewOnly, atMost, count])
    have := h.2
    simp [atMost, count] at this

end Mandate.Over

/-! ## Answer-blind mandates — the first slice's vocabulary -/

/-- **A mandate over a signature's operations**, blind to answers: the first
slice's `Mandate σ`. An event mandate that ignores answers is one of these
(`Mandate.ignoresAnswers_iff_ofOps`). -/
abbrev OpMandate (σ : Sig.{u}) : Type u := Mandate.Over σ.Op

namespace OpMandate

open Mandate (Over)

variable {σ : Sig.{u}}

/-- **A footprint, read as a mandate**: every operation's kind is in `ε`. -/
@[expose] def kinds (ε : Footprint σ.Kind) : OpMandate σ := Over.all (fun o => σ.kind o ∈ ε)

/-- How many operations of kind `k` a run performs. -/
@[expose] def count (k : σ.Kind) (t : List σ.Op) : Nat := Over.count (fun o => σ.kind o = k) t

theorem count_append (k : σ.Kind) (t s : List σ.Op) :
    count k (t ++ s) = count k t + count k s := Over.count_append ..

/-- **A budget**: at most `n` operations of kind `k`. -/
@[expose] def atMost (k : σ.Kind) (n : Nat) : OpMandate σ := Over.atMost (fun o => σ.kind o = k) n

/-- A smaller footprint is a narrower mandate. -/
theorem kinds_narrows {ε δ : Footprint σ.Kind} (h : Footprint.Subsumes ε δ) :
    Over.Narrows (kinds ε) (kinds δ) := Over.all_narrows fun _ ho => h _ ho

/-- A smaller budget is a narrower mandate. -/
theorem atMost_narrows {k : σ.Kind} {n n' : Nat} (h : n ≤ n') :
    Over.Narrows (atMost k n) (atMost k n') := Over.atMost_narrows h

end OpMandate

/-! ## Event mandates -/

/-- **A mandate over a signature**: a decidable, prefix-closed predicate on
histories of events, allowing the empty one (`toOver`), whose verdict on a new
operation is known BEFORE its answer: `permits t o` decides whether `o` may be
performed after the history `t`, and `allows_snoc` ties it to `allows`. -/
structure Mandate (σ : Sig.{u}) extends Mandate.Over (Event σ) where
  /-- May `o` be performed after the history `t`? Decided without `o`'s answer.
  Meaningful only on a permitted `t` (`allows_snoc`). -/
  permits : List (Event σ) → σ.Op → Prop
  /-- Its decision procedure. -/
  [decPermits : ∀ t, DecidablePred (permits t)]
  /-- **Judged before the answer**: a history extended by one event is
  permitted iff the history is and the operation is permitted after it —
  whatever the answer was. -/
  allows_snoc : ∀ t o (r : σ.Ret o), allows (t ++ [Event.mk o r]) ↔ allows t ∧ permits t o

attribute [instance] Mandate.decPermits

namespace Mandate

variable {σ : Sig.{u}}

/-- **The world cannot break a mandate**: if a permitted history may be
extended by an operation answered one way, it may be extended by the same
operation answered any other way. What a mandate constrains is what the agent
asks, given what it has seen. -/
theorem answer_cannot_refuse (m : Mandate σ) {t : List (Event σ)} {o : σ.Op} (r r' : σ.Ret o)
    (h : m.allows (t ++ [Event.mk o r])) : m.allows (t ++ [Event.mk o r']) :=
  (m.allows_snoc t o r').mpr ((m.allows_snoc t o r).mp h)

/-! ### The bridge: answer-blind mandates are the event mandates that ignore answers -/

/-- **An op-only mandate, as an event mandate**: it judges the history's
operations and never looks at an answer. -/
@[expose] def ofOps (m : OpMandate σ) : Mandate σ where
  toOver := m.comap Event.op
  permits t o := m.allows (t.map Event.op ++ [o])
  allows_snoc t o r := by
    change m.allows ((t ++ [Event.mk o r]).map Event.op) ↔ m.allows (t.map Event.op) ∧ _
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact ⟨fun h => ⟨m.prefixClosed _ _ h, h⟩, fun h => h.2⟩

theorem ofOps_allows (m : OpMandate σ) (t : List (Event σ)) :
    (ofOps m).allows t ↔ m.allows (t.map Event.op) := Iff.rfl

/-- **Ignores answers**: two histories asking the same operations are judged
alike. -/
@[expose] def IgnoresAnswers (M : Mandate σ) : Prop :=
  ∀ t t' : List (Event σ), t.map Event.op = t'.map Event.op → (M.allows t ↔ M.allows t')

theorem ofOps_ignoresAnswers (m : OpMandate σ) : (ofOps m).IgnoresAnswers :=
  fun t t' h => by rw [ofOps_allows, ofOps_allows, h]

/-- The op-only mandate an answer-ignoring `M` is, reading every operation as
answered by `dflt`. -/
@[expose] def toOps (dflt : (o : σ.Op) → σ.Ret o) (M : Mandate σ) : OpMandate σ :=
  M.toOver.comap fun o => Event.mk o (dflt o)

/-- **Exactly the answer-ignoring ones**: an event mandate ignores answers iff
it permits the same histories as some op-only mandate. The `dflt` hypothesis
(every operation can be answered) is what makes the op-only mandate
decidable: an operation without any answer never appears in a history, and an
op-only mandate's verdict on it could be anything. -/
theorem ignoresAnswers_iff_ofOps (dflt : (o : σ.Op) → σ.Ret o) (M : Mandate σ) :
    M.IgnoresAnswers ↔ ∃ m : OpMandate σ, ∀ t, M.allows t ↔ (ofOps m).allows t := by
  refine ⟨fun h => ⟨toOps dflt M, fun t => ?_⟩, fun ⟨m, hm⟩ t t' ht => ?_⟩
  · refine h _ _ ?_
    simp [List.map_map, Function.comp_def]
  · rw [hm, hm]; exact ofOps_ignoresAnswers m t t' ht

/-! ### The fragment, over events -/

/-- Every history. -/
@[expose] def allowAll : Mandate σ := ofOps Over.allowAll

/-- **Default deny**: only the empty history. -/
@[expose] def denyAll : Mandate σ := ofOps Over.denyAll

/-- **A footprint**: every operation's kind is in `ε`. -/
@[expose] def kinds (ε : Footprint σ.Kind) : Mandate σ := ofOps (OpMandate.kinds ε)

/-- **A budget**: at most `n` operations of kind `k`. -/
@[expose] def atMost (k : σ.Kind) (n : Nat) : Mandate σ := ofOps (OpMandate.atMost k n)

/-- **Both**. -/
@[expose] def and (m₁ m₂ : Mandate σ) : Mandate σ where
  toOver := m₁.toOver.and m₂.toOver
  permits t o := m₁.permits t o ∧ m₂.permits t o
  allows_snoc t o r := by
    change (m₁.allows _ ∧ m₂.allows _) ↔ (m₁.allows t ∧ m₂.allows t) ∧ _
    rw [m₁.allows_snoc, m₂.allows_snoc]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- **No write after a tainted read** — the answer-dependent mandate: once an
event satisfying `p` has happened (typically: a read whose ANSWER is labelled,
"the document came from organisation B"), no operation of kind `w` may follow.
`p` sees the answer; the write is judged on the history before it, so the
enforcement point needs no answer to refuse it. `Example.noLeakSpec` shows no
op-only mandate can do this. -/
@[expose] def noWriteAfterReadOf (p : Event σ → Prop) [DecidablePred p] (w : σ.Kind) :
    Mandate σ where
  toOver := Over.noAfter p (fun e => σ.kind e.op = w)
  permits t o := (∃ b ∈ t, p b) → ¬ σ.kind o = w
  allows_snoc t o r := Over.noAfter_snoc p (fun e => σ.kind e.op = w) t (Event.mk o r)

/-! ### Narrowing -/

/-- `Narrows m₁ m₂`: every history `m₁` permits, `m₂` permits. -/
@[expose] def Narrows (m₁ m₂ : Mandate σ) : Prop := m₁.toOver.Narrows m₂.toOver

variable {m m₁ m₂ m₃ : Mandate σ}

/-- **The headline**: a history admitted by the narrower mandate is admitted by
the wider. -/
theorem Narrows.allows (h : Narrows m₁ m₂) {t : List (Event σ)} (ht : m₁.allows t) :
    m₂.allows t := h t ht

@[refl] theorem Narrows.refl (m : Mandate σ) : Narrows m m := fun _ h => h

theorem Narrows.trans (h₁ : Narrows m₁ m₂) (h₂ : Narrows m₂ m₃) : Narrows m₁ m₃ :=
  fun t h => h₂ t (h₁ t h)

/-- Default deny is the bottom. -/
theorem denyAll_narrows (m : Mandate σ) : Narrows denyAll m := by
  intro t (h : t.map Event.op = [])
  rw [List.map_eq_nil_iff.mp h]
  exact m.allows_nil

/-- `allowAll` is the top. -/
theorem narrows_allowAll (m : Mandate σ) : Narrows m allowAll := fun _ _ => trivial

theorem and_narrows_left (m₁ m₂ : Mandate σ) : Narrows (m₁.and m₂) m₁ := fun _ h => h.1

theorem and_narrows_right (m₁ m₂ : Mandate σ) : Narrows (m₁.and m₂) m₂ := fun _ h => h.2

/-- `and` is the greatest lower bound. -/
theorem narrows_and (h₁ : Narrows m m₁) (h₂ : Narrows m m₂) : Narrows m (m₁.and m₂) :=
  fun t h => ⟨h₁ t h, h₂ t h⟩

/-- **Delegation decided on operations is delegation on events.** -/
theorem ofOps_narrows {m₁ m₂ : OpMandate σ} (h : Over.Narrows m₁ m₂) :
    Narrows (ofOps m₁) (ofOps m₂) := Over.comap_narrows Event.op h

/-- And back, when every operation can be answered: lifting loses no
narrowing fact. -/
theorem narrows_of_ofOps (dflt : (o : σ.Op) → σ.Ret o) {m₁ m₂ : OpMandate σ}
    (h : Narrows (ofOps m₁) (ofOps m₂)) : Over.Narrows m₁ m₂ := by
  intro os hos
  have := h (os.map fun o => Event.mk o (dflt o))
    (by simpa [ofOps_allows, List.map_map, Function.comp_def] using hos)
  simpa [ofOps_allows, List.map_map, Function.comp_def] using this

/-- A smaller footprint is a narrower mandate. -/
theorem kinds_narrows {ε δ : Footprint σ.Kind} (h : Footprint.Subsumes ε δ) :
    Narrows (kinds ε) (kinds δ) := ofOps_narrows (OpMandate.kinds_narrows h)

/-- A smaller budget is a narrower mandate. -/
theorem atMost_narrows {k : σ.Kind} {n n' : Nat} (h : n ≤ n') :
    Narrows (atMost k n) (atMost k n') := ofOps_narrows (OpMandate.atMost_narrows h)

/-- More taint is a narrower mandate. -/
theorem noWriteAfterReadOf_narrows {p p' : Event σ → Prop} [DecidablePred p] [DecidablePred p']
    {w : σ.Kind} (hp : ∀ e, p' e → p e) :
    Narrows (noWriteAfterReadOf p w) (noWriteAfterReadOf p' w) :=
  show Over.Narrows (Over.noAfter p fun e : Event σ => σ.kind e.op = w)
      (Over.noAfter p' fun e : Event σ => σ.kind e.op = w) from
    Over.noAfter_narrows hp fun _ h => h

/-! ### Admission — the enforcement point's check, before the answer -/

/-- **Admit one operation**, before it is performed: if the history is
permitted and `o` is permitted after it, return how the history grows once the
answer is in; otherwise refuse. -/
@[expose] def admit (m : Mandate σ) (t : List (Event σ)) (o : σ.Op) :
    Option (σ.Ret o → List (Event σ)) :=
  if m.allows t ∧ m.permits t o then some (fun r => t ++ [Event.mk o r]) else none

/-- **Sound**: whatever the answer, the grown history is the old one plus the
event, and the mandate holds of it. -/
theorem admit_sound {t : List (Event σ)} {o : σ.Op} {k : σ.Ret o → List (Event σ)}
    (h : m.admit t o = some k) (r : σ.Ret o) :
    k r = t ++ [Event.mk o r] ∧ m.allows (k r) := by
  unfold admit at h
  split at h
  · cases h; exact ⟨rfl, (m.allows_snoc t o r).mpr (by assumption)⟩
  · cases h

/-- **Complete**: an operation the mandate permits under one answer is
admitted, before any answer. -/
theorem admit_complete {t : List (Event σ)} {o : σ.Op} {r : σ.Ret o}
    (h : m.allows (t ++ [Event.mk o r])) :
    m.admit t o = some (fun r => t ++ [Event.mk o r]) := by
  simp [admit, (m.allows_snoc t o r).mp h]

/-- Refused exactly when the extension is out of bounds — under any answer. -/
theorem admit_eq_none {t : List (Event σ)} {o : σ.Op} (r : σ.Ret o) :
    m.admit t o = none ↔ ¬ m.allows (t ++ [Event.mk o r]) := by
  rw [m.allows_snoc]; unfold admit; split <;> simp_all

/-- **The check before the answer is the audit after it**: admitting `o` and
then recording its answer `r` is the letter-generic admission of the event. -/
theorem admit_audit (m : Mandate σ) (t : List (Event σ)) (o : σ.Op) (r : σ.Ret o) :
    (m.admit t o).map (fun k => k r) = m.toOver.admit t (Event.mk o r) := by
  have e := m.allows_snoc t o r
  unfold admit Over.admit
  by_cases h : m.allows t ∧ m.permits t o
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]; rfl

/-- **The monitor**: admit each operation before its answer, record the answer,
continue. -/
def monitorFrom (m : Mandate σ) (t : List (Event σ)) : List (Event σ) → Option (List (Event σ))
  | [] => some t
  | e :: es => (m.admit t e.op).bind fun k => m.monitorFrom (k e.ret) es

/-- The monitor from the empty history. -/
def monitor (m : Mandate σ) (es : List (Event σ)) : Option (List (Event σ)) := m.monitorFrom [] es

/-- The enforcement point's monitor is the audit's monitor. -/
theorem monitorFrom_audit (m : Mandate σ) (t es : List (Event σ)) :
    m.monitorFrom t es = m.toOver.monitorFrom t es := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨o, r⟩ := e
    simp only [monitorFrom, Over.monitorFrom, ← admit_audit]
    cases m.admit t o <;> simp [ih]

/-- **The live check is the offline check**: monitoring a history event by
event — each operation judged before its answer — admits it iff the mandate
allows it as a whole. -/
theorem monitor_eq (m : Mandate σ) (es : List (Event σ)) :
    m.monitor es = if m.allows es then some es else none := by
  rw [monitor, monitorFrom_audit]
  exact m.toOver.monitor_eq es

/-! ### The `Formality.Spec`: admission checks the whole history -/

/-- An enforcement point's admission step, for every mandate. -/
abbrev Admission (σ : Sig.{u}) : Type u :=
  Mandate σ → List (Event σ) → (o : σ.Op) → Option (σ.Ret o → List (Event σ))

/-- **Exact admission**: whatever it admits grows the history by the event, and
the mandate holds of that under every answer (sound); what the mandate permits
under some answer, it admits (complete). -/
@[expose] def Admission.Exact (adm : Admission σ) : Prop :=
  ∀ m t o, (∀ k, adm m t o = some k → ∀ r, k r = t ++ [Event.mk o r] ∧ m.allows (k r)) ∧
    (∀ r, m.allows (t ++ [Event.mk o r]) → adm m t o = some (fun r => t ++ [Event.mk o r]))

/-- **The plausible mistake**: judge the operation as if nothing had happened
(`permits []`). Indistinguishable from `admit` on a footprint; a budget of one
refuses it. -/
def admitNewOnly : Admission σ := fun m t o =>
  if m.permits [] o then some (fun r => t ++ [Event.mk o r]) else none

/-- **`Formality.Spec`**: admission is exact; the counter that forgets the
history is refused by a budget of one, at any signature with one event. -/
def admitSpec (e : Event σ) : Formality.Spec (Admission σ) where
  prop := Admission.Exact
  impl := admit
  satisfies _ _ _ := ⟨fun _ h => admit_sound h, fun _ h => admit_complete h⟩
  counter := admitNewOnly
  rejects hs := by
    have h := (hs (atMost (σ.kind e.op) 1) [e] e.op).1 _
      (by simp [admitNewOnly, atMost, ofOps, OpMandate.atMost, Over.atMost, Over.count]; rfl)
      e.ret
    have := h.2
    rw [h.1] at this
    simp [atMost, ofOps, OpMandate.atMost, Over.atMost, Over.count, Over.comap] at this

end Mandate

/-! ## Programs -/

namespace Program

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α : Type}

/-- **The history of a program under an answer function**: `trace` with the
answers recorded. -/
@[expose] def events (answer : (o : σ.Op) → σ.Ret o) : Program σ ε α → List (Event σ)
  | .done _ => []
  | .op o _ k => Event.mk o (answer o) :: (k (answer o)).events answer

/-- Forgetting the answers gives the trace. -/
theorem events_map_op (answer : (o : σ.Op) → σ.Ret o) (p : Program σ ε α) :
    (p.events answer).map Event.op = p.trace answer := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp [events, Program.trace, ih]

/-- **`p.Runs t`**: `t` is a prefix of a path through `p`, with the answers —
the events `p` produces, in order, when each operation is answered by ANY value
at the moment it is performed. Prefix-closed by construction (`nil` at every
node). -/
inductive Runs : Program σ ε α → List (Event σ) → Prop where
  /-- Every program may have done nothing yet. -/
  | nil (p : Program σ ε α) : Runs p []
  /-- Perform `o`; it is answered `r`; record the event; continue. -/
  | op {o : σ.Op} {h : σ.kind o ∈ ε} {k : σ.Ret o → Program σ ε α} (r : σ.Ret o)
      {t : List (Event σ)} : Runs (k r) t → Runs (.op o h k) (Event.mk o r :: t)

/-- The first slice's runs, of operations only: the runs' histories with the
answers forgotten. -/
@[expose] def OpRuns (p : Program σ ε α) (os : List σ.Op) : Prop :=
  ∃ t, p.Runs t ∧ t.map Event.op = os

/-- Every history under an answer function is a run. -/
theorem runs_events (answer : (o : σ.Op) → σ.Ret o) (p : Program σ ε α) :
    p.Runs (p.events answer) := by
  induction p with
  | done _ => exact .nil _
  | op o h k ih => exact .op (answer o) (ih _)

/-- Every `trace` is an op-run. -/
theorem opRuns_trace (answer : (o : σ.Op) → σ.Ret o) (p : Program σ ε α) :
    p.OpRuns (p.trace answer) := ⟨_, p.runs_events answer, p.events_map_op answer⟩

/-- **Widening keeps the runs**: a run of the weakened program is a run of
the original — so a specification proved of a body holds of the body as a
server-wide program (`Mcp.EffectTool.toProgram_respects`). -/
theorem Runs.of_weaken {δ : Footprint σ.Kind} (hs : Footprint.Subsumes ε δ) {p : Program σ ε α}
    {t : List (Event σ)} (hr : (p.weaken hs).Runs t) : p.Runs t := by
  induction p generalizing t with
  | done a =>
    change Runs (Program.done a : Program σ δ α) t at hr
    cases hr; exact .nil _
  | op o h k ih =>
    change Runs (Program.op o (hs _ h) fun r => (k r).weaken hs) t at hr
    cases hr with
    | nil => exact .nil _
    | op r hr' => exact .op r (ih r hr')

/-- Every operation of every run is in the footprint — `trace_kinds`, for runs. -/
theorem runs_kinds {p : Program σ ε α} {t : List (Event σ)} (hr : p.Runs t) :
    ∀ e ∈ t, σ.kind e.op ∈ ε := by
  induction hr with
  | nil => simp
  | @op o h k r t _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | hin
    · exact h
    · exact ih e hin

end Program

namespace Mandate

open Mandate (Over)

variable {σ : Sig.{u}} {m m₁ m₂ : Mandate σ} {ε : Footprint σ.Kind} {α : Type}

/-- **A program respects a mandate**: every run it can perform — with every
answer the world may give, at every step — is permitted. -/
@[expose] def Respects (m : Mandate σ) (p : Program σ ε α) : Prop :=
  ∀ t, p.Runs t → m.allows t

/-- The weaker form, over `Program.events`: every answer function's history is
permitted. Strictly weaker (`Example.traces_miss_a_run`); stated so that a
property proved of traces can be compared, never as the definition. -/
@[expose] def RespectsTraces (m : Mandate σ) (p : Program σ ε α) : Prop :=
  ∀ answer, m.allows (p.events answer)

theorem Respects.traces {p : Program σ ε α} (h : m.Respects p) : m.RespectsTraces p :=
  fun answer => h _ (p.runs_events answer)

/-- A program within the narrower mandate is within the wider. -/
theorem Respects.narrow {p : Program σ ε α} (h : m₁.Respects p) (hn : Narrows m₁ m₂) :
    m₂.Respects p := fun t ht => hn t (h t ht)

/-- **The footprint is the cheap filter**: a program whose footprint is within
`δ` respects the mandate `kinds δ` — decided by `Subsumes`, on the type alone,
without looking at the program. -/
theorem respects_kinds {δ : Footprint σ.Kind} (h : Footprint.Subsumes ε δ)
    (p : Program σ ε α) : (kinds δ).Respects p := by
  intro t ht o ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ho
  exact h _ (p.runs_kinds ht e he)

/-- Every program respects its own footprint. -/
theorem respects_footprint (p : Program σ ε α) : (kinds ε).Respects p :=
  respects_kinds (Footprint.Subsumes.refl ε) p

/-- **A respecting program is never stopped**: the live monitor admits every
run it can perform. -/
theorem Respects.monitor {p : Program σ ε α} (h : m.Respects p) {t : List (Event σ)}
    (ht : p.Runs t) : m.monitor t = some t := by
  simp [monitor_eq, h t ht]

end Mandate

namespace OpMandate

open Mandate (Over ofOps)

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α : Type}

/-- The first slice's `Respects`: every op-run is permitted. -/
@[expose] def Respects (m : OpMandate σ) (p : Program σ ε α) : Prop :=
  ∀ os, p.OpRuns os → m.allows os

/-- The first slice's `RespectsTraces`. -/
@[expose] def RespectsTraces (m : OpMandate σ) (p : Program σ ε α) : Prop :=
  ∀ answer, m.allows (p.trace answer)

/-- **The bridge, for programs**: an op-only mandate is respected iff its
event form is. -/
theorem respects_ofOps (m : OpMandate σ) (p : Program σ ε α) :
    (ofOps m).Respects p ↔ m.Respects p :=
  ⟨fun h _ ⟨t, ht, hos⟩ => hos ▸ h t ht, fun h t ht => h _ ⟨t, ht, rfl⟩⟩

theorem respectsTraces_ofOps (m : OpMandate σ) (p : Program σ ε α) :
    (ofOps m).RespectsTraces p ↔ m.RespectsTraces p := by
  simp only [Mandate.RespectsTraces, RespectsTraces, Mandate.ofOps_allows, Program.events_map_op]

/-- The first slice's `respects_kinds`, as a corollary of the event one. -/
theorem respects_kinds {δ : Footprint σ.Kind} (h : Footprint.Subsumes ε δ)
    (p : Program σ ε α) : (kinds δ).Respects p :=
  (respects_ofOps _ p).mp (Mandate.respects_kinds h p)

end OpMandate

namespace Mandate

open Mandate (Over)

/-! ## Why `Respects` is over runs, not traces -/

namespace Example

/-- A coin: one operation, answered `true` or `false`. -/
inductive CoinOp where
  | flip

/-- The coin's signature: one kind. -/
@[expose, reducible] def coin : Sig.{0} where
  Op := CoinOp
  Ret _ := Bool
  Kind := Unit
  kind _ := ()
  kinds := [()]
  mem_kinds _ := List.mem_singleton.mpr rfl

/-- Flip twice; if the answers differ, flip a third time. Under any single
answer function both flips are answered alike, so the third never appears in a
history. -/
def flipsUntilEqual : Program coin coin.every Unit :=
  .op CoinOp.flip (coin.mem_kinds ()) fun a =>
    .op CoinOp.flip (coin.mem_kinds ()) fun b =>
      if a = b then .done () else .op CoinOp.flip (coin.mem_kinds ()) fun _ => .done ()

/-- **`trace` misses a run**: every answer function's history of
`flipsUntilEqual` is within a budget of two flips, yet the program can flip
three times. So `RespectsTraces` does not imply `Respects`, and a mandate
checked only on traces is unsound for an environment that answers the same
operation differently. -/
theorem traces_miss_a_run :
    (atMost (σ := coin) () 2).RespectsTraces flipsUntilEqual ∧
      ¬ (atMost (σ := coin) () 2).Respects flipsUntilEqual := by
  refine ⟨fun answer => ?_, fun h => ?_⟩
  · show OpMandate.count () ((flipsUntilEqual.events answer).map Event.op) ≤ 2
    rw [Program.events_map_op]
    simp [flipsUntilEqual, Program.trace, OpMandate.count, Over.count]
  · -- Answer the flips `true`, then `false`: they differ, so the third flip runs.
    have hr : flipsUntilEqual.Runs
        [Event.mk CoinOp.flip true, Event.mk CoinOp.flip false, Event.mk CoinOp.flip true] := by
      refine .op _ ?_
      refine .op _ ?_
      exact .op _ (.nil _)
    exact absurd (h _ hr) (by decide)

/-! Concrete checks, by evaluation: the budget refuses the third flip, live
and offline. -/

private def f (b : Bool) : Event coin := Event.mk CoinOp.flip b

example : (atMost (σ := coin) () 2).allows [f true, f false] := by decide
example : ¬ (atMost (σ := coin) () 2).allows [f true, f false, f true] := by decide
example : ((atMost (σ := coin) () 2).admit [f true, f false] CoinOp.flip).isNone = true := by
  decide
example : (atMost (σ := coin) () 2).monitor [f true, f false] = some [f true, f false] := by
  rw [monitor_eq, ite_eq_left (by decide)]
example : ((denyAll (σ := coin)).admit [] CoinOp.flip).isNone = true := by decide
example : ((kinds (σ := coin) []).admit [] CoinOp.flip).isNone = true := by decide

/-! ## Why the history carries answers: no write after reading org B -/

/-- A document store: read a document, write a document. -/
inductive DocOp where
  | read (d : Nat)
  | write (d : Nat)

/-- The organisation a document belongs to — what a read answers. -/
inductive Org where
  | a
  | b
  deriving DecidableEq

/-- The two kinds of document operation. -/
inductive DocKind where
  | read
  | write
  deriving DecidableEq

/-- A read answers the document's organisation; a write answers nothing. -/
@[expose, reducible] def DocOp.Ret : DocOp → Type
  | .read _ => Org
  | .write _ => Unit

/-- The kind of a document operation. -/
@[expose, reducible] def DocOp.kind : DocOp → DocKind
  | .read _ => .read
  | .write _ => .write

/-- The document store's signature. -/
@[expose, reducible] def docs : Sig.{0} where
  Op := DocOp
  Ret := DocOp.Ret
  Kind := DocKind
  kind := DocOp.kind
  kinds := [.read, .write]
  mem_kinds k := by cases k <;> simp

/-- **The taint**: a read whose answer is organisation B. Sees the answer. -/
@[expose] def fromB : Event docs → Bool
  | ⟨.read _, r⟩ => decide (r = (Org.b : Org))
  | ⟨.write _, _⟩ => false

/-- **The mandate**: no write after reading anything of organisation B. -/
abbrev noLeak : Mandate docs := noWriteAfterReadOf (fun e => fromB e = true) .write

/-- Read document 1, answered `o`; then write document 2. -/
@[expose] def readThenWrite (o : Org) : List (Event docs) :=
  [Event.mk (.read 1) o, Event.mk (.write 2) ()]

/-- **The property**: refuse the write that follows a read of B's document;
permit it after a read of A's. -/
@[expose] def SeparatesLeak (M : Mandate docs) : Prop :=
  ¬ M.allows (readThenWrite .b) ∧ M.allows (readThenWrite .a)

/-- **No answer-blind mandate separates the leak from the harmless write**:
the two histories ask the same operations. -/
theorem ignoresAnswers_cannot_separate {M : Mandate docs} (h : M.IgnoresAnswers) :
    ¬ SeparatesLeak M :=
  fun ⟨hb, ha⟩ => hb ((h (readThenWrite .a) (readThenWrite .b) rfl).mp ha)

/-- In particular, no op-only mandate does — whether it refuses every write
after a read or permits the leak. -/
theorem no_op_mandate_separates (m : OpMandate docs) : ¬ SeparatesLeak (ofOps m) :=
  ignoresAnswers_cannot_separate (ofOps_ignoresAnswers m)

/-- **`Formality.Spec`**: `noLeak` separates; the counter, the op-only
"no write after any read", cannot see the answer and refuses the harmless
write too. `no_op_mandate_separates` says every op-only counter fails one of
the two ways. -/
def noLeakSpec : Formality.Spec (Mandate docs) where
  prop := SeparatesLeak
  impl := noLeak
  satisfies := ⟨by decide, by decide⟩
  counter := ofOps (Over.noAfter (fun o => docs.kind o = .read) (fun o => docs.kind o = .write))
  rejects := no_op_mandate_separates _

/-- A program that reads document 1 and writes document 2 only if the read
answered organisation A. -/
def writeUnlessB : Program docs docs.every Unit :=
  .op (.read 1) (docs.mem_kinds _) fun (r : Org) =>
    if r = .a then .op (.write 2) (docs.mem_kinds _) fun _ => .done () else .done ()

/-- **It respects `noLeak`**, on every path, whatever the store answers: the
program branched on the answer, and the mandate saw it. -/
theorem writeUnlessB_respects : noLeak.Respects writeUnlessB := by
  intro t ht
  cases ht with
  | nil => exact noLeak.allows_nil
  | op r ht =>
    cases r with
    | a =>
      dsimp only at ht
      rw [ite_eq_left rfl] at ht
      cases ht with
      | nil => decide
      | op r' ht' => cases ht' with | nil => cases r'; decide
    | b =>
      dsimp only at ht
      rw [ite_eq_right (by decide : ¬ Org.b = Org.a)] at ht
      cases ht with | nil => decide

/-- The program that writes regardless does not respect it. -/
def alwaysWrite : Program docs docs.every Unit :=
  .op (.read 1) (docs.mem_kinds _) fun _ => .op (.write 2) (docs.mem_kinds _) fun _ => .done ()

theorem alwaysWrite_not_respects : ¬ noLeak.Respects alwaysWrite := fun h =>
  absurd (h (readThenWrite .b) (by refine .op _ ?_; exact .op _ (.nil _))) (by decide)

/-! The enforcement point refuses the write before it happens, on the answer
it has already seen. -/

example : (noLeak.admit [Event.mk (.read 1) Org.b] (.write 2)).isNone = true := by decide
example : (noLeak.admit [Event.mk (.read 1) Org.a] (.write 2)).isSome = true := by decide

end Example

end Mandate

end Effects
