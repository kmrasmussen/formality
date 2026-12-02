-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Program
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Program

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `toStep`, and (until a dependent's migration lands) `stepAt`, `runAt`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Step` — a program as a resumable step machine

The design decision: the async boundary of a Worker is
**program as data**. The module never calls its host; it *returns* its next
operation, and the host performs it — with `await`, on a thread pool, against a
Durable Object, however it likes — and resumes the module with the answer.
An experiment in this project built that and measured it (about 7 µs a
crossing, 200 concurrent requests correct, no shadow-stack corruption, and a
Durable Object transaction drivable, which JSPI cannot do).

`Effects.Program` already is that shape: `done a | op o h k`. A `Step` is a
program with its footprint proof erased:

    inductive Step σ α | done (a : α) | ask (o : σ.Op) (k : σ.Ret o → Step σ α)

## Why a second type, when `Program` has the same shape

Because the party that holds it is different. A `Program σ ε α` is what an
author writes, and `ε` is the point: `trace_kinds` holds because every `op`
carries its membership proof. A host holds MANY programs at once — one per
request in flight, from routes with different footprints — in one table
(`Effects.Slots`). Their footprints were checked when each program was built;
the table neither needs nor can state them. So `Program.toStep` forgets the
proof, and `toStep_kinds` says what is not forgotten: every operation the step
asks for is still of a kind in the program's footprint.

## What is proved here

* `interp_toStep` — **stepping a program is interpreting it**, at every monad
  and every handler: a host that answers each `ask` as `handle` would computes
  exactly `Program.interp handle`. Stateful hosts included (a clock that
  advances, a database that changes), because the monad is arbitrary;
  `run_toStep` is the corollary at a `Model`.
* `trace_toStep` — and it asks for exactly the operations `Program.trace`
  lists, in order.
* `toStep_kinds` — the footprint survives the erasure.

The byte level — operations and answers as CBOR, a fault for an answer that
does not decode — is `Effects.Boundary`; the table of many in-flight steps is
`Effects.Slots`.
-/

namespace Effects

universe u v

/-- **A computation suspended at a host boundary.** Either finished, or asking
the host for one operation and holding what to do with its answer. -/
inductive Step (σ : Sig.{u}) (α : Type) : Type u where
  /-- Finished, with a value. -/
  | done (a : α)
  /-- Perform `o`, then continue with its answer. -/
  | ask (o : σ.Op) (k : σ.Ret o → Step σ α)

namespace Step

variable {σ : Sig.{u}} {α : Type}

/-- The operation a step is waiting on, if any. -/
def pending : Step σ α → Option σ.Op
  | .done _ => none
  | .ask o _ => some o

/-- The value a finished step holds. -/
def result? : Step σ α → Option α
  | .done a => some a
  | .ask _ _ => none

/-- **Drive a step in any monad**: the host loop, as a function. -/
def interp {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → m (σ.Ret o)) : Step σ α → m α
  | .done a => pure a
  | .ask o k => do let r ← handle o; interp handle (k r)

/-- The operations a step asks for, given how each is answered. -/
def trace (answer : (o : σ.Op) → σ.Ret o) : Step σ α → List σ.Op
  | .done _ => []
  | .ask o k => o :: trace answer (k (answer o))

/-- Drive a step with a pure answer function. -/
def drive (answer : (o : σ.Op) → σ.Ret o) : Step σ α → α
  | .done a => a
  | .ask o k => drive answer (k (answer o))

theorem drive_eq_interp (answer : (o : σ.Op) → σ.Ret o) (s : Step σ α) :
    s.drive answer = Id.run (s.interp (m := Id) answer) := by
  induction s with
  | done a => rfl
  | ask o k ih => exact ih (answer o)

/-- Driving a step through an interpretation that is a monad morphism: the
interpretation commutes with the loop. Stated for `ExceptT.lift`, the one
`Effects.Boundary` needs. -/
theorem interp_lift {m : Type → Type v} [Monad m] [LawfulMonad m] {ε : Type}
    (handle : (o : σ.Op) → m (σ.Ret o)) (s : Step σ α) :
    s.interp (m := ExceptT ε m) (fun o => ExceptT.lift (handle o))
      = ExceptT.lift (s.interp handle) := by
  induction s with
  | done a => simp [interp, ExceptT.lift_pure]
  | ask o k ih => simp [interp, ih, ExceptT.lift_bind]

end Step

namespace Program

variable {σ : Sig.{u}} {ε : Footprint σ.Kind} {α : Type}

/-- **A program as a step machine**: the footprint proofs erased, nothing else
changed. Structural. -/
-- Exposed, pending two dependents' migrations: their `freshValue_free_on`,
-- `freshValues_free_on` and `*_atMostOne` close `StoreFree` goals by `.done _`
-- through this body, and the migrations rewrite with `toStep_done` /
-- `toStep_op` (below) first.
@[expose] def toStep : Program σ ε α → Step σ α
  | .done a => .done a
  | .op o _ k => .ask o fun r => toStep (k r)

/-! `toStep`'s defining equations: what a proof cites, in place
of unfolding the body. -/

theorem toStep_done (a : α) : (Program.done a : Program σ ε α).toStep = .done a := (rfl)

theorem toStep_op (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).toStep = .ask o fun r => (k r).toStep := (rfl)

/-- **Stepping a program is interpreting it**, at every monad. -/
theorem interp_toStep {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → m (σ.Ret o))
    (p : Program σ ε α) : p.toStep.interp handle = p.interp handle := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toStep, Step.interp, interp, ih]

/-- The trace of the step is the trace of the program. -/
theorem trace_toStep (answer : (o : σ.Op) → σ.Ret o) (p : Program σ ε α) :
    p.toStep.trace answer = p.trace answer := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [toStep, Step.trace, trace, ih]

/-- **The footprint survives the erasure**: every operation the step asks for
is of a kind in `ε`. -/
theorem toStep_kinds (answer : (o : σ.Op) → σ.Ret o) (p : Program σ ε α) :
    ∀ o ∈ p.toStep.trace answer, σ.kind o ∈ ε := by
  rw [trace_toStep]
  exact p.trace_kinds answer

/-- Against a model, stepping is `run`. -/
theorem run_toStep (M : Model σ) (p : Program σ ε α) (s : M.State) :
    (p.toStep.interp (m := StateM M.State) (fun o => fun s => M.step o s)).run s = p.run M s := by
  rw [interp_toStep, interp_stateM]

/-- Weakening a program does not change its step. -/
theorem toStep_weaken {δ : Footprint σ.Kind} (hs : Footprint.Subsumes ε δ) (p : Program σ ε α) :
    (p.weaken hs).toStep = p.toStep := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [weaken, toStep, ih]

end Program

end Effects
