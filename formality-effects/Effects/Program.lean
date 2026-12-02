-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Footprint
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Footprint

public section

/-! **Exposed bodies**: `Sig.every`; and, exposed until their clients'
migration to the equations lands, `bind`, `perform`, `trace`, `interpIn`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Program` — a program as data, over a signature, under a footprint

`Eff ε α` (`Effects.Core`) is a SHALLOW embedding: a wrapper over `IO` whose
index is bookkeeping, so nothing can be proved about what an `Eff` does except
against a separate model (`Effects.Theory` §2). Two packages in this project
then built the DEEP alternative independently, each for its own vocabulary:

* a SQL layer's transaction type — `done | abort | step (s : Statement) (k :
  s.Result → Txn ε α)`, a transaction body as data, run by ONE combinator over
  an abstract backend, so its theorems are about the function the real runner
  calls;
* an authorization layer's program type — `done | abort | op (e : A.Eff g)
  (hk : A.kind e ∈ ε) (k …)`, an operation body under a footprint of the
  application's effect kinds, run by its policy-enforcement point.

They are the same type: a free monad over a signature of operations, indexed
by a footprint of the operations' kinds. This module states that type once, so
that a THIRD instance — a web handler — is not a third copy, and so that the
two existing ones have somewhere to converge (not done here: both carry an
`abort` constructor and richer interpreters, and moving them is its own
change).

## The single design decision

The only effectful constructor is `op`, and it carries a PROOF that the
operation's kind is in the footprint. There is no constructor holding `IO`, so
— unlike `Eff` — there is nothing to forge: a program whose type says
`ε` cannot contain an operation outside `ε`, and that is a fact about the
value, checkable by the kernel, not a convention guarded by `private`.

(A host signature that admits registered primitives — `Effects.Registry`,
a web framework's registered-operation constructor — has an operation holding a
`Registration`, which holds the live `IO`. There the sentence reads: the only
`IO` a program can reach is a pinned registration's.)

## Two interpreters, one program

`interp` runs a program in any monad, given a handler for each operation: the
real one (a web framework's dispatcher in `ContextAsync`, say) is `interp` at
that monad. `run` runs it against a pure `Model`. `interp_stateM` says `run` IS
`interp` at the state monad, so a theorem about `run` is a theorem about the
function the dispatcher calls, at a different handler — the lesson the SQL
layer's transaction module records, and the rule that **you cannot prove that a
function is called**. What remains unproved is that the REAL handler behaves like the
model's `step`; that is the classification premise, stated in
`Effects.Safety`, exactly as `Effects.Theory.wellClassified` states it for
`Eff`.

A program is not `IO` and does not need `IO` to wait: `interp` at
`ContextAsync` awaits each operation as it is interpreted. The gap
`EffectsExample/SiteHandler.lean` notes for `Eff` ("an `Eff` cannot await")
does not arise for this type.
-/

namespace Effects

universe u v

/-- **A signature**: the operations a program may request, what each returns,
and the KIND each operation is of. A footprint is a set of kinds, so the kind
is the granularity at which a program's type can say what it does — finer
than the operation would make footprints unreadable (one entry per argument),
coarser would make them say nothing. -/
structure Sig : Type (u + 1) where
  /-- The operations, with their arguments. In `Type u`, not `Type`: an
  operation may carry a value whose type is a parameter — a database read
  holding a database read of any `α` (a web framework's effect) — and a type that
  quantifies over `Type` lives in `Type 1`. The mailbox example is at `u = 0`. -/
  Op : Type u
  /-- What an operation returns. -/
  Ret : Op → Type
  /-- The kinds a footprint is made of. -/
  Kind : Type
  [kindEq : DecidableEq Kind]
  /-- Every operation is of exactly one kind. -/
  kind : Op → Kind
  /-- Every kind, so "the program may do anything in this signature" is a
  footprint (`Sig.every`) and erasing an index is `weaken`. -/
  kinds : List Kind
  mem_kinds : ∀ k, k ∈ kinds

attribute [instance] Sig.kindEq

/-- The footprint permitting every kind of `σ`. Reducible: it IS `σ.kinds`,
and a client proves an operation permitted by `σ.mem_kinds _`, whose type
says `kinds`. The language's equations (`perform_eq`, `op_bind`, …) unify that
proof against `σ.kind o ∈ σ.every` at reducible transparency, so without this
they would not fire on any program built that way (found by a Worker host's
`ask`). -/
@[expose, reducible] def Sig.every (σ : Sig) : Footprint σ.Kind := σ.kinds

theorem Sig.subsumes_every (σ : Sig) (ε : Footprint σ.Kind) :
    Footprint.Subsumes ε σ.every := fun k _ => σ.mem_kinds k

/-- **A program over `σ` whose every operation is of a kind in `ε`**, finishing
with an `α`. The proof `h` is part of the value: it is what makes the
footprint a property of the program rather than a label on it. -/
inductive Program (σ : Sig.{u}) (ε : Footprint σ.Kind) (α : Type) : Type u where
  /-- Finished, with a value. -/
  | done (a : α)
  /-- Perform `o` — permitted, because its kind is in `ε` — and continue. -/
  | op (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α)

namespace Program

variable {σ : Sig.{u}} {ε δ : Footprint σ.Kind}

/-- Sequencing. Structural recursion through the continuation. -/
-- Exposed, pending a dependent's migration: its `programExec_eq` and its route
-- proofs reduce through this body, and the migration will cite
-- `done_bind`/`op_bind`/`map_eq` (below). Hide once that lands.
@[expose] def bind {α β : Type} : Program σ ε α → (α → Program σ ε β) → Program σ ε β
  | .done a, f => f a
  | .op o h k, f => .op o h (fun r => (k r).bind f)

instance : Monad (Program σ ε) where
  pure := .done
  bind := Program.bind

@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : Program σ ε α) = .done a := rfl
@[simp] theorem bind_eq {α β : Type} (p : Program σ ε α) (f : α → Program σ ε β) :
    p >>= f = p.bind f := rfl

/-- Binding the finished program changes nothing (the right identity). -/
theorem bind_done {α : Type} (p : Program σ ε α) : p.bind .done = p := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [Program.bind, ih]

theorem bind_assoc {α β γ : Type} (p : Program σ ε α) (f : α → Program σ ε β)
    (g : β → Program σ ε γ) : (p.bind f).bind g = p.bind (fun a => (f a).bind g) := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp only [Program.bind, ih]

/-- **A program is a lawful monad** — the free monad over the signature's
operations, so the laws hold by induction on the program. Without it, a
theorem stated over every `[LawfulMonad m]` (an MCP layer's dispatcher
theorems) said nothing about a host that runs programs. -/
instance : LawfulMonad (Program σ ε) := LawfulMonad.mk'
  (id_map := fun p => bind_done p)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun p f g => bind_assoc p f g)

/-- **Perform one operation** — the only way a program touches the world. The
membership proof is `by decide` at a concrete footprint, so it vanishes at a
call site that is permitted and is the error at one that is not. -/
-- Exposed, pending a dependent's migration: its `programExec_eq` is `rfl`, and
-- its policy-enforcement proofs simp through this body; the migration will cite
-- `perform_eq` (below). Hide once that lands.
@[expose] def perform (o : σ.Op) (h : σ.kind o ∈ ε := by decide) : Program σ ε (σ.Ret o) :=
  .op o h .done

/-- Use a program where a wider footprint is permitted. The only way a
footprint changes, and it can only grow. -/
def weaken {α : Type} (hs : Footprint.Subsumes ε δ) : Program σ ε α → Program σ δ α
  | .done a => .done a
  | .op o h k => .op o (hs _ h) (fun r => (k r).weaken hs)

/-- **The operations a program performs**, given how each is answered — the
trace, the observable a property about a program's behaviour is stated over.
The same move as `Orm.Txn.trace`. -/
-- Exposed, pending a dependent's migration: its `programExec_trace` and
-- `respond_trace_head` are `rfl` through this body, and the migration will cite
-- `trace_done`/`trace_op` (below). Hide once that lands.
@[expose] def trace (answer : (o : σ.Op) → σ.Ret o) {α : Type} : Program σ ε α → List σ.Op
  | .done _ => []
  | .op o _ k => o :: (k (answer o)).trace answer

/-- **The footprint is honest**: every operation in every trace is of a kind
in `ε`. By induction — the proof each `op` carries is the whole argument. -/
theorem trace_kinds (answer : (o : σ.Op) → σ.Ret o) {α : Type} (p : Program σ ε α) :
    ∀ o ∈ p.trace answer, σ.kind o ∈ ε := by
  induction p with
  | done _ => simp [trace]
  | op o h k ih =>
    intro o' ho'
    simp only [trace, List.mem_cons] at ho'
    rcases ho' with rfl | hin
    · exact h
    · exact ih _ o' hin

/-- Weakening changes the index and nothing else: the trace is the same. -/
theorem trace_weaken (answer : (o : σ.Op) → σ.Ret o) {α : Type} (hs : Footprint.Subsumes ε δ)
    (p : Program σ ε α) : (p.weaken hs).trace answer = p.trace answer := by
  induction p with
  | done _ => rfl
  | op o h k ih => simp [weaken, trace, ih]

/-! ## Interpreters -/

/-- **Run a program in any monad**, given what each operation does there. The
real dispatcher is this at its monad; the pure model below is this at
`StateM` (`interp_stateM`). -/
def interp {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → m (σ.Ret o)) {α : Type} :
    Program σ ε α → m α
  | .done a => pure a
  | .op o _ k => do let r ← handle o; interp handle (k r)

/-- **Run a program, given a handler that may use the footprint.** `handle`
receives, with each operation, the proof that its kind is in `ε` — the proof
the `op` constructor carries. That is what lets an interpreter be built from
LESS than the whole signature: a handler for a footprint with no `mutate` kind
can answer a mutating operation with `absurd`, so it needs no write capability
at all (a web framework's `ReadHandlers`, which holds only a read-only
connection). `interp` is the special case that ignores the proof
(`interpIn_eq_interp`). -/
-- Exposed, pending two dependents' migrations: one's `envFor_default` is `rfl`
-- through this body, and an MCP layer's `programExecIntrospected_trace` simps with
-- it. Their migrations cite `interpIn_op`/`interpIn_done`. Hide once they
-- land.
@[expose] def interpIn {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → σ.kind o ∈ ε → m (σ.Ret o))
    {α : Type} : Program σ ε α → m α
  | .done a => pure a
  | .op o h k => do let r ← handle o h; interpIn handle (k r)

/-- A handler that ignores the membership proof interprets as `interp`. -/
theorem interpIn_eq_interp {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → m (σ.Ret o))
    {α : Type} (p : Program σ ε α) :
    p.interpIn (fun o _ => handle o) = p.interp handle := by
  induction p with
  | done a => rfl
  | op o h k ih => simp only [interpIn, interp, ih]

end Program

/-- **A model of the world a signature talks to**: a state, and what each
operation does to it. The pure interpreter's semantics, and the specification
a real handler for `σ` is claimed to implement. -/
structure Model (σ : Sig.{u}) where
  State : Type
  step : (o : σ.Op) → State → σ.Ret o × State

namespace Program

variable {σ : Sig.{u}} {ε δ : Footprint σ.Kind}

/-- Run a program against a model. -/
def run (M : Model σ) {α : Type} : Program σ ε α → M.State → α × M.State
  | .done a, s => (a, s)
  | .op o _ k, s => (k (M.step o s).1).run M (M.step o s).2

/-- **`run` is `interp` at the state monad.** So a theorem about `run` is a
theorem about `interp` — the function the real dispatcher is an instance of —
and not about a parallel definition that merely looks the same. -/
theorem interp_stateM (M : Model σ) {α : Type} (p : Program σ ε α) (s : M.State) :
    (p.interp (m := StateM M.State) (fun o => fun s => M.step o s)).run s = p.run M s := by
  induction p generalizing s with
  | done a => rfl
  | op o h k ih =>
    simp only [interp, run, StateT.run] at *
    exact ih _ _

/-- **`run` is `interpIn` at the state monad**, for any handler that answers
each operation as the model does — whatever it does with the membership proof.
The form a footprint-restricted interpreter (`interpIn`) is related to the
model by. -/
theorem interpIn_stateM (M : Model σ) {α : Type} (p : Program σ ε α)
    (handle : (o : σ.Op) → σ.kind o ∈ ε → StateM M.State (σ.Ret o))
    (hh : ∀ o h s, (handle o h).run s = M.step o s) (s : M.State) :
    (p.interpIn (m := StateM M.State) handle).run s = p.run M s := by
  induction p generalizing s with
  | done a => rfl
  | op o h k ih =>
    show (handle o h >>= fun r => (k r).interpIn handle).run s = _
    simp only [StateT.run_bind]
    have := hh o h s
    simp only [StateT.run] at this ⊢
    rw [this]
    exact ih _ _

/-! ## The semantics, as equations

Each of `bind`, `perform`, `trace`, `interp`, `interpIn` and `run` is a fold
over the free monad, so its two defining equations — one per constructor —
**are** its specification, and `interp_unique`, `interpIn_unique` and `run_unique` say so: a function
satisfying them is the definition. A client proves through these and not by
unfolding the bodies (`simp [Program.interp_op]`, never `simp
[Program.interp]`), so the interpreter's body is the meaning of the language
only by these equations. Not `@[simp]`: adding them to the default set would
change what an existing `simp` call in a dependent does. `interp` and `run` are not exposed at all: these
equations are the interface. -/

theorem done_bind {α β : Type} (a : α) (f : α → Program σ ε β) :
    (Program.done a : Program σ ε α).bind f = f a := (rfl)

theorem op_bind {α β : Type} (o : σ.Op) (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α)
    (f : α → Program σ ε β) :
    (Program.op o h k).bind f = .op o h (fun r => (k r).bind f) := (rfl)

/-- `<$>` is the monad's: bind, then finish with the image. With `bind`'s body
hidden this is the form a proof reaches `f <$> p` by. -/
theorem map_eq {α β : Type} (f : α → β) (p : Program σ ε α) :
    f <$> p = p.bind (fun a => .done (f a)) := (rfl)

theorem perform_eq (o : σ.Op) (h : σ.kind o ∈ ε) :
    (perform o h : Program σ ε (σ.Ret o)) = .op o h .done := (rfl)

theorem trace_done (answer : (o : σ.Op) → σ.Ret o) {α : Type} (a : α) :
    (Program.done a : Program σ ε α).trace answer = [] := (rfl)

theorem trace_op (answer : (o : σ.Op) → σ.Ret o) {α : Type} (o : σ.Op) (h : σ.kind o ∈ ε)
    (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).trace answer = o :: (k (answer o)).trace answer := (rfl)

section interp
variable {m : Type → Type v} [Monad m]

theorem interp_done (handle : (o : σ.Op) → m (σ.Ret o)) {α : Type} (a : α) :
    (Program.done a : Program σ ε α).interp handle = pure a := (rfl)

theorem interp_op (handle : (o : σ.Op) → m (σ.Ret o)) {α : Type} (o : σ.Op) (h : σ.kind o ∈ ε)
    (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).interp handle = (do let r ← handle o; (k r).interp handle) := (rfl)

/-- **`interp` is the only interpreter.** A function on programs that answers
`done a` with `pure a` and performs `handle o` before continuing at an `op` is
`interp handle` — the universal property of the free monad. So `interp_done`
and `interp_op` are the whole of what `interp` means. -/
theorem interp_unique (handle : (o : σ.Op) → m (σ.Ret o)) {α : Type}
    (f : Program σ ε α → m α) (hd : ∀ a, f (.done a) = pure a)
    (ho : ∀ o h k, f (.op o h k) = (do let r ← handle o; f (k r))) :
    f = interp handle := by
  funext p
  induction p with
  | done a => exact hd a
  | op o h k ih => rw [ho]; simp only [interp, ih]

theorem interpIn_done (handle : (o : σ.Op) → σ.kind o ∈ ε → m (σ.Ret o)) {α : Type} (a : α) :
    (Program.done a : Program σ ε α).interpIn handle = pure a := (rfl)

theorem interpIn_op (handle : (o : σ.Op) → σ.kind o ∈ ε → m (σ.Ret o)) {α : Type} (o : σ.Op)
    (h : σ.kind o ∈ ε) (k : σ.Ret o → Program σ ε α) :
    (Program.op o h k).interpIn handle = (do let r ← handle o h; (k r).interpIn handle) := (rfl)

/-- `interpIn`'s universal property, as `interp_unique`. -/
theorem interpIn_unique (handle : (o : σ.Op) → σ.kind o ∈ ε → m (σ.Ret o)) {α : Type}
    (f : Program σ ε α → m α) (hd : ∀ a, f (.done a) = pure a)
    (ho : ∀ o h k, f (.op o h k) = (do let r ← handle o h; f (k r))) :
    f = interpIn handle := by
  funext p
  induction p with
  | done a => exact hd a
  | op o h k ih => rw [ho]; simp only [interpIn, ih]

/-- **`interp` is a monad morphism**: interpreting a sequence is interpreting
its parts in sequence. From the two equations alone. -/
theorem interp_bind [LawfulMonad m] (handle : (o : σ.Op) → m (σ.Ret o)) {α β : Type}
    (p : Program σ ε α) (f : α → Program σ ε β) :
    (p >>= f).interp handle = p.interp handle >>= fun a => (f a).interp handle := by
  rw [bind_eq]
  induction p with
  | done a => rw [done_bind, interp_done, pure_bind]
  | op o h k ih => simp only [op_bind, interp_op, ih, LawfulMonad.bind_assoc]

/-- Interpreting one operation is handling it. -/
theorem interp_perform [LawfulMonad m] (handle : (o : σ.Op) → m (σ.Ret o)) (o : σ.Op)
    (h : σ.kind o ∈ ε) : (perform o h : Program σ ε (σ.Ret o)).interp handle = handle o := by
  rw [perform_eq, interp_op]
  simp only [interp_done, bind_pure]

theorem interp_pure (handle : (o : σ.Op) → m (σ.Ret o)) {α : Type} (a : α) :
    (pure a : Program σ ε α).interp handle = pure a := (rfl)

end interp

theorem run_done (M : Model σ) {α : Type} (a : α) (s : M.State) :
    (Program.done a : Program σ ε α).run M s = (a, s) := (rfl)

theorem run_op (M : Model σ) {α : Type} (o : σ.Op) (h : σ.kind o ∈ ε)
    (k : σ.Ret o → Program σ ε α) (s : M.State) :
    (Program.op o h k).run M s = (k (M.step o s).1).run M (M.step o s).2 := (rfl)

/-- **`run` is the only model semantics**: a function that returns `done`'s
value unchanged and steps the model at each `op` is `run M`. -/
theorem run_unique (M : Model σ) {α : Type} (f : Program σ ε α → M.State → α × M.State)
    (hd : ∀ a s, f (.done a) s = (a, s))
    (ho : ∀ o h k s, f (.op o h k) s = f (k (M.step o s).1) (M.step o s).2) :
    f = run M := by
  funext p
  induction p with
  | done a => funext s; exact hd a s
  | op o h k ih => funext s; rw [ho]; simp only [run, ih]

/-- Weakening does not change what a program does. -/
theorem run_weaken (M : Model σ) {α : Type} (hs : Footprint.Subsumes ε δ)
    (p : Program σ ε α) (s : M.State) : (p.weaken hs).run M s = p.run M s := by
  induction p generalizing s with
  | done _ => rfl
  | op o h k ih => simp [weaken, run, ih]

end Program

end Effects
