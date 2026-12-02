-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.TxnTheory — what the transaction combinator provably does.

THE METHOD. `transact` (in `Orm/Txn.lean`) is written once, over any monad and
any `Backend`. The real runner, `Conn.transaction`, is that function at `IO`
with the SQLite backend. Here it is instantiated at a PURE monad — a state
monad that records every call the combinator makes (`Event`) — with a backend
whose answers are an arbitrary `World`. Every theorem quantifies over the
`World`, so it holds for every way the database could answer: every statement
result, every `BEGIN` and `COMMIT` failure.

Because it is the SAME `transact`, these are theorems about the code that runs,
not about a helper beside it. That is a failure mode this project has recorded
before: two theorems about "refresh the environment per request" that kept
passing when the dispatcher stopped calling the helper. Here, editing
`transact` to commit a failed body breaks `transact_never_commits_failure` —
checked by a hand mutation.

WHAT IS NOT HERE, AND WHY. That the `IO` backend's `commit` actually makes the
writes durable, that `ROLLBACK` actually undoes them, and that the mutex
actually excludes other tasks, are properties of SQLite and of
`Std.BaseMutex` — FFI, outside Lean's logic. They are covered by the
concurrency fixture `txnrace` (a test, against the real library), not by
anything in this file.

No `sorry`; the axiom audit is at the bottom.
-/
public import Orm.Txn
public import Spec
import Std.Data.DTreeMap.Internal.Operations
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm.TxnTheory

-- The proofs below pass one shared list of `StateT` unfoldings to every `simp`
-- call; which of them a given branch needs differs, and pruning per branch
-- would make the proofs harder to read without making them stronger.
set_option linter.unusedSimpArgs false

open Orm Formality

/-! ## The trace model -/

/-- One call the combinator makes on its backend. -/
inductive Event where
  | begin
  | exec (s : Statement)
  | commit
  | rollback

/-- Predicates rather than `DecidableEq`: `Statement` carries `Float`
parameters, so it has no decidable equality, and none is needed. -/
def Event.isCommit : Event → Bool
  | .commit => true
  | _ => false

def Event.isBegin : Event → Bool
  | .begin => true
  | _ => false

def Event.isRollback : Event → Bool
  | .rollback => true
  | _ => false

/-- How the database answers: an arbitrary choice of outcome for `BEGIN`, for
`COMMIT`, and for every statement. The theorems hold for all of them. -/
structure World where
  beginR : Except OrmErr Unit
  commitR : Except OrmErr Unit
  answer : (s : Statement) → Except OrmErr s.Result

/-- The recording monad. -/
abbrev TraceM := StateM (List Event)

/-- A backend that records each call and answers from the `World`. -/
def traceBackend (w : World) : Backend TraceM where
  begin := do modify (· ++ [.begin]); pure w.beginR
  exec s := do modify (· ++ [.exec s]); pure (w.answer s)
  commit := do modify (· ++ [.commit]); pure w.commitR
  rollback := modify (· ++ [.rollback])

/-! ## The body's meaning, independent of any backend -/

/-- What a body evaluates to, given the statements' answers. -/
def Txn.eval (ans : (s : Statement) → Except OrmErr s.Result) :
    Txn ε α → Except (TxnErr ε) α
  | .done a => .ok a
  | .abort e => .error (.aborted e)
  | .step s k =>
      match ans s with
      | .error e => .error (.db e)
      | .ok r => Txn.eval ans (k r)

/-- The statements a body issues, given the answers (stopping at the first
failure, as `interp` does). -/
def Txn.execs (ans : (s : Statement) → Except OrmErr s.Result) :
    Txn ε α → List Event
  | .done _ => []
  | .abort _ => []
  | .step s k =>
      .exec s :: match ans s with
        | .error _ => []
        | .ok r => Txn.execs ans (k r)

/-- A body's statements are statements: the trace of interpreting a body
contains no `begin`, `commit` or `rollback`. -/
theorem execs_only_exec (ans : (s : Statement) → Except OrmErr s.Result) (body : Txn ε α) :
    ∀ e ∈ Txn.execs ans body, ∃ s, e = .exec s := by
  induction body with
  | done a => simp [Txn.execs]
  | abort e => simp [Txn.execs]
  | step s k ih =>
    intro e he
    simp only [Txn.execs, List.mem_cons] at he
    rcases he with h | h
    · exact ⟨s, h⟩
    · split at h
      · simp at h
      · exact ih _ e h

/-- **Interpreting a body against the trace backend**: the result is the
body's `eval`, and the log grows by exactly its statements. -/
theorem interp_trace (w : World) (body : Txn ε α) (log : List Event) :
    (body.interp (traceBackend w)).run log = (Txn.eval w.answer body, log ++ Txn.execs w.answer body) := by
  induction body generalizing log with
  | done a => simp [Txn.interp, Txn.eval, Txn.execs, StateT.run, pure, StateT.pure]
  | abort e => simp [Txn.interp, Txn.eval, Txn.execs, StateT.run, pure, StateT.pure]
  | step s k ih =>
    cases h : w.answer s with
    | error e =>
      simp [Txn.interp, Txn.eval, Txn.execs, traceBackend, h, StateT.run, bind, StateT.bind,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure]
    | ok r =>
      have := ih r (log ++ [Event.exec s])
      simp [Txn.interp, Txn.eval, Txn.execs, traceBackend, h, StateT.run, bind, StateT.bind,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure] at this ⊢
      simpa using this

/-- `interp_trace`, applied form (what `simp` sees inside a `bind`). -/
theorem interp_trace' (w : World) (body : Txn ε α) (log : List Event) :
    body.interp (traceBackend w) log = (Txn.eval w.answer body, log ++ Txn.execs w.answer body) :=
  interp_trace w body log

/-! ## Everything `transact` does, in one statement

The complete observable behaviour of the combinator, for every `World` and
every body: its result and every call it makes, in order. The properties below
are corollaries; this is the theorem a reviewer reads. -/

@[simp] theorem tb_begin (w : World) (log : List Event) :
    (traceBackend w).begin log = (w.beginR, log ++ [.begin]) := rfl
@[simp] theorem tb_commit (w : World) (log : List Event) :
    (traceBackend w).commit log = (w.commitR, log ++ [.commit]) := rfl
@[simp] theorem tb_rollback (w : World) (log : List Event) :
    (traceBackend w).rollback log = ((), log ++ [.rollback]) := rfl

/-- What `transact` returns and records, from an empty log. -/
def expected (w : World) (body : Txn ε α) : Except (TxnErr ε) α × List Event :=
  match w.beginR with
  | .error e => (.error (.db e), [.begin])
  | .ok () =>
    match Txn.eval w.answer body with
    | .error e => (.error e, [.begin] ++ Txn.execs w.answer body ++ [.rollback])
    | .ok a =>
      match w.commitR with
      | .ok () => (.ok a, [.begin] ++ Txn.execs w.answer body ++ [.commit])
      | .error e => (.error (.db e), [.begin] ++ Txn.execs w.answer body ++ [.commit, .rollback])

theorem transact_trace (w : World) (body : Txn ε α) :
    (transact (traceBackend w) body).run [] = expected w body := by
  unfold expected
  cases hb : w.beginR with
  | error e =>
    simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb]
  | ok u =>
    cases he : Txn.eval w.answer body with
    | error e =>
      simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb, interp_trace', he]
    | ok a =>
      cases hc : w.commitR with
      | error e =>
        simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb, interp_trace', he, hc]
      | ok v =>
        simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb, interp_trace', he, hc]

/-! ## Property 1 — a body that did not finish is never committed -/

/-- A transaction runner, over the trace monad. Polymorphic in the body's
types, as `transact` is. -/
abbrev Runner := ∀ {ε α : Type}, Backend TraceM → Txn ε α → TraceM (Except (TxnErr ε) α)

/-- A body's statements contain no `commit`. -/
theorem execs_no_commit (ans : (s : Statement) → Except OrmErr s.Result) (body : Txn ε α) :
    (Txn.execs ans body).any Event.isCommit = false := by
  rw [List.any_eq_false]
  intro e he
  obtain ⟨s, rfl⟩ := execs_only_exec ans body e he
  simp [Event.isCommit]

/-- A body's statements contain no `begin`. -/
theorem execs_no_begin (ans : (s : Statement) → Except OrmErr s.Result) (body : Txn ε α) :
    (Txn.execs ans body).countP Event.isBegin = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  obtain ⟨s, rfl⟩ := execs_only_exec ans body e he
  simp [Event.isBegin]

/-- **The property**: whenever the body fails — it aborted, or one of its
statements failed — the runner never issues `COMMIT`. Quantified over every
`World`, so over every way the database could answer. -/
def NeverCommitsFailure (run : Runner) : Prop :=
  ∀ (ε α : Type) (w : World) (body : Txn ε α) (e : TxnErr ε),
    Txn.eval w.answer body = .error e →
      ((run (traceBackend w) body).run []).2.any Event.isCommit = false

theorem transact_never_commits_failure : NeverCommitsFailure (fun b body => transact b body) := by
  intro ε α w body e he
  show ((transact (traceBackend w) body).run []).2.any Event.isCommit = false
  rw [transact_trace]
  unfold expected
  cases w.beginR with
  | error _ => rfl
  | ok _ =>
    rw [he]
    simp [execs_no_commit, Event.isCommit]

/-- **The plausible wrong runner.** Begin, run the body, commit, return what
the body returned. Its author's reasoning: "if the body failed, it already
reported the failure; committing the statements that DID succeed keeps partial
progress." That is precisely a non-atomic transaction, and it is what a
refactor that "simplifies the error handling" produces. -/
def commitAnyway [Monad m] (b : Backend m) (body : Txn ε α) : m (Except (TxnErr ε) α) := do
  match ← b.begin with
  | .error e => pure (.error (.db e))
  | .ok () =>
    let r ← body.interp b
    let _ ← b.commit
    pure r

/-- A world in which everything succeeds — the database is not the problem.
The counterexamples below need no more than this, which is the point: the
wrong runners are wrong when NOTHING else goes wrong. -/
def okWorld : World where
  beginR := .ok ()
  commitR := .ok ()
  answer := fun _ => .error .noRows

def neverCommitsFailureSpec : Spec Runner where
  prop := NeverCommitsFailure
  impl := fun b body => transact b body
  satisfies := transact_never_commits_failure
  counter := fun b body => commitAnyway b body
  rejects := by
    intro h
    have := h Unit Unit okWorld (.abort ()) (.aborted ()) rfl
    exact absurd this (by decide)

/-! ## Property 2 — every transaction that began is closed

Measured, not assumed: a failed `COMMIT` leaves the transaction OPEN
(`research/txn-probe.out` M2). A runner that reports the commit failure and
stops leaves the shared connection inside a transaction, and every later
statement from every request silently joins it — the M1 corruption again, from
a different direction. -/

/-- Did `COMMIT` succeed in this world? -/
def World.commitOk (w : World) : Bool :=
  match w.commitR with
  | .ok _ => true
  | .error _ => false

/-- A log ends a transaction properly: its last call is a `ROLLBACK`, or a
`COMMIT` that succeeded. -/
def closes (commitOk : Bool) (log : List Event) : Bool :=
  match log.getLast? with
  | some .rollback => true
  | some .commit => commitOk
  | _ => false

theorem getLast?_cons_append_single (x : Event) (l : List Event) (y : Event) :
    (x :: (l ++ [y])).getLast? = some y := by
  rw [← List.cons_append, List.getLast?_concat]

theorem getLast?_cons_append_pair (x : Event) (l : List Event) (y z : Event) :
    (x :: (l ++ [y, z])).getLast? = some z := by
  rw [show [y, z] = [y] ++ [z] from rfl, ← List.append_assoc, ← List.cons_append,
    List.getLast?_concat]

/-- **The property**: if `BEGIN` succeeded, the runner's last call is either a
`ROLLBACK`, or a `COMMIT` that succeeded. -/
def AlwaysCloses (run : Runner) : Prop :=
  ∀ (ε α : Type) (w : World) (body : Txn ε α),
    w.beginR = .ok () → closes w.commitOk ((run (traceBackend w) body).run []).2 = true

theorem transact_always_closes : AlwaysCloses (fun b body => transact b body) := by
  intro ε α w body hb
  show closes w.commitOk ((transact (traceBackend w) body).run []).2 = true
  rw [transact_trace]
  unfold expected
  rw [hb]
  cases Txn.eval w.answer body with
  | error _ => simp [closes, getLast?_cons_append_single]
  | ok _ =>
    cases hc : w.commitR with
    | ok _ => simp [closes, getLast?_cons_append_single, World.commitOk, hc]
    | error _ => simp [closes, getLast?_cons_append_pair]

/-- **The plausible wrong runner**: `transact` without the rollback after a
failed commit. Its author's reasoning is SQLite's own documentation for most
errors — "the transaction is rolled back automatically" — which is false for
the one error a busy server sees most: `SQLITE_BUSY` at `COMMIT` leaves it
open. A runner that issues `ROLLBACK` and reports the failure gets this right;
this is the version that forgets. -/
def noRollbackOnFailedCommit [Monad m] (b : Backend m) (body : Txn ε α) :
    m (Except (TxnErr ε) α) := do
  match ← b.begin with
  | .error e => pure (.error (.db e))
  | .ok () =>
    match ← body.interp b with
    | .error e => b.rollback; pure (.error e)
    | .ok a =>
      match ← b.commit with
      | .ok () => pure (.ok a)
      | .error e => pure (.error (.db e))

def busyAtCommit : World where
  beginR := .ok ()
  commitR := .error (.busy "database is locked")
  answer := fun _ => .error .noRows

def alwaysClosesSpec : Spec Runner where
  prop := AlwaysCloses
  impl := fun b body => transact b body
  satisfies := transact_always_closes
  counter := fun b body => noRollbackOnFailedCommit b body
  rejects := by
    intro h
    have := h Unit Unit busyAtCommit (.done ()) rfl
    exact absurd this (by decide)

/-! ## The result, exactly -/

/-- `transact` succeeds with `a` exactly when `BEGIN` succeeded, the body
finished with `a`, and `COMMIT` succeeded. In particular a successful result
is never reported for a commit that failed. -/
theorem transact_ok_iff (w : World) (body : Txn ε α) (a : α) :
    ((transact (traceBackend w) body).run []).1 = .ok a ↔
      w.beginR = .ok () ∧ Txn.eval w.answer body = .ok a ∧ w.commitR = .ok () := by
  rw [transact_trace]
  unfold expected
  cases hb : w.beginR <;> simp
  cases he : Txn.eval w.answer body <;> simp
  cases hc : w.commitR <;> simp

/-! ## Property 3 — retry is bounded, and only for `busy` -/

/-- A retrying runner, by its retry budget. -/
abbrev RetryRunner := Nat → Runner

/-- How many transactions a run began. -/
def begins (log : List Event) : Nat := log.countP Event.isBegin

theorem begins_append (a b : List Event) : begins (a ++ b) = begins a + begins b := by
  simp [begins, List.countP_append]

/-- `transact` from any starting log appends exactly what it appends from the
empty one. -/
theorem transact_run_log (w : World) (body : Txn ε α) (log : List Event) :
    (transact (traceBackend w) body).run log =
      ((expected w body).1, log ++ (expected w body).2) := by
  unfold expected
  cases hb : w.beginR with
  | error e => simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb]
  | ok u =>
    cases he : Txn.eval w.answer body with
    | error e =>
      simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb, interp_trace', he]
    | ok a =>
      cases hc : w.commitR <;>
        simp [transact, StateT.run, bind, StateT.bind, pure, StateT.pure, hb, interp_trace', he, hc]

/-- One attempt begins exactly one transaction. -/
theorem expected_begins (w : World) (body : Txn ε α) : begins (expected w body).2 = 1 := by
  unfold expected begins
  cases w.beginR with
  | error _ => simp [Event.isBegin]
  | ok _ =>
    cases Txn.eval w.answer body with
    | error _ => simp [List.countP_cons, List.countP_append, execs_no_begin, Event.isBegin]
    | ok _ =>
      cases w.commitR <;>
        simp [List.countP_cons, List.countP_append, execs_no_begin, Event.isBegin]

/-- **The property**: an attempt whose outcome is not `busy` is not repeated —
a run whose first attempt failed for any other reason begins exactly one
transaction. -/
def RetriesOnlyBusy (run : RetryRunner) : Prop :=
  ∀ (n : Nat) (ε α : Type) (w : World) (body : Txn ε α) (e : TxnErr ε),
    (expected w body).1 = .error e → e.retryable = false →
      begins ((run n (traceBackend w) body).run []).2 = 1

theorem transactRetrying_only_busy :
    RetriesOnlyBusy (fun n => fun b body => transactRetrying b n body) := by
  intro n ε α w body e he hr
  show begins ((transactRetrying (traceBackend w) n body).run []).2 = 1
  cases n with
  | zero =>
    unfold transactRetrying
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure] at *
    have := transact_run_log w body []
    simp [StateT.run] at this
    rw [this, he]
    simp [expected_begins]
  | succ k =>
    unfold transactRetrying
    have := transact_run_log w body []
    simp [StateT.run] at this
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure, this, he, hr, expected_begins]

/-- **The plausible wrong runner**: retry on ANY failure. "Transient errors
happen; retry a few times" is the common reflex, and it re-runs a body that
ABORTED — which decided, on the data it read, that the write must not happen
(`.tooMany`). The retry asks the same question again on purpose, and burns a
transaction and a lock hold per attempt on an outcome that cannot change. -/
def retryAnything [Monad m] (b : Backend m) : Nat → Txn ε α → m (Except (TxnErr ε) α)
  | 0, body => transact b body
  | n + 1, body => do
    match ← transact b body with
    | .ok a => pure (.ok a)
    | .error _ => retryAnything b n body

def retriesOnlyBusySpec : Spec RetryRunner where
  prop := RetriesOnlyBusy
  impl := fun n => fun b body => transactRetrying b n body
  satisfies := transactRetrying_only_busy
  counter := fun n => fun b body => retryAnything b n body
  rejects := by
    intro h
    have := h 1 Unit Unit okWorld (.abort ()) (.aborted ()) rfl rfl
    exact absurd this (by decide)

/-- **Retry is bounded.** However the database answers, a run with budget `n`
begins at most `n + 1` transactions. -/
theorem transactRetrying_bounded (w : World) (body : Txn ε α) :
    ∀ (n : Nat) (log : List Event),
      begins ((transactRetrying (traceBackend w) n body).run log).2 ≤ begins log + n + 1 := by
  intro n
  induction n with
  | zero =>
    intro log
    have ht := transact_run_log w body log
    simp only [transactRetrying, ht, begins_append, expected_begins]
    omega
  | succ k ih =>
    intro log
    have ht := transact_run_log w body log
    cases h : (expected w body).1 with
    | ok a =>
      have hstep : ((transactRetrying (traceBackend w) (k + 1) body).run log).2 =
          log ++ (expected w body).2 := by
        simp [transactRetrying, StateT.run, bind, StateT.bind, pure, StateT.pure] at ht ⊢
        simp [ht, h]; rfl
      rw [hstep, begins_append, expected_begins]; omega
    | error e =>
      cases hr : e.retryable with
      | false =>
        have hstep : ((transactRetrying (traceBackend w) (k + 1) body).run log).2 =
            log ++ (expected w body).2 := by
          simp [transactRetrying, StateT.run, bind, StateT.bind, pure, StateT.pure] at ht ⊢
          simp [ht, h, hr]; rfl
        rw [hstep, begins_append, expected_begins]; omega
      | true =>
        have hstep : (transactRetrying (traceBackend w) (k + 1) body).run log =
            (transactRetrying (traceBackend w) k body).run (log ++ (expected w body).2) := by
          simp [transactRetrying, StateT.run, bind, StateT.bind] at ht ⊢
          simp [ht, h, hr]
        rw [hstep]
        have := ih (log ++ (expected w body).2)
        rw [begins_append, expected_begins] at this
        omega

end Orm.TxnTheory

/-! ## Axiom audit — expected: `propext`, `Quot.sound` at most; never `sorryAx`.

Checked by an axiom audit that reads every body at the private level.
The `#print axioms` lines that stood here were removed when this file became a
`module`: inside a module `#print axioms` rests on Lean's exported
axiom summary for imported declarations, and no verdict may. -/
