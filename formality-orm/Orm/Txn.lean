-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Txn — a transaction body is a VALUE that can only talk to the database.

THE BUG THIS EXISTS FOR is not a missing `BEGIN`. It is doing something
IRREVERSIBLE inside a transaction — copying an object in S3, sending an email,
calling a payment API — and then rolling the database back while the side effect
stands. A photo upload in a marketplace app has exactly that shape: count the
photos, copy the upload in S3, insert the row, delete the staging object. Wrap
that in `BEGIN … COMMIT` naively and a rollback leaves an S3 object no row
points at, or (worse, with a retry) copies it twice.

THE DESIGN. `Txn ε α` is a program, as data:

    | done  (a : α)                              -- finished with a value
    | abort (e : ε)                              -- the body decided "no"
    | step  (s : Statement) (k : s.Result → Txn ε α)  -- run a statement, continue

The ONLY effectful constructor is `step`, and it takes a `Statement` — a closed
inductive of typed SELECT/INSERT/UPDATE/DELETE (`Orm/Statement.lean`). The
continuation `k` is a pure Lean function. There is no constructor that takes an
`IO` action, so there is no way to put one in a body: an S3 call inside a
transaction is a TYPE ERROR, not a code-review finding.
`OrmExample/NegativeTxn.lean` pins the exact message.

WHY A DEDICATED TYPE AND NOT THE EFFECTS LAYER'S `Eff [.db] α`. `Eff` was the
obvious candidate and was rejected for three concrete reasons:

  1. **It cannot say WHICH database.** `Eff [.db]` would admit a statement
     against any connection the body closes over — a second `Conn`, opened
     elsewhere, whose writes are outside this transaction. A `Txn` names no
     connection at all: the runner supplies the one that holds the transaction,
     so a write escaping it is not representable.
  2. **It has an exported forging primitive.** `Eff.unsafeAssume` wraps any
     `IO` (by design — see its docstring); `Txn` has no analogue.
  3. **It is a shallow embedding over `IO`, so nothing can be proved about what
     a body DOES.** A `Txn` is data, so the transaction combinator below is
     written once over an abstract `Backend` and its theorems
     (`Orm/TxnTheory.lean`) are about the very function the real runner calls.

What `Eff` gets right and `Txn` copies: the private-constructor idea is the
same idea, carried further — here there is no constructor to hide.

WHY THE BODY CANNOT AWAIT, AND WHY THAT IS A FEATURE. A `Txn` has no way to
wait for anything but its own statements. So the runner executes a whole
transaction as ONE blocking unit while holding the connection's lock
(`Orm/Run.lean`). That is what makes a single shared connection correct: no
other request's statement can land inside this transaction, which is the
corruption `research/txn-probe.out` M1 measured (request B's write rolled back
by request A's ROLLBACK). If a body could await, the lock would be held across
the await and every other request would stall behind an S3 round trip.

THE PATTERN THIS FORCES, and its honest consequence. External effects go
OUTSIDE: do the irreversible thing before or after, never during.

    let copied ← s3Copy …                 -- before: may need a compensation
    match ← conn.transaction (recordPhotoTxn …) with
    | .ok id => s3Delete staging          -- after: may fail; the DB is committed
    | .error (.aborted .tooMany) => s3Delete copied   -- the compensation

What happens when an effect AFTER a commit fails is not something a transaction
can fix — the database is committed and the effect did not happen. The three
honest answers are (a) make the effect retryable and idempotent, (b) record the
intent in the same transaction (an outbox row) and have a worker perform it, or
(c) accept and log it when the failure is harmless (an orphaned staging
object). Each operation decides which of the three it uses, in the open; this
type forces the question to be asked, which is all a type can do.

TheoDD-comment-required: made unrepresentable — `Txn`'s only effectful
constructor takes a `Statement`, so an `IO` action cannot inhabit a transaction
body: the defect (an irreversible effect inside a rollback's scope) has no
inhabitant rather than being ruled out by a theorem.
-/
public import Orm.Statement
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-- A transaction body: a program that performs typed statements and finishes
with a value of type `α` or aborts with a domain reason of type `ε`. -/
inductive Txn (ε : Type) (α : Type) : Type where
  /-- Finished: commit, and return `a`. -/
  | done (a : α)
  /-- The body decided not to proceed: roll back, and report `e`. This is the
  "the listing already has twelve photos" outcome — a decision, not a failure. -/
  | abort (e : ε)
  /-- Run `s`, then continue with its result. -/
  | step (s : Statement) (k : s.Result → Txn ε α)

namespace Txn

/-- Sequencing. Structural recursion through the continuation. -/
def bind : Txn ε α → (α → Txn ε β) → Txn ε β
  | done a, f => f a
  | abort e, _ => abort e
  | step s k, f => step s (fun r => bind (k r) f)

instance : Monad (Txn ε) where
  pure := done
  bind := bind

/-! ## The statements, as body operations

Each is `step s done`: issue the statement, finish with its result. The result
type is `Statement.Result s`, which reduces to the type written in the signature —
so `select` returns rows already decoded to `s.RowT`, exactly as `Conn.select`
does. -/

/-- A typed SELECT inside the transaction. -/
def select {t : Table} (s : Select t) : Txn ε (Array s.RowT) := step (.select s) done

/-- A typed INSERT. -/
def insert {t : Table} (i : Insert t) : Txn ε Unit := step (.insert i) done

/-- A typed INSERT returning column `r` of the new row (usually its id). -/
def insertReturning {t : Table} (i : Insert t) (r : ColRef t) : Txn ε r.asType :=
  step (.insertReturning i r) done

/-- A typed INSERT that writes nothing when a row with the same values in the
declared UNIQUE index `u` exists. `some v` (column `r` of the new row) when it
wrote; `none` when the existing row won. -/
def insertUnlessConflict {t : Table} (i : Insert t) (u : UniqueRef t)
    (r : ColRef t) : Txn ε (Option r.asType) :=
  step (.insertUnlessConflict i u r) done

/-- A typed UPDATE; yields the number of rows changed. -/
def update {t : Table} (u : Update t) : Txn ε Nat := step (.update u) done

/-- A typed DELETE; yields the number of rows deleted. -/
def delete {t : Table} (d : Delete t) : Txn ε Nat := step (.delete d) done

/-- The first row of a SELECT, or `none`. -/
def selectFirst {t : Table} (s : Select t) : Txn ε (Option s.RowT) := do
  let rows ← select s
  return rows[0]?

/-- Abort with a domain reason: roll back and report `e`. -/
def fail (e : ε) : Txn ε α := abort e

/-- The statements a body issues, in order, when every statement's result is
supplied by `answer`. A pure function of the body — what a reviewer, or a
theorem, reads instead of running it. -/
def trace (answer : (s : Statement) → s.Result) : Txn ε α → List Statement
  | done _ => []
  | abort _ => []
  | step s k => s :: trace answer (k (answer s))

/-- What a body finishes with when every statement's result is supplied by
`answer` — `trace`'s companion. A refinement assumption ("SQLite answers these
SELECTs as the model says") is a statement about `value`. -/
def value (answer : (s : Statement) → s.Result) : Txn ε α → Except ε α
  | done a => .ok a
  | abort e => .error e
  | step s k => value answer (k (answer s))

/-- Relabel the abort reason. Same statements, same results. -/
def mapError (f : ε → ε') : Txn ε α → Txn ε' α
  | done a => done a
  | abort e => abort (f e)
  | step s k => step s (fun r => mapError f (k r))

theorem trace_bind (answer : (s : Statement) → s.Result) (t : Txn ε α) (f : α → Txn ε β) :
    trace answer (bind t f) =
      trace answer t ++ (match value answer t with
        | .ok a => trace answer (f a)
        | .error _ => []) := by
  induction t with
  | done a => rfl
  | abort e => rfl
  | step s k ih => simp only [bind, trace, value, ih, List.cons_append]

theorem value_bind (answer : (s : Statement) → s.Result) (t : Txn ε α) (f : α → Txn ε β) :
    value answer (bind t f) =
      (match value answer t with
        | .ok a => value answer (f a)
        | .error e => .error e) := by
  induction t with
  | done a => rfl
  | abort e => rfl
  | step s k ih => simp only [bind, value, ih]

/-- **A sequence that answered, answered at both halves** — the first half's
value is found, not named: a proof that steps through a `bind` this way does
not restate the first half's arguments, so it is not broken by a change to
them that it says nothing about. -/
theorem value_bind_ok {answer : (s : Statement) → s.Result} {t : Txn ε α} {f : α → Txn ε β} {v : β}
    (h : value answer (bind t f) = .ok v) : ∃ a, value answer t = .ok a ∧ value answer (f a) = .ok v := by
  rw [value_bind] at h
  cases ht : value answer t with
  | error e => rw [ht] at h; cases h
  | ok a => rw [ht] at h; exact ⟨a, rfl, h⟩

@[simp] theorem trace_mapError (answer : (s : Statement) → s.Result) (f : ε → ε') (t : Txn ε α) :
    trace answer (mapError f t) = trace answer t := by
  induction t with
  | done a => rfl
  | abort e => rfl
  | step s k ih => simp only [mapError, trace, ih]

/-- Mapping the abort reason by the identity is the body itself — what lets a
fact proved of `r.toTxn.mapError f` (an `Orm.Reads` lifted into a caller's
error type) be read back about `r.toTxn`, a typed handler's persistence. -/
@[simp] theorem mapError_id (t : Txn ε α) : mapError id t = t := by
  induction t with
  | done a => rfl
  | abort e => rfl
  | step s k ih => simp only [mapError, ih]

@[simp] theorem value_mapError (answer : (s : Statement) → s.Result) (f : ε → ε') (t : Txn ε α) :
    value answer (mapError f t) = (value answer t).mapError f := by
  induction t with
  | done a => rfl
  | abort e => rfl
  | step s k ih => simp only [mapError, value, ih]

/-! ## Read-only bodies

**A body that writes nothing, on any path**: every statement it can issue,
whatever the database answers, is one whose `Statement.writes` is `false` — a
SELECT. Stated over the body's STRUCTURE (every continuation, for every result)
rather than over `trace`, so it needs no answer function to be inhabited and
cannot hold vacuously; `ReadOnly.trace` is the statement in terms of `trace`.

What it is for: RFC 9110 §9.2.1's "safe" request performs no state change on
the origin server, and a database row is origin state. `Conn.read` runs only a
body carrying this proof, so a handler that resolves something through it
cannot INSERT on the way — an account lookup, a page render.

**`writes`, not `Statement.mutation`.** `Orm.Statement.mutation` (`Orm.Cost`)
weighs an INSERT 0 — it measures *append-only*, and an append is not a read.
`Bounded mutation 0` therefore admits an INSERT; `ReadOnly` does not
(`ReadOnly.not_insert`). An effects layer's design pass named this trap when it
classified database operations as observing or changing.

This is the proof-carrying form of a read. The typed form — a body language
with only a `select` constructor, `Orm.Reads` — is the refinement, and is in
this package: its `toTxn` is `ReadOnly` by a one-line induction, so the two
compose rather than compete. -/

/-- Every statement this body can issue, on every path, writes nothing. -/
inductive ReadOnly : Txn ε α → Prop where
  | done (a : α) : ReadOnly (done a)
  | abort (e : ε) : ReadOnly (abort e)
  | step (s : Statement) (k : s.Result → Txn ε α) :
      s.writes = false → (∀ r, ReadOnly (k r)) → ReadOnly (step s k)

namespace ReadOnly

/-- **The meaning in terms of `trace`**: for every answer the database could
give, every statement the body issues writes nothing. -/
theorem trace {t : Txn ε α} (h : ReadOnly t) (answer : (s : Statement) → s.Result) :
    ∀ s ∈ Txn.trace answer t, s.writes = false := by
  induction h with
  | done => intro s hs; cases hs
  | abort => intro s hs; cases hs
  | step s k hs _ ih =>
    intro s' hs'
    simp only [Txn.trace, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · exact hs
    · exact ih _ s' hs'

theorem bind {t : Txn ε α} {f : α → Txn ε β} (ht : ReadOnly t) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (Txn.bind t f) := by
  induction ht with
  | done a => exact hf a
  | abort e => exact .abort e
  | step s k hs _ ih => exact .step s _ hs (fun r => ih r hf)

/-- `bind` as `do`-notation writes it. -/
theorem bindM {t : Txn ε α} {f : α → Txn ε β} (ht : ReadOnly t) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (t >>= f) :=
  bind ht hf

theorem select {t : Table} (s : Select t) : ReadOnly (Txn.select (ε := ε) s) :=
  .step _ _ rfl (fun _ => .done _)

theorem selectFirst {t : Table} (s : Select t) : ReadOnly (Txn.selectFirst (ε := ε) s) :=
  bind (select s) (fun _ => .done _)

/-- **A body that begins with a write is not read-only** — what every
counter-implementation's refutation reduces to. -/
theorem not_of_head {s : Statement} {k : s.Result → Txn ε α} (h : s.writes = true) :
    ¬ ReadOnly (Txn.step s k) := by
  intro hr
  cases hr with
  | step _ _ hs _ => rw [hs] at h; cases h

/-- An INSERT is not a read, though `Statement.mutation` weighs it 0. -/
theorem not_insert {t : Table} {i : Insert t} {k : Unit → Txn ε α} :
    ¬ ReadOnly (Txn.step (.insert i) k) :=
  not_of_head rfl

/-- Nor is an INSERT that may write nothing: whether it writes is the
database's answer, and `ReadOnly` is about every answer. -/
theorem not_insertUnlessConflict {t : Table} {i : Insert t} {u : UniqueRef t} {r : ColRef t}
    {k : Option r.asType → Txn ε α} :
    ¬ ReadOnly (Txn.step (.insertUnlessConflict i u r) k) :=
  not_of_head rfl

/-- **`read_only`: discharge `Txn.ReadOnly` for a body written in `do`
notation**, by its structure — each `bind` split into its two halves, each
`match`/`if` into its branches, each SELECT by `select`/`selectFirst`, each
`pure`/`fail` by `done`/`abort`. It proves nothing a reader could not by hand;
it exists because the hand proof follows the body's shape line by line and
breaks on every edit to it. A body that issues a write leaves a goal
`ReadOnly (step (.insert …) …)` this tactic cannot close, so the failure names
the statement. -/
macro "read_only" : tactic => `(tactic| repeat (first
  | exact Txn.ReadOnly.done _
  | exact Txn.ReadOnly.abort _
  | exact Txn.ReadOnly.select _
  | exact Txn.ReadOnly.selectFirst _
  | refine Txn.ReadOnly.bindM ?_ ?_
  | intro _
  | split))

end ReadOnly

end Txn

/-! ## Running a body: the one combinator, over an abstract backend

`transact` is written ONCE, over any monad and any `Backend`. The real runner
(`Conn.transaction`, `Orm/Run.lean`) is `transact` instantiated at `IO` with
the SQLite backend; `Orm/TxnTheory.lean` instantiates it at a pure trace monad
and proves what it does. Same function, so the theorems are about the code that
runs — not about a helper the runner happens to call. That distinction is the
lesson CLAUDE.md records about "the dispatcher refreshes the environment": a
theorem about a helper says nothing about whether the helper is used. -/

/-- Why a transaction did not commit. -/
inductive TxnErr (ε : Type) where
  /-- The body chose to abort, with its own reason. Rolled back. -/
  | aborted (e : ε)
  /-- The database failed — at `BEGIN`, in a statement, or at `COMMIT`. Rolled
  back (or never begun). -/
  | db (e : OrmErr)
deriving Repr

/-- What the combinator needs from a database connection. Every operation
returns its failure as a VALUE; the SQLite backend catches inside each one, so
nothing can throw past `transact` and leave a transaction open. -/
structure Backend (m : Type → Type) where
  /-- Open a write transaction (`BEGIN IMMEDIATE`). -/
  begin : m (Except OrmErr Unit)
  /-- Run one statement inside it. -/
  exec : (s : Statement) → m (Except OrmErr s.Result)
  /-- Commit. -/
  commit : m (Except OrmErr Unit)
  /-- Roll back. Its own failure is not reported (see `transact`). -/
  rollback : m Unit

/-- Interpret a body against a backend, stopping at the first failed
statement or `abort`. Does not begin, commit or roll back — `transact` does. -/
def Txn.interp [Monad m] (b : Backend m) : Txn ε α → m (Except (TxnErr ε) α)
  | .done a => pure (.ok a)
  | .abort e => pure (.error (.aborted e))
  | .step s k => do
      match ← b.exec s with
      | .error e => pure (.error (.db e))
      | .ok r => Txn.interp b (k r)

/--
Run `body` as one transaction: `BEGIN`; the body; `COMMIT` if it finished,
`ROLLBACK` if it aborted or a statement failed.

Two details are load-bearing, and both were MEASURED (`research/txn-probe.out`):

  * **A failed `COMMIT` leaves the transaction OPEN** (M2: "a: still in its txn
    after the failed COMMIT? = true"). So a commit failure is followed by an
    explicit `ROLLBACK`. Without it the connection stays inside a transaction
    and EVERY later statement on it — from any request — silently joins it.
    `Orm.TxnTheory.transact_closes` states that every path that began ends in a
    successful commit or a rollback; the `Spec` there has the
    no-rollback-after-failed-commit runner as its counterexample.
  * **The rollback's own failure is not reported.** The error worth returning is
    the one that caused the rollback. A rollback that fails leaves SQLite to roll
    back at the next `BEGIN` or on close; that is SQLite's guarantee, an FFI
    axiom, stated rather than proved.
-/
def transact [Monad m] (b : Backend m) (body : Txn ε α) : m (Except (TxnErr ε) α) := do
  match ← b.begin with
  | .error e => pure (.error (.db e))
  | .ok () =>
    match ← body.interp b with
    | .error e =>
        b.rollback
        pure (.error e)
    | .ok a =>
        match ← b.commit with
        | .ok () => pure (.ok a)
        | .error e =>
            b.rollback
            pure (.error (.db e))

/-- Is this outcome worth re-running the body for? Only `busy`: another
connection held the write lock past the busy timeout, so nothing this body did
was the problem. A constraint violation, a domain abort or any other failure
would happen again. -/
def TxnErr.retryable : TxnErr ε → Bool
  | .db (.busy _) => true
  | _ => false

/--
`transact`, re-run up to `retries` more times while the outcome is `busy`.

**Retrying is safe here BY CONSTRUCTION, and that is the property worth having.**
Re-running a transaction body is safe exactly when the body has no effects
outside the database — because the rollback undoes everything else it did. A
body that had sent an email would send it twice. A `Txn` cannot send an email
(the header), so every body this function can be handed is one that is safe to
re-run. Nothing has to be remembered at the call site; the type has already
decided.

`retries` is a parameter with no default: how long a request should keep
trying against a contended database is the operator's call (`Orm.ConnConfig`).
-/
def transactRetrying [Monad m] (b : Backend m) : Nat → Txn ε α → m (Except (TxnErr ε) α)
  | 0, body => transact b body
  | n + 1, body => do
    match ← transact b body with
    | .ok a => pure (.ok a)
    | .error e => if e.retryable then transactRetrying b n body else pure (.error e)

end Orm
