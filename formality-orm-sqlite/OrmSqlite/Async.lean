-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmSqlite.Async — the same capability record, in `ContextAsync`.

This step was expected to be "mechanical". It very nearly is, but not entirely,
and the two places it is not are worth stating because they are exactly the
places a naive port would go wrong.

WHAT IS MECHANICAL
Every `AsyncConn` operation is the `Conn` operation wrapped in
`liftM (m := Async) (spawnBlocking ...)`, exactly as the web framework's
database bridge does it.
That part is a find-and-replace. (It was once a record restating `Conn`'s
fields; see `AsyncConn` for why it is a wrapper now.)

WHAT IS NOT (1): the dependent result type survives the monad change.
`select`'s result type is `Except OrmErr (Array s.RowT)` where `s` is the
function's OWN argument. Restating that in `ContextAsync` means writing

    select : {t : Table} -> (s : Select t) -> ContextAsync (Except OrmErr (Array s.RowT))

with `s` still named in the binder. `ContextAsync` is a `ReaderT` over `Async`,
so this is a dependent function returning a monadic value — fine, but it does
mean `AsyncConn` cannot be produced from `Conn` by a generic
`{m : Type -> Type} -> Conn m` abstraction without making `Conn` itself take the
monad as a parameter. We chose duplication over parameterising `Conn`, because
parameterising it would change `Conn`'s type and break `OrmSqliteExample/Negative.lean`'s
`#guard_msgs` output (the error messages name `Conn` and `IO` literally).

WHAT IS NOT (2): `spawnBlocking` swallows the `Except` layer, not the errors.
`spawnBlocking : IO α -> Async α` uses `act.toBaseIO` internally, so a THROWN
`IO.Error` inside the blocking action would be re-thrown on the `Async` side
rather than becoming an `OrmErr` value. The bodies below therefore keep their
`try/catch` INSIDE the `IO` action (as `OrmSqlite.Run` already does), so the value
handed to `spawnBlocking` is already an `Except OrmErr _` and nothing can throw
across the boundary. Moving the `try` outside the `spawnBlocking` would compile
and would be wrong.

`AsyncConn` wraps a `Conn`, so both APIs share one handle and one lock.
-/
public import OrmSqlite.Run
public import Std.Async.ContextAsync
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `OrmSqlite.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

open SQLite Std.Async

/-- Run a blocking `IO` action on a dedicated task so it does not occupy the
libuv pool. The web framework's async layer has the same function; it is
restated here so this package depends on nothing above it. The two definitions
are identical, so a caller that has both can use either. -/
def spawnBlocking (act : IO α) : Async α :=
  Async.ofPromise do
    let p ← IO.Promise.new
    let _ ← IO.asTask (prio := Task.Priority.dedicated) do
      p.resolve (← act.toBaseIO)
    pure p

/-- Lift a blocking `IO` action into `ContextAsync`, the shape the web
framework's database access has. -/
@[inline] def blocking (act : IO α) : ContextAsync α :=
  liftM (m := Async) (spawnBlocking act)

/--
The database capability, in `ContextAsync`: a `Conn` whose operations each run
on a dedicated blocking task.

**A wrapper around `Conn`, no longer a record of functions** (2026-10-11). The
record restated `Conn`'s fields, which was harmless while every field was
indexed by a `Table` (a value). `transaction` is polymorphic in the body's
result and abort types, and a structure field quantifying over `Type` puts the
structure in `Type 1` — which would push every app's `Env`, which holds one,
out of `Type`, where the web framework's environment type requires it. So the
operations are functions on the wrapper instead, and there is exactly one
`Conn` underneath: one lock, one place where SQL meets SQLite.
-/
structure AsyncConn where
  /-- The synchronous connection every operation runs on. -/
  conn : Conn

/-- Lift a synchronous `Conn` to an `AsyncConn`. -/
def Conn.toAsync (c : Conn) : AsyncConn := ⟨c⟩

namespace AsyncConn

/-- Run a SELECT; rows come back already decoded to `s.RowT`. -/
def select (c : AsyncConn) {t : Table} (s : Select t) :
    ContextAsync (Except OrmErr (Array s.RowT)) := blocking (c.conn.select s)

/-- Run an INSERT. -/
def insert (c : AsyncConn) {t : Table} (i : Insert t) : ContextAsync (Except OrmErr Unit) :=
  blocking (c.conn.insert i)

/-- Run an INSERT returning column `r` of the new row. -/
def insertReturning (c : AsyncConn) {t : Table} (i : Insert t) (r : ColRef t) :
    ContextAsync (Except OrmErr r.asType) := blocking (c.conn.insertReturning i r)

/-- Run an INSERT unless the declared UNIQUE index `u` already has the row. -/
def insertUnlessConflict (c : AsyncConn) {t : Table} (i : Insert t) (u : UniqueRef t)
    (r : ColRef t) : ContextAsync (Except OrmErr (Option r.asType)) :=
  blocking (c.conn.insertUnlessConflict i u r)

/-- Run an UPDATE. -/
def update (c : AsyncConn) {t : Table} (u : Update t) : ContextAsync (Except OrmErr Unit) :=
  blocking (c.conn.update u)

/-- Run a DELETE. -/
def delete (c : AsyncConn) {t : Table} (d : Delete t) : ContextAsync (Except OrmErr Unit) :=
  blocking (c.conn.delete d)

/-- Create a table and its indexes. -/
def createTable (c : AsyncConn) (t : Table) : ContextAsync (Except OrmErr Unit) :=
  blocking (c.conn.createTable t)

/-- Run `body` as one transaction, on a dedicated blocking task.

The whole transaction — `BEGIN` to `COMMIT` — is ONE blocking action. That is
only possible because a `Txn` cannot await (`Orm/Txn.lean`): there is nothing
in a body for the event loop to interleave with, so it never holds the
connection's lock across a suspension point. -/
def transaction (c : AsyncConn) (body : Txn ε α) : ContextAsync (Except (TxnErr ε) α) :=
  blocking (c.conn.transaction body)

/-- Run a SELECT and return its first row, or `noRows`. -/
def selectOne (c : AsyncConn) {t : Table} (s : Select t) :
    ContextAsync (Except OrmErr s.RowT) := blocking (c.conn.selectOne s)

end AsyncConn

end Orm
