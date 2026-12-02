-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmSqlite.Run — executing typed statements and transactions against SQLite.

`Conn.select` takes a `Select t` and returns `Except OrmErr (Array s.RowT)`.
There is no decode-error constructor in `OrmErr`, because a query built through
this layer has no decode step that can fail: the SQL asks for exactly the
columns `s.columns` names, and the decoder reads exactly those columns. That is
the elimination of `badRow`.

## `Conn` is a handle with a lock, not a record of functions (changed 2026-10-11)

`Conn` used to be a public record of five `IO` functions closed over a raw
`SQLite` handle, and every app built ONE and shared it across every concurrent
request. That is wrong the moment a transaction exists, and it was measured
rather than assumed (`research/txn-probe.out`, M1): request A runs
`BEGIN IMMEDIATE`, awaits; request B, on the same connection, runs its own
`BEGIN` — refused, "cannot start a transaction within a transaction" — and then
its INSERT, which succeeds, INSIDE A's transaction. A rolls back. B's row is
gone, and B was told it was written. A transaction is a property of a
CONNECTION, so on a shared connection one request's rollback is everyone's.

So a `Conn` now owns its handle and a mutex, its constructor is private, and
every operation — a single statement or a whole transaction — runs while
holding the lock. A transaction holds it from `BEGIN` to `COMMIT`/`ROLLBACK`,
which is bounded because a `Txn` body cannot await (`Orm/Txn.lean`). There is
no way left to issue a statement on this connection without the lock, because
there is no way left to reach the handle except `Conn.withRaw`, which takes it.

What the lock does NOT cover: OTHER connections — another process (the
migration tool, a `sqlite3` shell, a second server) on the same file. That is
SQLite's file locking, and the answer to it is `BEGIN IMMEDIATE` plus a busy
timeout plus bounded retry (M2: a DEFERRED transaction that read and then tries
to write gets `SQLITE_BUSY` immediately, without consulting the busy handler;
an IMMEDIATE one waits at `BEGIN` and proceeds when the lock frees).

TheoDD-comment-required: not provable — "no statement runs on this connection
while another task's transaction is open" is a property of `Std.BaseMutex`, an
FFI primitive, and of the OS scheduler. Made structurally unreachable instead
(the handle is private; every path takes the lock), and covered by the
concurrency fixture `txnrace`, which reproduces the photo-cap race before the
fix and its absence after.
-/
public import OrmSqlite.Decode
public import Orm.Txn
public import Orm.Reads
public import Orm.Wire
public import Std.Sync.Mutex
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `OrmSqlite.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

open SQLite

/-- Bind one parameter at a 1-based index.

**A text containing U+0000 is refused, not bound.** leansqlite's
`sqlite3_bind_text` passes length `-1` — "up to the first NUL" — and its
`sqlite3_column_text` reader builds the string with `strlen`
(`bindings/leansqlite.c`, `leansqlite_bind_text`, `leansqlite_column_text`,
at v4.35.0), so `"a\u0000b"` was stored as `"a"`: silent truncation of the
caller's data. Found 2026-11-12 by a native-versus-Worker differential test
(`note-create-nul`): a Durable Object stores and returns the same text
exactly. The fix belongs upstream (bind with the byte length, read with
`sqlite3_column_bytes`); until it lands this layer refuses the write, which is
the failure in the safe direction. A NUL already on disk, written by another
tool, still reads back truncated: only the upstream fix closes that half.
TheoDD-comment-required: not provable — the truncation is C in leansqlite,
outside Lean's logic. Covered by the differential, which found it, and stated
as an upstream issue. -/
def bindParam (stmt : Stmt) (i : Int32) : Param -> IO Unit
  | .int v => stmt.bindInt64 i v
  | .text v =>
    if v.contains (Char.ofNat 0) then
      throw (IO.userError s!"parameter {i}: a text containing U+0000, which leansqlite would truncate at the NUL (refused, not bound)")
    else stmt.bindText i v
  | .float v => stmt.bindFloat i v
  | .null => stmt.bindNull i

/-- Prepare a statement and bind all its parameters. -/
def prepareWith (db : SQLite) (sql : String) (params : Array Param) : IO Stmt := do
  let stmt ← SQLite.prepare db sql
  for h : i in [0:params.size] do
    bindParam stmt (Int32.ofNat (i + 1)) params[i]
  return stmt

/-- Step the statement to exhaustion, decoding each row with the column list. -/
def readAll (stmt : Stmt) (cs : List Column) : IO (Array (RowType cs)) := do
  let mut rows : Array (RowType cs) := #[]
  while ← stmt.step do
    rows := rows.push (← readRow stmt cs)
  return rows

/-- SQLite's primary result codes this layer distinguishes (sqlite3.h). -/
def sqliteBusy : UInt32 := 5
/-- `SQLITE_LOCKED`. -/
def sqliteLocked : UInt32 := 6
/-- `SQLITE_CONSTRAINT`. -/
def sqliteConstraint : UInt32 := 19

/-- Convert an IO error to an `OrmErr` value, classified by the SQLite result
CODE leansqlite puts in `IO.Error.otherError` — a number, not the message.

`&&& 0xff` takes the primary code out of an extended one. leansqlite never
enables extended codes today (M3 reports 19 for every constraint kind), so this
is the identity now and stays correct if that changes upstream. -/
def toOrmErr : IO.Error -> OrmErr
  | .otherError code msg =>
      let primary := code &&& 0xff
      if primary == sqliteBusy || primary == sqliteLocked then .busy msg
      else if primary == sqliteConstraint then .constraint msg
      else .sqlite msg
  | e => .sqlite (toString e)

/-- Run an `IO` action, turning anything it throws into an `OrmErr` value.
Errors are values past this boundary. -/
def catching (act : IO α) : IO (Except OrmErr α) := do
  try return .ok (← act)
  catch e => return .error (toOrmErr e)

/-- Prepare, bind and run a statement that yields no rows. -/
private def execRaw (db : SQLite) (sql : String) (params : Array Param) : IO Unit := do
  let stmt ← prepareWith db sql params
  stmt.exec

/-- The exactly-one row an `INSERT … RETURNING` without a conflict clause
yields. SQLite either writes the row or raises, so zero rows means the
statement did not do what its text says; reported, never invented. -/
private def theOne (rows : Array α) : IO α :=
  match rows[0]? with
  | some v => pure v
  | none => throw (IO.userError "INSERT … RETURNING produced no row")

/--
Execute one statement on a raw handle. The ONLY function in the layer that
turns a `Statement` into SQLite calls — `Conn`'s operations and the transaction
backend both go through it, so a statement run alone and the same statement run
inside a transaction cannot be executed differently.

It takes the raw handle and therefore NOT the lock; `Conn` is what apps hold. -/
@[no_expose] def execStatement (db : SQLite) (st : Statement) : IO (Except OrmErr st.Result) :=
  -- The SQL text and the parameters are `Statement.toWire`'s (`Orm.Wire`):
  -- the very data a store reached across the Worker boundary is handed, so the
  -- two hosts cannot be sent different SQL for one statement.
  let w := st.toWire
  match st with
  | .select s => catching do
      readAll (← prepareWith db w.sql w.params) s.columns
  | .insert _ => catching (execRaw db w.sql w.params)
  | .insertReturning _ r => catching do
      theOne (← readAll (← prepareWith db w.sql w.params) [r.col])
  | .insertUnlessConflict _ _ r => catching do
      let rows ← readAll (← prepareWith db w.sql w.params) [r.col]
      return rows[0]?
  | .update _ => catching do
      execRaw db w.sql w.params
      return (← SQLite.FFI.changes db.connection).toNatClampNeg
  | .delete _ => catching do
      execRaw db w.sql w.params
      return (← SQLite.FFI.changes db.connection).toNatClampNeg

/-- One column's value as SQLite stored it, by its storage class. A BLOB is
not a value this layer has (`SqlType`): reported, never read as text. -/
private def readValueAs (stmt : Stmt) (i : Int32) : IO Param := do
  match ← stmt.columnType i with
  | .integer => return .int (← stmt.columnInt64 i)
  | .float => return .float (← stmt.columnDouble i)
  | .text => return .text (← stmt.columnText i)
  | .null => return .null
  | .blob => throw (IO.userError s!"column {i} holds a BLOB, which formality-orm has no type for")

/--
**A statement as data, run on a raw handle** — the leansqlite engine for
`Orm.Wire`: the SQL text prepared and its parameters bound exactly as
`execStatement` does, and the answer reported as VALUES, by storage class, in
the statement's `Shape` — what a Durable Object reports for the same statement
(its host driver in JavaScript). Decoding is then `Statement.decode`, the
same for both stores.

Not what `Conn` runs: `execStatement` reads each column at its declared type,
as it always has. This is the native twin of the Worker's store, for a host
that must answer a wire statement without JavaScript — the Workers host's
suite drives the Worker program against it, every statement and every
answer crossing as CBOR. Whether `execStatement` should become `decode ∘
execWire ∘ toWire` (one decoder for both stores) is a design question this
package leaves open: the two readers are separate today.
-/
@[no_expose] def execWire (db : SQLite) (w : WireStatement) : IO (Except OrmErr Outcome) :=
  catching do
    let stmt ← prepareWith db w.sql w.params
    match w.shape with
    | .none =>
      stmt.exec
      return .done
    | .changes =>
      stmt.exec
      return .changes (← SQLite.FFI.changes db.connection).toNatClampNeg
    | .rows =>
      let n := stmt.columnCount.toNat
      let mut rows : Array (Array Param) := #[]
      while ← stmt.step do
        let mut row : Array Param := #[]
        for i in [0:n] do
          row := row.push (← readValueAs stmt (Int32.ofNat i))
        rows := rows.push row
      return .rows rows

/-- The SQLite transaction backend: `BEGIN IMMEDIATE`, statements through
`execStatement`, `COMMIT`, `ROLLBACK`.

`BEGIN IMMEDIATE`, not `BEGIN`: a deferred transaction takes no lock until it
first writes, so two of them can both read, and the second to write gets
`SQLITE_BUSY` at once — the busy handler is not consulted for a read→write
upgrade, because waiting could deadlock (M2: "returned after 0 ms"). By then it
has done work and decided on stale data. IMMEDIATE takes the write lock at
`BEGIN`, so contention surfaces before the body runs, and the busy timeout
makes it a wait rather than a failure (M2: "waited 329 ms"). -/
def sqliteBackend (db : SQLite) : Backend IO where
  begin := catching (db.exec "BEGIN IMMEDIATE")
  exec := execStatement db
  commit := catching (db.exec "COMMIT")
  rollback := do let _ ← catching (db.exec "ROLLBACK")

/-- **The read transaction backend**: `sqliteBackend` with `BEGIN DEFERRED`,
for a body that cannot write (`Conn.read`, which demands `Txn.ReadOnly`).

`IMMEDIATE` exists for a body that will write: it takes the RESERVED lock at
`BEGIN` so a read→write upgrade never fails mid-body (above). A read-only body
has no upgrade to protect, and taking the write lock for it only makes a page
render queue behind every writer — and every writer queue behind it. Under
`DEFERRED` the first SELECT takes a SHARED lock, which any number of readers
hold at once; the busy timeout still governs waiting for a writer's EXCLUSIVE
commit. (A design pass found the contention defect: every
transaction in the tree, including a learning app's SELECT-only snapshot, ran
under `IMMEDIATE`.) Found twice on 2026-11-10, by a marketplace app's account
lookup and by the effects migration; one backend. -/
def sqliteReadBackend (db : SQLite) : Backend IO :=
  { sqliteBackend db with begin := catching (db.exec "BEGIN DEFERRED") }

/-! ## Configuration — every value stated -/

/-- How a connection behaves under contention from OTHER connections. Both
fields are required: they are the operator's decisions (a default would decide something the operator should
decide), and SQLite's own busy timeout
of 0 (M0) turns every overlap with a migration tool into an immediate failure. -/
structure ConnConfig where
  /-- How long a statement or `BEGIN IMMEDIATE` waits for another connection's
  lock before reporting `busy`, in milliseconds. -/
  busyTimeoutMs : Nat
  /-- How many more times `Conn.transaction` re-runs a body whose attempt ended
  `busy`. Safe for every body (`transactRetrying`); bounded so a wedged
  database fails a request rather than hanging it. -/
  transactionRetries : Nat
deriving Repr

/-! ## The meter — what one request asked of the database

Counted at the BACKEND the connection runs, so a count is a count of `exec`
calls — the events `Orm.TxnTheory.interp_trace` proves are exactly
`Txn.trace`. A handler cannot under-report, because it does not report: it
holds a `Conn` whose backend counts. -/

/-- What a metered connection has done. -/
structure MeterCounts where
  /-- `BEGIN`s: transactions, retries included. -/
  transactions : Nat := 0
  statements : Nat := 0
  selects : Nat := 0
  inserts : Nat := 0
  updates : Nat := 0
  deletes : Nat := 0
  /-- Rows SELECTs returned. -/
  rows : Nat := 0
  /-- Nanoseconds inside statement execution (`execStatement`). -/
  nanos : Nat := 0
  deriving Repr, Inhabited

/-- The rows a statement's result carries (SELECTs only). -/
def Statement.rowsOf : (s : Statement) → Except OrmErr s.Result → Nat
  | .select _, .ok rows => rows.size
  | _, _ => 0

/-- Count one executed statement. -/
def MeterCounts.record (c : MeterCounts) (s : Statement) (rows nanos : Nat) : MeterCounts :=
  let c := { c with statements := c.statements + 1, rows := c.rows + rows, nanos := c.nanos + nanos }
  match s with
  | .select _ => { c with selects := c.selects + 1 }
  | .insert _ | .insertReturning .. | .insertUnlessConflict .. => { c with inserts := c.inserts + 1 }
  | .update _ => { c with updates := c.updates + 1 }
  | .delete _ => { c with deletes := c.deletes + 1 }

/-- **Two meters' counts, together** — what one request asked of two
connections (an app's read-only reader and its read-write writer, each a
`metered` view of its own): every field summed. -/
def MeterCounts.add (a b : MeterCounts) : MeterCounts :=
  { transactions := a.transactions + b.transactions, statements := a.statements + b.statements
    selects := a.selects + b.selects, inserts := a.inserts + b.inserts, updates := a.updates + b.updates
    deletes := a.deletes + b.deletes, rows := a.rows + b.rows, nanos := a.nanos + b.nanos }

instance : Add MeterCounts := ⟨MeterCounts.add⟩

/-- `b`, with every `begin` and `exec` counted into `m`. Same results: the
meter reads, it does not decide. -/
def meteredBackend (m : IO.Ref MeterCounts) (b : Backend IO) : Backend IO :=
  { b with
    begin := do
      m.modify fun c => { c with transactions := c.transactions + 1 }
      b.begin
    exec := fun s => do
      let t0 ← IO.monoNanosNow
      let r ← b.exec s
      let t1 ← IO.monoNanosNow
      m.modify (·.record s (s.rowsOf r) (t1 - t0))
      pure r }

/-- Each executed statement counts exactly one, whatever its kind — so the
`statements` total is the number of `exec` calls, the quantity `Orm.Cost`
bounds. (That `meteredBackend.exec` returns the backend's result unchanged is
the code shape `let r ← b.exec s; …; pure r`, not a theorem: IO.) -/
theorem MeterCounts.record_counts_one (c : MeterCounts) (s : Statement) (rows nanos : Nat) :
    (c.record s rows nanos).statements = c.statements + 1 := by
  cases s <;> rfl

/-! ## The connection -/

/-- **What a connection may do.** The index of `Conn`. -/
inductive Conn.Mode where
  /-- Opened `SQLITE_OPEN_READONLY` (`Conn.openReadOnly`): SQLite refuses
  every statement that would change the file, and the type offers none —
  `select`, `selectOne` and `read` only. -/
  | readOnly
  /-- Opened read-write (`Conn.open`): every operation. -/
  | readWrite
  deriving DecidableEq, Repr

/-- A SQLite connection that serialises its own use, **indexed by what it may
do** (`Conn.Mode`; 2026-11-10).

Private constructor: the only ways to get one are `Conn.open`, which gives a
`Conn` (`Conn .readWrite`, the default index, so every connection written
before the index existed is unchanged), and `Conn.openReadOnly`, which gives a
`Conn .readOnly`. The operations that write — `exec`, `insert`, `update`,
`delete`, `createTable`, `transaction` — are defined on `Conn` alone, so on a
read-only connection they do not exist; `select`, `selectOne` and `read` are
defined at every mode.

So a read-only connection is read-only twice: by its type, which offers no
write, and by SQLite, which was told so at open (`SQLITE_OPEN_READONLY`) and
refuses one. The second is what makes the first worth trusting at a boundary
the type cannot see — `withRaw`, which hands over the raw handle (boot-time
tooling); a write through it on a read-only connection fails inside SQLite.

TheoDD-comment-required: made unrepresentable — a write on a read-only
connection has no well-typed call (`Conn.insert` takes `Conn`, i.e.
`Conn .readWrite`); `OrmSqliteExample/Negative.lean` pins the message. That SQLite
also refuses it is FFI, tested by `txnrace`'s read-only fixture. -/
structure Conn (mode : Conn.Mode := .readWrite) where
  private mk ::
  private db : SQLite
  private lock : Std.BaseMutex
  private config : ConnConfig
  /-- Counting, when this is a `metered` view. Shares the handle and the lock. -/
  private meter : Option (IO.Ref MeterCounts) := none

/-- The backend every operation on this connection runs: SQLite, metered when
this connection is a `metered` view. ONE definition, used by `exec` and
`transaction` alike, so a statement cannot reach SQLite uncounted except
through `withRaw` (boot-time tooling, greppable). -/
private def Conn.backendOf {mode : Conn.Mode} (c : Conn mode) (b : SQLite → Backend IO) :
    Backend IO :=
  match c.meter with
  | none => b c.db
  | some m => meteredBackend m (b c.db)

/-- The write-transaction backend (`BEGIN IMMEDIATE`). -/
private def Conn.backend {mode : Conn.Mode} (c : Conn mode) : Backend IO :=
  c.backendOf sqliteBackend

/-- **A view of this connection that counts.** Same handle, same lock, same
configuration — so it serialises with every other view — and a fresh counter
that only this view's operations touch. An app makes one per request, so the
counts are the request's own even under
concurrency: they are attributed by WHICH `Conn` value ran the statement, not
by a global counter's before/after. -/
@[no_expose] def Conn.metered {mode : Conn.Mode} (c : Conn mode) : IO (Conn mode × IO MeterCounts) := do
  let m ← IO.mkRef {}
  return ({ c with meter := some m }, m.get)

/-- Run `act` holding the connection's lock. Not re-entrant: `act` must not
use this `Conn` again (it cannot, from inside a `Txn`). -/
private def Conn.locked {mode : Conn.Mode} (c : Conn mode) (act : IO α) : IO α := do
  c.lock.lock
  try act finally c.lock.unlock

/-- Shared by `Conn.open` and `Conn.openReadOnly`: the per-connection settings
on a handle `opener` produces. -/
private def Conn.openWith (mode : Conn.Mode) (opener : IO SQLite) (cfg : ConnConfig) :
    IO (Except OrmErr (Conn mode)) := do
  match ← catching opener with
  | .error e => return .error e
  | .ok db =>
    match ← catching (do
        SQLite.FFI.busyTimeout db.connection (Int32.ofNat cfg.busyTimeoutMs)
        db.exec "PRAGMA foreign_keys = ON"
        let s ← SQLite.prepare db "PRAGMA foreign_keys"
        if ← s.step then pure ((← s.columnInt64 0) != 0) else pure false) with
    | .error e => return .error e
    | .ok false => return .error (.sqlite "PRAGMA foreign_keys = ON did not take effect")
    | .ok true => return .ok { db, lock := ← Std.BaseMutex.new, config := cfg, meter := none }

/--
Open a database file as a `Conn`.

Sets, on THIS connection (both are per-connection in SQLite, which is why only
`Conn.openWith`, behind this function and `Conn.openReadOnly`, makes a `Conn`):

  * `PRAGMA foreign_keys = ON` — the bundled SQLite opens with it OFF (M0), and
    a declared foreign key on a connection without it is not enforced at all
    (M3: the violating INSERT succeeds). It is read back, and the open fails if
    it did not take: a declared-but-unenforced foreign key reads as a guarantee
    and is none.
  * the busy timeout from `cfg`.
-/
@[no_expose] def Conn.open (path : System.FilePath) (cfg : ConnConfig) : IO (Except OrmErr Conn) :=
  Conn.openWith .readWrite (SQLite.open path) cfg

/--
Open an EXISTING database file for reading only (`SQLITE_OPEN_READONLY`), with
everything `Conn.open` sets.

Every statement that would change the file fails inside SQLite
(`SQLITE_READONLY`), so a program holding only such a connection cannot write
the database — by construction, not by care. The first client is a
development dashboard's CI tab, which reads the build gate's database while
the gates write it: a dashboard is not one of its writers, and this makes that
a property of the connection rather than of every call site.

What it does not stop: SQLite's own bookkeeping files. A read-only reader of a
WAL database maps the `-shm` index like any reader (it must exist, or the
directory be writable); that is SQLite's locking protocol, not the database.
A file that does not exist is an error (`OrmErr.sqlite`), never created.
-/
@[no_expose] def Conn.openReadOnly (path : System.FilePath) (cfg : ConnConfig) :
    IO (Except OrmErr (Conn .readOnly)) :=
  Conn.openWith .readOnly (SQLite.openWith path .readonly) cfg


/-- `Conn.open`, throwing on failure. For tests, demos and probes, where a
database that will not open is the end of the run; an app's boot path matches on
`Conn.open` and reports a startup error naming the file instead. -/
def Conn.openOrThrow (path : System.FilePath) (cfg : ConnConfig) : IO Conn := do
  match ← Conn.open path cfg with
  | .ok c => return c
  | .error e => throw (IO.userError s!"opening {path}: {repr e}")

/-- The configuration this connection was opened with. -/
@[no_expose] def Conn.configuration {mode : Conn.Mode} (c : Conn mode) : ConnConfig := c.config

/--
**The escape hatch, named.** Run `f` on the raw handle, holding the lock.

For boot-time tooling that has its own SQL — a migration runner and
`Orm.verifySchema` — and for nothing a request handler does. Greppable on
purpose. `f` must not call back into `c` (the lock is not re-entrant).
-/
@[no_expose] def Conn.withRaw {mode : Conn.Mode} (c : Conn mode) (f : SQLite → IO α) : IO α :=
  c.locked (f c.db)

/-- Run one statement, under the lock. -/
@[no_expose] def Conn.exec (c : Conn) (s : Statement) : IO (Except OrmErr s.Result) :=
  c.locked (c.backend.exec s)

/-- Run a SELECT; rows come back already decoded to `s.RowT`. At either mode:
a SELECT is the one statement a read-only connection runs. -/
@[no_expose] def Conn.select {mode : Conn.Mode} (c : Conn mode) {t : Table} (s : Select t) :
    IO (Except OrmErr (Array s.RowT)) :=
  c.locked (c.backend.exec (.select s))

/-- Run an INSERT. -/
def Conn.insert (c : Conn) {t : Table} (i : Insert t) : IO (Except OrmErr Unit) :=
  c.exec (.insert i)

/-- Run an INSERT and return column `r` of the new row — typically its id. -/
def Conn.insertReturning (c : Conn) {t : Table} (i : Insert t) (r : ColRef t) :
    IO (Except OrmErr r.asType) :=
  c.exec (.insertReturning i r)

/-- Run an INSERT unless a row with the same values in the declared UNIQUE
index `u` exists; `none` when it did. -/
def Conn.insertUnlessConflict (c : Conn) {t : Table} (i : Insert t) (u : UniqueRef t)
    (r : ColRef t) : IO (Except OrmErr (Option r.asType)) :=
  c.exec (.insertUnlessConflict i u r)

/-- Run an UPDATE. -/
def Conn.update (c : Conn) {t : Table} (u : Update t) : IO (Except OrmErr Unit) := do
  return (← c.exec (.update u)).map (fun _ => ())

/-- Run a DELETE. -/
def Conn.delete (c : Conn) {t : Table} (d : Delete t) : IO (Except OrmErr Unit) := do
  return (← c.exec (.delete d)).map (fun _ => ())

/-- Create a table and its indexes, idempotently (`Table.bootstrapSql`), in one
transaction, so a table is never left without the indexes it declares. -/
@[no_expose] def Conn.createTable (c : Conn) (t : Table) : IO (Except OrmErr Unit) :=
  c.locked do
    let b := sqliteBackend c.db
    match ← b.begin with
    | .error e => return .error e
    | .ok () =>
      for sql in t.bootstrapSql do
        match ← catching (c.db.exec sql) with
        | .error e => b.rollback; return .error e
        | .ok () => pure ()
      match ← b.commit with
      | .ok () => return .ok ()
      | .error e => b.rollback; return .error e

/--
**Run `body` as one transaction.** `BEGIN IMMEDIATE`, the body's statements,
`COMMIT` — or `ROLLBACK` if the body aborted or a statement failed — all while
holding this connection's lock, re-running the body up to
`config.transactionRetries` more times if the database was `busy`.

This is `transactRetrying` instantiated at `IO` with the SQLite backend — the
same function `Orm/TxnTheory.lean` proves things about.
-/
@[no_expose] def Conn.transaction (c : Conn) (body : Txn ε α) : IO (Except (TxnErr ε) α) :=
  c.locked (transactRetrying c.backend c.config.transactionRetries body)

/--
**Run a body that writes nothing**, at either mode: `BEGIN DEFERRED`, the
SELECTs, `COMMIT` — or `ROLLBACK` if the body aborted or a statement failed —
holding this connection's lock, re-run on `busy` like `transaction`.

The body carries `Txn.ReadOnly`, a proof the caller supplies: built for a
hand-written body by `ReadOnly.select`, `.selectFirst`, `.bind`, and for every
`Orm.Reads` by `Reads.toTxn_readOnly` (`Conn.reads`). What the proof buys: a
caller that resolves something through `read` cannot INSERT on the way, which
is what a handler on a safe method (RFC 9110 §9.2.1) needs to be able to say.

One transaction, so the SELECTs see one snapshot. `DEFERRED`, so it takes no
write lock (`sqliteReadBackend`). It is `transactRetrying` at the read backend
— the same combinator `transaction` is, so `Orm.TxnTheory`'s theorems hold of
it unchanged; only `begin` differs.

(Merged 2026-11-10 from two independent designs — agent-safe-get-fixes's
proof-carrying `Txn` and the effects migration's `Reads` — as one function:
`Conn.reads` is this one at `Reads.toTxn`.)
-/
@[no_expose] def Conn.read {mode : Conn.Mode} (c : Conn mode) (body : Txn ε α)
    (_readOnly : body.ReadOnly) : IO (Except (TxnErr ε) α) :=
  c.locked (transactRetrying (c.backendOf sqliteReadBackend) c.config.transactionRetries body)

/-- **Run a `Reads`** as one read transaction: `Conn.read` at its `toTxn`,
whose read-only proof is `Reads.toTxn_readOnly`. -/
def Conn.reads {mode : Conn.Mode} (c : Conn mode) (r : Reads α) : IO (Except ReadErr α) :=
  c.read r.toTxn (Reads.toTxn_readOnly r)

/-! ## Convenience: exactly-one-row queries -/

/-- Run a SELECT and return its first row, or `noRows`. -/
def Conn.selectOne {mode : Conn.Mode} (c : Conn mode) {t : Table} (s : Select t) :
    IO (Except OrmErr s.RowT) := do
  match ← c.select s with
  | .error e => return .error e
  | .ok rows =>
    match rows[0]? with
    | none => return .error .noRows
    | some r => return .ok r

end Orm
