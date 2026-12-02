-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


/-
OrmSqlite.Drift — the boot-time schema check.

THE WALL THIS ADDRESSES. Everything else in this layer proves the SQL text and
the row decoder agree WITH EACH OTHER, because both are computed from one
`Table` value. Nothing proves either agrees with the bytes on disk. If someone
runs `ALTER TABLE posts RENAME COLUMN body TO content` by hand, every query in
the program still type-checks and every one of them fails — or worse, does not
fail: SQLite's type affinity will happily hand `columnInt64` a TEXT value and
return 0 rather than erroring.

That gap CANNOT be closed inside Lean. `stmt.columnInt64` is an FFI call whose
behaviour is an axiom. What can be done is to check the declaration against the
database ONCE, at boot, and refuse to start on a mismatch — trading an
unbounded number of silent wrong answers for a single loud failure.

HOW. SQLite exposes `PRAGMA table_info("t")`, which returns one row per column:

    cid | name | type | notnull | dflt_value | pk

`checkTable` reads that, and compares it to the declared `Table` on four axes:

  1. the table exists at all       (empty pragma result ⇒ `missingTable`)
  2. every declared column is present  (⇒ `missingColumn`)
  3. its declared type matches      (⇒ `typeMismatch`)
  4. its nullability matches        (⇒ `nullabilityMismatch`)

and additionally reports columns the DATABASE has that the declaration does not
(`extraColumn`) — a warning-grade finding rather than an error, because an extra
column is harmless to a layer that never does `SELECT *`. It is reported so the
operator knows the declaration is stale.

TWO DELIBERATE LOOSENINGS, both about SQLite rather than about rigour:

  * TYPE COMPARISON IS BY AFFINITY, not by string. SQLite's declared type is
    free text and its affinity rules are documented (an `INT` column, a
    `BIGINT` column and an `INTEGER PRIMARY KEY` all have INTEGER affinity).
    Comparing `"INTEGER" == decltype` would reject databases that are in fact
    perfectly compatible, so `affinityOf` implements SQLite's actual five-rule
    algorithm and we compare affinities. This makes the check ACCEPT more than
    a naive string match — which is correct, because affinity is what governs
    what `columnInt64` will actually see.

  * A PRIMARY KEY IS TREATED AS NOT NULL. In SQLite, `INTEGER PRIMARY KEY` is
    the rowid alias and cannot be null, but `PRAGMA table_info` reports
    `notnull = 0` for it (a long-standing quirk — the constraint comes from
    being the rowid, not from a NOT NULL clause). Comparing `notnull` naively
    would therefore flag every primary key in every table as drifted. We take
    `pk = 1` as implying NOT NULL.

CONSTRAINTS (added 2026-10-11, with `Orm.Constraint`): declared indexes are
compared by name with `PRAGMA index_list`/`index_info`, declared foreign keys
as a set with `PRAGMA foreign_key_list`, in BOTH directions — a missing
declared UNIQUE and an undeclared physical UNIQUE are both fatal — and a schema
that declares any foreign key is refused on a connection with
`PRAGMA foreign_keys = 0`. The comparison is pure (`checkIndexes`,
`checkForeignKeys`) so it can carry a theorem.

DEFAULT CLAUSES (added 2026-11-10): a declared column's `dflt_value` is
compared with the DEFAULT the caller says it carries (`checkDefaults`; a
migration runner passes the ones its history gave). A
missing or different expected DEFAULT is fatal — an `INSERT` omitting the
column fails, or writes another value; an unexpected one is a note.

WHAT IT STILL DOES NOT CATCH: column ORDER (irrelevant — every query names its
columns), CHECK constraints, COLLATE, triggers, partial
indexes' WHERE clauses, ON UPDATE actions, and any drift introduced AFTER boot.
It is a boot check, not a guarantee.

THE SPLIT (2026-11-13): everything above is decided in
`Orm.Drift.Portable`, which reaches no leansqlite, so a store driven from
JavaScript (a Durable Object) can link it. This module is that check at
`execWire`, and the `Conn`/`ContextAsync` entry points.
-/
public import Orm.Drift.Portable
public import OrmSqlite.Async
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `OrmSqlite.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

open SQLite Std.Async

/-! ## The native check: `Orm.Drift.Portable` at leansqlite

Everything the check decides is in `Orm.Drift.Portable`, which
reaches no `SQLite`; what is here is that check run through `execWire`, the
leansqlite engine for a statement as data, plus the `Conn` conveniences. One
reader, not two: a Durable Object host runs the same statements through the
same decoders. -/

/-- The native readers: `Orm.Drift.Portable`'s `…Via` readers at leansqlite
(`execWire`). A failure
is thrown as an `IO.Error` carrying the `OrmErr`'s message, as these readers
always threw. -/
def ofOrm (r : Except OrmErr α) : IO α :=
  match r with
  | .ok v => pure v
  | .error (.busy m) | .error (.constraint m) | .error (.sqlite m) => throw (IO.userError m)
  | .error .noRows => throw (IO.userError "no rows")

/-- Read `PRAGMA table_info` for one table, natively. -/
def readPhysical (db : SQLite) (table : String) : IO (Array PhysicalColumn) := do
  ofOrm (← (readPhysicalVia (execWire db) table).run)

/-- Read a table's indexes, natively. -/
def readIndexes (db : SQLite) (table : String) : IO (List PhysicalIndex) := do
  ofOrm (← (readIndexesVia (execWire db) table).run)

/-- Read a table's foreign keys, natively. -/
def readForeignKeys (db : SQLite) (table : String) : IO (List PhysicalForeignKey) := do
  ofOrm (← (readForeignKeysVia (execWire db) table).run)

/-- Is foreign-key enforcement on for this connection? -/
def foreignKeysEnforced (db : SQLite) : IO Bool := do
  ofOrm (← (foreignKeysEnforcedVia (execWire db)).run)

/-- Check one declared table against the database, natively. -/
def checkTable (db : SQLite) (t : Table) (expected : ColumnDefaults := []) : IO (List Drift) := do
  ofOrm (← (checkTableVia (execWire db) t expected).run)

/-- Check a whole declared schema, natively. -/
def checkSchema (db : SQLite) (ts : List Table) (defaults : SchemaDefaults := []) :
    IO (List Drift) := do
  ofOrm (← (checkSchemaVia (execWire db) ts defaults).run)

/--
The boot check. Returns `.ok ()` when every declared table matches, and
`.error message` naming every fatal disagreement when it does not.

Informational findings (`extraColumn`) never fail the boot; they are included in
the message only when something else already failed. Call this once, at
startup, before serving anything. The recommended integration is to `panic` /
exit non-zero on `.error` — a process that keeps running against a drifted
schema is a process quietly returning wrong data.

`verifySchemaVia` at leansqlite's `execWire`: the statements and the decoder
a Durable Object host runs are these.
-/
def verifySchema (db : SQLite) (ts : List Table) (defaults : SchemaDefaults := []) :
    IO (Except OrmErr Unit) :=
  verifySchemaVia (execWire db) ts defaults

/-- `verifySchema`, in `ContextAsync`, for use from a server's startup path. -/
def verifySchemaAsync (c : Conn) (ts : List Table) :
    ContextAsync (Except OrmErr Unit) :=
  blocking (c.withRaw (verifySchema · ts))

/--
Create every declared table (and its indexes), then verify. The intended
startup sequence for an app without migrations: `bootstrapSql` is `IF NOT
EXISTS`, so on a fresh database this creates, and on an existing one it is a
no-op and the verify does the work.

Takes only the `Conn` (it used to take the raw handle as a second argument,
which let a caller verify one database and serve from another). The verify runs
on the connection's own handle via `Conn.withRaw` — so the
`foreignKeysNotEnforced` axis checks the connection that will actually serve.
-/
def migrateAndVerify (c : Conn) (ts : List Table) : IO (Except OrmErr Unit) := do
  for t in ts do
    match ← c.createTable t with
    | .error e => return .error e
    | .ok _ => pure ()
  c.withRaw (verifySchema · ts)

/-- `verifySchema` on a `Conn`'s own handle. -/
def Conn.verifySchema {mode : Conn.Mode} (c : Conn mode) (ts : List Table)
    (defaults : SchemaDefaults := []) : IO (Except OrmErr Unit) :=
  c.withRaw (Orm.verifySchema · ts defaults)

end Orm
