-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Run-time Lean-free: pinned by `Orm.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()` — a legacy root is never slim.

/-
Orm.Schema — the schema layer.

The whole design rests on ONE idea:

  A table's column list is a Lean VALUE. From that single value we compute
  BOTH the SQL text and the row decoder. Because they are two functions of
  the same argument, they cannot disagree — there is no second, independent
  fact to fall out of sync.

Contrast with an untyped SQL layer, where
    "SELECT id, body FROM notes"        (a String)
    #[.int id, .text body] -> Note      (a pattern match)
are independent, and a `badRow` error exists precisely to catch the case
where they drift apart.
-/

public section
@[expose] section

namespace Orm

/-! ## SQL types

We model only the SQLite storage classes we support. `blob` is deliberately
omitted — an untyped SQL layer rejects it at runtime too. -/

/-- The SQL type of a column. `nullable` marks a column that may hold NULL. -/
inductive SqlType where
  | int
  | text
  | float
deriving Repr, DecidableEq, Inhabited

/--
A column: its name, its SQL type, whether it admits NULL, and whether it is the
table's INTEGER PRIMARY KEY.

`primaryKey` matters for more than DDL: in SQLite an `INTEGER PRIMARY KEY` column
is filled in automatically on INSERT, so such a column must be OMITTABLE from an
insert even though it is NOT NULL. The `notes` table is exactly this case —
`INSERT INTO notes (body) VALUES (?)` leaves `id` to SQLite.
-/
structure Column where
  name : String
  type : SqlType
  nullable : Bool := false
  primaryKey : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Errors are VALUES, never thrown.

Classified by **what a caller does differently**, not by every SQLite result
code:

  * `busy` — try again later; nothing the request did was wrong. The ONLY
    outcome `transactRetrying` re-runs a body for.
  * `constraint` — the database refused the write. Retrying cannot help.
  * `sqlite` — anything else: the database failed.
  * `noRows` — data, not failure: a `selectOne` matched nothing.

**Which constraint** a `constraint` names is NOT decoded, deliberately. The
bundled leansqlite reports only SQLite's PRIMARY result code — 19 for UNIQUE,
NOT NULL, CHECK, PRIMARY KEY and FOREIGN KEY alike (`research/txn-probe.out`
M3) — and never enables extended result codes. Telling them apart from here
would mean parsing the English message (`"UNIQUE constraint failed: p.k"`),
which is the stringly-typed check this project refuses. The structural answer
for the case that matters — "a row with these unique values exists" — is
`Txn.insertUnlessConflict`, where the conflict is the statement's OUTCOME and
no error is raised at all. FRAMEWORK GAP (leansqlite, upstream): expose
`sqlite3_extended_errcode`, after which this constructor can carry a typed kind.

`message` is for operators and is never matched on. -/
inductive OrmErr where
  /-- Another connection held the lock past the busy timeout (SQLITE_BUSY /
  SQLITE_LOCKED). Retryable. -/
  | busy (message : String)
  /-- A constraint refused the write (SQLITE_CONSTRAINT): UNIQUE, NOT NULL,
  CHECK, PRIMARY KEY or FOREIGN KEY — which one is not decodable (above). -/
  | constraint (message : String)
  /-- The database failed in any other way. -/
  | sqlite (message : String)
  /-- A query returned no rows where exactly one was required. -/
  | noRows
deriving Repr

/-! ## Mapping a SqlType to a Lean type

`SqlType.asType` is a function from a VALUE (`SqlType`) to a TYPE. This is the
one piece of genuine type-level machinery in the layer, so it deserves a plain
explanation:

In Lean, types are ordinary terms, so a function may return one. `SqlType.asType`
is just a three-case match whose branches happen to be `Int64`, `String`, `Float`
rather than numbers. When Lean later sees `SqlType.asType .int` it *reduces* it
to `Int64` during type checking.

What this buys: a column list can COMPUTE the Lean type of a row read from it.
The decoder's type is then not something we assert and hope for — it is derived.
-/

/-- The Lean type that a non-null value of this SQL type reads back as. -/
abbrev SqlType.asType : SqlType -> Type
  | .int => Int64
  | .text => String
  | .float => Float

/-- The Lean type a column reads back as: wrapped in `Option` exactly when the
column is nullable. A NOT NULL column therefore yields a plain `Int64`/`String`,
with no `Option` for the caller to unwrap — nullability is tracked in the type. -/
abbrev Column.asType (c : Column) : Type :=
  match c.nullable with
  | false => c.type.asType
  | true => Option c.type.asType

/-! ## The row type of a column list

`RowType` folds a list of columns into a right-nested tuple type:

    RowType []           = Unit
    RowType [c]          = c.asType
    RowType [c1, c2]     = c1.asType x c2.asType
    RowType [c1, c2, c3] = c1.asType x (c2.asType x c3.asType)

Special-casing the singleton keeps `SELECT body` returning a bare `String`
instead of `String x Unit`, which matters a lot for ergonomics.
-/
abbrev RowType : List Column -> Type
  | [] => Unit
  | [c] => c.asType
  | c :: cs => c.asType × RowType cs

end Orm
