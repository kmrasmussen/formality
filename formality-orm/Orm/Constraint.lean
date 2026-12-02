-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Run-time Lean-free: pinned by `Orm.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()` — a legacy root is never slim.

public section
@[expose] section
/-
Orm.Constraint — indexes, UNIQUE constraints and FOREIGN KEYs, as values.

THE GAP THIS CLOSES. Until this module, `Table` was a name and a column list,
so the schema language could not say UNIQUE, FOREIGN KEY or "index this".
Three features of one marketplace app found the same hole independently:

  * listings: `listings.owner_id` is a reference only the application enforces;
  * photos:   "one row per uploaded object" was a check-then-insert, and two
              concurrent confirms of one ticket both pass the check;
  * chat:     "one conversation per (listing, tenant)" had to be smuggled into
              a TEXT primary key `"<listing>:<tenant>"`, because a composite
              UNIQUE was not expressible.

A UNIQUE constraint makes a race impossible AT THE DATABASE, even if the code
above it is wrong. That is the strongest guarantee a web app gets about its own
data, and the schema language could not state it.

WHY ONE `Index` WITH A `unique` FLAG, NOT A SEPARATE `Unique` CONSTRAINT.

SQLite offers two spellings of a uniqueness rule: a table constraint
`UNIQUE (a, b)` inside `CREATE TABLE`, and `CREATE UNIQUE INDEX n ON t (a, b)`.
They enforce the same thing. They differ in what a MIGRATION can do with them —
measured in `research/txn-probe.out`, M5:

    ALTER TABLE r ADD CONSTRAINT r_k UNIQUE (k)   -> syntax error
    CREATE UNIQUE INDEX r_k ON r (k)              -> ok (on an existing table)
    CREATE UNIQUE INDEX over duplicate rows       -> UNIQUE constraint failed

So the table-constraint spelling can only be added by rebuilding the table, and
the index spelling can be added in place — and REFUSES to be added over data
that already violates it, which is exactly the behaviour a migration wants.
This layer therefore emits every uniqueness rule as a named `CREATE UNIQUE
INDEX`, and a plain index is the same value with `unique := false`. One shape,
one DDL path, one drift comparison, and one migration constructor pair.

WHY INDEXES ARE NAMED BY THE DECLARATION. SQLite index names live in the SAME
namespace as tables (M5: `CREATE INDEX u ON r (k)` → "there is already a table
named u"), and `DROP INDEX` needs the name. A derived name would silently
change meaning on a table rename (SQLite keeps an index's name when its table
is renamed). So the name is stated, like every other fact here.

WHY FOREIGN KEYS ARE INLINE, AND WHAT THAT COSTS. SQLite has no way to add a
foreign key to an existing column (M5: `ALTER TABLE .. ADD FOREIGN KEY` is a
syntax error). A foreign key is part of `CREATE TABLE` or it does not exist. So
`ForeignKey` is rendered as a table constraint, and adding one to an existing
table needs a table rebuild — the migration tool already does one for a column
type change. This layer does not perform that rebuild: the constraint language
states what a table is, and the migration is the tool's to plan.

AND ONE MORE FACT THAT IS EASY TO MISS: a declared foreign key is enforced only
on a connection that has run `PRAGMA foreign_keys = ON` — the bundled SQLite
opens with it OFF (M0), and the pragma is silently ignored inside a transaction
(M5). A declared-but-unenforced foreign key is worse than none, because it reads
as a guarantee. `Orm.Database.open` sets it, and `Orm.Drift` refuses a
connection that declares foreign keys and does not enforce them.
-/
namespace Orm

/-- An index over some of a table's columns, by name. `unique := true` makes it
a UNIQUE constraint: SQLite then refuses any write that would give two rows the
same values in `columns`.

`unique` has no default. "Is this a constraint or a performance hint?" is the
whole question, and a defaulted answer is one nobody made. -/
structure Index where
  /-- The index's name. Global in SQLite: shared with table names. -/
  name : String
  /-- The indexed columns, in order, by name. Checked against the table by
  `Table.wellFormed`. -/
  columns : List String
  /-- Is this a UNIQUE constraint? -/
  unique : Bool
deriving Repr, DecidableEq, Inhabited

/-- What happens to referencing rows when the referenced row is deleted.

Exactly the four SQLite actions that make a decision (`SET DEFAULT` is omitted:
this layer has no column defaults to set). No default value — "deleting a user
deletes their posts" is a product decision, not a technicality. -/
inductive FkAction where
  /-- Refuse the delete (checked at statement end). SQLite's own default. -/
  | noAction
  /-- Refuse the delete, checked immediately. -/
  | restrict
  /-- Delete the referencing rows too. -/
  | cascade
  /-- Set the referencing columns to NULL; they must be nullable. -/
  | setNull
deriving Repr, DecidableEq, Inhabited

/-- The SQL spelling of a foreign-key action, which is ALSO the spelling
`PRAGMA foreign_key_list` reports it in (M6: `on_delete = CASCADE`). The drift
check compares through this one function, so the DDL and the comparison cannot
disagree about the name of an action. -/
def FkAction.sql : FkAction → String
  | .noAction => "NO ACTION"
  | .restrict => "RESTRICT"
  | .cascade => "CASCADE"
  | .setNull => "SET NULL"

/-- A foreign key: `columns` of this table reference `refColumns` of
`refTable`. -/
structure ForeignKey where
  columns : List String
  refTable : String
  refColumns : List String
  onDelete : FkAction
deriving Repr, DecidableEq, Inhabited

/-- `s` with every `q` doubled — SQL's escape inside a quoted name (`"`) or a
text literal (`'`). Written over `List Char` rather than as `s.replace`, so
that the KERNEL evaluates it: `String.replace` is a searcher loop the kernel
does not reduce, so no statement whose text passed through it could be pinned
by `kernel_decide` (found when an authorization server's data migrations had to
be pinned to the SQL their suite tested). The result is the same as
`s.replace` of the one-character pattern by its double. -/
def doubleChar (q : Char) (s : String) : String :=
  String.ofList (s.toList.flatMap fun c => if c = q then [c, c] else [c])

/-- Quote an identifier for DDL: `"` doubled inside `"…"`. Identifiers come
from Lean source, never from user input; this is so a name containing a quote
produces correct DDL rather than broken DDL. -/
def quoteIdent (s : String) : String := "\"" ++ doubleChar '"' s ++ "\""

/-- A comma-separated, quoted column list. -/
def quoteIdents (cs : List String) : String :=
  String.intercalate ", " (cs.map quoteIdent)

/-- The table-constraint clause for a foreign key, as it appears inside
`CREATE TABLE`. -/
def ForeignKey.ddl (fk : ForeignKey) : String :=
  s!"FOREIGN KEY ({quoteIdents fk.columns}) REFERENCES {quoteIdent fk.refTable} \
    ({quoteIdents fk.refColumns}) ON DELETE {fk.onDelete.sql}"

/-- The statement that creates an index on table `table`.

NOT `IF NOT EXISTS`, for the same reason the migration tool refuses it for
tables: an index that already exists when a step says to create it means the
database is not in the state the plan claims. The bootstrap path
(`Table.createSqlAll`) states its own idempotence separately. -/
def Index.createSql (table : String) (ix : Index) : String :=
  let kw := if ix.unique then "CREATE UNIQUE INDEX" else "CREATE INDEX"
  s!"{kw} {quoteIdent ix.name} ON {quoteIdent table} ({quoteIdents ix.columns})"

/-- `DROP INDEX`. -/
def Index.dropSql (name : String) : String := s!"DROP INDEX {quoteIdent name}"

end Orm
