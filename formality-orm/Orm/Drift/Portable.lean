-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Drift.Portable — the boot-time schema check over ANY store that runs a
statement as data. The SQLite-free half of `Orm.Drift`.

`Orm.Drift`'s header is the account of what the check compares and why; this
module holds every part of it that is not leansqlite: the findings (`Drift`),
SQLite's affinity rule, the pragmas as `WireStatement`s, their pure decoders
(`Orm.DriftRead`), the comparisons, and the check itself over an
`Orm.Exec m` (`checkSchemaVia`, `verifySchemaVia`). `Orm.Drift` is these at
leansqlite's `execWire`, and nothing else.

WHY A MODULE OF ITS OWN. A Cloudflare Durable Object runs this check through
its own `exec` — a migration runner hands it a store, not a connection — and
the Worker's wasm module cannot link leansqlite. While the check lived in
`Orm.Drift` its *interface* was portable and its *module* was not: importing
it reached `Orm.Async` → `Orm.Run` → `SQLite`. `Orm.All` pins the split:
`#forbid_runtime_imports from Orm.Drift.Portable : SQLite Orm.Run Orm.Async`.
-/
public import Orm.Wire
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-! ## What the pragma tells us -/

/-- One row of `PRAGMA table_info`, as we use it. -/
structure PhysicalColumn where
  /-- The column name as the database has it. -/
  name : String
  /-- The DECLARED type text, verbatim — free-form in SQLite. -/
  declType : String
  /-- The `notnull` flag. -/
  notNull : Bool
  /-- Part of the primary key. -/
  primaryKey : Bool
  /-- Does the column have a `DEFAULT` clause?

  **Read because its absence is what makes an extra column unwritable.** An
  `INSERT` built from the declaration omits every column the declaration does
  not mention. If the database has such a column `NOT NULL` with no default,
  that insert fails at run time — SQLite error 19 — while startup reported only
  an informational note. See `Drift.extraColumnUnwritable`.

  `PRAGMA table_info` returns it in column 4. It was skipped until 2026-09-19,
  and `readPhysical`'s own comment NAMED column 4 as `dflt` while reading 1, 2,
  3 and 5 — the field was documented and not read, which is how the gap
  survived review.

  Since 2026-11-10 the DEFAULT's SQL TEXT (`dflt_value`, e.g. `0`, `''`), not
  only its presence: `checkDefaults` compares it with the DEFAULTs the
  database is expected to carry. -/
  dflt : Option String
deriving Repr, Inhabited

/-- Does the column have a `DEFAULT` clause? -/
def PhysicalColumn.hasDefault (p : PhysicalColumn) : Bool := p.dflt.isSome

/-- One index as `PRAGMA index_list` + `PRAGMA index_info` report it. -/
structure PhysicalIndex where
  name : String
  unique : Bool
  /-- `c` (CREATE INDEX), `u` (an inline UNIQUE constraint) or `pk` (the
  primary key's own index). Measured in `research/txn-probe.out` M6. -/
  origin : String
  /-- The indexed columns, in index order. -/
  columns : List String
deriving Repr, Inhabited

/-- One foreign key as `PRAGMA foreign_key_list` reports it, its rows grouped by
`id` and ordered by `seq`. `onDelete` is SQLite's spelling, compared through
`FkAction.sql` — the same function that wrote the DDL. -/
structure PhysicalForeignKey where
  columns : List String
  refTable : String
  refColumns : List String
  onDelete : String
deriving Repr, Inhabited

/-- Does a physical foreign key implement this declared one exactly? -/
def PhysicalForeignKey.implements (p : PhysicalForeignKey) (fk : ForeignKey) : Bool :=
  p.columns == fk.columns && p.refTable == fk.refTable
    && p.refColumns == fk.refColumns && p.onDelete == fk.onDelete.sql

/-! ## SQLite type affinity

Implemented from SQLite's documented rules (datatype3.html §3.1), in order:

  1. contains "INT"                                  -> INTEGER
  2. contains "CHAR", "CLOB" or "TEXT"                -> TEXT
  3. contains "BLOB", or is empty                     -> BLOB
  4. contains "REAL", "FLOA" or "DOUB"                -> REAL
  5. otherwise                                        -> NUMERIC

The rules are ordered and the FIRST match wins — which is why `POINT` is
NUMERIC but `VARCHAR` is TEXT and `INTEGER` beats everything. Getting the order
wrong would, for instance, classify "FLOATING POINT" as REAL when SQLite
classifies it INTEGER (because it contains "INT"). That is not a hypothetical;
it is the example SQLite's own documentation uses. -/

/-- SQLite's five type affinities. -/
inductive Affinity where
  | integer | text | blob | real | numeric
deriving Repr, DecidableEq, Inhabited

/-- SQLite's affinity determination algorithm, rules applied in order. -/
def affinityOf (declType : String) : Affinity :=
  let t := declType.toUpper
  if (t.splitOn "INT").length > 1 then .integer
  else if (t.splitOn "CHAR").length > 1
       || (t.splitOn "CLOB").length > 1
       || (t.splitOn "TEXT").length > 1 then .text
  else if (t.splitOn "BLOB").length > 1 || t.trimAscii.isEmpty then .blob
  else if (t.splitOn "REAL").length > 1
       || (t.splitOn "FLOA").length > 1
       || (t.splitOn "DOUB").length > 1 then .real
  else .numeric

/-- The affinity a declared `SqlType` requires of the physical column. -/
def SqlType.affinity : SqlType → Affinity
  | .int => .integer
  | .text => .text
  | .float => .real

/-! ## Findings -/

/-- One way the database can disagree with the declaration. -/
inductive Drift where
  /-- The table is absent from the database entirely. -/
  | missingTable (table : String)
  /-- A declared column is not in the physical table. -/
  | missingColumn (table col : String) (available : List String)
  /-- A column exists but its affinity is wrong. -/
  | typeMismatch (table col : String) (declared : SqlType) (physical : String)
  /-- A column exists but is nullable where the declaration says NOT NULL, or
  the reverse. -/
  | nullabilityMismatch (table col : String) (declaredNullable physicalNullable : Bool)
  /-- The database has a column the declaration does not mention, **and the
  column can be left out of an `INSERT`**. Informational: harmless for a layer
  that never selects `*`, but it means the declaration is stale. -/
  | extraColumn (table col : String)
  /-- The database has a column the declaration does not mention, and it is
  `NOT NULL` with **no `DEFAULT`** — so every `INSERT` this layer generates,
  which omits it, will fail.

  **Fatal, and the split from `extraColumn` is the whole point.** The old
  classification reasoned that "a column the declaration ignores cannot corrupt
  a decode" — which is true, and is about READS. An `INSERT` built from the
  declaration omits the column, and whether that is survivable depends on a fact
  the declaration does not record: does the physical column have a usable
  default?

  Measured on 2026-09-19, before this constructor existed:

  ```
  physical: [id, a, b NOT NULL (no default)]   declared: [id, a]
  verifySchema SAID OK  -> the server STARTS
  stale-code INSERT omitting "b": FAILED at RUNTIME
      -- NOT NULL constraint failed: t.b (error code: 19)
  ```

  So the boot gate passed a database the code could not write to, and reported
  it as a note. Rollback is the likeliest way to produce this shape — roll the
  schema back past a column the running code still does not know about — which
  is how a rollback investigation found it, but the defect
  is this layer's and independent of rollback.

  A primary key is excluded: `INTEGER PRIMARY KEY` is the rowid alias and SQLite
  fills it in, so it is writable without a `DEFAULT` clause. -/
  | extraColumnUnwritable (table col : String)
  /-- The declaration itself is inconsistent: a constraint names a column the
  table does not have, or a foreign key a table the schema does not declare.
  Fatal — the boot gate cannot compare a declaration against the disk when the
  declaration does not mean anything. -/
  | illFormed (table : String)
  /-- A declared UNIQUE index is absent from the database. **Fatal, and the
  reason this axis exists**: the declaration says "two rows cannot share these
  values", the code above may rely on it to be race-free (`insertUnlessConflict`
  does), and the database would accept the duplicate. -/
  | missingUnique (table index : String) (columns : List String)
  /-- A declared plain index is absent. Informational: a missing index makes
  queries slow, never wrong. -/
  | missingIndex (table index : String)
  /-- An index of that name exists, but over different columns or with
  different uniqueness. Fatal when either side is unique. -/
  | indexMismatch (table index : String)
      (declaredColumns physicalColumns : List String) (declaredUnique physicalUnique : Bool)
  /-- The database has a UNIQUE index (or an inline `UNIQUE` constraint) the
  declaration does not mention. **Fatal**, by the `extraColumnUnwritable`
  argument: the database refuses writes the declaration says are fine. -/
  | extraUnique (table index : String) (columns : List String)
  /-- The database has a plain index the declaration does not mention.
  Informational. -/
  | extraIndex (table index : String)
  /-- A declared foreign key is absent (or differs — columns, referenced table,
  referenced columns or ON DELETE). Fatal: a reference the code believes is
  enforced is not. -/
  | missingForeignKey (table : String) (fk : ForeignKey)
  /-- The database has a foreign key the declaration does not mention. Fatal:
  it refuses writes (or cascades deletes) the code does not know about. -/
  | extraForeignKey (table : String) (fk : PhysicalForeignKey)
  /-- The schema declares foreign keys, and this connection does not enforce
  them (`PRAGMA foreign_keys` is 0). Fatal: every declared foreign key is then
  decoration. SQLite opens with enforcement OFF (`research/txn-probe.out` M0);
  `Conn.open` turns it on. -/
  | foreignKeysNotEnforced
  /-- A declared column the caller says carries `DEFAULT expected` has no
  DEFAULT. **Fatal**: every `INSERT` that leaves the column out — an older
  binary's, which does not know it, or this one's when it omits it — now
  fails on a NOT NULL column (SQLite error 19). The shape a table rebuild that
  forgot its DEFAULTs leaves behind (the migration tool's type change, until
  2026-11-10). -/
  | missingDefault (table col expected : String)
  /-- The column's DEFAULT is another expression than the expected one.
  **Fatal**: an omitting `INSERT` writes a value the history did not say. -/
  | defaultMismatch (table col expected physical : String)
  /-- The column has a DEFAULT nobody said it carries. Informational: it
  makes no write fail, and refusing it would refuse every hand-built database
  `Migrate.Baseline` adopts (a DEFAULT is not expressible in a plan). -/
  | unexpectedDefault (table col physical : String)
deriving Repr

/-- Is this finding fatal (as opposed to informational)?

`extraColumn` is survivable: a column the declaration ignores cannot corrupt a
decode, and one that can be omitted from an `INSERT` cannot break a write
either.

`extraColumnUnwritable` is NOT, and that distinction is the 2026-09-19 fix. The
reasoning that made every extra column survivable was about reads; writes need
the column to be omittable, which needs a default. See the constructor. -/
def Drift.isFatal : Drift → Bool
  | .extraColumn _ _ => false
  | .missingIndex _ _ => false
  | .extraIndex _ _ => false
  | .indexMismatch _ _ _ _ du pu => du || pu
  | .unexpectedDefault _ _ _ => false
  | _ => true

/-- A human-readable line for one finding. These are the strings an operator
sees at 3am, so they name the table, the column, and both sides of the
disagreement. -/
def Drift.describe : Drift → String
  | .missingTable t =>
      s!"table \"{t}\" does not exist in the database"
  | .missingColumn t c avail =>
      s!"table \"{t}\": declared column \"{c}\" is missing; \
         database has [{String.intercalate ", " avail}]"
  | .typeMismatch t c declared physical =>
      s!"table \"{t}\".\"{c}\": declared {declared.sqlName} \
         (affinity {repr declared.affinity}), but database says \
         \"{physical}\" (affinity {repr (affinityOf physical)})"
  | .nullabilityMismatch t c dn pn =>
      let s (b : Bool) := if b then "NULL" else "NOT NULL"
      s!"table \"{t}\".\"{c}\": declared {s dn}, but database says {s pn}"
  | .extraColumn t c =>
      s!"table \"{t}\": database has extra column \"{c}\" not in the declaration \
         (harmless, but the declaration is stale)"
  | .illFormed t =>
      s!"table \"{t}\": the DECLARATION is inconsistent — a constraint names a \
         column the table does not declare, an index has no columns or shares a \
         name, or a foreign key names an undeclared table or column"
  | .missingUnique t ix cs =>
      s!"table \"{t}\": declared UNIQUE index \"{ix}\" on [{String.intercalate ", " cs}] \
         is missing — the database would accept the duplicates the code relies \
         on it to refuse"
  | .missingIndex t ix =>
      s!"table \"{t}\": declared index \"{ix}\" is missing (slower, not wrong)"
  | .indexMismatch t ix dc pc du pu =>
      let u (b : Bool) := if b then "UNIQUE " else ""
      s!"table \"{t}\": index \"{ix}\" is declared {u du}on \
         [{String.intercalate ", " dc}], but the database has {u pu}on \
         [{String.intercalate ", " pc}]"
  | .extraUnique t ix cs =>
      s!"table \"{t}\": database has UNIQUE index \"{ix}\" on \
         [{String.intercalate ", " cs}] that the declaration does not mention — it \
         refuses writes the code believes are allowed"
  | .extraIndex t ix =>
      s!"table \"{t}\": database has extra index \"{ix}\" (harmless)"
  | .missingForeignKey t fk =>
      s!"table \"{t}\": declared foreign key {fk.ddl} is missing or differs"
  | .extraForeignKey t fk =>
      s!"table \"{t}\": database has foreign key \
         ({String.intercalate ", " fk.columns}) -> {fk.refTable} \
         ({String.intercalate ", " fk.refColumns}) ON DELETE {fk.onDelete} that the \
         declaration does not mention"
  | .foreignKeysNotEnforced =>
      "this connection has PRAGMA foreign_keys = 0, so no declared foreign key \
       is enforced — open it with Orm.Conn.open, which turns enforcement on"
  | .extraColumnUnwritable t c =>
      s!"table \"{t}\": database has extra column \"{c}\" not in the \
         declaration, and it is NOT NULL with no DEFAULT — every INSERT this \
         code generates omits it and will fail at run time (SQLite error 19). \
         Either add \"{c}\" to the declaration, or give it a DEFAULT, or drop \
         it. This is the shape a rollback past a column leaves behind."
  | .missingDefault t c e =>
      s!"table \"{t}\".\"{c}\": its history gave it DEFAULT {e}, and the database has \
         no DEFAULT — every INSERT that leaves the column out fails on it. A \
         table rebuild that did not carry its DEFAULTs leaves this shape."
  | .defaultMismatch t c e p =>
      s!"table \"{t}\".\"{c}\": expected DEFAULT {e}, but the database has DEFAULT {p}"
  | .unexpectedDefault t c p =>
      s!"table \"{t}\".\"{c}\": database has DEFAULT {p}, which nothing declared \
         (harmless to writes; the history does not explain it)"

/-! ## Reading the physical schema — its statements as DATA

Since 2026-11-12 the drift check's statements are `WireStatement`s
and its answers rows of `Param`s (`Orm.Wire`), decoded here by pure functions.
That is what lets a store NOT reached through leansqlite — a Cloudflare Durable
Object, whose `storage.sql` is driven from JavaScript — run the very check the
native boot runs: the same SQL text, the same decoder, one fact. The native
readers (`readPhysical`, …) are these at `execWire`; there is no second reader.
A probe recorded in a migration tool's research notes that a Durable
Object accepts every one of these pragmas and answers them in the same columns.

The pragmas take the table name as a literal, not a bound parameter — SQLite
does not allow `?1` in a pragma — so the name is interpolated. It comes from a
`Table` declaration in Lean source or from SQLite's own catalogue, never from
user input, so this is not an injection surface; the double-quote doubling is
belt-and-braces.

**Decoding, and why it is strict.** Each pragma's columns have a fixed storage
class in SQLite's source (`pragma.c`: `table_info` is `issisi`, `index_list`
`isisi`, `index_info` `iis`, `foreign_key_list` `iissssss`), so a cell of
another class is reported, never converted. A NULL reads as `""` in a TEXT
column and `0` in an INTEGER one — what leansqlite's `columnText` /
`columnInt64` returned for it when these readers read through them — EXCEPT
`dflt_value`, where NULL ("no DEFAULT clause") and `''` must stay apart
(`PhysicalColumn.dflt`). -/

/-- **What the drift check needs of a store**: run one statement, as data. -/
abbrev Exec (m : Type → Type) := WireStatement → m (Except OrmErr Outcome)

/-- A pragma over one name, as data. -/
def pragmaOn (pragma name : String) : WireStatement :=
  ⟨s!"PRAGMA {pragma}(\"{name.replace "\"" "\"\""}\")", #[], .rows⟩

/-- `PRAGMA table_info("t")`. -/
def tableInfoStmt (table : String) : WireStatement := pragmaOn "table_info" table
/-- `PRAGMA index_list("t")`. -/
def indexListStmt (table : String) : WireStatement := pragmaOn "index_list" table
/-- `PRAGMA index_info("ix")`. -/
def indexInfoStmt (index : String) : WireStatement := pragmaOn "index_info" index
/-- `PRAGMA foreign_key_list("t")`. -/
def foreignKeyListStmt (table : String) : WireStatement := pragmaOn "foreign_key_list" table
/-- `PRAGMA foreign_keys`: is enforcement on for this connection? -/
def foreignKeysStmt : WireStatement := ⟨"PRAGMA foreign_keys", #[], .rows⟩

namespace DriftRead

/-- Cell `i` of a row. -/
def cell (r : Array Param) (i : Nat) : Except String Param :=
  match r[i]? with
  | some p => .ok p
  | none => .error s!"a pragma row with {r.size} column(s), where column {i} was read"

/-- A TEXT cell; NULL reads as `""`. -/
def text (r : Array Param) (i : Nat) : Except String String := do
  match ← cell r i with
  | .text s => .ok s
  | .null => .ok ""
  | _ => .error s!"column {i} of a pragma row is not TEXT"

/-- An INTEGER cell; NULL reads as `0`. -/
def int (r : Array Param) (i : Nat) : Except String Int64 := do
  match ← cell r i with
  | .int v => .ok v
  | .null => .ok 0
  | _ => .error s!"column {i} of a pragma row is not an INTEGER"

/-- A TEXT-or-NULL cell, NULL kept apart from `''`. -/
def textOrNull (r : Array Param) (i : Nat) : Except String (Option String) := do
  match ← cell r i with
  | .text s => .ok (some s)
  | .null => .ok none
  | _ => .error s!"column {i} of a pragma row is not TEXT or NULL"

/-- One `table_info` row: 0=cid 1=name 2=type 3=notnull 4=dflt_value 5=pk. -/
def tableInfoRow (r : Array Param) : Except String PhysicalColumn := do
  pure { name := ← text r 1, declType := ← text r 2, notNull := (← int r 3) != 0
       , primaryKey := (← int r 5) != 0, dflt := ← textOrNull r 4 }

/-- One `index_list` row: 0=seq 1=name 2=unique 3=origin 4=partial. -/
def indexListRow (r : Array Param) : Except String (String × Bool × String) := do
  pure (← text r 1, (← int r 2) != 0, ← text r 3)

/-- One `index_info` row: 0=seqno 1=cid 2=name. -/
def indexInfoRow (r : Array Param) : Except String (Int64 × String) := do
  pure (← int r 0, ← text r 2)

/-- One `foreign_key_list` row: 0=id 1=seq 2=table 3=from 4=to 5=on_update
6=on_delete 7=match. -/
def foreignKeyRow (r : Array Param) :
    Except String (Int64 × Int64 × String × String × String × String) := do
  pure (← int r 0, ← int r 1, ← text r 2, ← text r 3, ← text r 4, ← text r 6)

/-- The foreign keys, from `foreign_key_list`'s rows: grouped by `id`,
ordered by `seq`. -/
def groupForeignKeys (rows : Array (Int64 × Int64 × String × String × String × String)) :
    List PhysicalForeignKey :=
  let ids := (rows.map (·.1)).toList.eraseDups
  ids.map fun id =>
    let mine := (rows.filter (·.1 == id)).qsort (fun a b => a.2.1 < b.2.1)
    let first := mine[0]!
    { columns := mine.toList.map (·.2.2.2.1)
      refTable := first.2.2.1
      refColumns := mine.toList.map (·.2.2.2.2.1)
      onDelete := first.2.2.2.2.2 }

end DriftRead

/-- Run a pragma and decode its rows; a decoding failure is the store's
answer not having the pragma's shape, reported as such. -/
def readRows [Monad m] (exec : Exec m) (w : WireStatement)
    (row : Array Param → Except String α) : ExceptT OrmErr m (Array α) := do
  let r : Except OrmErr Outcome ← ExceptT.lift (exec w)
  match r with
  | .error e => throw e
  | .ok (.rows rs) =>
    match rs.mapM row with
    | .ok xs => pure xs
    | .error why => throw (Outcome.malformed s!"{w.sql}: {why}")
  | .ok _ => throw (Outcome.malformed s!"{w.sql} reported no rows")

/-- `PRAGMA table_info` for one table. Empty when there is no such table. -/
def readPhysicalVia [Monad m] (exec : Exec m) (table : String) :
    ExceptT OrmErr m (Array PhysicalColumn) :=
  readRows exec (tableInfoStmt table) DriftRead.tableInfoRow

/-- A table's indexes: `PRAGMA index_list`, then `PRAGMA index_info` for each. -/
def readIndexesVia [Monad m] (exec : Exec m) (table : String) :
    ExceptT OrmErr m (List PhysicalIndex) := do
  let heads ← readRows exec (indexListStmt table) DriftRead.indexListRow
  let mut out : List PhysicalIndex := []
  for (name, unique, origin) in heads do
    let cols ← readRows exec (indexInfoStmt name) DriftRead.indexInfoRow
    let ordered := (cols.qsort (fun a b => a.1 < b.1)).toList.map (·.2)
    out := out ++ [{ name, unique, origin, columns := ordered }]
  return out

/-- A table's foreign keys, from `PRAGMA foreign_key_list`. -/
def readForeignKeysVia [Monad m] (exec : Exec m) (table : String) :
    ExceptT OrmErr m (List PhysicalForeignKey) := do
  return DriftRead.groupForeignKeys (← readRows exec (foreignKeyListStmt table) DriftRead.foreignKeyRow)

/-- Is foreign-key enforcement on? (A Durable Object answers 1, and cannot be
made to enforce less: measured against the platform.) -/
def foreignKeysEnforcedVia [Monad m] (exec : Exec m) : ExceptT OrmErr m Bool := do
  let rs ← readRows exec foreignKeysStmt (DriftRead.int · 0)
  return match rs[0]? with
    | some v => v != 0
    | none => false

/-! ## Comparing constraints — PURE, so it can carry a `Formality.Spec`

The reading above runs in a store's monad; the decision is not. Splitting them is what lets
`Orm.TxnTheory.drift_unique_spec` prove that the check refuses a missing UNIQUE
index, with the columns-only checker this file used to be as the
counterexample. -/

/-- Compare a table's declared indexes with the physical ones. Matched by
NAME: the name is what a migration drops and what SQLite reports. The primary
key's own index (`origin = pk`) is not a declared index and is skipped. -/
def checkIndexes (t : Table) (ps : List PhysicalIndex) : List Drift :=
  let declared := t.indexes.flatMap fun ix =>
    match ps.find? (·.name == ix.name) with
    | none =>
        if ix.unique then [Drift.missingUnique t.name ix.name ix.columns]
        else [Drift.missingIndex t.name ix.name]
    | some p =>
        if p.columns == ix.columns && p.unique == ix.unique then []
        else [Drift.indexMismatch t.name ix.name ix.columns p.columns ix.unique p.unique]
  let names := t.indexes.map (·.name)
  let extras := ps.filterMap fun p =>
    if p.origin == "pk" || names.contains p.name then none
    else if p.unique then some (Drift.extraUnique t.name p.name p.columns)
    else some (Drift.extraIndex t.name p.name)
  declared ++ extras

/-- Compare a table's declared foreign keys with the physical ones, as sets:
each declared one must be implemented by some physical one, and each physical
one must implement some declared one. -/
def checkForeignKeys (t : Table) (ps : List PhysicalForeignKey) : List Drift :=
  let missing := t.foreignKeys.filterMap fun fk =>
    if ps.any (·.implements fk) then none else some (Drift.missingForeignKey t.name fk)
  let extra := ps.filterMap fun p =>
    if t.foreignKeys.any p.implements then none else some (Drift.extraForeignKey t.name p)
  missing ++ extra

/-- **Can an `INSERT` leave this column out?** SQLite fills it with its DEFAULT,
with NULL when it is nullable, or — for the rowid alias — with a fresh key.
One of the three, or every INSERT that omits it fails (error 19). -/
def PhysicalColumn.omittable (p : PhysicalColumn) : Bool :=
  !p.notNull || p.hasDefault || p.primaryKey

/-- **How a column the declaration does not name is reported** — PURE, so the
2026-09-19 rule carries a theorem (`ConstraintTheory.classifyExtra_fatal_iff`):
fatal exactly when an `INSERT` built from the declaration, which omits it,
cannot succeed. This is also the condition a migration tool's compatibility
model assumes of a database an older binary serves, so the boot gate checks on
disk what that theorem assumes. -/
def classifyExtra (table : String) (p : PhysicalColumn) : Drift :=
  if p.omittable then .extraColumn table p.name else .extraColumnUnwritable table p.name

/-- Find a physical column by name. -/
private def findPhysical (ps : Array PhysicalColumn) (n : String) :
    Option PhysicalColumn :=
  ps.find? (fun p => p.name = n)

/-- Compare one declared column against the physical table. -/
@[no_expose] def checkColumn (tableName : String) (ps : Array PhysicalColumn) (c : Column) :
    List Drift :=
  match findPhysical ps c.name with
  | none => [.missingColumn tableName c.name (ps.toList.map (·.name))]
  | some p =>
    let typeDrift :=
      if affinityOf p.declType == c.type.affinity then []
      else [Drift.typeMismatch tableName c.name c.type p.declType]
    -- `PRAGMA table_info` reports notnull = 0 for an INTEGER PRIMARY KEY even
    -- though it cannot hold NULL, so a primary key counts as NOT NULL.
    let physNullable := !(p.notNull || p.primaryKey)
    let nullDrift :=
      if physNullable == c.nullable then []
      else [Drift.nullabilityMismatch tableName c.name c.nullable physNullable]
    typeDrift ++ nullDrift

/-- **Compare a table's declared columns' DEFAULTs with the expected ones** —
PURE, so the rule carries a theorem (`ConstraintTheory.defaultsSpec`). Only
declared columns: an undeclared one is `classifyExtra`'s, and a missing one
is `missingColumn`. -/
def checkDefaults (t : String) (expected : ColumnDefaults) (declared : List Column)
    (ps : List PhysicalColumn) : List Drift :=
  declared.filterMap fun c =>
    match ps.find? (·.name == c.name) with
    | none => none
    | some p =>
      match expected.lookup c.name, p.dflt with
      | none, none => none
      | some e, none => some (.missingDefault t c.name e)
      | some e, some x => if e == x then none else some (.defaultMismatch t c.name e x)
      | none, some x => some (.unexpectedDefault t c.name x)

/-- Check one declared table against the store, `expected` its DEFAULTs. -/
def checkTableVia [Monad m] (exec : Exec m) (t : Table) (expected : ColumnDefaults := []) :
    ExceptT OrmErr m (List Drift) := do
  let ps ← readPhysicalVia exec t.name
  -- An empty pragma result means "no such table". SQLite reports this by
  -- returning zero rows rather than by raising, so it must be tested for.
  if ps.isEmpty then
    return [.missingTable t.name]
  let declared := t.columns.flatMap (checkColumn t.name ps)
  let declaredNames := t.columns.map (·.name)
  -- Can an `INSERT` that omits an undeclared column succeed? `classifyExtra`
  -- decides, and `ConstraintTheory.classifyExtra_fatal_iff` says what.
  let extras := ps.toList.filterMap fun p =>
    if declaredNames.contains p.name then none else some (classifyExtra t.name p)
  let constraints :=
    checkIndexes t (← readIndexesVia exec t.name) ++ checkForeignKeys t (← readForeignKeysVia exec t.name)
  return declared ++ extras ++ constraints ++ checkDefaults t.name expected t.columns ps.toList

/-- Check a whole list of declared tables: the declaration's own consistency,
each table against the store, and — when anything declares a foreign key —
that the store enforces them. -/
def checkSchemaVia [Monad m] (exec : Exec m) (ts : List Table) (defaults : SchemaDefaults := []) :
    ExceptT OrmErr m (List Drift) := do
  let mut out : List Drift := []
  for t in ts do
    if !(t.wellFormed && t.resolvesIn ts) then
      out := out ++ [.illFormed t.name]
    out := out ++ (← checkTableVia exec t ((defaults.lookup t.name).getD []))
  if ts.any (!·.foreignKeys.isEmpty) && !(← foreignKeysEnforcedVia exec) then
    out := out ++ [.foreignKeysNotEnforced]
  return out

/-! ## The boot gate -/

/-- Render findings as a multi-line report. -/
def Drift.report (ds : List Drift) : String :=
  String.intercalate "\n" (ds.map (fun d =>
    let tag := if d.isFatal then "  DRIFT " else "  note  "
    tag ++ d.describe))

/-- The verdict on a set of findings: `.ok ()` unless one is fatal. -/
def Drift.verdict (ts : List Table) (ds : List Drift) : Except OrmErr Unit :=
  let fatal := ds.filter (·.isFatal)
  if fatal.isEmpty then
    .ok ()
  else
    .error (.sqlite s!"schema drift: the database does not match the \
      declared schema\n{Drift.report ds}\n  \
      ({fatal.length} fatal finding(s) across {ts.length} declared table(s))")

/-- **The boot check, on any store that runs a statement as data** — the
native one is this at `execWire`; a Durable Object host passes its own
`exec`. -/
def verifySchemaVia [Monad m] (exec : Exec m) (ts : List Table) (defaults : SchemaDefaults := []) :
    m (Except OrmErr Unit) := do
  match ← (checkSchemaVia exec ts defaults).run with
  | .error e => return .error e
  | .ok ds => return Drift.verdict ts ds

end Orm
