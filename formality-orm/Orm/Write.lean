-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Write — INSERT, UPDATE, DELETE.

Same principle as SELECT: the column list drives the SQL text, and the VALUES
supplied must have the Lean type that same list dictates.

For INSERT this needs a heterogeneous list: inserting into
`[id : INTEGER, body : TEXT]` must demand an `Int64` and a `String`, in that
order. `RowType` already computes exactly that tuple type, so we reuse it —
the type of the values you insert is the same type a row reads back as.
-/
public import Orm.Query
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-! ## Turning a row-shaped tuple back into parameters

`paramsOfRow` is the mirror of `readRowFrom`: it walks the column list and the
tuple in lockstep, producing one `Param` per column. Because its argument type
is `RowType cs`, you cannot pass a tuple of the wrong length or the wrong element
types — that is a type error at the call site.

Nullable columns become `Option`, which maps to `Param.null` when absent.
-/
def paramsOfRow : (cs : List Column) -> RowType cs -> Array Param
  | [], _ => #[]
  | [c], v => #[paramOfColumn c v]
  | c :: c2 :: rest, v => #[paramOfColumn c v.1] ++ paramsOfRow (c2 :: rest) v.2
where
  /-- One column's value to a `Param`, honouring nullability. -/
  paramOfColumn (c : Column) (v : c.asType) : Param := by
    unfold Column.asType at v
    match h : c.nullable with
    | false =>
        rw [h] at v
        exact Param.ofType c.type v
    | true =>
        rw [h] at v
        exact match v with
          | none => Param.null
          | some x => Param.ofType c.type x

/-! ## INSERT -/

/--
The plain `Column` list underlying a list of checked column references.

Written as an explicit `@[reducible]` structural recursion rather than as
`target.map (·.col)`, for the same transparency reason that makes `col%` splice
a literal `ColRef.mk`. Typeclass synthesis unfolds only at *reducible*
transparency, and `List.map` is not reducible enough: with `RowType (List.map
(·.col) [bodyCol, idCol])` as the expected type, `RowType` could not reduce past
the stuck `List.map` application, so `OfNat` synthesis failed and a numeric
literal in a multi-column INSERT would not elaborate:

    { target := [bodyCol, idCol], values := ("hi", 1) }
      -- failed to synthesize OfNat (RowType (List.map (fun x => x.col) [idCol])) 1

The literal had to be ascribed `(1 : Int64)`. `colsOf` reduces structurally, so
`RowType (colsOf [bodyCol, idCol])` reduces all the way to `String × Int64` and
the literal elaborates.

(Only the LAST element of the tuple was affected, which is what made the bug
easy to miss: the head positions get their expected type propagated eagerly,
while the tail is unified through `RowType`'s recursive case.)
-/
@[reducible] def colsOf {t : Table} : List (ColRef t) → List Column
  | [] => []
  | c :: cs => c.col :: colsOf cs

/-- `colsOf` agrees with the `List.map` it replaces — so the theorems in
`Orm.Theory`, which are stated in terms of `List.map`, still apply. -/
theorem colsOf_eq_map {t : Table} (cs : List (ColRef t)) :
    colsOf cs = cs.map (·.col) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [colsOf, ih]

/-- An INSERT into table `t` targeting `cols`, supplying values of exactly the
types `cols` dictates. -/
structure Insert (t : Table) where
  /-- The columns being written, each checked to belong to `t`. -/
  target : List (ColRef t)
  /-- The values, whose type is COMPUTED from `target`. -/
  values : RowType (colsOf target)

/-- Render an INSERT to SQL. -/
def Insert.toSql {t : Table} (i : Insert t) : String :=
  let cs := colsOf i.target
  let names := quoteNames cs
  let holes := String.intercalate ", " ((List.range cs.length).map (fun n => s!"?{n + 1}"))
  s!"INSERT INTO \"{t.name}\" ({names}) VALUES ({holes})"

/-- The parameters an INSERT binds, in column order. -/
def Insert.params {t : Table} (i : Insert t) : Array Param :=
  paramsOfRow (colsOf i.target) i.values

/-! ## UPDATE

An assignment pairs a checked column with a value of that column's type, so
`SET body = 42` does not compile. -/

/--
One `SET col = value` assignment.

`value`'s type is `col.col.asType` — the column's type INCLUDING nullability —
rather than `col.col.type.asType`. The difference matters: with the latter, a
nullable column's assignment took the bare underlying type, so
`SET display_name = NULL` was not expressible at all. A schema with a nullable
column could set it but never clear it, which is a silent hole rather than a
compile error.

With `Column.asType`, a nullable column's assignment takes `Option String`, so
`value := none` renders NULL and `value := some "Ada"` renders the string, while
a NOT NULL column still takes the bare value and cannot be set to NULL.
-/
structure Assign (t : Table) where
  col : ColRef t
  value : col.col.asType

/-- An UPDATE over table `t`. -/
structure Update (t : Table) where
  /-- The assignments. At least one is expected; an empty list renders invalid
  SQL, which `toSql` reports by producing a query SQLite will reject. -/
  set : List (Assign t)
  /-- Optional WHERE clause. -/
  where? : Option (Cond t) := none

/-- Render an UPDATE. Placeholders are numbered SET-first, then WHERE, matching
`Update.params`. -/
def Update.toSql {t : Table} (u : Update t) : String :=
  let sets := u.set.zipIdx.map (fun (a, n) => s!"\"{a.col.col.name}\" = ?{n + 1}")
  let base := s!"UPDATE \"{t.name}\" SET " ++ String.intercalate ", " sets
  match u.where? with
  | none => base
  | some c => base ++ " WHERE " ++ (c.toSqlFrom (u.set.length + 1)).1

/-- The parameters an UPDATE binds: the SET values, then the WHERE values.

Reuses `paramsOfRow.paramOfColumn`, which already handles the nullable case by
mapping `none` to `Param.null` — the same function `INSERT` uses, so the two
write paths cannot disagree about how a NULL is bound. -/
def Update.params {t : Table} (u : Update t) : Array Param :=
  let setParams :=
    (u.set.map (fun a => paramsOfRow.paramOfColumn a.col.col a.value)).toArray
  match u.where? with
  | none => setParams
  | some c => setParams ++ c.params

/-! ## DELETE -/

/-- A DELETE from table `t`. -/
structure Delete (t : Table) where
  where? : Option (Cond t) := none

/-- Render a DELETE. -/
def Delete.toSql {t : Table} (d : Delete t) : String :=
  let base := s!"DELETE FROM \"{t.name}\""
  match d.where? with
  | none => base
  | some c => base ++ " WHERE " ++ (c.toSqlFrom 1).1

/-- The parameters a DELETE binds. -/
def Delete.params {t : Table} (d : Delete t) : Array Param :=
  match d.where? with
  | none => #[]
  | some c => c.params

/-! ## CREATE TABLE

Generated from the schema too, so the physical table cannot disagree with the
declaration the queries are checked against. -/

/-- The SQLite type name for a SQL type. -/
def SqlType.sqlName : SqlType -> String
  | .int => "INTEGER"
  | .text => "TEXT"
  | .float => "REAL"

/-- What a PRIMARY KEY column needs AFTER `PRIMARY KEY` to be NOT NULL.

**`NOT NULL` is implied by PRIMARY KEY only for `INTEGER PRIMARY KEY`** — the
rowid alias, which cannot hold NULL. For any other type SQLite keeps a
documented legacy bug: a `TEXT PRIMARY KEY` accepts NULL, and accepts it more
than once, because NULLs are distinct under UNIQUE. Measured on SQLite 3.50.4,
2026-10-11:

    CREATE TABLE c ("id" TEXT PRIMARY KEY, "x" INTEGER NOT NULL);
    INSERT INTO c VALUES (NULL, 1); INSERT INTO c VALUES (NULL, 2);
    SELECT count(*), sum(id IS NULL) FROM c;     -- 2|2: two rows, both keyless

This function used to emit no `NOT NULL` for any primary key, with the comment
"implied by PRIMARY KEY and would be redundant" — true of the only primary keys
in the tree then (all `INTEGER`), false of the first `TEXT` one (a marketplace's
conversations, whose key IS the uniqueness guarantee).

TheoDD-comment-required: regression theorem added — `Column.pkNotNull_of_ne_int`
(with `Column.ddl_primaryKey`, which puts the clause in every key's DDL), and it
fails under mutation (the clause emptied) (checked). -/
def Column.pkNotNull (c : Column) : String :=
  match c.type with
  | .int => ""
  | _ => " NOT NULL"

/-- Render one column's DDL.

An INTEGER PRIMARY KEY is emitted as such (SQLite then autoassigns it on INSERT);
any other primary key also says `NOT NULL` — see `pkNotNull`. -/
def Column.ddl (c : Column) : String :=
  match c.primaryKey with
  | true => s!"\"{c.name}\" {c.type.sqlName} PRIMARY KEY{c.pkNotNull}"
  | false =>
    let nn := match c.nullable with
      | false => " NOT NULL"
      | true => ""
    s!"\"{c.name}\" {c.type.sqlName}{nn}"

/-- Every primary key's DDL ends in its `pkNotNull` clause. -/
theorem Column.ddl_primaryKey (c : Column) (h : c.primaryKey = true) :
    c.ddl = s!"\"{c.name}\" {c.type.sqlName} PRIMARY KEY{c.pkNotNull}" := by
  simp [Column.ddl, h]

/-- **A non-INTEGER primary key is declared NOT NULL**, so SQLite's legacy
NULL-in-primary-key behaviour (see `pkNotNull`) cannot make the key non-unique.
With `ddl_primaryKey`, this is the rendered DDL of every such column. -/
theorem Column.pkNotNull_of_ne_int (c : Column) (h : c.type ≠ .int) :
    c.pkNotNull = " NOT NULL" := by
  unfold Column.pkNotNull; split <;> simp_all

/-- And an INTEGER one is unchanged: it is the rowid alias, already NOT NULL,
and the existing databases in this tree were created with exactly that text. -/
theorem Column.pkNotNull_int (c : Column) (h : c.type = .int) : c.pkNotNull = "" := by
  simp [Column.pkNotNull, h]

/-- The body of `CREATE TABLE` — every column, then every foreign key as a
table constraint. ONE function, used by the bootstrap below and by the
migration tool's create-table and table-rebuild paths, so a table
created by any of the three has the same foreign keys. (A rebuild that forgot
them would silently drop the table's references — the bug class this exists to
make unwritable.) -/
def Table.bodyDdl (t : Table) : String :=
  String.intercalate ", " (t.columns.map (·.ddl) ++ t.foreignKeys.map (·.ddl))

/-! ### DEFAULT clauses — a physical fact the declaration does not carry

`Column` records no DEFAULT, and `Column.ddl` renders none, so a table this
layer creates has none. A table can still HAVE them: the migration tool's
`addColumn` of a NOT NULL column must give one (SQLite refuses the column
otherwise), so its DEFAULTs are a fact of the migration history rather than
of the declaration. Whoever rebuilds such a table must say them again, or
they are lost — and an `INSERT` that leaves the column out goes from
succeeding to failing. -/

/-- The DEFAULT clauses of one table: column name → the default's SQL text,
exactly as `PRAGMA table_info` reports it in `dflt_value` (`0`, `''`). -/
abbrev ColumnDefaults := List (String × String)

/-- The DEFAULTs of a whole schema: table name → its columns' DEFAULT clauses.
`[]` says "none anywhere", which is true of every table this layer creates
(`Column.ddl` renders no DEFAULT); `Orm.verifySchema` defaults to it. -/
abbrev SchemaDefaults := List (String × ColumnDefaults)

/-- One column's DDL with its DEFAULT clause, if it has one. -/
def Column.ddlWith (dflt : Option String) (c : Column) : String :=
  match dflt with
  | some d => c.ddl ++ " DEFAULT " ++ d
  | none => c.ddl

/-- `bodyDdl`, carrying the DEFAULT clauses `ds` gives. ONE renderer: the
plain body is this with none (`bodyDdlWith_nil`). -/
def Table.bodyDdlWith (ds : ColumnDefaults) (t : Table) : String :=
  String.intercalate ", "
    (t.columns.map (fun c => c.ddlWith (ds.lookup c.name)) ++ t.foreignKeys.map (·.ddl))

theorem Table.bodyDdlWith_nil (t : Table) : t.bodyDdlWith [] = t.bodyDdl := by
  simp [Table.bodyDdlWith, Table.bodyDdl, Column.ddlWith, List.lookup]

/-- **A column `ds` gives a DEFAULT is rendered with it**: its fragment of the
body is its plain DDL followed by `DEFAULT <d>`. -/
theorem Column.ddlWith_some (c : Column) (d : String) :
    c.ddlWith (some d) = c.ddl ++ " DEFAULT " ++ d := rfl

/-- `CREATE TABLE IF NOT EXISTS` for this table, derived from its columns and
foreign keys. Indexes are separate statements (`Table.indexSql`): SQLite has no
way to declare a named index inside `CREATE TABLE`. -/
def Table.createSql (t : Table) : String :=
  s!"CREATE TABLE IF NOT EXISTS \"{t.name}\" ({t.bodyDdl})"

/-- One `CREATE [UNIQUE] INDEX` per declared index, in declaration order. -/
def Table.indexSql (t : Table) : List String :=
  t.indexes.map (Index.createSql t.name)

/-- The idempotent bootstrap: the table, then its indexes, each `IF NOT
EXISTS`. Used by `Conn.createTable` / `Orm.migrateAndVerify` only — a MIGRATION
must not be idempotent this way (the migration tool's create-table path
refuses it).
An index that exists with different columns is not repaired here; `Orm.Drift`
reports it. -/
def Table.bootstrapSql (t : Table) : List String :=
  t.createSql :: t.indexes.map (fun ix =>
    let kw := if ix.unique then "CREATE UNIQUE INDEX IF NOT EXISTS" else "CREATE INDEX IF NOT EXISTS"
    s!"{kw} {quoteIdent ix.name} ON {quoteIdent t.name} ({quoteIdents ix.columns})")

end Orm
