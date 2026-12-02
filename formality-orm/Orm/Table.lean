-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


/-
Orm.Table — tables, and column references that are checked at compile time.

The trick for "a typo'd column name does not compile":

A column reference is NOT a String. It is a value of `ColRef table`, which
carries the column it names *plus a proof that that column is in the table's
column list*. To build one you must supply the proof. We build it with
`by decide`, so Lean CHECKS membership during elaboration. A typo means the
membership proposition is false, `decide` fails, and you get a compile error
rather than a query that explodes at runtime.
-/
public import Orm.Constraint
public import Orm.Table.Analysis
public meta import Orm.Table.Analysis
public meta import Lean.Meta.Eval
public meta import Lean.Elab.SyntheticMVars
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- This module's `Lean` imports are `meta` only, so its initializer does not
-- call `lean_initialize()`. `col%` runs only at compile time. A `lake shake
-- --fix` pass added a run-time `import Lean.Exception` here once, which linked
-- libLean into every executable using the ORM. The check below is
-- the compiler's own rule, run on this module's environment
-- (formality-core/LeanFree.lean); a run-time `Lean*` import fails it here.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-- A table: a name plus its columns. This single value is the source of truth
from which both SQL text and decoders are computed.

`DecidableEq` is derived, and it is load-bearing rather than decoration.
`Column` already had it (it is what makes `ColRef`'s membership proof
`decide`-able, which is the whole compile-time column check). `Table` did not,
which meant an equation between two whole tables — or between two schemas, which
are `List Table` — could be proved by `rfl` when both sides happened to reduce,
but could never be *decided*, so it could not appear in a `#guard` or as a
`Bool`.

That gap was found by the migration tool, whose schema module states in
prose that applying no migrations to a declared schema is "a decidable equation
between two computed values". It was not decidable: `DecidableEq Table` failed
to synthesize. The claim was true of the VALUES and false of the INSTANCES,
which is the sort of discrepancy that only shows up when a second package tries
to use the first one's stated property — the method of building on a layer to
find its gaps, one layer up from building a site.

TheoDD-comment-required: made unrepresentable — the missing instance is now
derived, so "compare two schemas" is a decision procedure rather than a
statement only the elaborator can sometimes discharge. There is no theorem to
remember to apply; `decide` simply works where the docs already said it would. -/
structure Table where
  name : String
  columns : List Column
  /-- Indexes, including every UNIQUE constraint. See `Orm.Constraint` for why
  uniqueness is spelled as a named unique index.

  **Defaulted to `[]`, and that is a deliberate exception to "no defaults".**
  Every `Table` literal in the tree predates constraints, and `[]` is exactly
  what each of them meant. It cannot fail in the permissive direction against
  a real database: `Orm.Drift` refuses a physical UNIQUE index or foreign key
  that the declaration does not mention (`extraUnique`, `extraForeignKey`), so
  a constraint that exists on disk and was left out here stops the boot. What
  it cannot catch is a constraint missing from BOTH — the state every table
  was in before this field existed. -/
  indexes : List Index := []
  /-- Foreign keys, rendered inline in `CREATE TABLE` (SQLite cannot add one
  later — see `Orm.Constraint`). Defaulted to `[]` on the same argument. -/
  foreignKeys : List ForeignKey := []
deriving Repr, DecidableEq

/-! ## Well-formedness of a table's constraints

A constraint names columns by STRING, because a `Table` cannot hold a `ColRef`
to itself. So "every name a constraint mentions is a column" is a separate,
decidable fact, checked in two places:

  * `Orm.Drift` reports an ill-formed declaration as fatal at boot, and
  * a declaration states `example : t.wellFormed = true := by decide`, which
    makes it a compile error (the pattern the examples use).

Why not a proof field inside `Table`? Because the migration tool builds tables
with `{ t with columns := … }` on OPEN terms, where `by decide` cannot run, and
dropping a column a constraint names is a migration that has to be REPORTED
by the scheme checker, not made inexpressible. -/

/-- Does `t` have a column with this name? -/
def Table.hasColumn (t : Table) (n : String) : Bool :=
  t.columns.any (·.name == n)

/-- Every column an index names exists, every index names at least one
column, and no two indexes share a name. -/
def Table.indexesWellFormed (t : Table) : Bool :=
  t.indexes.all (fun ix => !ix.columns.isEmpty && ix.columns.all t.hasColumn)
    && decide (t.indexes.map (·.name)).Nodup

/-- Every foreign key's local columns exist, and it pairs as many local columns
as referenced ones. (Whether the REFERENCED columns exist is a fact about
another table; `Orm.schemaWellFormed` checks it across a schema.) -/
def Table.foreignKeysWellFormed (t : Table) : Bool :=
  t.foreignKeys.all (fun fk =>
    !fk.columns.isEmpty && fk.columns.length == fk.refColumns.length
      && fk.columns.all t.hasColumn)

/-- A table's constraints refer only to its own columns. -/
def Table.wellFormed (t : Table) : Bool :=
  t.indexesWellFormed && t.foreignKeysWellFormed

/-- Every foreign key of `t` names a table of `ts` and columns that table has. -/
def Table.resolvesIn (t : Table) (ts : List Table) : Bool :=
  t.foreignKeys.all fun fk =>
    match ts.find? (·.name == fk.refTable) with
    | none => false
    | some r => fk.refColumns.all r.hasColumn

/-- Across a schema: every table is well formed, and every foreign key names a
table of the schema and columns that table has. -/
def schemaWellFormed (ts : List Table) : Bool :=
  ts.all fun t => t.wellFormed && t.resolvesIn ts

/--
A reference to a column of `t`, carrying proof that it really is one of `t`'s
columns.

`mem` is the proof obligation. Because `Column` has `DecidableEq`, membership in
a literal list is decidable, so callers can discharge it with `by decide` — which
runs at ELABORATION time. That is the whole compile-time check.
-/
structure ColRef (t : Table) where
  col : Column
  mem : col ∈ t.columns
deriving Repr

/-- The Lean type this column reference reads back as. -/
abbrev ColRef.asType {t : Table} (c : ColRef t) : Type := c.col.asType

/-- If `findColumn` succeeds, the column it found really is in the list.
This lets the `col!` macro produce the membership proof automatically. -/
theorem findColumn_mem {cs : List Column} {n : String} {c : Column}
    (h : findColumn cs n = some c) : c ∈ cs := by
  induction cs with
  | nil => simp [findColumn] at h
  | cons hd tl ih =>
    simp only [findColumn] at h
    split at h
    · -- head matched: `some hd = some c`, so c = hd
      simp only [Option.some.injEq] at h
      exact h ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/--
`col! t "name"` elaborates to a `ColRef t` for the named column.

It is a plain definition rather than a macro: given the name, it computes the
column and the proof. The `Option` is forced away by the `h` argument, which the
caller discharges with `by decide` (or `rfl`) — that is where a typo fails.
-/
@[reducible] def colRef (t : Table) (n : String)
    (c : Column) (h : findColumn t.columns n = some c) : ColRef t :=
  { col := c, mem := findColumn_mem h }


/-! ## Nicer surface syntax for column references

`col% tbl "name"` elaborates to a `ColRef tbl`.

Why a custom elaborator rather than plain `colRef t "id" _ (by rfl)`: the raw
version reports a typo as a failed `rfl`, which mentions neither the column name
nor what the valid names are. This elaborator evaluates the table's column list
at ELABORATION time, and if the name is absent calls `throwError` with a message
naming the table and listing its real columns.
-/

open Lean Elab Term Meta in
/-- Evaluate a `Table`-valued expression at elaboration time so we can inspect
its column names. `unsafe` because `evalExpr` runs compiled code. -/
meta unsafe def evalTableExpr (e : Expr) : TermElabM Orm.Table :=
  evalExpr Orm.Table (mkConst ``Orm.Table) e

open Lean Elab Term Meta in
@[implemented_by evalTableExpr]
meta opaque evalTableExpr' (e : Expr) : TermElabM Orm.Table

open Lean Elab Term Meta in
/-- Syntax for a `SqlType` literal, used by the `col%` elaborator. -/
meta def sqlTypeSyntax : SqlType -> TermElabM (TSyntax `term)
  | .int => `(SqlType.int)
  | .text => `(SqlType.text)
  | .float => `(SqlType.float)

open Lean Elab Term Meta in
/-- `col% tbl "name"` -- a compile-time-checked reference to a column of `tbl`. -/
elab "col% " t:term:max s:str : term => do
  let name := s.getString
  let tExpr ← elabTerm t (some (mkConst ``Orm.Table))
  synthesizeSyntheticMVars
  let tVal ← evalTableExpr' (← instantiateMVars tExpr)
  match Orm.findColumn tVal.columns name with
  | none =>
      throwError "no column named {repr name} in table {repr tVal.name}\n\
        available columns: {tVal.columns.map (·.name)}"
  | some c =>
      -- Splice the LITERAL column we just found, rather than leaving it as a
      -- metavariable for unification to fill with a `findColumn` application.
      -- This matters: a literal `Column` lets `c.col.type.asType` reduce during
      -- TYPECLASS SYNTHESIS (which only unfolds at reducible transparency), so
      -- numeric literals like `.eq idCol 1` elaborate. With a stuck `findColumn`
      -- application there, `OfNat` resolution fails even though the type is
      -- definitionally `Int64`.
      let tyStx ← sqlTypeSyntax c.type
      let nullStx ← if c.nullable then `(true) else `(false)
      let pkStx ← if c.primaryKey then `(true) else `(false)
      let colStx ← `(Column.mk $(Syntax.mkStrLit c.name) $tyStx $nullStx $pkStx)
      -- Emit `ColRef.mk <literal column> (by decide)` rather than going through
      -- `colRef`. Both are correct, but only this form REDUCES during typeclass
      -- synthesis: projecting `.col` out of a literal `ColRef.mk` is immediate,
      -- whereas projecting it out of a `colRef ...` application gets stuck on
      -- the proof argument. That difference is what lets you write
      -- `.eq idCol 1` with a numeric literal instead of `.eq idCol (1 : Int64)`.
      let stx ← `(ColRef.mk (t := $t) $colStx (by decide))
      elabTerm stx none

end Orm
