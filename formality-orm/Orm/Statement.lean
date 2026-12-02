-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


/-
Orm.Statement — every statement this layer can send, as ONE inductive, with its
result type computed from the statement.

WHY A CLOSED INDUCTIVE. `Orm.Txn` (a transaction body) is a program built from
these statements and nothing else. "A transaction body can only perform
database operations" is then not a convention but a fact about a type: the
body's only effectful constructor takes a `Statement`, and there is no `Statement` that
calls S3. See `Orm/Txn.lean`.

It also gives the two new INSERT forms the transaction work needed a place to
live:

  * `insertReturning i r` — `INSERT … RETURNING "r"`, so the id of the row just
    written comes back from the statement that wrote it. A listings feature
    re-queried "the newest listing of this owner" to learn the id, which
    is a race (a concurrent insert by the same owner is newer). `RETURNING` is
    supported by the bundled SQLite 3.51.1 (`research/txn-probe.out` M4).
    `last_insert_rowid()` is the other option and was rejected: it is
    PER-CONNECTION state, so on a connection shared by concurrent handlers it
    returns whichever insert happened last on any of them.

  * `insertUnlessConflict i u r` — `INSERT … ON CONFLICT (u's columns) DO NOTHING
    RETURNING "r"`. `none` means a row with those values already exists and
    nothing was written. This is how "the conversation already exists → return
    it" is decided WITHOUT reading an error string: the conflict is an outcome
    of the statement, not an exception from it. And the conflict target is a
    `UniqueRef t` — a proof that `u` is a UNIQUE index the table DECLARES —
    because SQLite refuses a target that matches no unique index
    (M4: "ON CONFLICT clause does not match any PRIMARY KEY or UNIQUE
    constraint"). That runtime error is now a compile error; `Orm.Drift`
    covers the remaining gap (the index declared but absent on disk).
-/
public import Orm.Write
public meta import Orm.Table
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- This module's `Lean` imports are `meta` only, so its initializer does not
-- call `lean_initialize()`. `unique%` runs only at compile time. A `lake shake
-- --fix` pass added a run-time `import Lean.Exception` here once, which linked
-- libLean into every executable using the ORM. The check below is
-- the compiler's own rule, run on this module's environment
-- (formality-core/LeanFree.lean); a run-time `Lean*` import fails it here.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

/-! ## References to declared UNIQUE indexes -/

/-- A UNIQUE index `t` declares, with the proof that it does. The analogue of
`ColRef` for constraints: an `ON CONFLICT` target that is not one of these does
not compile. -/
structure UniqueRef (t : Table) where
  index : Index
  mem : index ∈ t.indexes
  isUnique : index.unique = true

open Lean Elab Term Meta in
/-- `unique% tbl "name"` — a compile-time-checked reference to a UNIQUE index of
`tbl`. Fails with the table's actual unique indexes listed when the name is
absent or names a non-unique index.

Splices a LITERAL `Index`, for the same reason `col%` splices a literal
`Column`: projections out of a literal
reduce during elaboration, projections out of a lookup do not. -/
elab "unique% " t:term:max s:str : term => do
  let name := s.getString
  let tExpr ← elabTerm t (some (mkConst ``Orm.Table))
  synthesizeSyntheticMVars
  let tVal ← evalTableExpr' (← instantiateMVars tExpr)
  let uniques := tVal.indexes.filter (·.unique)
  match uniques.find? (·.name == name) with
  | none =>
      if tVal.indexes.any (·.name == name) then
        throwError "index {repr name} on table {repr tVal.name} is not UNIQUE, so it \
          cannot be a conflict target (SQLite refuses ON CONFLICT on a non-unique \
          index)\nunique indexes: {uniques.map (·.name)}"
      else
        throwError "no UNIQUE index named {repr name} on table {repr tVal.name}\n\
          unique indexes: {uniques.map (·.name)}"
  | some ix =>
      let cols : Array (TSyntax `term) := (ix.columns.map (fun c => ⟨Syntax.mkStrLit c⟩)).toArray
      let ixStx ← `(Index.mk $(Syntax.mkStrLit ix.name) [$cols,*] true)
      let stx ← `(UniqueRef.mk (t := $t) $ixStx (by decide) rfl)
      elabTerm stx none

/-! ## The new INSERT renderings -/

/-- `INSERT … RETURNING "r"`. -/
def Insert.toSqlReturning {t : Table} (i : Insert t) (r : ColRef t) : String :=
  i.toSql ++ s!" RETURNING {quoteIdent r.col.name}"

/-- `INSERT … ON CONFLICT (cols) DO NOTHING RETURNING "r"`. -/
def Insert.toSqlUnlessConflict {t : Table} (i : Insert t) (u : UniqueRef t)
    (r : ColRef t) : String :=
  i.toSql ++ s!" ON CONFLICT ({quoteIdents u.index.columns}) DO NOTHING \
    RETURNING {quoteIdent r.col.name}"

/-! ## Statements -/

/-- Every statement a transaction body (or a `Conn`) can issue. -/
inductive Statement where
  /-- A typed SELECT. -/
  | select {t : Table} (s : Select t)
  /-- A typed INSERT. -/
  | insert {t : Table} (i : Insert t)
  /-- An INSERT returning one column of the new row. -/
  | insertReturning {t : Table} (i : Insert t) (r : ColRef t)
  /-- An INSERT that does nothing if it would violate the declared UNIQUE index
  `u`, returning one column of the new row if it wrote one. -/
  | insertUnlessConflict {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t)
  /-- A typed UPDATE. -/
  | update {t : Table} (u : Update t)
  /-- A typed DELETE. -/
  | delete {t : Table} (d : Delete t)

/-- What a statement yields, computed from the statement — the same move
`Select.RowT` makes for a query. `update`/`delete` yield the number of rows
they changed (`sqlite3_changes`, read under the connection lock, so it is this
statement's count and not a concurrent one's). -/
abbrev Statement.Result : Statement → Type
  | .select s => Array s.RowT
  | .insert _ => Unit
  | .insertReturning _ r => r.asType
  | .insertUnlessConflict _ _ r => Option r.asType
  | .update _ => Nat
  | .delete _ => Nat

/-- Does this statement write? Used by nothing that enforces anything — it is
the classification a reader of a transaction's trace wants. -/
def Statement.writes : Statement → Bool
  | .select _ => false
  | _ => true

end Orm
