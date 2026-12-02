-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmSqlite.Decode — reading a row, with the decoder DERIVED from the column list.

This is the module that kills `badRow`.

`readRow` is a function of the column list `cs`. Its RETURN TYPE is `RowType cs`,
computed from that same list. So there is no way to write a `readRow` that
decodes a different shape than the list says: the shape is in the type, and Lean
checks it. The SELECT text is generated from the same `cs` (see Orm.Query), so
the two cannot drift.

Note the return type is `IO (RowType cs)`, NOT `IO (Except DecodeErr (RowType cs))`.
There is no decode-error case to return, because there is no decision left to get
wrong: the number of columns and their order come from `cs`, and SQLite is asked
for column `i` with the reader for `cs[i]`.
-/
public import Orm.ReadPlan
public import SQLite.LowLevel
-- Run-time Lean-free: pinned by `OrmSqlite.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()` — a legacy root is never slim.

public section
@[expose] section

namespace Orm

open SQLite

/--
Read one non-null column value at index `i` according to its SQL type.

The return type `t.asType` DEPENDS on the value `t`, so each branch must return
the type that branch's `SqlType` maps to. Lean checks that: putting
`stmt.columnText` in the `.int` branch is a type error, not a runtime surprise.
-/
def readValue (stmt : Stmt) (i : Int32) : (t : SqlType) -> IO t.asType
  | .int => stmt.columnInt64 i
  | .text => stmt.columnText i
  | .float => stmt.columnDouble i

/-- Read one column, honouring nullability. A nullable column reads as `Option`;
a NOT NULL column reads as the bare value. -/
def readColumn (stmt : Stmt) (i : Int32) (c : Column) : IO c.asType := by
  -- `c.asType` reduces by cases on `c.nullable`, so we case-split and give each
  -- branch its own reader. Written as a tactic proof because the motive depends
  -- on `c.nullable`; the two branches are just the two readers.
  unfold Column.asType
  match h : c.nullable with
  | false => exact readValue stmt i c.type
  | true =>
      exact do
        match (← stmt.columnType i) with
        | .null => return none
        | _ => return some (← readValue stmt i c.type)

/--
Read a whole row, starting at column index `i`.

The shape of the result is `RowType cs` — computed from the very list of columns
we are iterating. The singleton case returns a bare value (no trailing `Unit`),
matching `RowType`'s definition.
-/
def readRowFrom (stmt : Stmt) (i : Int32) : (cs : List Column) -> IO (RowType cs)
  | [] => return ()
  | [c] => readColumn stmt i c
  | c :: c2 :: rest => do
      let v ← readColumn stmt i c
      let vs ← readRowFrom stmt (i + 1) (c2 :: rest)
      return (v, vs)

/-- Read a row from column 0. -/
def readRow (stmt : Stmt) (cs : List Column) : IO (RowType cs) :=
  readRowFrom stmt 0 cs

/-! ## The plan-driven decoder

`readRowFrom` is `IO`-valued, and its results come from `stmt.columnInt64` and
friends — FFI primitives whose behaviour is an axiom. So nothing can be proved
about the *values* it returns.

But what the agreement theorem needs to say is not about values. It is about
**which columns the decoder consults, and in what order**, and that is a pure
structural fact about the recursion, independent of what SQLite hands back.
`readPlan` makes that fact a first-class value: one `(index, column)` pair per
column read, in the order read.

    readPlan i [a, b, c] = [(i, a), (i+1, b), (i+2, c)]

The plan itself (`readPlan`, `planNames`, …) is the core's, `Orm.ReadPlan`: a pure
value, so the theorems about it live with the core. The load-bearing part is
`readRowFrom_eq_planned` in `OrmSqlite.Theory`: the real
decoder is not merely *accompanied* by this plan, it is **equal to** the generic
decoder driven by it. So a decoder that walked its columns in a different order
would be a different function from `decodeByPlan (readPlan 0 cs)`, and the
theorem relating the plan to the SELECT's projection would not hold of it. That
is what stops the property being `x = x`.
-/

/--
The generic, plan-driven decoder: read whatever the plan says, at the index the
plan says, in the plan's order.

Its result type is `RowType (planColumns p)` — computed from the plan — so the
plan alone determines both which columns are read and what shape comes back.
`readRowFrom` below is literally this function applied to `readPlan`, which is
what makes the access pattern provable rather than merely documented.
-/
def decodeByPlan (stmt : Stmt) : (p : List (Int32 × Column)) →
    IO (RowType (planColumns p))
  | [] => return ()
  | [(i, c)] => readColumn stmt i c
  | (i, c) :: p2 :: rest => do
      let v ← readColumn stmt i c
      let vs ← decodeByPlan stmt (p2 :: rest)
      return (v, vs)

end Orm
