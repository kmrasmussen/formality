-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.ReadPlan — the decoder's access pattern, as a pure value.

The row decoder (`readRowFrom`, in formality-orm-sqlite's `OrmSqlite.Decode`) is
`IO`-valued, and what it returns comes from leansqlite's `columnInt64` and
friends — FFI primitives whose behaviour is an axiom. So nothing can be proved
about the *values* it returns.

But what the decoder/projection agreement needs to say is not about values. It
is about **which columns the decoder consults, and in what order**, and that is
a pure structural fact about the recursion, independent of what SQLite hands
back. `readPlan` makes that fact a first-class value: one `(index, column)`
pair per column read, in the order read.

    readPlan i [a, b, c] = [(i, a), (i+1, b), (i+2, c)]

This module is the pure half: the plan and its three projections, which
`Orm.Theory` states the agreement over. The other half — `decodeByPlan`, the
generic decoder driven by a plan, and `readRowFrom_eq_planned`, the proof that
the real decoder IS that function — is formality-orm-sqlite's, because it
mentions a leansqlite `Stmt`. Splitting it this way is what lets
the core link no C: the theorems about a plan stay with the core, the theorem
tying the plan to the real decoder stays with the decoder.
-/
public import Orm.Schema
-- Run-time Lean-free: pinned by `Orm.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here (same reason as `Orm.Schema`: the guard's
-- `meta import LeanFree` would put `Lean` in every legacy importer's closure).

public section
@[expose] section

namespace Orm

/-- The `(column index, column)` pairs `readRowFrom stmt i cs` reads, in the
order it reads them. A pure description of the decoder's access pattern. -/
def readPlan (i : Int32) : List Column → List (Int32 × Column)
  | [] => []
  | c :: cs => (i, c) :: readPlan (i + 1) cs

/-- The column names a plan reads, in reading order. -/
def planNames (p : List (Int32 × Column)) : List String := p.map (·.2.name)

/-- The column indices a plan touches, in reading order. -/
def planIndices (p : List (Int32 × Column)) : List Int32 := p.map (·.1)

/-- The columns a plan reads, in reading order. -/
def planColumns (p : List (Int32 × Column)) : List Column := p.map (·.2)

end Orm
