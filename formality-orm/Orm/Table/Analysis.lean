-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Schema
-- Run-time Lean-free: pinned by `Orm.All`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()` — a legacy root is never slim.

public section
@[expose] section

/-! `findColumn`, the column lookup shared by run-time code and the `col%`
elaborator (`Orm.Table`). It lives in its own module so `Orm.Table` can import
it both normally and `meta`: the module system's way to share code between the
two phases without making it noncomputable at run time. -/

namespace Orm

/--
Look up a column by name in a list, returning the column value itself.
Used by the `col%` elaborator (`Orm.Table`) so the user writes a NAME, not a
`Column` literal.
-/
def findColumn (cs : List Column) (n : String) : Option Column :=
  match cs with
  | [] => none
  | c :: rest => if c.name = n then some c else findColumn rest n

end Orm
