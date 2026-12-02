-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.NegativeRow — `#guard_msgs` tests for `derive_row%` and the feed
schema.

Same contract as `OrmSqliteExample/Negative.lean`: every block asserts the EXACT
compiler output, so the build fails if any of these stops being an error.

These are the tests for the drift-as-compile-error claim. The `derive_row%`
elaborator exists to make a structure and a table disagree LOUDLY, so the
interesting cases are all the ways they can disagree.

Kept in a separate file from `OrmSqliteExample/Negative.lean` so that the original
seven-bug-class deliverable stays as it was and is not confused with the
follow-up work.
-/
public import OrmSqliteExample.Feed
import Orm.Row
-- The derive_row% sites below evaluate tables defined in OrmExample.Feed at elaboration time
-- (`evalExpr`), which needs their compiled code; shake sees only references.
public meta import OrmSqliteExample.Feed -- shake: keep (evalExpr of its tables)

public section
@[expose] section

namespace OrmExample.NegativeRow

open Orm OrmExample.Feed

/-! ## 8. A field whose type does not match its column

`body` is TEXT, so the field must be `String`. This is the drift case: rename or
retype a column in the schema and the structure stops compiling. -/

structure BadFieldType where
  id : Int64
  authorId : Int64
  body : Int64
  createdAt : Int64

/--
error: derive_row%: field body of OrmExample.NegativeRow.BadFieldType has type
  Int64
but column "body" of table "posts" reads back as
  String
(column is Orm.SqlType.text, NOT NULL)
-/
#guard_msgs in
derive_row% BadFieldType from posts [id, author_id, body, created_at]

/-! ## 9. A NULLABLE column decoded into a non-`Option` field

`users.display_name` is nullable, so it reads back as `Option String`. Declaring
the field `String` would make the decoder produce a value the type says cannot
be absent — exactly the class of lie the layer exists to prevent. -/

structure BadNullability where
  id : Int64
  googleSub : String
  email : String
  displayName : String
  createdAt : Int64

/--
error: derive_row%: field displayName of OrmExample.NegativeRow.BadNullability has type
  String
but column "display_name" of table "users" reads back as
  Option String
(column is Orm.SqlType.text, nullable)
-/
#guard_msgs in
derive_row% BadNullability from users [id, google_sub, email, display_name, created_at]

/-! ## 10. Wrong ARITY — fewer fields than columns

The structure-side counterpart of negative test 6 (INSERT arity). -/

structure ShortRow where
  id : Int64
  body : String

/--
error: derive_row%: OrmExample.NegativeRow.ShortRow has 2 field(s) but the column list names 4
fields:  [id, body]
columns: [id, author_id, body, created_at]
-/
#guard_msgs in
derive_row% ShortRow from posts [id, author_id, body, created_at]

/-! ## 11. A typo'd column name in the row declaration

Reuses `findColumn`, so the message is `col%`'s — one lookup, one error format,
wherever a column is named. -/

structure TypoRow where
  id : Int64
  authorId : Int64
  body : String
  createdAt : Int64

/--
error: derive_row%: no column named "auther_id" in table "posts"
available columns: [id, author_id, body, created_at]
-/
#guard_msgs in
derive_row% TypoRow from posts [id, auther_id, body, created_at]

/-! ## 12. Field ORDER matters

Both `id` and `author_id` are `Int64`, so a swap is invisible to the type
checker AT THE TUPLE LEVEL — this is precisely the bug tuples reintroduce. But
`derive_row%` compares field NAMES positionally against COLUMN names, so the
swap is caught by the type check on the third field, which is where the shapes
first diverge. -/

structure SwappedRow where
  id : Int64
  body : String
  authorId : Int64
  createdAt : Int64

/--
error: derive_row%: field body of OrmExample.NegativeRow.SwappedRow has type
  String
but column "author_id" of table "posts" reads back as
  Int64
(column is Orm.SqlType.int, NOT NULL)
-/
#guard_msgs in
derive_row% SwappedRow from posts [id, author_id, body, created_at]

/-! ## 13. `ofRow` will not accept a row from a DIFFERENT projection

`Post.ofRow` takes `RowType Post.rowColumns` — the four-column list. A row from
a two-column SELECT is a different type, so it does not compile. This is what
makes `ofRow` safe to hand any row: only the right one type-checks. -/

axiom someConn : Conn

/-- A two-column projection over the same table. -/
def bodyOnly : Select posts := { project := [pId, pBody] }

/--
error: Application type mismatch: The argument
  r
has type
  bodyOnly.RowT
but is expected to have type
  RowType Post.rowColumns
in the application
  Post.ofRow r
-/
#guard_msgs in
example /- badOfRowSource -/ (r : bodyOnly.RowT) : Post := Post.ofRow r

/-! ## 14. A NOT NULL column still cannot be set to NULL

`Assign.value` now takes `Column.asType` (nullability included) rather than the
bare underlying type, so a NULLABLE column CAN be cleared — see the positive
controls. A NOT NULL column still cannot, which is the half that must not
regress. -/

/--
error: Type mismatch
  none
has type
  Option ?m.4
but is expected to have type
  pBody.col.asType
-/
#guard_msgs in
example /- badNullUpdate -/ : Update posts := { set := [{ col := pBody, value := none }] }

/-! ## What still compiles (positive controls) -/

/-! ### Clearing a NULLABLE column

Before `Assign.value` was widened from `col.col.type.asType` to
`col.col.asType`, this was NOT expressible: a nullable column could be set but
never cleared. That was a silent hole rather than a compile error, which is the
worse kind. -/

/-- Set a nullable column to NULL. -/
def goodClearNullable : Update users :=
  { set := [{ col := uDisplayName, value := none }] }

/-- Set the same nullable column to a value — note the `some`. -/
def goodSetNullable : Update users :=
  { set := [{ col := uDisplayName, value := some "Ada" }] }

/-- A NOT NULL column still takes the bare value, with no `Option` to unwrap. -/
def goodSetNotNull : Update posts :=
  { set := [{ col := pBody, value := "edited" }] }


/-- The generated projection feeds the generated decoder. -/
def goodRoundTrip (r : Post.selectAll.RowT) : Post := Post.ofRow r

/-- A raw four-tuple in the right order also works, because `RowType
Post.rowColumns` IS that tuple type. -/
def goodTuple : Post := Post.ofRow (1, 2, "hi", 3)

/-- A nullable column round-trips as `Option`. -/
def goodUser : User := User.ofRow (1, "sub", "a@b.c", some "Alice", 0)

/-- ... including when it is absent. -/
def goodUserNoName : User := User.ofRow (1, "sub", "a@b.c", none, 0)

end OrmExample.NegativeRow
