-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.Negative — the most important file in this project.

The claim of the typed layer is "these mistakes become COMPILE errors". This
file proves it, and the proof is checked by `lake build`: every block below uses
`#guard_msgs`, which asserts the EXACT compiler output. If a check ever stopped
failing — or started failing differently — the build would break here.

`#guard_msgs in` swallows the error it matched, so this file compiles cleanly
while still containing code that must not compile.
-/
public import OrmSqliteExample.Notes
-- The col% sites below evaluate tables defined in OrmExample.Notes at elaboration time
-- (`evalExpr`), which needs their compiled code; shake sees only references.
public meta import OrmSqliteExample.Notes -- shake: keep (evalExpr of its tables)

public section
@[expose] section

namespace OrmExample.Negative

open Orm OrmExample

/-- A stand-in connection. `axiom` rather than a real one: these declarations
must fail to ELABORATE, so they never run. -/
axiom someConn : Conn

/-! ## 1. A typo'd column name does not compile

The `col%` elaborator looks the name up in the table at elaboration time and
reports the valid columns. -/

/--
error: no column named "boddy" in table "notes"
available columns: [id, body]
-/
#guard_msgs in
example /- badColumnName -/ : ColRef notes := col% notes "boddy"

/-! ## 2. Wrong parameter type: comparing an INTEGER column to a String

`id` is declared `.int`, so `Cond.eq idCol` demands an `Int64`. -/

/--
error: Application type mismatch: The argument
  "hello"
has type
  String
but is expected to have type
  idCol.col.type.asType
in the application
  Cond.eq idCol "hello"
-/
#guard_msgs in
example /- badParamType -/ : Cond notes := .eq idCol "hello"

/-! ## 3. Wrong parameter type the other way: a TEXT column compared to a number

This one surfaces as a failed `OfNat` synthesis rather than a type mismatch,
because numeric literals are elaborated through the `OfNat` class. The effect is
the same — it does not compile — but the message is less direct. -/

/--
error: failed to synthesize instance of type class
  OfNat bodyCol.col.type.asType 42
numerals are polymorphic in Lean, but the numeral `42` cannot be used in a context where the expected type is
  bodyCol.col.type.asType
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example /- badParamTypeText -/ : Cond notes := .eq bodyCol 42

/-! ## 4. Decoding into a mismatched structure

THIS IS THE `badRow` CASE. In the untyped layer, asking for `SELECT id, body`
and then decoding it as something else was a RUNTIME error
(`NotesError.badRow "unexpected row shape"`). Here Lean states the derived row
type — `Int64 × String` — and rejects the mismatch outright. -/

/--
error: Type mismatch
  getNote someConn 1
has type
  IO (Except OrmErr (Int64 × String))
but is expected to have type
  IO (Except OrmErr (String × String))
-/
#guard_msgs in
example /- badDecodeTypes -/ : IO (Except OrmErr (String × String)) := getNote someConn 1

/-! ### 4b. Wrong ARITY — the exact shape mismatch `badRow` used to catch -/

/--
error: Type mismatch
  getNote someConn 1
has type
  IO (Except OrmErr (Int64 × String))
but is expected to have type
  IO (Except OrmErr Int64)
-/
#guard_msgs in
example /- badDecodeArity -/ : IO (Except OrmErr Int64) := getNote someConn 1

/-! ### 4c. A record with the right field types is still not the row type

Worth showing: the layer decodes to a tuple, and does not silently coerce into a
same-shaped structure. Mapping to a record is `derive_row%`'s job, and nothing
else may do it. -/

/-- A structure whose fields match the query's columns. -/
structure Note where
  id : Int64
  body : String

/--
error: Type mismatch
  getNote someConn 1
has type
  IO (Except OrmErr (Int64 × String))
but is expected to have type
  IO (Except OrmErr Note)
-/
#guard_msgs in
example /- badDecodeStruct -/ : IO (Except OrmErr Note) := getNote someConn 1

/-! ## 5. INSERT with a value of the wrong type

`body` is TEXT, so the inserted value must be a `String`. -/

/--
error: failed to synthesize instance of type class
  OfNat (RowType (colsOf [bodyCol])) 99
numerals are polymorphic in Lean, but the numeral `99` cannot be used in a context where the expected type is
  RowType (colsOf [bodyCol])
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example /- badInsertType -/ : Insert notes := { target := [bodyCol], values := 99 }

/-! ## 6. INSERT with the wrong NUMBER of values

Targeting two columns demands a pair. Supplying one value is a type error —
the arity of an INSERT is checked, which the untyped layer never did. -/

/--
error: Type mismatch
  "only one"
has type
  String
but is expected to have type
  RowType (colsOf [idCol, bodyCol])
-/
#guard_msgs in
example /- badInsertArity -/ : Insert notes := { target := [idCol, bodyCol], values := "only one" }

/-! ## 7. UPDATE ... SET with a wrong-typed value -/

/--
error: failed to synthesize instance of type class
  OfNat bodyCol.col.asType 5
numerals are polymorphic in Lean, but the numeral `5` cannot be used in a context where the expected type is
  bodyCol.col.asType
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example /- badUpdateType -/ : Update notes := { set := [{ col := bodyCol, value := 5 }] }

/-! ## What still compiles (the positive controls)

These must all elaborate; if the layer became too strict they would break. -/

/-- A correct condition on an INTEGER column, with a literal. -/
def goodIntCond : Cond notes := .eq idCol 1
/-- A correct condition on a TEXT column. -/
def goodTextCond : Cond notes := .eq bodyCol "hello"
/-- A correct insert. -/
def goodInsert : Insert notes := { target := [bodyCol], values := "hi" }
/-- A correct two-column insert. -/
def goodInsert2 : Insert notes := { target := [idCol, bodyCol], values := (1, "hi") }

/-! ### Numeric literals in the TAIL of an insert tuple

Regression test for the transparency bug fixed by making `Insert`'s column list
`Orm.colsOf` (a `@[reducible]` recursion) instead of `List.map`. With `List.map`
there, the LAST element of a multi-column insert could not be a bare numeral —
`RowType` got stuck on the unreduced map, `OfNat` synthesis failed, and the
literal had to be written `(1 : Int64)`. Head positions were unaffected, which
is why it went unnoticed.

The same transparency rule that forces `col%` to splice a literal `ColRef.mk`
is what forces this. If someone "simplifies"
`colsOf` back to `List.map`, THIS declaration stops compiling. -/

/-- A literal in the tail position. -/
def goodInsertTailLiteral : Insert notes :=
  { target := [bodyCol, idCol], values := ("hi", 1) }

/-- ... and in every position of a longer tuple. -/
def goodInsertAllLiterals : Insert notes :=
  { target := [idCol, bodyCol], values := (1, "hi") }
/-- A correct update. -/
def goodUpdate : Update notes := { set := [{ col := bodyCol, value := "hi" }] }

end OrmExample.Negative
