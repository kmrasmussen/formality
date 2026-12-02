-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.Notes — a notes table, reimplemented through the typed layer.

Compare with the untyped layer this package replaces. The untyped original is
reproduced in comments beside each typed version so the difference is visible;
its qualified names are shortened to `Row`, `DbErr` and `Param`.
-/
public import OrmSqlite.Run

public section
@[expose] section

namespace OrmExample

open Orm

/-! ## The schema

ONE declaration. Everything below — the CREATE TABLE, the SELECT text, the row
type, the decoder — is computed from it.

    CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT NOT NULL)
-/
@[reducible] def notes : Table := {
  name := "notes"
  columns := [
    { name := "id",   type := .int,  nullable := false, primaryKey := true },
    { name := "body", type := .text, nullable := false }
  ]
}

/-- Checked column references. A typo in either string is a compile error. -/
@[reducible] def idCol : ColRef notes := col% notes "id"
@[reducible] def bodyCol : ColRef notes := col% notes "body"

/-! ## getNote

UNTYPED ORIGINAL:

    def Note.ofRow : Row -> Except DbErr Note
        | #[.int id, .text body] => .ok { id, body }
        | r => .error (.decode s!"expected [int, text], got {r.size} columns")

    match <- db.query "SELECT id, body FROM notes WHERE id = ?1" #[Param.int req.id] with
    | Except.error e => return Except.error (NotesError.db e)
    | Except.ok rows =>
        match rows[0]? with
        | none => return Except.error (NotesError.notFound req.id)
        | some row =>
            match Note.ofRow row with
            | Except.error _ => return Except.error (NotesError.badRow "unexpected row shape")
            | Except.ok note => return Except.ok { body := note.body }

Note the THREE independent facts: the SQL string, the `#[.int id, .text body]`
pattern, and the `Note` structure. Nothing relates them.

TYPED VERSION: one query value; the row type is computed from it.
-/

/-- The SELECT used by `getNote`, as a value. -/
def getNoteQuery (noteId : Int64) : Select notes := {
  project := [idCol, bodyCol]
  where? := some (.eq idCol noteId)
}

/-- What one row of that query is: Lean computes `Int64 x String` from the
projection. This is not an annotation we assert — it is derived, and the example
below proves it holds definitionally. -/
example (n : Int64) : (getNoteQuery n).RowT = (Int64 × String) := rfl

/--
`getNote` — the typed equivalent of `getNoteHandler`.

There is no `badRow` case. The error type has only `sqlite` (the database
failed) and `noRows` (nothing matched) — there is no third case for "the row had
the wrong shape", because that cannot happen.
-/
def getNote (c : Conn) (noteId : Int64) : IO (Except OrmErr (Int64 × String)) :=
  c.selectOne (getNoteQuery noteId)

/-- Projecting a single column gives a BARE value, not a 1-tuple. -/
def getNoteBody (c : Conn) (noteId : Int64) : IO (Except OrmErr String) :=
  c.selectOne { project := [bodyCol], where? := some (.eq idCol noteId) }

/-! ## createNote

UNTYPED ORIGINAL:

    match <- db.exec "INSERT INTO notes (body) VALUES (?1)" #[Param.text req.body] with

Again two independent facts: the column list in the string, and the parameter
array. Swap them and it compiles, then fails at runtime.
-/

/-- `createNote` — the typed equivalent of `createNoteHandler`. The value's type
is forced to `String` by the fact that `body` is a TEXT column. -/
def createNote (c : Conn) (body : String) : IO (Except OrmErr Unit) :=
  c.insert { target := [bodyCol], values := body }

/-! ## The rest of the SQL surface -/

/-- All notes, newest first, capped. Exercises ORDER BY and LIMIT. -/
def recentNotes (c : Conn) (n : Nat) : IO (Except OrmErr (Array (Int64 × String))) :=
  c.select {
    project := [idCol, bodyCol]
    orderBy := [{ col := idCol, dir := .desc }]
    limit? := some n
  }

/-- Notes whose id is above a bound. Exercises a non-equality comparison. -/
def notesAfter (c : Conn) (lowId : Int64) : IO (Except OrmErr (Array (Int64 × String))) :=
  c.select {
    project := [idCol, bodyCol]
    where? := some (.gt idCol lowId)
    orderBy := [{ col := idCol, dir := .asc }]
  }

/-- Rewrite a note's body. Exercises UPDATE with SET and WHERE. -/
def renameNote (c : Conn) (noteId : Int64) (newBody : String) : IO (Except OrmErr Unit) :=
  c.update {
    set := [{ col := bodyCol, value := newBody }]
    where? := some (.eq idCol noteId)
  }

/-- Delete a note. Exercises DELETE. -/
def deleteNote (c : Conn) (noteId : Int64) : IO (Except OrmErr Unit) :=
  c.delete { where? := some (.eq idCol noteId) }

/-! ## The generated SQL, for inspection -/

/-- The CREATE TABLE derived from the schema. -/
def notesDdl : String := notes.createSql

end OrmExample
