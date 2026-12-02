-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoSqlite.Db
public import Std.Async
public import Ndugueo.Error
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler)
public import Std.Http

public section
@[expose] section

open Std.Async

namespace NotesApp

structure Note where
    id : Int64
    body : String
deriving Repr

def Note.ofRow : Ndugueo.Row -> Except Ndugueo.DbErr Note
    | #[.int id, .text body] => .ok { id, body }
    | r => .error (.decode s!"expected [int, text], got {r.size} columns")

inductive NotesError where
    | db (e : Ndugueo.DbErr)
    | notFound (id: Int64)
    | badRow (message : String)

instance : Ndugueo.ApiErrorLike NotesError where
    toHttpErrorResponse
    | NotesError.db _ => {
        status := Std.Http.Status.internalServerError
        body := Ndugueo.internalErrorJson
    }
    | NotesError.notFound id => {
        status := Std.Http.Status.notFound,
        body := .obj [
            ("error", .str "not_found"),
            ("id", Json.encode id)
        ]
    }
    | NotesError.badRow _ => {
        status := Std.Http.Status.internalServerError
        body := Ndugueo.internalErrorJson
    }

structure CreateNoteReq where
    body : String
deriving Ndugueo.ApiType

structure CreateNoteRes where
    ok : Bool
deriving Ndugueo.ApiType

def createNoteHandler (db : Ndugueo.Db) (req : CreateNoteReq) : ContextAsync (Except NotesError CreateNoteRes) := do
    match <- db.exec "INSERT INTO notes (body) VALUES (?1)" #[Ndugueo.Param.text req.body] with
    | Except.error e => return Except.error (NotesError.db e)
    | Except.ok _ => return Except.ok { ok := true }

structure GetNoteReq where
    id : Int64
deriving Ndugueo.ApiType

structure GetNoteRes where
    body : String
deriving Ndugueo.ApiType

def getNoteHandler (db : Ndugueo.Db) (req : GetNoteReq) : ContextAsync (Except NotesError GetNoteRes) := do
    match <- db.query "SELECT id, body FROM notes WHERE id = ?1" #[Ndugueo.Param.int req.id] with
    | Except.error e => return Except.error (NotesError.db e)
    | Except.ok rows =>
        match rows[0]? with
        | none => return Except.error (NotesError.notFound req.id)
        | some row =>
            match Note.ofRow row with
            | Except.error _ => return Except.error (NotesError.badRow "unexpected row shape")
            | Except.ok note => return Except.ok { body := note.body }

end NotesApp