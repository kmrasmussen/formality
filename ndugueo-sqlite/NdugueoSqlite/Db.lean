-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- `SQLite.LowLevel`, NOT the `SQLite` root. The root publicly imports
-- `SQLite.QueryParam`, whose header carries `import Lean.Elab.Command` at RUN
-- time (upstream 4ed2f27, v4.35.0), so importing the root puts all of `Lean`
-- in this module's run-time closure and `NdugueoSqlite.All`'s
-- `#forbid_runtime_imports … : Lean` fails — as it did, unnoticed, from the
-- package split, until a cache miss ran it.
-- Nothing here uses `QueryParam`; the modules below need `Stmt`, `SQLite` and
-- `SQLite.prepare`, all of which are `LowLevel`'s. `formality-orm-sqlite` took
-- the same route for the same reason (`OrmSqlite/Decode.lean`) — and it is the
-- layer that owns the claim, so the fix belongs here rather than in the app
-- that noticed.
public import SQLite.LowLevel
public import Ndugueo.Async
public import Std.Async
public import Ndugueo.Error

public section
@[expose] section

open SQLite Std.Async

namespace Ndugueo

/-! `Int64` as JSON is formality-json's codec since (a string
holding the number, RFC 7493 §2.2, where this module wrote a JSON number); its
refusal of an out-of-range value — never a wrap — is
`Json.decode_int64_overflow`, the regression theorem that was
`int64_refuses_overflow` here. -/

inductive DbValue where
    | int (v : Int64)
    | text (v : String)
    | float (v : Float)
    | null
deriving Repr, Inhabited

abbrev Row := Array DbValue

inductive DbErr where
    | sqlite (code : UInt32) (message : String)
    | decode (message : String)
deriving Repr

inductive Param where
    | int (v : Int64)
    | text (v : String)
    | float (v : Float)
    | null
deriving Repr, Inhabited

structure Db where
    query : String -> Array Param -> ContextAsync (Except DbErr (Array Row))
    exec  : String -> Array Param -> ContextAsync (Except DbErr Unit)

def bindParam (stmt : Stmt) (i : Int32) : Param -> IO Unit
    | .int v => stmt.bindInt64 i v
    | .text v => stmt.bindText i v
    | .float v => stmt.bindFloat i v
    | .null => stmt.bindNull i

def readColumn (stmt : Stmt) (i : Int32) : IO DbValue := do
    match <- stmt.columnType i with
    | .integer => return .int (<- stmt.columnInt64 i)
    | .float => return .float (<- stmt.columnDouble i)
    | .text => return .text (<- stmt.columnText i)
    | .null => return .null
    | .blob => throw (IO.userError "blob columns are not supported yet")

def readRow (stmt : Stmt) : IO Row := do
    let n := stmt.columnCount
    let mut row : Row := #[]
    for i in [0:n.toNat] do
        row := row.push (<- readColumn stmt (Int32.ofNat i))
    return row

def readAllRows (stmt : Stmt) : IO (Array Row) := do
    let mut rows : Array Row := #[]
    while <- stmt.step do
        rows := rows.push (<- readRow stmt)
    return rows

def prepareWith (db : SQLite) (sql : String) (params : Array Param) : IO Stmt := do
    let stmt <- SQLite.prepare db sql
    for h : i in [0:params.size] do
        bindParam stmt (Int32.ofNat (i + 1)) params[i]
    return stmt

def toDbErr : IO.Error -> DbErr
    | .otherError code msg => .sqlite code msg
    | e => .sqlite 0 (toString e)

def sqlite (db : SQLite) : Db where
    query sql params :=
        liftM (m := Async) (spawnBlocking (
            try
                let stmt <- prepareWith db sql params
                let rows <- readAllRows stmt
                return .ok rows
            catch e =>
                return .error (toDbErr e)
        ))
    exec sql params :=
        liftM (m := Async) (spawnBlocking (
            try
                let stmt <- prepareWith db sql params
                stmt.exec
                return .ok ()
            catch e =>
                return .error (toDbErr e)
        ))

/-- Lives here rather than in `Ndugueo.Error` so that the API core does not
    have to import `Ndugueo.Db` — and therefore does not have to build
    `leansqlite`'s C sources — just to define its error vocabulary. An
    API-only consumer never links a C toolchain. -/
instance : ApiErrorLike DbErr where
    toHttpErrorResponse _ := {
        status := Std.Http.Status.internalServerError,
        body := internalErrorJson
    }

end Ndugueo
