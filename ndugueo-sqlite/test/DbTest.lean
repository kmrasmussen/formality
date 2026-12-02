-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoSqlite.Db
public import Check

public section
@[expose] section
open Ndugueo SQLite Std.Async

/-!
# `dbtest` — `Ndugueo.Db` against a real SQLite

## Why this file was rewritten (2026-10-11)

It was a demonstration listed as a test suite. `main : IO Unit` printed what
happened — "created table", "got 2 rows", "UNEXPECTED: bad query succeeded" —
and exited 0 whatever it printed, so the CI gate passed it unconditionally and
reported `dbtest ?`. The word UNEXPECTED was the only failure signal, and
nothing read it.

The same round trip is now asserted: each observation is gathered in
`ContextAsync` (where `Ndugueo.Db` lives), then judged with `Check`, which
reports the count to the gate as a typed `Check.Outcome`. Every check below is
something the old demo printed for a human to eyeball.
-/

def show' : DbValue → String
  | .int v => s!"int {v}"
  | .text v => s!"text {v}"
  | .float v => s!"float {v}"
  | .null => "null"

/-- What the round trip observed. Rows are rendered with `show'` because
`DbValue` carries a `Float` and so has no `BEq`. -/
structure Observed where
  created : Except String Unit
  inserted : List (Except String Unit)
  rows : Except String (List (List String))
  /-- `SELECT` from a table that does not exist: must be an `.error` VALUE. -/
  badQuery : Except String Nat

def observe : IO Observed := Async.block <| ContextAsync.run do
  let conn ← liftM (m := IO) (SQLite.open ":memory:")
  let db := Ndugueo.sqlite conn
  let err {α} (r : Except DbErr α) : Except String α := r.mapError (reprStr ·)
  let created := err (← db.exec "CREATE TABLE notes (id INTEGER PRIMARY KEY, body TEXT NOT NULL)" #[])
  let i1 := err (← db.exec "INSERT INTO notes (body) VALUES (?1)" #[.text "first note"])
  let i2 := err (← db.exec "INSERT INTO notes (body) VALUES (?1)" #[.text "second note"])
  let rows := (err (← db.query "SELECT id, body FROM notes ORDER BY id" #[])).map
    fun rs => rs.toList.map fun r => r.toList.map show'
  let badQuery := (err (← db.query "SELECT * FROM nonexistent" #[])).map (·.size)
  return { created, inserted := [i1, i2], rows, badQuery }

open Check in
/-- The judgement, separate from the observation so each check reads alone. -/
def judge (o : Observed) : CheckM Unit := do
  check "CREATE TABLE succeeds" (o.created matches .ok _)
    (match o.created with | .error e => e | .ok _ => "")
  check "both INSERTs succeed through the interface" (o.inserted.all (· matches .ok _))
  let want := [["int 1", "text first note"], ["int 2", "text second note"]]
  match o.rows with
  | .ok rows => checkEqRepr "the rows come back in order, decoded" rows want
  | .error e => failWith "the rows come back in order, decoded" s!"query failed: {e}"
  check "a bad query is an .error VALUE, not a thrown exception or a success"
    (o.badQuery matches .error _)
    (match o.badQuery with | .ok n => s!"succeeded with {n} rows" | .error _ => "")

def main : IO UInt32 := do
  -- A throw here means `Ndugueo.Db` threw where it promises a value; the gate
  -- sees a non-zero exit, which is the right verdict.
  let o ← observe
  Check.main "ndugueo-db" [("Ndugueo.Db over SQLite", judge o)]
