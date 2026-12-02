-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.Demo — the runnable proof that the feed schema, the `ofRow`
handler and the drift check all work against a real SQLite file.

Kept as a library module (rather than inline in `Main.lean`) so that the
acceptance run is a named thing that can be called from elsewhere.
-/
public import OrmExample.Txn
public import OrmSqliteExample.Feed
public import Check.Scratch
public import OrmSqlite.Drift

public section
@[expose] section

namespace OrmExample.Demo

open Orm OrmExample.Feed

/-- Print an `Except OrmErr` result. -/
def report (label : String) : Except OrmErr α → (α → String) → IO Unit
  | .error e, _ => IO.println s!"  {label}: ERROR {repr e}"
  | .ok v, fmt => IO.println s!"  {label}: {fmt v}"

/-- Print a `Post` using its FIELD NAMES. This is the ergonomic payoff: compare
with `fun (i, a, b, t) => ...`, where nothing stops `i` and `a` being swapped. -/
def showPost (p : Post) : String :=
  s!"#{p.id} by user {p.authorId} at {p.createdAt}: {p.body}"

def showUser (u : User) : String :=
  let name := match u.displayName with
    | none => "(no display name)"
    | some n => n
  s!"#{u.id} {u.email} [{u.googleSub}] {name}"

/-- The demo's connection settings, stated: a demo has no contention, so the
values only have to be legal. -/
def demoConfig : ConnConfig := { busyTimeoutMs := 1000, transactionRetries := 2 }

/-! ## Part 1 — the happy path -/

def runFeed (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeFile path
  let conn ← Conn.openOrThrow path demoConfig

  IO.println "=== generated DDL (from the ONE schema list) ==="
  for t in schema do
    IO.println s!"  {t.createSql}"
  IO.println ""

  IO.println "=== migrate + verify (create tables, then check for drift) ==="
  report "migrateAndVerify" (← migrateAndVerify conn schema) (fun _ => "ok, no drift")
  IO.println ""

  IO.println "=== insert users ==="
  report "user 1" (← createUser conn "sub-google-001" "kasper@example.com"
                    (some "Alice") 1700000000) (fun _ => "ok")
  report "user 2" (← createUser conn "sub-google-002" "ada@example.com"
                    none 1700000100) (fun _ => "ok")
  IO.println ""

  IO.println "=== userByGoogleSub (nullable display_name comes back as Option) ==="
  report "kasper" (← userByGoogleSub conn "sub-google-001") showUser
  report "ada (no name)" (← userByGoogleSub conn "sub-google-002") showUser
  IO.println ""

  IO.println "=== insert posts ==="
  report "post 1" (← createPost conn 1 "first post" 1700000200) (fun _ => "ok")
  report "post 2" (← createPost conn 1 "second post" 1700000300) (fun _ => "ok")
  report "post 3" (← createPost conn 2 "hello from ada" 1700000400) (fun _ => "ok")
  IO.println ""

  IO.println "=== the SQL a 4-column typed SELECT generates ==="
  IO.println s!"  {Post.selectAll.toSql}"
  IO.println ""

  IO.println "=== timeline (ofRow -> named fields, not a 4-tuple) ==="
  report "timeline" (← timeline conn 10)
    (fun ps => "\n    " ++ String.intercalate "\n    " (ps.toList.map showPost))
  IO.println ""

  IO.println "=== postsByAuthor 1 ==="
  report "byAuthor" (← postsByAuthor conn 1)
    (fun ps => "\n    " ++ String.intercalate "\n    " (ps.toList.map showPost))
  IO.println ""

  IO.println "=== getPost 2, edit it, read it back ==="
  report "before" (← getPost conn 2) showPost
  report "editPost" (← editPost conn 2 "second post (edited)") (fun _ => "ok")
  report "after" (← getPost conn 2) showPost
  IO.println ""

  IO.println "=== setDisplayName for ada, read back ==="
  report "set" (← setDisplayName conn 2 (some "Ada L.")) (fun _ => "ok")
  report "ada" (← userByGoogleSub conn "sub-google-002") showUser
  IO.println "  now CLEAR it back to NULL (needs Assign.value : Option String)"
  report "clear" (← setDisplayName conn 2 none) (fun _ => "ok")
  report "ada" (← userByGoogleSub conn "sub-google-002") showUser
  IO.println ""

  IO.println "=== deletePost 1, then getPost 1 ==="
  report "deletePost" (← deletePost conn 1) (fun _ => "ok")
  report "getPost 1" (← getPost conn 1) showPost
  IO.println ""

  IO.println "=== deletePostsBy 1 (account deletion), then timeline ==="
  report "deletePostsBy" (← deletePostsBy conn 1) (fun _ => "ok")
  report "timeline" (← timeline conn 10)
    (fun ps => "\n    " ++ String.intercalate "\n    " (ps.toList.map showPost))

/-! ## Part 2 — the drift check, against DELIBERATELY WRONG databases

Each case builds a database whose `posts` table disagrees with the declaration
in one specific way, states UP FRONT whether the boot check must accept or
reject it, and compares. This is the honest test of the "highest-value next
step": a check nobody has seen fail is not a check.

THE DEFECT THIS SECTION USED TO HAVE. `driftCase` printed a label and printed
what `verifySchema` returned, and nothing anywhere compared the two. The
pass/fail intent lived only inside the label STRING ("must PASS"), which no
code reads. An audit mutated `Orm/Drift.lean`'s `ds.filter (·.isFatal)` to
`fun _ => false` — disabling drift detection entirely, so all nine cases were
wrong — and the demo still printed its output and exited 0. The check between
this ORM and silent data corruption could not fail.

The fix: `Expect` makes the intent a VALUE, `driftCase` returns whether the
case held, `runDriftChecks` counts failures, and `main` exits non-zero. Verified
by re-running that same mutation against the BUILT BINARY (`lake exe` can
replay a cached module, so the binary is run directly): it reports
"3/9 held, 6 failed" and exits 1. The three that still hold are exactly the
three `accept` cases, which an always-accept check gets right by luck — which is
itself the reason the expectation has to be a value rather than a label.
-/

/-- What a drift case expects of the boot check. The intent as a value rather
than as prose inside a label, so that code can compare against it. -/
inductive Expect where
  /-- `verifySchema` must accept this database. -/
  | accept
  /-- `verifySchema` must reject it. -/
  | reject
deriving Repr, DecidableEq

/-- Build a database from hand-written DDL on a connection with foreign-key
enforcement `fkOn`, run the boot check against the declared schema `decl`,
print the result, and report whether it matched what the case expected.
Returns `true` when the case held. -/
def driftCaseFor (decl : List Table) (fkOn : Bool) (label : String) (expect : Expect)
    (ddl : List String) : IO Bool := do
  let path ← Check.Scratch.path "formality-orm-drift.db"
  if ← path.pathExists then IO.FS.removeFile path
  let db ← SQLite.open path
  SQLite.exec db (if fkOn then "PRAGMA foreign_keys = ON" else "PRAGMA foreign_keys = OFF")
  for sql in ddl do
    SQLite.exec db sql
  IO.println s!"--- {label}"
  for sql in ddl do
    IO.println s!"    physical: {sql}"
  let result ← verifySchema db decl
  match result with
  | .ok _ => IO.println "    RESULT: ok (no drift detected)"
  | .error (.sqlite msg) => IO.println s!"    RESULT: {msg}"
  | .error e => IO.println s!"    RESULT: {repr e}"
  let actual : Expect := match result with
    | .ok _ => .accept
    | .error _ => .reject
  let held := actual == expect
  if held then
    IO.println s!"    VERDICT: ok (expected {repr expect})"
  else
    IO.println s!"    VERDICT: *** FAILED *** expected {repr expect}, got {repr actual}"
  IO.println ""
  return held

/-- The original nine cases' form: the demo's own schema, enforcement on. -/
def driftCase (label : String) (expect : Expect) (ddl : List String) : IO Bool :=
  driftCaseFor schema true label expect ddl

/-- The correct `users` DDL, reused by every case so that only `posts` varies. -/
def goodUsersDdl : String := users.createSql

/-- Run every drift case. Returns the number that FAILED, so the caller can
turn it into an exit code. -/
def runDriftChecks : IO (Nat × Nat) := do
  IO.println "=== schema-drift boot check ==="
  IO.println ""

  let mut results : List Bool := []

  results := results.concat (← driftCase
    "A. the declared schema itself — must PASS" .accept
    [goodUsersDdl, posts.createSql])

  results := results.concat (← driftCase
    "B. missing table (posts never created)" .reject
    [goodUsersDdl])

  results := results.concat (← driftCase
    "C. missing column (body dropped)" .reject
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"created_at\" INTEGER NOT NULL)"])

  results := results.concat (← driftCase
    "D. wrong type (body declared INTEGER instead of TEXT)" .reject
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"body\" INTEGER NOT NULL, \"created_at\" INTEGER NOT NULL)"])

  results := results.concat (← driftCase
    "E. wrong nullability (body has no NOT NULL)" .reject
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"body\" TEXT, \"created_at\" INTEGER NOT NULL)"])

  results := results.concat (← driftCase
    "F. renamed column (body -> content) — reads as MISSING + EXTRA" .reject
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"content\" TEXT NOT NULL, \"created_at\" INTEGER NOT NULL)"])

  results := results.concat (← driftCase
    "G. compatible type alias (BIGINT for author_id) — must PASS by affinity" .accept
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" BIGINT NOT NULL, \"body\" VARCHAR(255) NOT NULL, \"created_at\" INTEGER NOT NULL)"])

  results := results.concat (← driftCase
    "H. extra column only — informational, must PASS" .accept
    [goodUsersDdl,
     "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"body\" TEXT NOT NULL, \"created_at\" INTEGER NOT NULL, \"edited_at\" INTEGER)"])

  results := results.concat (← driftCase
    "I. several problems at once — every one is reported" .reject
    [ "CREATE TABLE \"users\" (\"id\" INTEGER PRIMARY KEY, \"google_sub\" TEXT NOT NULL, \"email\" TEXT NOT NULL, \"created_at\" TEXT NOT NULL)",
      "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" TEXT NOT NULL, \"body\" TEXT)"])

  -- Constraints (2026-10-11): indexes, UNIQUE, foreign keys, enforcement.
  -- Declared schema: `OrmExample.Txn.schema`. The physical DDL is generated
  -- from the declarations and then varied in exactly one way per case.
  let tx := OrmExample.Txn.schema
  let base := tx.flatMap (·.bootstrapSql)
  -- every statement except the one that mentions `drop`
  let without (drop : String) : List String := base.filter (fun q => (q.splitOn drop).length ≤ 1)
  let photosNoFk := { OrmExample.Txn.photos with foreignKeys := [] }
  let noAction : ForeignKey :=
    { columns := ["listing_id"], refTable := "listings", refColumns := ["id"], onDelete := .noAction }
  let photosNoAction := { OrmExample.Txn.photos with foreignKeys := [noAction] }
  results := results.concat (← driftCaseFor tx true
    "J. constrained schema exactly as declared — must PASS" .accept base)
  results := results.concat (← driftCaseFor tx true
    "K. the UNIQUE index on object_key is missing — the race is open again" .reject
    (without "\"listing_photos_object_key\""))
  results := results.concat (← driftCaseFor tx true
    "L. a plain index is missing — slower, not wrong, must PASS" .accept
    (without "\"listing_photos_listing\""))
  results := results.concat (← driftCaseFor tx true
    "M. the UNIQUE pair index covers only listing_id" .reject
    ((without "\"conversations_listing_tenant\"") ++
      ["CREATE UNIQUE INDEX \"conversations_listing_tenant\" ON \"conversations\" (\"listing_id\")"]))
  results := results.concat (← driftCaseFor tx true
    "N. an UNDECLARED unique index refuses writes the code allows" .reject
    (base ++ ["CREATE UNIQUE INDEX \"x\" ON \"listing_photos\" (\"listing_id\")"]))
  results := results.concat (← driftCaseFor tx true
    "O. an undeclared inline UNIQUE column constraint, likewise" .reject
    ((base.filter (fun q => !(q.startsWith "CREATE TABLE IF NOT EXISTS \"listings\""))) ++
      ["CREATE TABLE \"listings\" (\"id\" INTEGER PRIMARY KEY, \"owner_id\" INTEGER NOT NULL UNIQUE)"]))
  results := results.concat (← driftCaseFor tx true
    "P. an extra plain index — harmless, must PASS" .accept
    (base ++ ["CREATE INDEX \"y\" ON \"listing_photos\" (\"created_at\")"]))
  results := results.concat (← driftCaseFor tx true
    "Q. the foreign key from listing_photos is missing" .reject
    ([OrmExample.Txn.listings, photosNoFk, OrmExample.Txn.conversations].flatMap (·.bootstrapSql)))
  results := results.concat (← driftCaseFor tx true
    "R. the foreign key exists with ON DELETE NO ACTION instead of CASCADE" .reject
    ([OrmExample.Txn.listings, photosNoAction, OrmExample.Txn.conversations].flatMap (·.bootstrapSql)))
  results := results.concat (← driftCaseFor [photosNoFk, OrmExample.Txn.listings] true
    "S. an UNDECLARED foreign key in the database" .reject
    (OrmExample.Txn.listings.bootstrapSql ++ OrmExample.Txn.photos.bootstrapSql))
  results := results.concat (← driftCaseFor tx false
    "T. everything as declared, but the connection does not enforce foreign keys" .reject base)

  let failed := (results.filter (· == false)).length
  IO.println s!"=== drift cases: {results.length - failed}/{results.length} held, {failed} failed ==="
  IO.println ""
  return (results.length - failed, failed)

/-! ## Part 3 — the drift check catches a bug that would otherwise be SILENT

This is the argument for the whole feature. Case D above (`body` declared
INTEGER) is not a crash: SQLite's type affinity means the INSERT succeeds, and
`columnText` on an INTEGER column returns the number rendered as text. Without
the boot check the app runs, serves wrong data, and nothing anywhere reports an
error. -/

def runSilentCorruption : IO Unit := do
  IO.println "=== what the drift check PREVENTS (run with the check bypassed) ==="
  let path ← Check.Scratch.path "formality-orm-silent.db"
  if ← path.pathExists then IO.FS.removeFile path
  let db ← SQLite.open path
  SQLite.exec db goodUsersDdl
  -- `body` is INTEGER here, but the Lean declaration says TEXT.
  SQLite.exec db "CREATE TABLE \"posts\" (\"id\" INTEGER PRIMARY KEY, \"author_id\" INTEGER NOT NULL, \"body\" INTEGER NOT NULL, \"created_at\" INTEGER NOT NULL)"
  SQLite.exec db "INSERT INTO \"posts\" (\"author_id\", \"body\", \"created_at\") VALUES (1, 42, 1700000000)"
  let conn ← Conn.openOrThrow path demoConfig
  IO.println "  the row was inserted with body = 42 (an INTEGER)"
  report "getPost 1" (← getPost conn 1) showPost
  IO.println "  ^ note: NO error was raised. The typed layer called columnText on"
  IO.println "    an INTEGER column and SQLite coerced it. Every type in this"
  IO.println "    program is correct; the DATA is wrong. That is the gap the boot"
  IO.println "    check closes, and the only thing that can close it."
  IO.println ""
  IO.println "  with the check, boot fails instead:"
  match ← verifySchema db schema with
  | .ok _ => IO.println "    (unexpectedly ok)"
  | .error (.sqlite msg) => IO.println s!"    {msg}"
  | .error e => IO.println s!"    {repr e}"

/--
The whole acceptance run. Returns how many drift cases HELD and how many
FAILED, so `main` can exit non-zero and report both.

Returning a count rather than printing one is the point of the fix: the pass/
fail intent used to live only in a label string, so a `verifySchema` that had
been mutated into always-accept still produced a clean run and exit 0. The
held count was added on 2026-10-11 so the CI gate receives "9 held", not only
"0 failed" — which is also what a run that executed no cases would say.
-/
def run : IO (Nat × Nat) := do
  runFeed (← Check.Scratch.path "formality-orm-feed.db")
  IO.println ""
  let counts ← runDriftChecks
  runSilentCorruption
  return counts

end OrmExample.Demo
