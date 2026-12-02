-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import SQLite
import Std.Async

/-!
# `txnprobe` — what SQLite (as bundled by leansqlite) actually does

Every design decision in `Orm/Txn.lean` and `Orm/Constraint.lean` rests on a
fact about SQLite's behaviour, and none of those facts is a property of a Lean
term. So they are MEASURED here, against the same amalgamation the stack links,
and the recorded output (`research/txn-probe.out`) is what those modules cite.

Not a default target: it opens databases under `/tmp`, and its value is the
recorded output, re-run by hand when a claim is questioned:

    lake build txnprobe && ./.lake/build/bin/txnprobe | tee research/txn-probe.out
-/

open SQLite Std.Async

/-- Run a statement; render the outcome, including the SQLite result CODE that
leansqlite puts in `IO.Error.otherError`. -/
def run (db : SQLite) (sql : String) : IO String := do
  try
    db.exec sql
    return "ok"
  catch
    | .otherError code msg => return s!"ERROR code={code} msg={msg}"
    | e => return s!"ERROR (non-sqlite) {e}"

def scalar (db : SQLite) (sql : String) : IO String := do
  try
    let s ← SQLite.prepare db sql
    if ← s.step then return toString (← s.columnText 0) else return "<no row>"
  catch
    | .otherError code msg => return s!"ERROR code={code} msg={msg}"
    | e => return s!"ERROR {e}"

def rows (db : SQLite) (sql : String) (n : Nat) : IO (List String) := do
  try
    let s ← SQLite.prepare db sql
    let mut out := []
    while ← s.step do
      let mut cells := []
      for i in [0:n] do
        cells := cells ++ [← s.columnText (Int32.ofNat i)]
      out := out ++ [String.intercalate "|" cells]
    return out
  catch
    | .otherError code msg => return [s!"ERROR code={code} msg={msg}"]
    | e => return [s!"ERROR {e}"]

def fresh (name : String) : IO System.FilePath := do
  let p := (← IO.FS.createTempDir) / s!"formality-orm-txnprobe-{name}.db"
  for suffix in ["", "-journal", "-wal", "-shm"] do
    let q : System.FilePath := p.toString ++ suffix
    if ← q.pathExists then IO.FS.removeFile q
  return p

def say (s : String) : IO Unit := IO.println s

/-! ## M0 — the library itself -/
def m0 : IO Unit := do
  say "== M0  the bundled SQLite"
  let db ← SQLite.open (← fresh "m0")
  say s!"  sqlite_version()                = {← scalar db "SELECT sqlite_version()"}"
  let opts ← rows db "PRAGMA compile_options" 1
  say s!"  THREADSAFE compile option       = {opts.filter (·.startsWith "THREADSAFE")}"
  say s!"  DEFAULT_FOREIGN_KEYS option     = {opts.filter (·.startsWith "DEFAULT_FOREIGN_KEYS")}"
  say s!"  PRAGMA foreign_keys on open     = {← scalar db "PRAGMA foreign_keys"}"
  say s!"  PRAGMA journal_mode on open     = {← scalar db "PRAGMA journal_mode"}"
  say s!"  PRAGMA busy_timeout on open     = {← scalar db "PRAGMA busy_timeout"}"

/-! ## M1 — ONE connection shared by two concurrent tasks

This is the shape of an app with one long-lived connection:
`databaseReady` opens one `SQLite` and every
handler uses the `Conn` built from it. Task A opens a transaction and, while it
is open (in a real handler: while it awaits S3), task B writes on the SAME
connection. Question: whose transaction is B's write in? -/
def m1 : IO Unit := do
  say "== M1  one shared connection, a transaction spanning an await"
  let db ← SQLite.open (← fresh "m1")
  let _ ← run db "CREATE TABLE t (id INTEGER PRIMARY KEY, who TEXT NOT NULL)"
  let aDone ← IO.Promise.new
  let bWrote ← IO.Promise.new
  let taskA ← IO.asTask do
    say s!"  A: BEGIN IMMEDIATE            -> {← run db "BEGIN IMMEDIATE"}"
    say s!"  A: INSERT 'A'                 -> {← run db "INSERT INTO t (who) VALUES ('A')"}"
    -- the await: B runs now
    IO.wait bWrote.result!
    say s!"  A: body fails -> ROLLBACK      -> {← run db "ROLLBACK"}"
    aDone.resolve ()
  let taskB ← IO.asTask do
    IO.sleep 50
    say s!"  B: BEGIN IMMEDIATE (own txn)  -> {← run db "BEGIN IMMEDIATE"}"
    say s!"  B: INSERT 'B' (no txn of B's) -> {← run db "INSERT INTO t (who) VALUES ('B')"}"
    say s!"  B: autocommit? (B believes its write is durable) = {← db.inAutocommit}"
    bWrote.resolve ()
  let _ ← IO.wait taskA; let _ ← IO.wait taskB
  IO.wait aDone.result!
  say s!"  rows after A's rollback        = {← rows db "SELECT who FROM t" 1}"
  say "  => B's write was inside A's transaction and was rolled back with it."

/-! ## M2 — two connections, DEFERRED vs IMMEDIATE, and SQLITE_BUSY -/
def m2 : IO Unit := do
  say "== M2  two connections to one file: BEGIN (deferred) vs BEGIN IMMEDIATE"
  let p ← fresh "m2"
  let a ← SQLite.open p
  let _ ← run a "CREATE TABLE t (id INTEGER PRIMARY KEY, n INTEGER NOT NULL)"
  let b ← SQLite.open p
  say "  -- deferred, no busy timeout: both read, then both try to write"
  say s!"  a: BEGIN                       -> {← run a "BEGIN"}"
  say s!"  b: BEGIN                       -> {← run b "BEGIN"}"
  say s!"  a: SELECT count(*)             -> {← scalar a "SELECT count(*) FROM t"}"
  say s!"  b: SELECT count(*)             -> {← scalar b "SELECT count(*) FROM t"}"
  say s!"  a: INSERT                      -> {← run a "INSERT INTO t (n) VALUES (1)"}"
  say s!"  b: INSERT                      -> {← run b "INSERT INTO t (n) VALUES (2)"}"
  say s!"  a: COMMIT                      -> {← run a "COMMIT"}"
  say s!"  a: still in its txn after the failed COMMIT? = {!(← a.inAutocommit)}"
  say s!"  b: ROLLBACK                    -> {← run b "ROLLBACK"}"
  say s!"  a: COMMIT again                -> {← run a "COMMIT"}"
  say "  -- deferred WITH a 2000ms busy timeout on b: does waiting help an upgrade?"
  SQLite.FFI.busyTimeout b.connection 2000
  say s!"  a: BEGIN                       -> {← run a "BEGIN"}"
  say s!"  b: BEGIN                       -> {← run b "BEGIN"}"
  say s!"  a: SELECT                      -> {← scalar a "SELECT count(*) FROM t"}"
  say s!"  b: SELECT                      -> {← scalar b "SELECT count(*) FROM t"}"
  say s!"  a: INSERT                      -> {← run a "INSERT INTO t (n) VALUES (3)"}"
  let t0 ← IO.monoMsNow
  let r ← run b "INSERT INTO t (n) VALUES (4)"
  let t1 ← IO.monoMsNow
  say s!"  b: INSERT                      -> {r}   (returned after {t1 - t0} ms: the busy handler is NOT consulted for a read->write upgrade that would deadlock)"
  say s!"  b: ROLLBACK                    -> {← run b "ROLLBACK"}"
  say s!"  a: COMMIT                      -> {← run a "COMMIT"}"
  say "  -- IMMEDIATE, no busy timeout on a: the second writer fails at BEGIN"
  SQLite.FFI.busyTimeout b.connection 0
  say s!"  a: BEGIN IMMEDIATE             -> {← run a "BEGIN IMMEDIATE"}"
  say s!"  b: BEGIN IMMEDIATE             -> {← run b "BEGIN IMMEDIATE"}"
  say s!"  b: autocommit after refusal    = {← b.inAutocommit}"
  say s!"  a: COMMIT                      -> {← run a "COMMIT"}"
  say "  -- IMMEDIATE with busy timeout 2000ms on b, a commits after 300ms"
  SQLite.FFI.busyTimeout b.connection 2000
  say s!"  a: BEGIN IMMEDIATE             -> {← run a "BEGIN IMMEDIATE"}"
  let releaser ← IO.asTask do
    IO.sleep 300
    let _ ← run a "INSERT INTO t (n) VALUES (5)"
    run a "COMMIT"
  let t0 ← IO.monoMsNow
  let r ← run b "BEGIN IMMEDIATE"
  let t1 ← IO.monoMsNow
  say s!"  b: BEGIN IMMEDIATE             -> {r}   (waited {t1 - t0} ms)"
  say s!"  a: COMMIT (in releaser)        -> {(← IO.wait releaser).toOption.getD "?"}"
  say s!"  b: SELECT inside its txn       -> {← scalar b "SELECT count(*) FROM t"}"
  say s!"  b: COMMIT                      -> {← run b "COMMIT"}"

/-! ## M3 — what a constraint violation looks like from Lean -/
def m3 : IO Unit := do
  say "== M3  constraint violations: the code leansqlite reports"
  let db ← SQLite.open (← fresh "m3")
  let _ ← run db "CREATE TABLE p (id INTEGER PRIMARY KEY, k TEXT NOT NULL)"
  let _ ← run db "CREATE UNIQUE INDEX p_k ON p (k)"
  let _ ← run db "CREATE TABLE c (id INTEGER PRIMARY KEY, p_id INTEGER NOT NULL REFERENCES p (id), x INTEGER NOT NULL CHECK (x > 0))"
  let _ ← run db "INSERT INTO p (k) VALUES ('a')"
  say s!"  UNIQUE violation               -> {← run db "INSERT INTO p (k) VALUES ('a')"}"
  say s!"  NOT NULL violation             -> {← run db "INSERT INTO p (k) VALUES (NULL)"}"
  say s!"  PRIMARY KEY violation          -> {← run db "INSERT INTO p (id, k) VALUES (1, 'z')"}"
  say s!"  CHECK violation                -> {← run db "INSERT INTO c (p_id, x) VALUES (1, 0)"}"
  say s!"  FK violation, foreign_keys=OFF -> {← run db "INSERT INTO c (p_id, x) VALUES (99, 1)"}"
  let _ ← run db "DELETE FROM c"
  let _ ← run db "PRAGMA foreign_keys = ON"
  say s!"  FK violation, foreign_keys=ON  -> {← run db "INSERT INTO c (p_id, x) VALUES (99, 1)"}"
  say s!"  BUSY is code 5, LOCKED 6, CONSTRAINT 19 (sqlite3.h); extended codes would be 2067 UNIQUE, 787 FK, 1299 NOTNULL, 1555 PK, 275 CHECK"
  say "  -- the transaction survives a failed statement:"
  say s!"  BEGIN IMMEDIATE                -> {← run db "BEGIN IMMEDIATE"}"
  say s!"  INSERT 'b'                     -> {← run db "INSERT INTO p (k) VALUES ('b')"}"
  say s!"  INSERT 'a' (dup)               -> {← run db "INSERT INTO p (k) VALUES ('a')"}"
  say s!"  still in txn?                  = {!(← db.inAutocommit)}"
  say s!"  COMMIT                         -> {← run db "COMMIT"}"
  say s!"  rows                           = {← rows db "SELECT k FROM p ORDER BY id" 1}"

/-! ## M4 — RETURNING, last_insert_rowid, ON CONFLICT DO NOTHING -/
def m4 : IO Unit := do
  say "== M4  getting the new row's id back"
  let db ← SQLite.open (← fresh "m4")
  let _ ← run db "CREATE TABLE q (id INTEGER PRIMARY KEY, a INTEGER NOT NULL, b INTEGER NOT NULL)"
  let _ ← run db "CREATE UNIQUE INDEX q_ab ON q (a, b)"
  say s!"  INSERT .. RETURNING id         -> {← rows db "INSERT INTO q (a, b) VALUES (1, 1) RETURNING id" 1}"
  say s!"  INSERT .. RETURNING id         -> {← rows db "INSERT INTO q (a, b) VALUES (1, 2) RETURNING id" 1}"
  say s!"  ON CONFLICT (a,b) DO NOTHING RETURNING id (conflict) -> {← rows db "INSERT INTO q (a, b) VALUES (1, 1) ON CONFLICT (a, b) DO NOTHING RETURNING id" 1}"
  say s!"  changes() after that           = {← SQLite.FFI.changes db.connection}"
  say s!"  ON CONFLICT (a) DO NOTHING (no such unique) -> {← rows db "INSERT INTO q (a, b) VALUES (1, 1) ON CONFLICT (a) DO NOTHING RETURNING id" 1}"
  say s!"  last_insert_rowid              = {← SQLite.FFI.lastInsertRowId db.connection}"
  say "  -- last_insert_rowid is PER CONNECTION: another task's insert in between overwrites it"

/-! ## M5 — constraints on an EXISTING table: what needs a rebuild -/
def m5 : IO Unit := do
  say "== M5  adding constraints to an existing table"
  let db ← SQLite.open (← fresh "m5")
  let _ ← run db "CREATE TABLE u (id INTEGER PRIMARY KEY)"
  let _ ← run db "CREATE TABLE r (id INTEGER PRIMARY KEY, u_id INTEGER NOT NULL, k TEXT NOT NULL)"
  let _ ← run db "INSERT INTO r (u_id, k) VALUES (1, 'x'), (1, 'x')"
  say s!"  ALTER TABLE ADD CONSTRAINT UNIQUE   -> {← run db "ALTER TABLE r ADD CONSTRAINT r_k UNIQUE (k)"}"
  say s!"  CREATE UNIQUE INDEX over duplicates -> {← run db "CREATE UNIQUE INDEX r_k ON r (k)"}"
  let _ ← run db "DELETE FROM r WHERE id = 2"
  say s!"  CREATE UNIQUE INDEX, clean data     -> {← run db "CREATE UNIQUE INDEX r_k ON r (k)"}"
  say s!"  CREATE INDEX (plain)                -> {← run db "CREATE INDEX r_u ON r (u_id)"}"
  say s!"  index name colliding with a table   -> {← run db "CREATE INDEX u ON r (k)"}"
  say s!"  ALTER TABLE ADD FOREIGN KEY         -> {← run db "ALTER TABLE r ADD FOREIGN KEY (u_id) REFERENCES u (id)"}"
  say s!"  ADD COLUMN .. REFERENCES (nullable) -> {← run db "ALTER TABLE r ADD COLUMN v_id INTEGER REFERENCES u (id)"}"
  let _ ← run db "PRAGMA foreign_keys = ON"
  say s!"  ADD COLUMN .. NOT NULL DEFAULT 0 REFERENCES, fk ON -> {← run db "ALTER TABLE r ADD COLUMN w_id INTEGER NOT NULL DEFAULT 0 REFERENCES u (id)"}"
  say "  -- index DDL is transactional:"
  let _ ← run db "BEGIN IMMEDIATE"
  let _ ← run db "CREATE UNIQUE INDEX r_uk ON r (u_id, k)"
  let _ ← run db "ROLLBACK"
  say s!"  r_uk after ROLLBACK                 = {← rows db "SELECT name FROM sqlite_master WHERE name = 'r_uk'" 1}"
  say "  -- PRAGMA foreign_keys inside a transaction:"
  let _ ← run db "BEGIN IMMEDIATE"
  let _ ← run db "PRAGMA foreign_keys = OFF"
  say s!"  foreign_keys after OFF inside txn   = {← scalar db "PRAGMA foreign_keys"}"
  let _ ← run db "ROLLBACK"
  say "  -- DROP COLUMN of a column in an index:"
  say s!"  DROP COLUMN k (in unique index r_k)  -> {← run db "ALTER TABLE r DROP COLUMN k"}"
  say "  -- RENAME COLUMN rewrites the index definition:"
  say s!"  RENAME COLUMN k TO kk               -> {← run db "ALTER TABLE r RENAME COLUMN k TO kk"}"
  say s!"  index_info(r_k) after rename        = {← rows db "PRAGMA index_info(r_k)" 3}"

/-! ## M6 — what the catalogue pragmas report, for the drift check -/
def m6 : IO Unit := do
  say "== M6  PRAGMA index_list / index_info / foreign_key_list"
  let db ← SQLite.open (← fresh "m6")
  let _ ← run db "CREATE TABLE u (id INTEGER PRIMARY KEY, email TEXT NOT NULL UNIQUE)"
  let _ ← run db "CREATE TABLE s (id TEXT PRIMARY KEY NOT NULL, u_id INTEGER NOT NULL REFERENCES u (id) ON DELETE CASCADE, a INTEGER NOT NULL, b INTEGER NOT NULL, UNIQUE (a, b))"
  let _ ← run db "CREATE UNIQUE INDEX s_ab2 ON s (b, a)"
  let _ ← run db "CREATE INDEX s_u ON s (u_id)"
  say "  index_list(u)  seq|name|unique|origin|partial"
  for r in ← rows db "PRAGMA index_list(u)" 5 do say s!"    {r}"
  say "  index_list(s)"
  for r in ← rows db "PRAGMA index_list(s)" 5 do say s!"    {r}"
  for ix in ["s_ab2", "s_u", "sqlite_autoindex_s_2"] do
    say s!"  index_info({ix}) seqno|cid|name = {← rows db s!"PRAGMA index_info({ix})" 3}"
  say "  foreign_key_list(s) id|seq|table|from|to|on_update|on_delete|match"
  for r in ← rows db "PRAGMA foreign_key_list(s)" 8 do say s!"    {r}"

/-! ## M7 — Std.Async: does `spawnBlocking` serialise anything? -/
def m7 : IO Unit := do
  say "== M7  concurrent spawnBlocking tasks on one connection interleave"
  let db ← SQLite.open (← fresh "m7")
  let _ ← run db "CREATE TABLE t (id INTEGER PRIMARY KEY, n INTEGER NOT NULL)"
  -- 8 tasks each do: count, sleep, insert (the check-then-act of the photo cap)
  let tasks ← (List.range 8).mapM fun i => IO.asTask (prio := .dedicated) do
    let n ← scalar db "SELECT count(*) FROM t"
    IO.sleep 20
    if n.toNat! < 4 then
      let _ ← run db s!"INSERT INTO t (n) VALUES ({i})"
  for t in tasks do let _ ← IO.wait t
  say s!"  cap 4, 8 concurrent check-then-insert -> {← scalar db "SELECT count(*) FROM t"} rows"

def main : IO Unit := do
  m0; m1; m2; m3; m4; m5; m6; m7
