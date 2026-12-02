-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
`txnrace` — two real race conditions, reproduced against a real SQLite file,
before and after.

WHY A TEST AND NOT A THEOREM. "Two concurrent confirms cannot both insert" is a
claim about `Std.BaseMutex`, SQLite's locking and the OS scheduler — none of
which is a Lean term. `Orm/TxnTheory.lean` proves what the combinator does with
whatever the database answers; this file checks that the database and the lock
answer the way the combinator needs.

EACH "BEFORE" CASE MUST FAIL ITS INVARIANT, and is asserted to. A race fixture
whose "before" case happens not to race proves nothing about its "after" case —
"a check you have never seen fail is not yet a check". The window
between the check and the insert — the S3 copy in the photos branch, real in
production — is a `Check.Race` rendezvous: every check happens before any
insert, so each "before" case's count is EXACT (eight confirms of one ticket
record eight rows), a fact of the schedule rather than a likelihood of the
scheduler. Until 2026-11-11 it was `IO.sleep 60`, which made that schedule
probable and asserted only "more than one". Each control has a COUNTER: the
same lookup, the same forced window, with the write done by the shipped
transaction against the constrained database, gives the single-success
outcome — so the harness is not a machine that always reports a race. A
control whose threads never all reach the window reports "did not race" after
one patience instead of hanging.

The "after" cases are not forced. They are stress tests of the shipped code
under `Check.Race.concurrently` (released together by a barrier), whose
invariant must hold under every schedule.

TheoDD-comment-required: not provable — real concurrency (the scheduler,
SQLite's locks, the connection mutex). Covered by a deterministic control plus
its counter (above) plus the uncontrolled "after" stress checks.

"BEFORE" means the code shape the branches have today (check, await, insert —
each statement atomic on its own) against a database WITHOUT the new
constraints. The constraint-less tables are generated from the same
declarations with `indexes := []`, so the only difference between before and
after is the thing being tested.
-/
public import OrmSqlite
public import OrmExample.Txn
public import Std.Async
public import Check
public import Check.Race

public section
@[expose] section

open Orm OrmExample.Txn Std.Async Check.Race

namespace TxnRace

structure Tally where
  passed : Nat := 0
  failed : Nat := 0

def Tally.check (t : Tally) (label : String) (ok : Bool) (detail : String) : IO Tally := do
  IO.println s!"  {if ok then "ok  " else "FAIL"}  {label}\n          {detail}"
  return if ok then { t with passed := t.passed + 1 } else { t with failed := t.failed + 1 }

/-- A forced control's line: it passes only if the schedule was the forced
one AND the outcome is the exact one that schedule produces. -/
def Tally.forced {α : Type} (t : Tally) (label : String) (f : Forced α) (ok : Bool)
    (outcome : String) : IO Tally :=
  t.check label (f.together && ok) (f.detail outcome)

/-- Settings for the fixture's connections: a generous busy timeout, so only
the cases that are ABOUT contention see `busy`. -/
def cfg : ConnConfig := { busyTimeoutMs := 5000, transactionRetries := 3 }

def fresh (name : String) : IO System.FilePath := do
  let p ← Check.Scratch.path s!"formality-orm-txnrace-{name}.db"
  for suffix in ["", "-journal", "-wal", "-shm"] do
    let q : System.FilePath := p.toString ++ suffix
    if ← q.pathExists then IO.FS.removeFile q
  return p

def ok! (what : String) (r : Except OrmErr α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {repr e}")

/-- The tables WITHOUT their constraints — what every database looked like
before this change. Same columns, same DDL generator. -/
def unconstrained (t : Table) : Table := { t with indexes := [], foreignKeys := [] }

/-- A database with a listing, either fully constrained (`Conn.createTable`,
which emits the indexes) or as it was before. -/
def setup (name : String) (constrained : Bool) : IO Conn := do
  let c ← Conn.openOrThrow (← fresh name) cfg
  for t in schema do
    if constrained then ok! "createTable" (← c.createTable t)
    else c.withRaw (fun db => db.exec (unconstrained t).createSql)
  ok! "listing 1" (← c.insert { target := [lId, lOwner], values := (1, 100) })
  ok! "listing 2" (← c.insert { target := [lId, lOwner], values := (2, 100) })
  return c

def photoCount (c : Conn) (listing : Int64) : IO Nat := do
  return (← ok! "count" (← c.select { project := [pId], where? := some (.eq pListing listing) })).size

def seedPhotos (c : Conn) (listing : Int64) (n : Nat) : IO Unit := do
  for i in [0:n] do
    ok! "seed" (← c.insert { target := [pListing, pKey, pCreatedAt]
                             values := (listing, s!"photos/listings/{listing}/seed-{i}", 0) })

/-- The S3 copy's latency, in the shipped confirm (`txnConfirm`), which copies
OUTSIDE its transaction. Not a race window: nothing is checked before it. -/
def s3Copy : IO Unit := IO.sleep 60

/-! ## The photo cap -/

/-- The photos branch's confirm, today: count, copy (`window`), insert. -/
def naiveConfirm (c : Conn) (listing : Int64) (key : String) (window : IO Unit) : IO Bool := do
  let n ← photoCount c listing
  window
  if n ≥ maxPhotosPerListing then return false
  ok! "insert" (← c.insert { target := [pListing, pKey, pCreatedAt], values := (listing, key, 1) })
  return true

/-- The control's counter: the same count and window, then the write as the
shipped transaction, which counts again under `BEGIN IMMEDIATE`. `true`: it
recorded a row. -/
def checkedConfirm (c : Conn) (listing : Int64) (key : String) (window : IO Unit) : IO Bool := do
  let n ← photoCount c listing
  window
  if n ≥ maxPhotosPerListing then return false
  return (← c.transaction (recordPhotoTxn listing key 1)) matches .ok (.recorded _)

/-- The confirm with the transaction: copy OUTSIDE, then the body; compensate a
refusal by deleting the copy (counted, since there is no S3 here). -/
def txnConfirm (c : Conn) (compensations : IO.Ref Nat) (listing : Int64) (key : String) :
    IO (Except (TxnErr RecordRefused) Recorded) := do
  s3Copy
  let r ← c.transaction (recordPhotoTxn listing key 1)
  match r with
  | .error (.aborted .tooMany) => compensations.modify (· + 1)   -- delete the final object
  | _ => pure ()
  return r

def capCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- the photo cap (12), 11 photos already, 8 concurrent confirms"
  -- BEFORE, forced: every count before any insert, so all eight see 11.
  let c ← setup "cap-before" false
  seedPhotos c 1 11
  let f ← forced 8 (fun i => naiveConfirm c 1 s!"photos/listings/1/new-{i}")
  let n ← photoCount c 1
  t ← t.forced "BEFORE: check-then-insert, every count before any insert (forced): all 8 insert, 19 photos"
        f (n == 19 && f.count id == 8) s!"{n} photos on a listing capped at {maxPhotosPerListing}"
  -- …and its counter: the same counts and window, the transaction as the write.
  let c ← setup "cap-checked" true
  seedPhotos c 1 11
  let f ← forced 8 (fun i => checkedConfirm c 1 s!"photos/listings/1/new-{i}")
  let n ← photoCount c 1
  t ← t.forced "BEFORE, fixed: the same forced schedule with the transaction as the write records exactly one"
        f (n == maxPhotosPerListing && f.count id == 1) s!"{n} photos, {f.count id} recorded"
  -- AFTER
  let c ← setup "cap-after" true
  seedPhotos c 1 11
  let comp ← IO.mkRef 0
  let rs ← concurrently 8 (fun i => txnConfirm c comp 1 s!"photos/listings/1/new-{i}")
  let n ← photoCount c 1
  let recorded := rs.filter (fun r => match r with | .ok (.recorded _) => true | _ => false)
  let refused := rs.filter (fun r => match r with | .error (.aborted .tooMany) => true | _ => false)
  t ← t.check "AFTER: the transaction holds the cap" (n == maxPhotosPerListing)
        s!"{n} photos"
  t ← t.check "AFTER: exactly one confirm recorded, seven refused as tooMany"
        (recorded.size == 1 && refused.size == 7)
        s!"recorded {recorded.size}, refused {refused.size}"
  t ← t.check "AFTER: every refusal compensated its copy" ((← comp.get) == 7)
        s!"{← comp.get} compensating deletes"
  -- A second confirm of a photo that IS recorded, on the now-FULL listing, is
  -- "already recorded" — not `tooMany`, whose compensation would delete the
  -- object the recorded row shows. (Found while adopting this in
  -- the marketplace app: the body checked the cap first.)
  let comp2 ← IO.mkRef 0
  let r ← txnConfirm c comp2 1 "photos/listings/1/seed-0"
  t ← t.check "a re-confirm on a full listing is alreadyRecorded, and compensates nothing"
        ((match r with | .ok .alreadyRecorded => true | _ => false) && (← comp2.get) == 0) s!"{repr r}"
  return t

/-! ## One photo recorded twice -/

def naiveRecordOnce (c : Conn) (listing : Int64) (key : String) (window : IO Unit) : IO Unit := do
  let rows ← ok! "keyRecorded" (← c.select { project := [pId], where? := some (.eq pKey key) })
  window
  if rows.isEmpty then
    ok! "insert" (← c.insert { target := [pListing, pKey, pCreatedAt], values := (listing, key, 1) })

/-- The counter: the same lookup and window, the transaction as the write. -/
def checkedRecordOnce (c : Conn) (listing : Int64) (key : String) (window : IO Unit) : IO Unit := do
  let rows ← ok! "keyRecorded" (← c.select { project := [pId], where? := some (.eq pKey key) })
  window
  if rows.isEmpty then
    let _ ← c.transaction (recordPhotoTxn listing key 1)

def keyRows (c : Conn) (key : String) : IO Nat := do
  return (← ok! "count" (← c.select { project := [pId], where? := some (.eq pKey key) })).size

def duplicateCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- one ticket confirmed by 8 concurrent requests"
  let key := "photos/listings/2/the-one"
  let c ← setup "dup-before" false
  let f ← forced 8 (fun _ => naiveRecordOnce c 2 key)
  let n ← keyRows c key
  t ← t.forced "BEFORE: check-then-insert, every check before any insert (forced): the photo is recorded 8 times"
        f (n == 8) s!"{n} rows"
  let c ← setup "dup-checked" true
  let f ← forced 8 (fun _ => checkedRecordOnce c 2 key)
  let n ← keyRows c key
  t ← t.forced "BEFORE, fixed: the same forced schedule with the transaction as the write records it once"
        f (n == 1) s!"{n} rows"
  let c ← setup "dup-after" true
  let comp ← IO.mkRef 0
  let rs ← concurrently 8 (fun _ => txnConfirm c comp 2 key)
  let n ← keyRows c key
  let already := rs.filter (fun r => match r with | .ok .alreadyRecorded => true | _ => false)
  t ← t.check "AFTER: the UNIQUE index admits one row" (n == 1) s!"{n} rows"
  t ← t.check "AFTER: the other seven are told 'already recorded', not an error"
        (already.size == 7) s!"{already.size} alreadyRecorded"
  return t

/-! ## One conversation per (listing, tenant) -/

def conversationRows (c : Conn) : IO Nat := do
  return (← ok! "count" (← c.select { project := [cId] })).size

def naiveOpen (c : Conn) (listing tenant : Int64) (window : IO Unit) : IO Unit := do
  let byPair : Select conversations :=
    { project := [cId], where? := some (.and (.eq cListing listing) (.eq cTenant tenant)) }
  let rows ← ok! "find" (← c.select byPair)
  window   -- here: rendering, a notification, anything that awaits
  if rows.isEmpty then
    ok! "insert" (← c.insert { target := [cListing, cTenant, cCreatedAt], values := (listing, tenant, 1) })

/-- The counter: the same lookup and window, the transaction as the write. -/
def checkedOpen (c : Conn) (listing tenant : Int64) (window : IO Unit) : IO Unit := do
  let byPair : Select conversations :=
    { project := [cId], where? := some (.and (.eq cListing listing) (.eq cTenant tenant)) }
  let rows ← ok! "find" (← c.select byPair)
  window
  if rows.isEmpty then
    let _ ← c.transaction (openConversationTxn listing tenant 1)

def chatCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- 'message landlord' pressed by 8 concurrent requests"
  let c ← setup "chat-before" false
  let f ← forced 8 (fun _ => naiveOpen c 1 7)
  let n ← conversationRows c
  t ← t.forced "BEFORE: find-then-create, every find before any create (forced): 8 conversations"
        f (n == 8) s!"{n} conversations for one (listing, tenant)"
  let c ← setup "chat-checked" true
  let f ← forced 8 (fun _ => checkedOpen c 1 7)
  let n ← conversationRows c
  t ← t.forced "BEFORE, fixed: the same forced schedule with the transaction as the write opens one"
        f (n == 1) s!"{n} conversations"
  -- AFTER, through `AsyncConn` in `ContextAsync` — the path a web handler takes.
  let c ← setup "chat-after" true
  let ac := c.toAsync
  let jobs : Array (ContextAsync (Except (TxnErr OpenRefused) Int64)) :=
    (Array.range 8).map fun _ => ac.transaction (openConversationTxn 1 7 1)
  let rs ← (ContextAsync.concurrentlyAll jobs).run.block
  let ids := rs.filterMap (fun r => match r with | .ok id => some id | _ => none)
  let n ← conversationRows c
  t ← t.check "AFTER: one conversation" (n == 1) s!"{n} conversations"
  t ← t.check "AFTER: all eight requests got THE SAME conversation id"
        (ids.size == 8 && ids.all (· == ids[0]!)) s!"ids {ids}"
  -- A plain INSERT of the duplicate pair is refused as a CONSTRAINT, by code.
  let r ← c.insert { target := [cListing, cTenant, cCreatedAt], values := (1, 7, 2) }
  t ← t.check "a duplicate pair through plain insert is OrmErr.constraint"
        (match r with | .error (.constraint _) => true | _ => false) s!"{repr r}"
  -- And the foreign key is enforced on a `Conn` (Conn.open turned it on).
  let r ← c.insert { target := [cListing, cTenant, cCreatedAt], values := (999, 7, 2) }
  t ← t.check "a conversation for a listing that does not exist is OrmErr.constraint"
        (match r with | .error (.constraint _) => true | _ => false) s!"{repr r}"
  return t

/-! ## First sign-in: one account per identity -/

def userRows (c : Conn) : IO Nat := do
  return (← ok! "count" (← c.select { project := [uId] })).size

/-- `findOrCreateUser` as the marketplace app had it until 2026-10-14: read, then
insert, as separate statements. -/
def naiveSignIn (c : Conn) (issuer subject : String) (window : IO Unit) : IO Unit := do
  let byIdentity : Select users :=
    { project := [uId], where? := some (.and (.eq uIssuer issuer) (.eq uSubject subject)) }
  let rows ← ok! "find" (← c.select byIdentity)
  window   -- here: the provider round trip, rendering — anything that awaits
  if rows.isEmpty then
    ok! "insert" (← c.insert { target := [uIssuer, uSubject, uCreatedAt], values := (issuer, subject, 1) })

/-- The counter: the same lookup and window, the transaction as the write. -/
def checkedSignIn (c : Conn) (issuer subject : String) (window : IO Unit) : IO Unit := do
  let byIdentity : Select users :=
    { project := [uId], where? := some (.and (.eq uIssuer issuer) (.eq uSubject subject)) }
  let rows ← ok! "find" (← c.select byIdentity)
  window
  if rows.isEmpty then
    let _ ← c.transaction (signInTxn issuer subject 1)

def signInCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- two concurrent first sign-ins (a double-clicked 'Sign in', a prefetched callback)"
  let c ← setup "signin-before" false
  let f ← forced 2 (fun _ => naiveSignIn c "https://issuer" "sub-1")
  let n ← userRows c
  t ← t.forced "BEFORE: find-then-create, both finds before either create (forced): two accounts for one identity"
        f (n == 2) s!"{n} users rows for one (issuer, subject)"
  let c ← setup "signin-checked" true
  let f ← forced 2 (fun _ => checkedSignIn c "https://issuer" "sub-1")
  let n ← userRows c
  t ← t.forced "BEFORE, fixed: the same forced schedule with the transaction as the write makes one"
        f (n == 1) s!"{n} users rows"
  let c ← setup "signin-after" true
  let rs ← concurrently 8 (fun _ => c.transaction (signInTxn "https://issuer" "sub-1" 1))
  let ids := rs.filterMap (fun r => match r with | .ok id => some id | _ => none)
  let n ← userRows c
  t ← t.check "AFTER: one account" (n == 1) s!"{n} users rows"
  t ← t.check "AFTER: every sign-in got THE SAME account id"
        (ids.size == 8 && ids.all (· == ids[0]!)) s!"ids {ids}"
  -- The index refuses a second row even outside the body.
  let r ← c.insert { target := [uIssuer, uSubject, uCreatedAt], values := ("https://issuer", "sub-1", 2) }
  t ← t.check "a duplicate identity through plain insert is OrmErr.constraint"
        (match r with | .error (.constraint _) => true | _ => false) s!"{repr r}"
  -- Same subject, different issuer: a different person (OIDC Core §2).
  let r ← c.transaction (signInTxn "https://other-issuer" "sub-1" 1)
  t ← t.check "the same subject at another issuer is another account"
        (r matches .ok _ && (← userRows c) == 2) s!"{repr r}"
  return t

/-! ## Atomicity, and a request that is not in the transaction -/

/-- A body that writes and then aborts. -/
def writeThenAbort : Txn RecordRefused Unit := do
  Txn.insert { target := [pListing, pKey, pCreatedAt], values := (1, "partial", 1) }
  for _ in [0:2000] do
    let _ ← Txn.select { project := [pId], where? := some (.eq pListing 1) }
  Txn.fail .tooMany

def atomicityCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- an aborted body, and a concurrent request outside it"
  let c ← setup "atomic" true
  let ta ← IO.asTask (prio := .dedicated) (c.transaction writeThenAbort)
  IO.sleep 5
  let rb ← c.insert { target := [pListing, pKey, pCreatedAt], values := (1, "other-request", 1) }
  let ra ← IO.ofExcept (← IO.wait ta)
  t ← t.check "the aborted body's write is gone" ((← keyRows c "partial") == 0)
        s!"{repr ra}"
  t ← t.check "the concurrent request's write survives the other's rollback"
        (rb matches .ok _ && (← keyRows c "other-request") == 1)
        "the M1 corruption (research/txn-probe.out) does not recur"
  return t

/-! ## Another process holds the lock -/

def busyCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- a second connection (another process) holds the write lock for 400 ms"
  let path ← fresh "busy"
  let a ← Conn.openOrThrow path cfg
  ok! "listings" (← a.createTable listings)
  ok! "photos" (← a.createTable photos)
  ok! "listing" (← a.insert { target := [lId, lOwner], values := (1, 100) })
  let holder ← Conn.openOrThrow path cfg
  let hold : IO (Task (Except IO.Error Unit)) := IO.asTask (prio := .dedicated) do
    holder.withRaw fun db => do
      db.exec "BEGIN IMMEDIATE"
      IO.sleep 400
      db.exec "COMMIT"
  -- impatient: 50 ms timeout, no retries -> busy, reported as such
  let impatient ← Conn.openOrThrow path { busyTimeoutMs := 50, transactionRetries := 0 }
  let h ← hold
  IO.sleep 50
  let r ← impatient.transaction (recordPhotoTxn 1 "busy-1" 1)
  let _ ← IO.wait h
  t ← t.check "a short busy timeout reports OrmErr.busy, not a generic failure"
        (match r with | .error (.db (.busy _)) => true | _ => false) s!"{repr r}"
  -- patient: 2000 ms timeout waits the holder out
  let patient ← Conn.openOrThrow path { busyTimeoutMs := 2000, transactionRetries := 0 }
  let h ← hold
  IO.sleep 50
  let t0 ← IO.monoMsNow
  let r ← patient.transaction (recordPhotoTxn 1 "busy-2" 1)
  let t1 ← IO.monoMsNow
  let _ ← IO.wait h
  t ← t.check "a sufficient busy timeout waits for the lock and commits"
        (r matches .ok (.recorded _)) s!"{repr r} after {t1 - t0} ms"
  return t

/-- `Conn.openReadOnly`: the database a read-write connection wrote is
readable through it, every write through it is refused by SQLite, and a file
that does not exist is not created. The control: the same INSERT through a
read-write connection succeeds, so the refusal is the mode's, not the row's. -/
def readOnlyCases (t : Tally) : IO Tally := do
  let mut t := t
  IO.println "-- a read-only connection beside a writer (WAL)"
  let path ← fresh "readonly"
  let w ← Conn.openOrThrow path cfg
  w.withRaw fun db => db.exec "PRAGMA journal_mode = WAL"
  ok! "listings" (← w.createTable listings)
  ok! "listing" (← w.insert { target := [lId, lOwner], values := (1, 100) })
  match ← Conn.openReadOnly path cfg with
  | .error e => t ← t.check "a read-only connection opens an existing database" false s!"{repr e}"
  | .ok r =>
    let rows ← r.select { project := [lId], where? := none }
    t ← t.check "it reads what the writer wrote" (match rows with | .ok xs => xs.size == 1 | _ => false)
          s!"{repr (rows.map (·.size))}"
    -- The TYPE refuses `r.insert` (`Conn.insert` takes `Conn .readWrite`;
    -- `OrmSqliteExample/NegativeTxn.lean` pins the message). What the type cannot
    -- see is the raw handle, so SQLite's own refusal is checked there, with
    -- the very SQL and parameters the typed INSERT renders.
    let i : Insert listings := { target := [lId, lOwner], values := (2, 100) }
    let ins ← r.withRaw fun db => catching do (← prepareWith db i.toSql i.params).exec
    t ← t.check "an INSERT through its raw handle is refused by SQLite" (ins matches .error _) s!"{repr ins}"
    let ctl ← w.insert i
    t ← t.check "…and the same INSERT through the writer succeeds (the control)" (ctl matches .ok _) s!"{repr ctl}"
    -- A read transaction (`Conn.reads`, `BEGIN DEFERRED`) does not queue behind
    -- a writer that holds the write lock; a write transaction
    -- (`Conn.transaction`, `BEGIN IMMEDIATE`) running the same SELECTs does.
    -- Both with a 50 ms busy timeout and no retries. The discriminating case
    -- is a read through a READ-WRITE connection (a SELECT-only snapshot in a
    -- learning app): on a read-only connection SQLite lets even `BEGIN IMMEDIATE`
    -- proceed beside a writer (measured 2026-11-10 by mutating the read
    -- backend to IMMEDIATE: the read-only check still passed), so that check
    -- alone could not see the defect come back.
    let impatient : ConnConfig := { busyTimeoutMs := 50, transactionRetries := 0 }
    let rQuick ← match ← Conn.openReadOnly path impatient with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"reopen read-only: {repr e}")
    let wQuick ← Conn.openOrThrow path impatient
    let body : Reads Nat := do return (← Reads.rows { project := [lId], where? := none }).size
    w.withRaw fun db => db.exec "BEGIN IMMEDIATE"
    let rd ← rQuick.reads body
    let rdRw ← wQuick.reads body
    let wr ← wQuick.transaction body.toTxn
    w.withRaw fun db => db.exec "ROLLBACK"
    t ← t.check "a read transaction proceeds while a writer holds the write lock"
          (rd matches .ok 2) s!"{repr rd}"
    t ← t.check "…on a read-write connection too (BEGIN DEFERRED, not IMMEDIATE)"
          (rdRw matches .ok 2) s!"{repr rdRw}"
    t ← t.check "…and the same SELECTs as a write transaction wait and report busy (the control)"
          (match wr with | .error (.db (.busy _)) => true | _ => false) s!"{repr wr}"
  let missing ← fresh "readonly-missing"
  let m ← Conn.openReadOnly missing cfg
  t ← t.check "a file that does not exist is an error, and is not created"
        ((m matches .error _) && !(← missing.pathExists)) s!"exists: {← missing.pathExists}"
  return t

def main : IO UInt32 := do
  let mut t : Tally := {}
  t ← readOnlyCases t
  t ← capCases t
  t ← duplicateCases t
  t ← chatCases t
  t ← signInCases t
  t ← atomicityCases t
  t ← busyCases t
  -- Reported to the CI gate as a typed `Check.Outcome`, once per process.
  Check.reportCounts "txnrace" t.passed t.failed

end TxnRace

def main : IO UInt32 := TxnRace.main
