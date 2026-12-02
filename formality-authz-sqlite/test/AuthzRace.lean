-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz
public import AuthzSqlite
-- The native token check (`VerifiedAccess.verify`, OpenSSL): `Authz` itself
-- needs only the certificate type, so the test imports the mint.
public import OauthOpenssl
public import CryptoOpenssl.RsaSign
public import CryptoOpenssl.Token
public import Std.Async
public import Check
public import Check.Race

public section

/-!
# `authzrace` — the budget and revocation under concurrency, on a real SQLite file

WHY A TEST AND NOT A THEOREM. `Authz.Sql.sendTxn_trace` proves what the
transaction does with whatever SQLite answers; that SQLite and the connection
lock serialize two concurrent transactions is `SqliteSerializableWrites`, a
claim about OpenSSL-free C and the scheduler, not a Lean term. This file checks
it the way `formality-orm`'s `txnrace` does.

EACH "BEFORE" CASE MUST FAIL ITS INVARIANT, and is asserted to: a race fixture
whose naive case does not race proves nothing about the transactional one.
That control is DETERMINISTIC: the naive PEP's window between its count and
its insert is a `Check.Race` rendezvous, so every count happens before any
insert and the overspend is exact (eight sends, eight rows under a budget of
five). Until 2026-11-11 the window was `IO.sleep 60`, which made that schedule
probable and asserted only "more than five". Its COUNTER runs the same count
and the same forced window with the write done by `sendTxn`, and must send
exactly five — so the harness is not a machine that always reports a race. A
control whose threads never all reach the window reports "did not race" after
one patience instead of hanging the gate.

The "after" and revocation cases are not forced: they are stress tests of the
shipped transaction under `Check.Race.concurrently` (released together by a
barrier), whose invariant must hold under every schedule.

TheoDD-comment-required: not provable — real concurrency (the scheduler,
SQLite's locks, the connection mutex). Covered by a deterministic control plus
its counter (above) plus the uncontrolled stress checks.

The tokens are REAL: an RS256 key is generated, access tokens are signed with
it, and `VerifiedAccess.verify` checks them — so the path under test is the one
the resource server runs, from certificate to INSERT.
-/

open Authz Authz.Sql Orm Oauth.AccessToken Check.Race

namespace AuthzRace

structure Tally where
  passed : Nat := 0
  failed : Nat := 0

def Tally.check (t : Tally) (label : String) (ok : Bool) (detail : String) : IO Tally := do
  IO.println s!"  {if ok then "ok  " else "FAIL"}  {label}\n          {detail}"
  return if ok then { t with passed := t.passed + 1 } else { t with failed := t.failed + 1 }

def cfg : ConnConfig := { busyTimeoutMs := 10000, transactionRetries := 5 }

def ok! {α : Type} (what : String) (r : Except OrmErr α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {repr e}")

def fresh (name : String) : IO System.FilePath := do
  let p ← Check.Scratch.path s!"formality-authz-race-{name}.db"
  for suffix in ["", "-journal", "-wal", "-shm"] do
    let q : System.FilePath := p.toString ++ suffix
    if ← q.pathExists then IO.FS.removeFile q
  return p

def rs : String := "https://rs.example/mcp"
def iss : Oauth.Issuer := .ofLiteral "https://as.example"
def rsId : Oauth.ResourceIndicator := .ofLiteral "https://rs.example/mcp"

/-- The hour either side of `now`. A real clock is far below `wireNatBound`
(`10^20` seconds), so the fallback is unreachable; it is there because the
window's type demands its bound. -/
def aroundNow (now : Nat) : Authz.Window :=
  if h : now + 3600 < Authz.wireNatBound then ⟨now - 3600, now + 3600, by omega, h⟩ else ⟨0, 1, by decide, by decide⟩

/-- The grant: one entry, Nørrebro, ≤ 8000 DKK, at most 5 messages. -/
def entry (now : Nat) : ContactLandlord :=
  ⟨[rs], [.sendMessage], [.norrebro], 8000, 5, aroundNow now, [.phone], by decide, by decide, by decide⟩

def grantRow (now : Nat) : GrantRow ContactLandlord := ⟨7, ⟨id% 7, 1, by decide, ⟨"https://op.example", "tenant"⟩, .ofOpaque "agent", [entry now], ∅⟩, rs, .active, none⟩

def setup (name : String) (now : Nat) : IO Conn := do
  let c ← Conn.openOrThrow (← fresh name) cfg
  for t in schema do ok! "createTable" (← c.createTable t)
  for ddl in appendOnlyDdl do c.withRaw (fun db => db.exec ddl)
  ok! "listing" (← c.insert (listingInsert ⟨id% 10, id% 100, .norrebro, 7500, by decide⟩))
  ok! "account" (← c.insert (accountInsert ⟨id% 1, ⟨"12345678", "t@example.com"⟩, some ⟨"https://op.example", "tenant"⟩⟩))
  ok! "grant" (← c.insert (grantInsert (grantRow now)))
  return c

def ledgerRows (c : Conn) : IO Nat := do
  return (← ok! "count" (← c.select (ledgerSel (id% 7)))).size

/-- Sign an access token for grant 7 (the minting the AS does; here so the
fixture needs no AS). -/
def mint (key : Crypto.SigningKey) (now : Nat) (rowId : Nat := 7) : String :=
  let claims : AccessClaims := ⟨iss, tenantSubject 1, [.ofResource rsId], .ofOpaque "agent", now, now + 600, "j", rowId, ∅, none, none, none⟩
  let enc (j : Jose.JsonValue) := Rfc4648.encodeString .base64urlUnpadded j.printD.toUTF8
  let si := enc (mintHeader "k") ++ "." ++ enc claims.toJson
  si ++ "." ++ Rfc4648.encodeString .base64urlUnpadded (Crypto.rs256Sign key si.toUTF8)

/-- A forced control's line: it passes only if the schedule was the forced
one AND the outcome is the exact one that schedule produces. -/
def Tally.forced {α : Type} (t : Tally) (label : String) (f : Forced α) (ok : Bool)
    (outcome : String) : IO Tally :=
  t.check label (f.together && ok) (f.detail outcome)

/-- A ledger row charged to grant 7, at `now` (clamped into the column's
range: the suite's clock is far below `2^53`). -/
def ledgerRow (body : String) (now : Nat) : Message :=
  if h : now < Formality.idBound then ⟨id% 7, 0, id% 10, id% 1, id% 100, body, now, by decide, h⟩
  else ⟨id% 7, 0, id% 10, id% 1, id% 100, body, 0, by decide, by decide⟩

/-- The naive PEP: count, `window` (a model call, a render, anything that
awaits), insert — each statement atomic on its own, no transaction around
them. -/

def naiveSend (c : Conn) (now : Nat) (i : Nat) (window : IO Unit) : IO Bool := do
  let used ← ledgerRows c
  window
  if used ≥ 5 then return false
  ok! "insert" (← c.insert (ledgerInsert (ledgerRow s!"hello {i}" now)))
  return true

/-- The control's counter: the same count and window, then the write as the
shipped PEP transaction, which counts again under `BEGIN IMMEDIATE`. `true`:
it sent. -/
def checkedSend {jwks : Jose.JwkSet} {x : Expected} (c : Conn) (v : VerifiedAccess jwks x) (i : Nat) (window : IO Unit) : IO Bool := do
  let used ← ledgerRows c
  window
  if used ≥ 5 then return false
  return (← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, s!"hello {i}"⟩))) matches .ok ()

def budgetCases (t : Tally) (key : Crypto.SigningKey) (jwks : Jose.JwkSet) (now : Nat) : IO Tally := do
  let mut t := t
  IO.println "-- 'at most 5 messages', 8 concurrent sends"
  let .ok v := VerifiedAccess.verify jwks (.ofRemote iss rsId) (mint key now) now
    | t.check "the token verifies" false "VerifiedAccess.verify refused the fixture token"
  -- The positive control, forced: every count before any insert, so all eight see 0.
  let c ← setup "budget-before" now
  let f ← forced 8 (fun i => naiveSend c now i)
  let n ← ledgerRows c
  t ← t.forced "BEFORE: check-then-insert, every count before any insert (forced): all 8 sent under a budget of 5"
    f (n == 8 && f.count id == 8) s!"{n} messages under a budget of 5"
  -- …and its counter: the same counts and window, the PEP transaction as the write.
  let c ← setup "budget-checked" now
  let f ← forced 8 (fun i => checkedSend c v i)
  let n ← ledgerRows c
  t ← t.forced "BEFORE, fixed: the same forced schedule with the PEP transaction as the write sends exactly 5"
    f (n == 5 && f.count id == 5) s!"{n} messages, {f.count id} sent"
  let c ← setup "budget-after" now
  let rs ← concurrently 8 (fun i => c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, s!"hello {i}"⟩)))
  let n ← ledgerRows c
  let sent := rs.filter (fun r => match r with | .ok () => true | _ => false)
  let denied := rs.filter (fun r => match r with | .error (.aborted (.denied _)) => true | _ => false)
  t ← t.check "AFTER: the transaction holds the budget" (n == 5) s!"{n} messages"
  t ← t.check "AFTER: exactly five sent, three denied by the PEP" (sent.size == 5 && denied.size == 3)
    s!"sent {sent.size}, denied {denied.size}"
  return t

def revocationCases (t : Tally) (key : Crypto.SigningKey) (jwks : Jose.JwkSet) (now : Nat) : IO Tally := do
  let mut t := t
  IO.println "-- revocation, sequential and concurrent"
  let c ← setup "revoke" now
  let .ok v := VerifiedAccess.verify jwks (.ofRemote iss rsId) (mint key now) now
    | t.check "the token verifies" false "refused"
  let r1 ← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, "before"⟩))
  t ← t.check "a send before revocation is written" (match r1 with | .ok () => true | _ => false) s!"{repr (r1.map (fun _ => ()) |>.toOption)}"
  let _ ← ok! "revoke" (← c.update (revokeUpdate 7))
  let r2 ← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, "after"⟩))
  t ← t.check "the same, still-unexpired token after revocation: refused (grant revoked)"
    (match r2 with | .error (.aborted (.grant .revoked)) => true | _ => false) ""
  t ← t.check "…and nothing was written" ((← ledgerRows c) == 1) s!"{← ledgerRows c} rows"
  -- Concurrent: 8 sends racing one revocation. Whatever the interleaving, every
  -- send serialized after the revocation is refused, so once the revocation has
  -- committed no further send succeeds, and the successes are exactly the rows.
  let c ← setup "revoke-race" now
  let revoker ← IO.asTask (prio := .dedicated) do
    IO.sleep 5
    c.update (revokeUpdate 7)
  let rs ← concurrently 8 (fun i => c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, s!"race {i}"⟩)))
  let _ ← IO.wait revoker
  let n ← ledgerRows c
  let sent := (rs.filter (fun r => match r with | .ok () => true | _ => false)).size
  t ← t.check "racing a revocation: every success is a row, none beyond the budget" (sent == n && n ≤ 5)
    s!"{sent} sends succeeded, {n} rows"
  let after ← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, "late"⟩))
  t ← t.check "once the revocation has committed, the next send is refused"
    (match after with | .error (.aborted (.grant .revoked)) => true | _ => false) ""
  return t

/-! ## Family revocation down the delegation depth

`Authz.Sql.revokeFamilyTxn_rows` proves the transaction moves the rows as
`GrantTable.revokeFamily` does RELATIVE TO `ChildrenFaithful` (what SQLite
answers the frontier SELECTs) and Orm's reference semantics of the UPDATE.
This runs it on SQLite and compares every row's status with the model's, and
shows the depth-one statement it replaces missing the grandchild. -/

/-- A delegation tree: 7 → 8 → 9 → 10 (three derivations deep, the default
cap), and an unrelated family 11 → 12. Every row the same grant (the ledger is
shared), so a token naming any of them can send. -/
def familyTable (now : Nat) : GrantTable ContactLandlord :=
  let g := (grantRow now).grant
  [⟨7, g, rs, .active, none⟩, ⟨8, g, rs, .active, some 7⟩, ⟨9, g, rs, .active, some 8⟩,
   ⟨10, g, rs, .active, some 9⟩, ⟨11, g, rs, .active, none⟩, ⟨12, g, rs, .active, some 11⟩]

def setupFamily (name : String) (now : Nat) : IO Conn := do
  let c ← Conn.openOrThrow (← fresh name) cfg
  for t in schema do ok! "createTable" (← c.createTable t)
  ok! "listing" (← c.insert (listingInsert ⟨id% 10, id% 100, .norrebro, 7500, by decide⟩))
  ok! "account" (← c.insert (accountInsert ⟨id% 1, ⟨"12345678", "t@example.com"⟩, some ⟨"https://op.example", "tenant"⟩⟩))
  for r in familyTable now do ok! "grant" (← c.insert (grantInsert r))
  return c

/-- Every row's status as SQLite holds it, by row id. -/
def statuses (c : Conn) : IO (List (Nat × GrantStatus)) := do
  let mut out := []
  for i in [7, 8, 9, 10, 11, 12] do
    let rows ← ok! "select" (← c.select (grantSel i))
    match decodeAll decodeGrant rows with
    | .ok [r] => out := out ++ [(r.id, r.status)]
    | _ => throw (IO.userError s!"row {i} did not decode as one row")
  return out

def familyCases (t : Tally) (key : Crypto.SigningKey) (jwks : Jose.JwkSet) (now : Nat) : IO Tally := do
  let mut t := t
  IO.println "-- family revocation, down the delegation depth"
  let model := ((familyTable now).revokeFamily .default 7).map fun r => (r.id, r.status)
  -- The counter first: today's depth-one statement.
  let c ← setupFamily "family-depth-one" now
  let _ ← ok! "revoke" (← c.update (revokeFamilyUpdate 7))
  let st ← statuses c
  t ← t.check "BEFORE: depth-one revocation (revokeFamilyUpdate) leaves the grandchild live"
    (st.lookup 9 == some .active) s!"{repr st}"
  -- The transaction.
  let c ← setupFamily "family" now
  let .ok v := VerifiedAccess.verify jwks (.ofRemote iss rsId) (mint key now 10) now
    | t.check "the great-grandchild's token verifies" false "refused"
  let r1 ← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, "before"⟩))
  t ← t.check "the great-grandchild's token sends before the revocation"
    (match r1 with | .ok () => true | _ => false) ""
  let r ← c.transaction (revokeFamilyTxn (ε := String) .default id 7)
  t ← t.check "the family transaction commits and reports four rows"
    (match r with | .ok ids => ids.length == 4 | _ => false) s!"{repr (r.toOption)}"
  let st ← statuses c
  t ← t.check "AFTER: every row's status is the model's (revokeFamily)" (st == model) s!"{repr st}"
  let r2 ← c.transaction (sendTxn v (sendEndpoint · ⟨0, 10, "after"⟩))
  t ← t.check "…and the great-grandchild's token is refused (grant revoked)"
    (match r2 with | .error (.aborted (.grant .revoked)) => true | _ => false) ""
  -- Revoking a middle row leaves its ancestors standing.
  let c ← setupFamily "family-middle" now
  let _ ← c.transaction (revokeFamilyTxn (ε := String) .default id 9)
  let st ← statuses c
  t ← t.check "revoking row 9 revokes 9 and 10, and leaves 7, 8, 11, 12"
    (st == ((familyTable now).revokeFamily .default 9).map fun r => (r.id, r.status)) s!"{repr st}"
  return t

def appendOnlyCases (t : Tally) (now : Nat) : IO Tally := do
  let mut t := t
  IO.println "-- the ledger is append-only (F12)"
  let c ← setup "append-only" now
  ok! "insert" (← c.insert (ledgerInsert (ledgerRow "x" now)))
  let d ← c.delete ({ where? := some (.eq mGrant (7 : Int64)) } : Delete ledgerT)
  t ← t.check "a DELETE on the ledger fails (trigger)" (match d with | .error _ => true | _ => false) ""
  let u ← c.update ({ set := [⟨mBody, "rewritten"⟩] } : Update ledgerT)
  t ← t.check "an UPDATE on the ledger fails (trigger)" (match u with | .error _ => true | _ => false) ""
  t ← t.check "…and the row is still there" ((← ledgerRows c) == 1) ""
  return t

end AuthzRace

open AuthzRace in
def main : IO UInt32 := do
  let now ← Crypto.unixNow
  let .ok (_, key, pub) ← Crypto.generateSigningKey | IO.eprintln "key generation failed"; return 2
  let jwks : Jose.JwkSet := { keys := [{ kid := some "k", key := .rs256 pub }] }
  let mut t : Tally := {}
  t ← budgetCases t key jwks now
  t ← revocationCases t key jwks now
  t ← appendOnlyCases t now
  t ← familyCases t key jwks now
  Check.reportCounts "formality-authz race" t.passed t.failed
