-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz
public import AuthzSqlite
public import Check

public section

/-!
# `authzdiff` — the model PEP and SQLite, side by side, on the same plans

The differential test behind `Authz.Sql.SqlBinding`'s refinement theorems
(`txnUnder_trace`, `txnUnder_rows`): they are proved relative to `FaithfulAt`
(SQLite answers the snapshot's SELECTs as the model's slice) and to `Orm.Rows`
(SQLite executes a write as the reference semantics says). Neither is a Lean
term. `Authz.Sql.Diff` checks both, for any binding; this suite runs it on
the contact-landlord example's (`Authz.Sql.binding`), over a SEQUENCE of plans whose model
state is threaded, so the refinement is checked across transactions too.

It must also be seen to fail: the last case runs the audit-row binding
(`writeAudited`, the counter of `writeSpec`) and requires the oracle to report
the extra row.

Offline and gate-safe: a SQLite file in the scratch directory, no network, no
keys (the grant is given; `authzrace` and `astest` exercise the token path).
-/

open Authz Authz.Sql Orm

namespace AuthzDiff

structure Tally where
  passed : Nat := 0
  failed : Nat := 0

def Tally.check (t : Tally) (label : String) (ok : Bool) (detail : String) : IO Tally := do
  IO.println s!"  {if ok then "ok  " else "FAIL"}  {label}\n          {detail}"
  return if ok then { t with passed := t.passed + 1 } else { t with failed := t.failed + 1 }

def cfg : ConnConfig := { busyTimeoutMs := 10000, transactionRetries := 5 }

def fresh (name : String) : IO System.FilePath := do
  let p ← Check.Scratch.path s!"formality-authz-diff-{name}.db"
  for suffix in ["", "-journal", "-wal", "-shm"] do
    let q : System.FilePath := p.toString ++ suffix
    if ← q.pathExists then IO.FS.removeFile q
  return p

def mcp : String := "https://rooms.example.com/mcp"

/-- Nørrebro, ≤ 8000 DKK, at most TWO messages: small enough that the plans
below reach the budget. -/
def entry : ContactLandlord :=
  { locations := [mcp], actions := [.sendMessage], districts := [.norrebro], maxRentDkk := 8000,
    maxMessages := 2, window := ⟨1000, 1000 + 7 * 86400, by decide, by decide⟩, withhold := [.phone] }

def grant : Grant ContactLandlord :=
  { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "assistant", details := [entry],
    scopes := Oauth.ScopeSet.ofList [listingsRead] }

def world : Tables :=
  { listings :=
      [ ⟨id% 7, id% 20, .norrebro, 7500, by decide⟩, ⟨id% 8, id% 21, .norrebro, 9000, by decide⟩, ⟨id% 9, id% 22, .vesterbro, 6000, by decide⟩
      , ⟨id% 11, id% 23, .norrebro, 8000, by decide⟩ ]
    accounts := [⟨id% 10, ⟨"12345678", "tenant@example.com"⟩, some ⟨"https://op.example", "tenant"⟩⟩, ⟨id% 11, ⟨"87654321", "other@example.com"⟩, some ⟨"https://op.example", "other"⟩⟩]
    -- a message charged to ANOTHER grant: outside grant 1's slice, so it must
    -- survive untouched and never count against grant 1's budget.
    messages := [⟨id% 2, 0, id% 7, id% 11, id% 20, "unrelated", 1500, by decide, by decide⟩] }

def ctx : Ctx := ⟨mcp, 2000⟩

def req (listing : Nat) : SendReq := ⟨0, listing, "Hi, is the room still available?"⟩

def entry0 : Fin grant.details.length := ⟨0, by decide⟩

def setup (name : String) : IO Conn := do
  let c ← Conn.openOrThrow (← fresh name) cfg
  for t in schema ++ [auditT] do
    match ← c.createTable t with
    | .ok () => pure ()
    | .error e => throw (IO.userError s!"createTable {t.name}: {repr e}")
  Diff.seed c (binding.image world)
  return c

/-- The audit-row binding's transaction: `txnUnder` with `writeAudited` in place
of the binding's `write` — the wrong binding `writeSpec` rejects, run for real. -/
def auditedTxn {ε : Effects.Footprint Effect} {α : Type} (g : Grant ContactLandlord) (ctx : Ctx)
    (body : Prog roomie ε g α) : Txn (Refusal Req) α :=
  Txn.bind ((snapshot g).toTxn.mapError .storage) fun d =>
    let o := runUnder g ctx d body
    match o.result with
    | .error e => .abort e
    | .ok a => Txn.bind (SqlBinding.issue (o.written.flatMap writeAudited)) fun _ => .done a

def cases : IO Tally := do
  let mut t : Tally := {}
  let c ← setup "roomie"
  let mut d := world
  -- 1. one permitted send
  let (v, d1) ← Diff.run binding c grant ctx d (sendEndpoint grant (req 7))
  t ← t.check "send within the grant commits the one message the model writes" v.ok v.detail
  d := d1
  -- 2. a loop that reads listings and would send twice: the second send is over
  --    budget, so the whole plan is refused and nothing is written
  let (v, d2) ← Diff.run binding c grant ctx d (contactCheapNorrebro entry0 [7, 8, 9, 11] 8000 "Hello")
  t ← t.check "a plan refused mid-way writes nothing, in both" (v.ok && d2.messages.length == d.messages.length) v.detail
  d := d2
  -- 3. a read-only plan
  let (v, d3) ← Diff.run binding c grant ctx d (do
      let l ← readListing (ε := [.readListing]) (g := grant) 11
      return l.map (·.rentDkk))
  t ← t.check "a read-only plan reads the same listing and writes nothing" v.ok v.detail
  d := d3
  -- 4. the second (last) permitted send
  let (v, d4) ← Diff.run binding c grant ctx d (sendEndpoint grant (req 11))
  t ← t.check "the second send uses the last of the budget" v.ok v.detail
  d := d4
  -- 5. over budget
  let (v, d5) ← Diff.run binding c grant ctx d (sendEndpoint grant (req 7))
  t ← t.check "over budget: refused by both, nothing written" v.ok v.detail
  d := d5
  -- 6. wrong district
  let (v, d6) ← Diff.run binding c grant ctx d (sendEndpoint grant (req 9))
  t ← t.check "outside the grant's districts: denied by both" v.ok v.detail
  d := d6
  t ← t.check "the model ledger holds the unrelated row and exactly two of grant 1's"
    (d.messages.length == 3 && (d.messages.filter (·.grant == id% 1)).length == 2) s!"{d.messages.length} rows"
  -- 7. THE ORACLE MUST FAIL on the binding writing one extra row
  let c' ← setup "audited"
  let body := sendEndpoint grant (req 7)
  let (v, _) ← Diff.runRaw binding c' grant ctx world body (auditedTxn grant ctx body)
  t ← t.check "the audit-row binding is caught (the oracle can fail)" (!v.ok) v.detail
  return t

def main : IO UInt32 := do
  let t ← cases
  Check.reportCounts "formality-authz diff" t.passed t.failed

end AuthzDiff

def main : IO UInt32 := AuthzDiff.main
