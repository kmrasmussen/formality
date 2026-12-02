-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Authz.Endpoint
import Authz.Delegation
import Authz.Consent
import Authz.Slice
import Authz.Pep.Introspected

public section

/-!
# `authztest` — the scenario, driven through the real runner

Every check runs `Authz.run`, the function `run_sound` and
`sendEndpoint_exact` are about — so a check here and a theorem there are about
the same code. The theorems quantify over every input; these pin the scenario
the design was written for, so a reader can see the guarantee act on it:

> message landlords of listings under 8000 DKK in Nørrebro, at most 5
> messages, this week, never share my phone number.

`Check.main` reports through the suite harness (`Check.reportCounts`).
-/

open Check Authz

namespace Authz.Test

def mcp : String := "https://rooms.example.com/mcp"
def week : Window := ⟨1000, 1000 + 7 * 86400, by decide, by decide⟩

/-- The tenant's consent, as the scenario words it. -/
def scenarioEntry : ContactLandlord :=
  { locations := [mcp], actions := [.sendMessage], districts := [.norrebro], maxRentDkk := 8000,
    maxMessages := 5, window := week, withhold := [.phone] }

def grant : Grant ContactLandlord := { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "tenant"⟩, client := .ofOpaque "assistant", scopes := ∅, details := [scenarioEntry] }

def world : Tables :=
  { listings :=
      [ ⟨id% 7, id% 20, .norrebro, 7500, by decide⟩   -- in scope
      , ⟨id% 8, id% 21, .norrebro, 9000, by decide⟩   -- too expensive
      , ⟨id% 9, id% 22, .vesterbro, 6000, by decide⟩  -- wrong district
      , ⟨id% 11, id% 23, .norrebro, 8000, by decide⟩ ] -- exactly at the cap
    accounts := [⟨id% 10, ⟨"12345678", "tenant@example.com"⟩, some ⟨"https://op.example", "tenant"⟩⟩]
    messages := [] }

def now : Ctx := ⟨mcp, 2000⟩

/-- What `run` does once the grant row loads (`Authz.run_loaded`): the
footprint pre-check, then the PEP's semantics. This suite exercises the decision procedure with
the grant given; the certificate-level path (a real RS256 token, the grant row
loaded inside the transaction) is exercised by `txnrace` and `astest`, which
can mint keys. -/
def runAs {ε : Effects.Footprint Effect} {α : Type} (g : Grant ContactLandlord) (ctx : Ctx) (s : Tables)
    (body : Prog roomie ε g α) : Outcome roomie α :=
  runUnder g ctx s body

def send (s : Tables) (ctx : Ctx) (req : SendReq) : Outcome roomie Unit :=
  runAs grant ctx s (sendEndpoint grant req)

def req (listing : Nat) (body : String := "Hi, is the room still available?") : SendReq :=
  ⟨0, listing, body⟩

def ok? {α : Type} (o : Outcome roomie α) : Bool := match o.result with | .ok _ => true | .error _ => false

def scenario : CheckM Unit := do
  let o := send world now (req 7)
  check "a Nørrebro listing at 7500 DKK: sent" (ok? o && o.written.length == 1)
  check "…to that listing's landlord, not a recipient the agent named"
    (o.written.map (·.recipient.val) == [20])
  check "…charged to the grant's ledger, entry 0"
    (o.written.map (fun m => (m.grant.val, m.detail)) == [(1, 0)])
  check "exactly at the rent cap (8000): sent" (ok? (send world now (req 11)))
  check "9000 DKK: refused, nothing written"
    (!ok? (send world now (req 8)) && (send world now (req 8)).written.isEmpty)
  check "Vesterbro: refused" (!ok? (send world now (req 9)))
  check "a listing that does not exist: refused" (!ok? (send world now (req 99)))
  check "the phone number, however punctuated: refused"
    (!ok? (send world now (req 7 "Call me on +45 12 34-56 78")))
  check "the e-mail address is not withheld by this grant: sent"
    (ok? (send world now (req 7 "Write to tenant@example.com")))
  check "before the week: refused" (!ok? (send world ⟨mcp, 999⟩ (req 7)))
  check "the last second of the week: sent" (ok? (send world ⟨mcp, 1000 + 7 * 86400 - 1⟩ (req 7)))
  check "after the week: refused" (!ok? (send world ⟨mcp, 1000 + 7 * 86400⟩ (req 7)))
  check "at another resource server (token audience): refused"
    (!ok? (send world ⟨"https://evil.example/mcp", 2000⟩ (req 7)))
  check "an entry index the grant does not have: refused"
    (!ok? (runAs grant now world (sendEndpoint grant ⟨3, 7, "hi"⟩)))

/-- **The policy is asked about the person who consented**:
the application's `ownerOnly` admits a send only from an outbox the grantor's
identity owns. -/
def identity : CheckM Unit := do
  let refusedNotAdmitted (o : Outcome roomie Unit) : Bool :=
    match o.result with | .error (.notAdmitted _) => true | _ => false
  check "the tenant's account is the grantor's: sent" (ok? (send world now (req 7)))
  let unlinked := { world with accounts := world.accounts.map ({ · with owner := none }) }
  let o := send unlinked now (req 7)
  check "an account no identity is linked to (a pre-migration row): refused as not admitted"
    (refusedNotAdmitted o && o.written.isEmpty)
  let other := { world with accounts := world.accounts.map ({ · with owner := some ⟨"https://op.example", "mallory"⟩ }) }
  check "the account belongs to someone else than who consented: refused"
    (refusedNotAdmitted (send other now (req 7)))
  let elsewhere := { world with accounts := world.accounts.map ({ · with owner := some ⟨"https://other-op.example", "tenant"⟩ }) }
  check "…the same subject at another issuer is another person: refused"
    (refusedNotAdmitted (send elsewhere now (req 7)))

/-- Five sends succeed, the sixth is refused — the count is the ledger. -/
def budget : CheckM Unit := do
  let mut s := world
  let mut sent := 0
  for _ in [0:6] do
    let o := send s now (req 7)
    if ok? o then sent := sent + 1
    s := s.insertAll o.written
  checkEq "six attempts, five sent" sent 5
  checkEq "the ledger holds five" (used s (id% 1) 0) 5
  -- A body that sends twice when one is left: the second send is decided
  -- against the store INCLUDING the first, so it is refused — and the
  -- transaction is all-or-nothing, so the first is not written either.
  let four := (List.range 4).foldl (fun st _ => st.insertAll (send st now (req 7)).written) world
  checkEq "four sent" (used four (id% 1) 0) 4
  let twice : Prog roomie [.send] grant Unit := do
    sendMessage ⟨⟨0, by decide⟩, 7, "one"⟩
    sendMessage ⟨⟨0, by decide⟩, 11, "two"⟩
  let o := runAs grant now four twice
  check "a body sending twice with one left: refused" (!ok? o)
  check "…and nothing it wrote survives" o.written.isEmpty

/-- Exactness's counters, run: both sound, both wrong. -/
def exactness : CheckM Unit := do
  let o := runAs grant now world (silent grant (req 7))
  check "the silent endpoint writes nothing — sound, and not what was asked" o.written.isEmpty
  let two : Grant ContactLandlord := { grant with details := [scenarioEntry, scenarioEntry] }
  let w := (runAs two now world (firstEntry two ⟨1, 7, "hi"⟩)).written
  check "the first-entry endpoint charges entry 0 for a request under entry 1"
    (w.map (·.detail) == [0])
  let w' := (runAs two now world (sendEndpoint two ⟨1, 7, "hi"⟩)).written
  check "the real endpoint charges entry 1" (w'.map (·.detail) == [1])

/-- Exchange: narrows, shares the ledger — through the row-level exchange the
token endpoint calls (`Authz.exchange`). -/
def delegation : CheckM Unit := do
  let root : GrantRow ContactLandlord := ⟨1, grant, mcp, .active, none⟩
  let ask (ds : List ContactLandlord) : ExchangeRequest ContactLandlord := ⟨.ofOpaque "sub", ∅, ds, none, 5000⟩
  let ex (ds : List ContactLandlord) := exchange ContactLandlord.order .default [root] ⟨1, 3000⟩ (ask ds) 2
  let refused (r : Except ExchangeRefusal (Exchanged ContactLandlord)) (why : ExchangeRefusal) : Bool :=
    match r with | .error w => w == why | .ok _ => false
  check "a sub-agent asking for a higher rent cap: refused"
    (refused (ex [{ scenarioEntry with maxRentDkk := 9000, maxRentDkk_lt := by decide }]) .widens)
  check "a sub-agent asking to drop the phone restriction: refused"
    (refused (ex [{ scenarioEntry with withhold := [] }]) .widens)
  check "a sub-agent asking for an extra entry: refused"
    (refused (ex [scenarioEntry, scenarioEntry]) .widens)
  match ex [{ scenarioEntry with maxRentDkk := 7000, maxMessages := 2, maxRentDkk_lt := by decide, maxMessages_lt := by decide }] with
  | .error _ => failWith "a narrower request is issued" "exchange refused it"
  | .ok e =>
    pass "a narrower request is issued"
    let c := e.row.grant
    checkEq "the child keeps the parent's ledger id" c.id grant.id
    checkEq "the child row records its parent" e.row.derivedFrom (some 1)
    checkEq "the child expires with its parent, not after" e.exp 3000
    checkEq "the act chain: the sub-agent, then the assistant"
      (GrantTable.actChain ([root] ++ [e.row]) 3 e.row) (some [Oauth.ClientId.ofOpaque "sub", Oauth.ClientId.ofOpaque "assistant"])
    -- The parent has used 4 of 5; the child (budget 2) can send only 1 more,
    -- because it counts the SAME ledger.
    let four := (List.range 4).foldl (fun st _ => st.insertAll (send st now (req 7)).written) world
    let o1 := runAs c now four (sendEndpoint c ⟨0, 7, "hi"⟩)
    check "the child is refused at 4 used (its own cap is 2)" (!ok? o1)
  check "a target other than the parent's audience: invalid_target"
    (refused (exchange ContactLandlord.order .default [root] ⟨1, 3000⟩
      { ask [scenarioEntry] with target := some "https://other.example/mcp" } 2) .target)
  -- A chain at the cap: rows 2, 3, 4 derived from 1, 2, 3.
  let chain : GrantTable ContactLandlord :=
    [root, ⟨2, grant, mcp, .active, some 1⟩, ⟨3, grant, mcp, .active, some 2⟩, ⟨4, grant, mcp, .active, some 3⟩]
  check "an exchange from depth 2 is issued (depth 3 is within the cap)"
    (exchange ContactLandlord.order .default chain ⟨3, 3000⟩ (ask [scenarioEntry]) 5 matches .ok _)
  check "an exchange from depth 3 is refused (the cap is 3)"
    (refused (exchange ContactLandlord.order .default chain ⟨4, 3000⟩ (ask [scenarioEntry]) 5) .depth)
  check "a revoked subject row cannot be exchanged"
    (refused (exchange ContactLandlord.order .default [{ root with status := .revoked }] ⟨1, 3000⟩
      (ask [scenarioEntry]) 2) .subject)
  -- Family revocation reaches the great-grandchild; depth-one revocation does not.
  let revoked := chain.revokeFamily .default 1
  check "revoking the root revokes row 4, three levels down"
    (revoked.all (·.status == .revoked))
  check "revoking row 2 leaves the root standing"
    (((chain.revokeFamily .default 2).grant? 1).map (·.status) == some .active)
  check "depth-one revocation (today's revokeFamilyUpdate) leaves row 3 live"
    (((chain.revokeIds (chain.family 1 [1])).grant? 3).map (·.status) == some .active)

def consent : CheckM Unit := do
  check "the screen reads back as the grant" (ContactLandlord.ofClauses (ContactLandlord.render scenarioEntry) == some scenarioEntry)
  check "the stale template shows 'withhold my phone' and 'do not' the same"
    (ContactLandlord.renderBeforeWithhold scenarioEntry == ContactLandlord.renderBeforeWithhold { scenarioEntry with withhold := [] })
  check "the real screen does not"
    (ContactLandlord.render scenarioEntry != ContactLandlord.render { scenarioEntry with withhold := [] })

/-- A body that reads a listing, then sends to its landlord (under entry 0). -/
def readThenSend (g : Grant ContactLandlord) (listing : Nat) :
    Prog roomie [.readListing, .send] g (Option Nat) := do
  let l? ← readListing listing
  if h : 0 < g.details.length then
    sendMessage ⟨⟨0, h⟩, listing, "Hi, is the room still available?"⟩
    return l?.map (·.rentDkk)
  else Prog.fail "no entry"

def scopes : CheckM Unit := do
  let reader : Grant ContactLandlord := { grant with scopes := ⟨[listingsRead], by decide⟩ }
  let o := runAs reader now world (readThenSend reader 7)
  check "with listings:read, the read is served and the send goes through"
    (match o.result with | .ok (some 7500) => true | _ => false)
  checkEq "…one message written" o.written.length 1
  let o := runAs grant now world (readThenSend grant 7)
  check "without listings:read, the body is refused with the scope it lacks"
    (match o.result with | .error (.scope ts) => ts.toList == [listingsRead] | _ => false)
  check "…and the send after the refused read writes nothing" o.written.isEmpty
  -- K1: the footprint is checked against the grant BEFORE the first effect.
  let sendsOnly : Prog roomie [.readListing, .send] grant Unit := sendMessage ⟨⟨0, by decide⟩, 7, "hi"⟩
  let o := runAs grant now world sendsOnly
  check "a footprint needing listings:read, under a grant without it, is refused even if it only sends"
    (match o.result with | .error (.scope ts) => ts.toList == [listingsRead] | _ => false)
  check "…before its first effect: nothing written" o.written.isEmpty
  -- An operation written as ordinary Lean: a loop, a filter, a counter.
  let o := runAs reader now world (contactCheapNorrebro ⟨0, by decide⟩ [7, 8, 9, 11, 99] 8000 "Hi!")
  check "contactCheapNorrebro: Nørrebro at most 8000 DKK — listings 7 and 11"
    (match o.result with | .ok 2 => true | _ => false)
  check "…two messages, to their landlords" (o.written.map (·.recipient.val) == [20, 23])
  check "a send needs no scope: the RAR entry is the entitlement"
    (ok? (send world now (req 7)))
  checkEq "scopes_supported is the needs table" (scopesSupported.map (·.val)) ["listings:read"]

/-- Two decoder results are the same. (`Except` has no `BEq`.) -/
private def same {ε α : Type} [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error e, .error f => e == f
  | _, _ => false

/-- The registration is the one codec: request, column and introspection agree. -/
def registry : CheckM Unit := do
  let n := ContactLandlord.exampleNaming
  let R := ContactLandlord.registryOf n
  let uri := n.typeUri
  let printed := (R.encodeList [scenarioEntry]).printD
  check "encode → print → parse → decodeRequest is the identity" (same (R.decodeRequest printed) (.ok [scenarioEntry]))
  check "… and decodeStored agrees" (same (R.decodeStored printed) (.ok [scenarioEntry]))
  check "a request for nothing is refused" (same (R.decodeRequest "[]") (.error .empty))
  check "a grant with nothing is a grant: the introspection decoder accepts []"
    (match detailsDecoder R (.arr []) with | .ok [] => true | _ => false)
  check "an unregistered type is refused, stored or requested"
    (same (R.decodeStored "[{\"type\":\"https://bank.example/payment\"}]") (.error (.unknownType "https://bank.example/payment")))
  check "a repeated type is refused before the type's decoder runs"
    (same (R.decodeRequest s!"[\{\"type\":\"{uri}\",\"type\":\"{uri}\"}]") (.error (.repeatedMember "type")))
  checkEq "the registry advertises its one type" R.supportedTypes [uri]
  checkEq "an app with no RAR types advertises none" Rar.none.supportedTypes []
  check "… and refuses contact-landlord"
    (same (Rar.none.decodeRequest printed) (.error (.unknownType uri)))

/-- **The migration path for stored grants**: a deployment that renamed its
`type` reads the rows (and unexpired tokens) still carrying the old spelling,
decodes them as the present type, and re-encodes them under it — while a
REQUEST naming the old spelling is still refused, because the metadata
documents advertise `types` alone. -/
def renames : CheckM Unit := do
  let old := "urn:example:authz:contact-landlord-v1"
  let n : Rar.Naming := { typeUri := ContactLandlord.exampleNaming.typeUri, legacy := [old] }
  let R := ContactLandlord.registryOf n
  let legacyRow := (ContactLandlord.encodeEntry old scenarioEntry).printD
  check "a stored row under the retired spelling decodes as today's entry"
    (same (R.decodeStored s!"[{legacyRow}]") (.ok [scenarioEntry]))
  check "…and re-encodes under the present type: re-saving migrates the row"
    (match R.decodeStored s!"[{legacyRow}]" with
     | .ok ds => (R.encodeList ds).printD == (R.encodeList [scenarioEntry]).printD
     | .error _ => false)
  check "the request parameter still refuses the retired spelling"
    (same (R.decodeRequest s!"[{legacyRow}]") (.error (.unknownType old)))
  checkEq "and the retired spelling is not advertised" R.supportedTypes [n.typeUri]
  check "a type nobody recorded is still refused, stored"
    (same (R.decodeStored "[{\"type\":\"https://bank.example/payment\"}]")
      (.error (.unknownType "https://bank.example/payment")))
  check "a CURRENT type is never rewritten as another (no type confusion)"
    (R.renameTo? n.typeUri == Option.none)

end Authz.Test

def main : IO UInt32 :=
  Check.main "formality-authz"
    [ ("the scenario, one send at a time", Authz.Test.scenario)
    , ("the policy is asked about who consented", Authz.Test.identity)
    , ("the budget is the ledger", Authz.Test.budget)
    , ("exactness: what soundness does not see", Authz.Test.exactness)
    , ("delegation narrows and shares the ledger", Authz.Test.delegation)
    , ("consent: what you saw is what you granted", Authz.Test.consent)
    , ("scopes: which effects are reachable", Authz.Test.scopes)
    , ("the RAR registry: one codec, registered by the app", Authz.Test.registry)
    , ("a renamed type still reads stored grants", Authz.Test.renames) ]
