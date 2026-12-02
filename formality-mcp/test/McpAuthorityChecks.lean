-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpDelegation
public import OauthOpenssl.Rfc.Rfc9068
public import CryptoOpenssl.RsaSign
public import CryptoOpenssl.Token

public section

/-!
# `McpAuthorityChecks` — the attacks on delegated authority, end to end

`McpDelegation.Authority` is proved backed by its evidence for
every value of the type; what no theorem reaches is that the whole path — a
REAL RS256 token, signed, verified natively (`VerifiedAccess.verify`, OpenSSL),
minted into an authority against a grant table, and run through the executor
— refuses each attack. These checks run that path, for `mcptest`.

**Each attack is run twice** (the AuthzRace discipline: a race fixture whose
naive case does not race proves nothing). Once through the shipped code,
which must refuse it; once through the plausible wrong implementation the
matching `Formality.Spec` names — the counter, on the SAME verified claims —
which must let it through, writing the store. So every check here has been
seen to fail: the attack is real, and the protection under test is the one
that stops it. A positive control (alice writes her own card) must succeed,
or every refusal below would pass vacuously.

| attack | refused by (shipped) | let through by (counter) | theorem / Spec |
|---|---|---|---|
| E1 alice's token writes bob's card | `guarded`'s owner check | `skipOwner` | `soundSpec` |
| E2 a signed token naming no grant | `Authority.mint?` (`.noGrant`) | `viewFromToken` | `viewSpec` |
| E3 a token of a REVOKED grant | `Authority.mint?` (`.revoked`) | `viewFor` over a status-blind load (`Authz.loadIgnoringStatus`) | `Authz.revocationSpec`, `Authority.backed` |
| E4 another client presents the grant | `Authority.mint?` (`.mismatch`) | `skipClient` over the counter's view | `client_bound`, `skipClient_unsound` |
| E5 a token narrowed below its row | `Authority.mint?` (`.mismatch`, the declared strengthening) | `viewNarrowedFromRow` | `narrowedSpec` |
| E6 a sub-agent's exchanged token, narrowed to nothing | `guarded` (scope not held: the child's row) | an exchange that copies the parent (`Authz.deriveCopyParent`) | `mint?_never_widens`, `Authz.deriveRequestSpec` |
| E7 a grant row for another resource | `Authority.mint?` (`.mismatch`) | `viewFromToken` | `Authority.backed` (RFC 8707) |

E8, a forged `Authority` built by hand, is a compile-time refusal: it is in
`McpGuards` (`#guard_msgs` on the private constructor, `#mints`).

**Not expert-reviewed.**
-/

open Authz Oauth Oauth.AccessToken McpDelegation

namespace McpAuthorityChecks

def iss : Issuer := .ofLiteral "https://as.example"
def rsId : ResourceIndicator := .ofLiteral "https://rs.example/mcp"
def rs : String := rsId.toString
def x : Expected := .ofRemote iss rsId

/-- The application has no RAR types: `D := Empty`. -/
def noDetailsDecoder : Introspection.DetailsDecoder (List Empty) := fun _ => .ok []

def sub : ClientId := .ofOpaque "sub-agent"

/-- alice's grant to `claude`, on account 42, holding `write`. -/
def aliceGrant : Grant Empty := ⟨id% 7, 42, by decide, alice, claude, [], writeOnly⟩

def table : GrantTable Empty :=
  [ ⟨7, aliceGrant, rs, .active, none⟩
  , ⟨8, aliceGrant, rs, .revoked, none⟩
  , ⟨11, aliceGrant, "https://other.example/mcp", .active, none⟩ ]

/-- Sign an RFC 9068 access token (the minting the AS does; here so the
fixture needs no AS). -/
def mint (key : Crypto.SigningKey) (now : Nat) (grantId : Nat) (client : ClientId := claude)
    (scope : ScopeSet := writeOnly) : String :=
  let claims : AccessClaims :=
    ⟨iss, tenantSubject 42, [.ofResource rsId], client, now, now + 600, "j", grantId, scope, none, none, none⟩
  let enc (j : Jose.JsonValue) := Rfc4648.encodeString .base64urlUnpadded j.printD.toUTF8
  let si := enc (mintHeader "k") ++ "." ++ enc claims.toJson
  si ++ "." ++ Rfc4648.encodeString .base64urlUnpadded (Crypto.rs256Sign key si.toUTF8)

/-- The store after running `ex` under a view. -/
def runView (ex : Executor Bool Nat) (w : View) (card : Bool) : Bool → Nat :=
  after ex toyApp w setCard (card, 5) zero

/-- The store after running `ex` under a CERTIFICATE, through the framework's
one entry (`Authority.run`). -/
def runCert (ex : Executor Bool Nat) (a : Authority noDetailsDecoder x) (card : Bool) : Bool → Nat :=
  ((Authority.run ex toyApp a setCard (card, 5)).run zero).2

def wrote (s : Bool → Nat) (card : Bool) : Bool := s card == 5

def refusal : Except GrantRefusal (Authority noDetailsDecoder x) → String
  | .ok _ => "minted"
  | .error .noGrant => "noGrant"
  | .error .revoked => "revoked"
  | .error .mismatch => "mismatch"

def run (check : String → Bool → String → IO Unit) : IO Unit := do
  let now ← Crypto.unixNow
  let .ok (_, key, pub) ← Crypto.generateSigningKey
    | check "authority: an RS256 key is generated" false "generateSigningKey failed"
  let jwks : Jose.JwkSet := { keys := [{ kid := some "k", key := .rs256 pub }] }
  let verify (tok : String) : Except AccessTokenError (VerifiedAccess jwks x) :=
    VerifiedAccess.verify jwks x tok now
  let certify (v : VerifiedAccess jwks x) (t : GrantTable Empty := table) :=
    Authority.mint? (dec := noDetailsDecoder) (.loaded v t)

  /- E0, the positive control: alice's own token writes alice's card. -/
  let .ok vAlice := verify (mint key now 7)
    | check "authority E0: alice's token verifies" false "VerifiedAccess.verify refused the fixture token"
  match certify vAlice with
  | .error e =>
    check "authority E0: alice's token mints an authority" false s!"refused: {refusal (.error e)}"
  | .ok a =>
    check "authority E0: alice's authority writes her own card (positive control)"
      (wrote (runCert guarded a false) false) ""
    check "authority E0: the authority is the grant row's: grantor alice, client claude, write"
      (a.view == ⟨alice, claude, claude, writeOnly⟩) ""
    /- E1: the same authority asks for bob's card. -/
    check "authority E1: alice's authority does not write bob's card (guarded)"
      (!wrote (runCert guarded a true) true) ""
    check "authority E1 control: the executor that forgets ownership writes it (skipOwner)"
      (wrote (runCert skipOwner a true) true) ""

  /- E2: a validly signed token naming a grant that does not exist. -/
  let .ok v2 := verify (mint key now 99)
    | check "authority E2: the token verifies" false ""
  check "authority E2: a signed token naming no grant is not an authority"
    (refusal (certify v2) == "noGrant") (refusal (certify v2))
  check "authority E2 control: the token-only minter makes an authority of it (viewFromToken)"
    (match viewFromToken table x v2.claims with | .ok _ => true | .error _ => false) ""

  /- E3: a validly signed token of a REVOKED grant. -/
  let .ok v3 := verify (mint key now 8)
    | check "authority E3: the token verifies" false ""
  check "authority E3: a revoked grant's token is not an authority"
    (refusal (certify v3) == "revoked") (refusal (certify v3))
  check "authority E3 control: a loader that ignores the row's status lets it write (Authz.loadIgnoringStatus)"
    (match viewFor (table.map fun r => { r with status := .active }) x v3.claims with
      | .ok w => wrote (runView guarded w false) false
      | .error _ => false) ""

  /- E4: alice's grant presented by another client. -/
  let .ok v4 := verify (mint key now 7 evil)
    | check "authority E4: the token verifies" false ""
  check "authority E4: a grant issued to claude, presented by evil, is not an authority"
    (refusal (certify v4) == "mismatch") (refusal (certify v4))
  check "authority E4 control: the row's view with the presenting client, through skipClient, writes"
    (wrote (runView skipClient (viewOf v4.claims.clientId aliceGrant) false) false) ""

  /- E5: a token narrowed below its row (carries no scope; the row holds write). -/
  let .ok v5 := verify (mint key now 7 claude ∅)
    | check "authority E5: the token verifies" false ""
  check "authority E5: a token whose scope differs from its row is not an authority"
    (refusal (certify v5) == "mismatch") (refusal (certify v5))
  check "authority E5 control: narrowing done wrong (row scopes kept) writes with a scopeless token"
    (match viewNarrowedFromRow table x v5.claims with
      | .ok w => wrote (runView guarded w false) false
      | .error _ => false) ""

  /- E6: delegation. alice's agent exchanges its token for a sub-agent, asking
     for NO scope; the sub-agent's token for the child row tries to write. -/
  let ask : ExchangeRequest Empty := ⟨sub, ∅, [], none, now + 600⟩
  match exchange noDetails .default table ⟨7, now + 600⟩ ask 20 with
  | .error _ => check "authority E6: the exchange is issued" false ""
  | .ok e =>
    let t6 := table ++ [e.row]
    let .ok v6 := verify (mint key now 20 sub ∅)
      | check "authority E6: the sub-agent's token verifies" false ""
    match certify v6 t6 with
    | .error err => check "authority E6: the sub-agent's token mints an authority" false (refusal (.error err))
    | .ok a =>
      check "authority E6: the sub-agent's authority holds nothing its exchange did not ask for"
        (a.view.scopes == ∅ && a.view.grantor == alice && a.view.tokenClient == sub) ""
      check "authority E6: …so it cannot write alice's card"
        (!wrote (runCert guarded a false) false) ""
    -- The mistake `Authz.deriveRequestSpec` names: the exchange checks the
    -- request and then copies the parent, so the child row holds `write` and
    -- the AS mints the sub-agent's token with its row's scope.
    let copied : GrantRow Empty := { e.row with grant := { aliceGrant with client := sub } }
    let .ok v6' := verify (mint key now 20 sub writeOnly)
      | check "authority E6 control: the copied row's token verifies" false ""
    check "authority E6 control: an exchange that copies the parent's scopes lets the sub-agent write"
      (match certify v6' (table ++ [copied]) with
        | .ok a => wrote (runCert guarded a false) false
        | .error _ => false) ""

  /- E7: a grant row for another resource (RFC 8707). -/
  let .ok v7 := verify (mint key now 11)
    | check "authority E7: the token verifies" false ""
  check "authority E7: a grant for another resource is not an authority here"
    (refusal (certify v7) == "mismatch") (refusal (certify v7))
  check "authority E7 control: the token-only minter makes an authority of it (viewFromToken)"
    (match viewFromToken table x v7.claims with | .ok _ => true | .error _ => false) ""

end McpAuthorityChecks
