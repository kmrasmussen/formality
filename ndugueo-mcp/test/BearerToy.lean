-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import OauthRsNdugueo
import ModuleView
import NdugueoNative
import CryptoOpenssl.RsaSign
import CryptoOpenssl.Es256Sign
import Check
import Ndugueo.Theory
import Ndugueo.Deriving
import ModuleView.Fixture.Mint
import Ndugueo.TimeTheory
import Std.Http.Server
import KernelDecide
import Jose.Rfc.Rfc7515.Sign
import Oauth.SenderConstraint.Specs
import ImportGuard

/-!
# `rstest` — a PLAIN Ndugueo route behind the token guard

The claim this file exists to check: protecting an Ndugueo route with a bearer
token needs the resource-server role and nothing MCP, nothing OIDC and nothing
of the sign-in glue. The route below is an ordinary JSON `GET` — a notes API an
owner's script reads — and the guard is `Oauth.ResourceServer.verified`, the
same one ndugueo-mcp's protected endpoint runs.

It lives in ndugueo-mcp because the guard it drives is Ndugueo's
half of the role. The file imports `OauthRsNdugueo` and no MCP
module, so the claim is a fact about its imports, not about its package —
pinned below the header (`#forbid_imports Mcp Auth Oidc`).

Three kinds of evidence, in decreasing strength:

* **build-time** — `OauthRs.All`'s `#forbid_imports` (the pure role reaches
  no Ndugueo, no OpenSSL, no HTTP client, no sign-in glue, OIDC or MCP),
  `OauthRsOpenssl.All`'s (the host reaches no Ndugueo), and the
  `#forbid_runtime_imports` pins on the Worker-linkable modules.
* **theorems** — `notes_refuses_anonymous`: a request without credentials is
  refused before the handler, with the RFC 6750 / RFC 9728 challenge, for
  every environment and key set. Ndugueo's `run_refuses_before_handler`
  composed with `Oauth.ResourceServer.verified_absent`; and `notes_refuses_unstamped`:
  a request the dispatcher did not stamp with its time is refused whatever
  token it carries (`Oauth.ResourceServer.verified_unstamped`).
* **a run** — `main`: real RS256 tokens, sent over loopback HTTP to the app
  served by Ndugueo's own dispatcher (`Ndugueo.handle`, which stamps each
  request with its time): a good
  token reads the caller's notes, a token minted for another resource is
  `401 invalid_token`, an expired one likewise, and the metadata document is
  served at the RFC 9728 path. And the same good token, dispatched in-process
  through `AnyRoute.run` with no time, is refused: the wiring defect that used
  to admit every token now admits none. Runtime because RS256 is OpenSSL (FFI)
  and the dispatcher's stamping is a line of `handleAdmitted`, not a theorem.

Plus the axiom audit of `Oauth.ResourceServer`: its theorems
are split across three packages, and this file imports all
three, so the namespace is audited whole.
-/




/-- info: import closure clear of [Mcp, Auth, Oidc] -/
#guard_msgs in
#forbid_imports Mcp Auth Oidc

open Lean Ndugueo Oauth Oauth.AccessToken Oauth.Introspection Oauth.ResourceServer

/-! **This module's SHA-256 is the pure backend** (`Crypto.Sha256.Backend.pure`,
FIPS 180-4's definition), chosen locally because the protocol code it calls
takes `[Crypto.Sha256.Backend]` and this package does not yet use the
interface. Not `.openssl`: OpenSSL's backend carries the axiom
`sha256_standard` as its proof, so every theorem stated here would rest on it
(measured: ~60 `#print axioms` pins elsewhere would rest on it too); the pure
backend's proof is `rfl`. The cost is speed — ~5 µs for a
32-byte message natively against ~0.6 µs — on
PKCE/`ath`/`jkt`/`at_hash`, never bulk data. Replacing this line with a
`[Crypto.Sha256.Backend]` binder, and the choice with the executable's, is
the migration the package still needs. -/
attribute [local instance] Crypto.Sha256.Backend.pure

namespace OauthRsToy

def issId : Oauth.Issuer := .ofLiteral "https://as.example"
def resourceId : Oauth.ResourceIndicator := .ofLiteral "https://notes.example/api/notes"
def iss : String := issId.toString
def resource : String := resourceId.toString
def endpoint : Oauth.ResourceServer.Endpoint := .ofLiteral "https://notes.example/api/notes"
def expected : Expected := .ofRemote issId resourceId

/-- The authorization server's RFC 8414 document, publishing its keys at
`/jwks`. -/
def jwksId : HttpsIdentifier := .ofLiteral "https://as.example/jwks"
def asMetadata : AsMetadata := { sampleAsWithoutRar with jwksUri := some jwksId }

/-- **The keys the authorization server provides** (RFC 9068 §4): a set,
published by `asMetadata`, bound to the issuer this resource expects. The run
assembles them from the two documents (`AsKeys.ofDocuments`). -/
def asKeys (jwks : Jose.JwkSet) : AsKeys expected.issuer :=
  ⟨asMetadata, rfl, jwksId, rfl, jwks⟩

/-- What the route returns: the caller's notes. -/
structure Notes where
  owner : String
  notes : List String
  deriving Ndugueo.ApiType

/-- The application's environment: nothing. The guard takes the
dispatcher's reading from the request (`RequestContext.time?`), not from the
environment. -/
abbrev Env := Unit

/-- An ordinary route. Its `Deps` is the certificate, so "the handler ran" and
"the token verified for THIS resource" are one fact. -/
theorem notesReads : Reads.declaresAuthorization [bearerRead] = true := by decide

def notesRoute (k : AsKeys expected.issuer) : Route (VerifiedAccess k.keys expected) NoBody Notes Empty :=
  { method := .get, path := endpoint.mountPath
    summary := some "The caller's notes"
    reads := [bearerRead]
    handler := fun v _ => pure (.ok ⟨v.claims.sub.wire, ["buy milk"]⟩) }

def notesAnyRoute (k : AsKeys expected.issuer) : AnyRoute Env :=
  anyRouteGuarded (notesRoute k) (verified expected k endpoint notesReads)

def md : ResourceMetadata := endpoint.metadata (some "Notes") (.singleton issId) [] ["notes:read"]

/-- The two routes as an app's route list: the metadata and the resource. -/
def routes (k : AsKeys expected.issuer) : List (AnyRoute Env) :=
  [metadataRoute endpoint md, notesAnyRoute k]

/-- **No credential, no handler** — and the refusal is the challenge that
points at the metadata. For every key set, environment and capability set. -/
theorem notes_refuses_anonymous (k : AsKeys expected.issuer) (env : Env) (caps : Ndugueo.Effect.Caps) :
    AnyRoute.run (notesAnyRoute k) env caps {} =
      pure (.error ((challengeRefusal (endpoint.challenge none none)).pick .api)) :=
by
  apply run_refuses_before_handler
  · rfl
  · show verified expected k endpoint notesReads env
      (capture [bearerRead] #[] (fun _ => []) "") = _
    exact verified_absent env _ (by rfl)
  · -- the route has no screen (`Route.screen`'s default)
    rfl

/-- The same route under a deployment's `Admission` (here: local
verification), through the two-stage path a deployment that introspects
would also take. -/
def unitDecoder : DetailsDecoder Unit := fun _ => .ok ()

def admittedNotesRoute (k : AsKeys expected.issuer) : AnyRoute Env :=
  let adm : Admission unitDecoder expected := .localGrant k
  anyRouteGuarded
    ({ method := .get, path := "/api/notes-admitted", reads := [bearerRead]
       handler := admitThen (In := NoBody) (Err := Empty) endpoint fun a _ =>
         pure (.ok ⟨a.principal.subject.wire, ["buy milk"]⟩) } : Route (Pending adm) NoBody Notes (TokenRefusal ⊕ Empty))
    (adm.provide endpoint notesReads)

/-- **A request the dispatcher did not stamp never reaches the handler**,
whatever `Authorization` it carries — a forged, foreign or perfectly good
token alike. The refusal is the guard's (`Oauth.ResourceServer.verified_unstamped`),
through `run_refuses_before_handler`. The old guard, which read the
environment's `now` (a field defaulting to `0`), admitted every token here. -/
theorem notes_refuses_unstamped (k : AsKeys expected.issuer) (env : Env) (caps : Ndugueo.Effect.Caps)
    (req : RawRequest) (ht : req.time = none) :
    ∃ f : Refusal, AnyRoute.run (notesAnyRoute k) env caps req = pure (.error (f.pick .api)) := by
  cases hp : (notesAnyRoute k).provide env (guardCtxOf (notesAnyRoute k) req) with
  | ok v =>
    exact absurd hp (verified_unstamped (h := notesReads) env (guardCtxOf (notesAnyRoute k) req)
      (by rw [guardCtxOf, Ndugueo.TimeTheory.guardContext_time]; exact ht) v)
  | error f => exact ⟨f, run_refuses_before_handler _ _ _ _ f rfl hp⟩

/-- The routes the run serves: the metadata, the notes, and the notes under an
`Admission`. -/
def appRoutes (k : AsKeys expected.issuer) : List (AnyRoute Env) := routes k ++ [admittedNotesRoute k]

/-- The keys are the routes' methods and paths, which no key set changes —
so distinctness is decided once, at the empty one. -/
theorem appRoutes_keys (k : AsKeys expected.issuer) :
    (appRoutes k).map AnyRoute.dispatchKey = (appRoutes (asKeys { keys := [] })).map AnyRoute.dispatchKey := rfl

theorem appRoutes_distinct (k : AsKeys expected.issuer) : ((appRoutes k).map AnyRoute.dispatchKey).Nodup := by
  rw [appRoutes_keys]
  unfold appRoutes routes admittedNotesRoute notesAnyRoute
  kernel_decide

def app (k : AsKeys expected.issuer) : App Env :=
  { info := { title := "bearertest", version := "0" }
    env := ()
    deployment := .anyHost "a loopback test server"
    routes := appRoutes k
    routesDistinct := appRoutes_distinct k
    staticDir := none }

/-! ## The run -/

def mint (key : Crypto.SigningKey) (aud : String) (iat exp : Nat) (cnf : Option Jose.JwkThumbprint := none) : String :=
  let header := mintHeader "k"
  let claims : AccessClaims := ⟨issId, .ofNoColon "42" (by decide), [.ofWire aud], .ofOpaque "notes-cli", iat, exp, "j", 1, ∅, none, none, cnf⟩
  let enc (j : Jose.JsonValue) := Rfc4648.encodeString .base64urlUnpadded j.printD.toUTF8
  let si := enc header ++ "." ++ enc claims.toJson
  si ++ "." ++ Rfc4648.encodeString .base64urlUnpadded (Crypto.rs256Sign key si.toUTF8)

/-- One request to the served app, over loopback: the body of a `200`, or
`refused <status>` with the challenge it carried. -/
def dispatchWith (port : UInt16) (path : String) (hs : List (String × String)) : IO String := do
  match ← Http.requestVia (.plaintext "bearertest: its own server, on loopback") "127.0.0.1" port
      .get path hs none with
  | .error e => return s!"transport: {e}"
  | .ok r =>
    if r.status == 200 then return r.body
    return s!"refused {r.status}" ++
      ((r.header? "www-authenticate").map (s!" [www-authenticate: {·}]")).getD ""

def dispatch (port : UInt16) (path : String) (auth : Option String) : IO String :=
  dispatchWith port path (match auth with | some a => [("authorization", a)] | none => [])

/-! ## DPoP (RFC 9449 §7): the same notes, behind a route taking both schemes -/

/-- The path the DPoP route is mounted at; with the endpoint's origin, the
`htu` a proof must name. -/
def dpopPath : String := "/api/notes-dpop"

/-- ES256 proofs, a minute old at most. -/
def dpopPolicy : Oauth.DPoP.Policy := { algs := [.es256], window := { maxAge := 60 } }

/-- **The notes, admitting `Bearer` (unbound) and `DPoP` (bound)** — the
owner tagged with the scheme that admitted the caller. -/
def dpopNotesRoute (k : AsKeys expected.issuer) (store : ReplayStore) : Except String (AnyRoute Env) :=
  dpopRoute (In := NoBody) (Err := Empty) expected k endpoint dpopPolicy store .get dpopPath
    (some "The caller's notes, Bearer or DPoP") fun c _ =>
      pure (.ok ({ owner := c.access.claims.sub.wire ++ (match c with | .bearer .. => " (Bearer)" | .dpop _ => " (DPoP)")
                   notes := ["buy milk"] } : Notes))

def dpopApp (r : AnyRoute Env) : App Env :=
  { info := { title := "bearertest-dpop", version := "0" }
    env := ()
    deployment := .anyHost "a loopback test server"
    routes := [r]
    routesDistinct := by simp
    staticDir := none }

def b64 (s : String) : String := Rfc4648.encodeString .base64urlUnpadded s.toUTF8

/-- A DPoP proof (RFC 9449 §4.2) signed under `k`, carrying `jwk` (the public
key of `jwkOf`, `k`'s own unless said otherwise), for `GET` at `htu`. -/
def proofFor (k : Crypto.Es256.SigningKey) (htu : String) (iat : Nat) (jti : String) (ath : Option String)
    (jwkOf : Crypto.Es256.SigningKey := k) : IO String := do
  let ms := (Jose.VerificationKey.es256 jwkOf.publicKey).publicMembers
  let jwk := "{\"kty\":\"EC\"" ++ String.join (ms.map fun (n, v) => s!",\"{n}\":\"{v}\"") ++ "}"
  let header := s!"\{\"typ\":\"dpop+jwt\",\"alg\":\"ES256\",\"jwk\":{jwk}}"
  let athPart := match ath with | some a => s!",\"ath\":\"{a}\"" | none => ""
  let claims := s!"\{\"jti\":\"{jti}\",\"htm\":\"GET\",\"htu\":\"{htu}\",\"iat\":{iat}{athPart}}"
  let input := b64 header ++ "." ++ b64 claims
  let some sig ← (Jose.SigningKey.es256 (.openssl k)).sign input.toUTF8
    | throw (IO.userError "OpenSSL did not sign the proof")
  return input ++ "." ++ Rfc4648.encodeString .base64urlUnpadded sig.bytes

/-- The same request, dispatched in-process through `AnyRoute.run` — no
dispatcher, so no time (`RawRequest.time = none`). -/
def dispatchUnstamped (route : AnyRoute Env) (auth : Option String) : IO String := do
  let hs := match auth with | some a => [(authorizationFieldName, a)] | none => []
  let res ← Std.Async.Async.block <| Std.Async.ContextAsync.run <|
    route.run () Ndugueo.Effect.Caps.none { fieldLines := fieldLinesOf hs }
  return match res with
    | .ok r => r.body
    | .error e => s!"refused {e.status.toCode}" ++ String.join (e.wireHeaders.map fun (k, v) => s!" [{k}: {v}]")

end OauthRsToy

/-! ## The axiom audit of `Oauth.ResourceServer`

Every proof-carrying declaration in `Oauth.ResourceServer` (theorems and definitions, as
`McpGuards` audits `Mcp`) rests on `propext`, `Quot.sound` and
`Classical.choice` — **and on OpenSSL's two
verifier axioms and nothing else** (`hostAxioms`): `Jose.VerificationKey.verify`
is the standards' specification now, and the native guard verifies through
OpenSSL (`Jose.verify`), whose answer is tied to it by
`rs256Verify_standard`/`es256Verify_standard`. The guard always rested on
OpenSSL's verifier being right; the audit names that assumption instead
of being unable to see it. Any other axiom fails the build, as every axiom
did before. Seen failing: the audit refuses a planted axiom at build time.
The count is not pinned (a
committed number every branch re-pins collides in the merge queue and guards
nothing a re-pin does not bless). Vacuity is refused by name instead: the
population must hold `anchors`, the guard's decision theorems. -/
open Lean Elab Command in
/-- The audit above, as a named command so the module-view control below runs
it unchanged. Inside a `module` it refuses, for the reason
`McpGuards.axiomAudit` gives: imported theorems and non-`@[expose]`d `def`s
arrive as axioms and fall out of the census, `private` declarations are
absent. Like that audit, its `collectAxioms` reads Lean's per-module axiom
summary in any file, module or not. -/
def OauthRsToy.axiomAudit : CommandElabM Unit := do
  Formality.ModuleView.refuseInModule "the Oauth.ResourceServer axiom audit"
    "an imported theorem, or an imported `def` that is not `@[expose]`d, is an \
axiom with no value and falls out of the census, and imported `private` \
declarations are absent, so most of the population is never examined"
  let env ← getEnv
  let standard := [``propext, ``Quot.sound, ``Classical.choice]
  -- The native host's two verifier axioms (formality-crypto, stated beside
  -- their externs): permitted, and counted separately, so the report says how
  -- much of the guard rests on OpenSSL's verifier being the standard's.
  let hostAxioms := [``Crypto.Prim.Openssl.rs256Verify_standard,
    ``Crypto.Prim.Openssl.es256Verify_standard]
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut onHost : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    unless (`Oauth.ResourceServer).isPrefixOf n do continue
    if n.isInternal then continue
    let isProofCarrying := match ci with
      | .thmInfo _ | .defnInfo _ => true
      | _ => false
    unless isProofCarrying do continue
    decls := decls + 1
    if ci.isTheorem then theorems := theorems + 1
    let axs ← liftCoreM (collectAxioms n)
    if axs.any hostAxioms.contains then onHost := onHost + 1
    let foreign := axs.filter (fun a => !standard.contains a && !hostAxioms.contains a)
    unless foreign.isEmpty do bad := bad.push (n, foreign)
  for (n, axs) in bad do
    logError m!"{n} depends on {axs.toList}"
  let anchors := [``Oauth.ResourceServer.admit_ok, ``Oauth.ResourceServer.admit_invalid_is_401, ``Oauth.ResourceServer.admit_absent]
  for a in anchors do
    unless (env.find? a).any (·.isTheorem) do
      logError m!"{a} is not in the audited population ({decls} declarations, {theorems} theorems): the audit examined the wrong environment"
  logInfo m!"audited the Oauth.ResourceServer declarations: {bad.size} rest on a non-standard axiom \
other than OpenSSL's verifier axioms; {if onHost > 0 then "some" else "none"} rest on those"

/--
info: audited the Oauth.ResourceServer declarations: 0 rest on a non-standard axiom other than OpenSSL's verifier axioms; some rest on those
-/
#guard_msgs in
run_cmd OauthRsToy.axiomAudit

/-! The refusal, seen: the same command in an environment Lean assembled at the
exported level from formality-core's `module` fixture
(`Formality.ModuleView.importAsModule`; a `module` cannot import this package). Without the `refuseInModule` line the audit examines nothing, and the
three `anchors` are refused as absent (without the guard it would print a clean
census of `0 declarations`, which reads like a pass). -/
/--
error: the Oauth.ResourceServer axiom audit refuses to run inside a `module`. Here the environment is built at the exported level, so an imported theorem, or an imported `def` that is not `@[expose]`d, is an axiom with no value and falls out of the census, and imported `private` declarations are absent, so most of the population is never examined; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make the Oauth.ResourceServer axiom audit module-aware first and lift this refusal in the same change.
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  Formality.ModuleView.withEnvironment env OauthRsToy.axiomAudit



open OauthRsToy in
def main : IO UInt32 := do
  let c ← IO.mkRef (0, 0)
  let check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    let (p, f) ← c.get
    if ok then c.set (p + 1, f) else
      c.set (p, f + 1); IO.eprintln s!"  FAIL: {name}\n    {detail}"
  let .ok (_, key, pub) ← Crypto.generateSigningKey | IO.eprintln "key generation failed"; return 2
  -- The keys as a resource server's boot assembles them: the AS's metadata
  -- document and the set at the `jwks_uri` it names (`AsKeys.ofDocuments`).
  let published : Jose.PublishedJwks := .mk [{ kid := "k", key := .rs256 pub }]
  let k ← match AsKeys.ofDocuments expected asMetadata.render
      published.toJson.printD with
    | .ok k => pure k
    | .error _ => IO.eprintln "the AS's documents did not assemble"; return 2
  check "the keys are the AS's, published at the jwks_uri its metadata names (RFC 9068 §4)"
    (k.jwksUri.toString == "https://as.example/jwks" && k.metadata.issuer.toString == iss)
  let now ← Crypto.unixNow
  let handler : Std.Http.Server.StatelessHandler :=
    { onRequest := Ndugueo.handle (app k) .silent, onFailure := fun _ => pure () }
  let server ← Std.Async.Async.block
    (Std.Http.Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler)
  let some (.v4 addr) := server.localAddr | IO.eprintln "no local IPv4 address"; return 2
  let notes := dispatch addr.port endpoint.mountPath
  let challenge := (endpoint.challenge none none).render
  let anon ← notes none
  check "no credential: 401 with the challenge naming resource_metadata"
    (anon == s!"refused 401 [www-authenticate: {challenge}]") anon
  check "…and the challenge names the metadata URL"
    ((challenge.splitOn endpoint.metadataUrl).length > 1) challenge
  let good ← notes (some s!"Bearer {mint key resource now (now + 600)}")
  -- Members in field order (Lean's JSON encoder would sort them).
  check "a token for this resource reads the caller's notes" (good == "{\"owner\":\"42\",\"notes\":[\"buy milk\"]}") good
  let foreign ← notes (some s!"Bearer {mint key "https://other.example/api" now (now + 600)}")
  check "a token minted for another resource is 401 invalid_token (RFC 8707)"
    (foreign.startsWith "refused 401" && (foreign.splitOn "invalid_token").length > 1) foreign
  let expired ← notes (some s!"Bearer {mint key resource (now - 1200) (now - 600)}")
  check "an expired token is 401 invalid_token"
    (expired.startsWith "refused 401" && (expired.splitOn "invalid_token").length > 1) expired
  let basic ← notes (some "Basic dXNlcjpwdw==")
  check "another scheme is the no-error 401 (RFC 6750 §3.1)"
    (basic == s!"refused 401 [www-authenticate: {challenge}]") basic
  let doc ← dispatch addr.port endpoint.metadataPath none
  check "the metadata route serves the RFC 9728 document for this resource"
    (match ResourceMetadata.parseFields doc with | .ok d => decide (d = md) | .error _ => false) doc
  check "the endpoint is the split of its resource identifier"
    ((Oauth.ResourceServer.Endpoint.ofResource? ∅ resource).map (fun e => (e.origin, e.path)) == some (endpoint.origin, endpoint.path))
  check "the endpoint's identifier is the resource" (endpoint.uri == resource) endpoint.uri
  check "a resource server's identifier with a query is refused"
    (Oauth.ResourceServer.Endpoint.ofResource? ∅ "https://notes.example/api?x=1").isNone
  check "…and one not in canonical form (upper-case host), with the canonical form named"
    (match Oauth.ResourceServer.Endpoint.ofResource ∅ "https://Notes.example/api/notes" with
     | .error w => (w.splitOn "https://notes.example/api/notes").length > 1
     | .ok _ => false)
  check "…and plain http to another machine"
    (Oauth.ResourceServer.Endpoint.ofResource? ∅ "http://notes.example/api/notes").isNone
  let viaAdm ← dispatch addr.port "/api/notes-admitted" (some s!"Bearer {mint key resource now (now + 600)}")
  check "the Admission path (local) admits the same token" (viaAdm == good) viaAdm
  let anonAdm ← dispatch addr.port "/api/notes-admitted" none
  check "…and refuses the anonymous caller the same way" (anonAdm == anon) anonAdm
  -- The request's time: without the dispatcher, no reading, and
  -- the guard refuses the token that was just admitted — fail closed, where
  -- an environment clock defaulting to `0` would admit it (and every other).
  let goodTok := s!"Bearer {mint key resource now (now + 600)}"
  let unstamped ← dispatchUnstamped (notesAnyRoute k) (some goodTok)
  check "with no request time, a good token is refused: 401 invalid_token, naming why"
    (unstamped.startsWith "refused 401" && (unstamped.splitOn "invalid_token").length > 1
      && (unstamped.splitOn "no reading of the clock").length > 1) unstamped
  let unstampedAdm ← dispatchUnstamped (admittedNotesRoute k) (some goodTok)
  check "…and under an Admission likewise" (unstampedAdm == unstamped) unstampedAdm
  let unstampedAnon ← dispatchUnstamped (notesAnyRoute k) none
  check "…while no credential is still the no-error 401 (RFC 6750 §3.1)" (unstampedAnon == anon) unstampedAnon
  -- DPoP (RFC 9449 §7). A key the client holds, a token the
  -- AS bound to it (minted here: the AS binds nothing yet, W1).
  let dk ← Crypto.Es256.generate
  let jkt := (Jose.VerificationKey.es256 dk.publicKey).thumbprint
  let boundTok := mint key resource now (now + 600) (some jkt)
  let unboundTok := mint key resource now (now + 600)
  -- §7.2 on the Bearer-only guard: a bound token is refused as a bearer token.
  let downgrade ← notes (some s!"Bearer {boundTok}")
  check "the Bearer guard refuses a DPoP-bound token: 401 invalid_token (RFC 9449 §7.2)"
    (downgrade.startsWith "refused 401" && (downgrade.splitOn "invalid_token").length > 1
      && (downgrade.splitOn "DPoP-bound").length > 1) downgrade
  let downgradeAdm ← dispatch addr.port "/api/notes-admitted" (some s!"Bearer {boundTok}")
  check "…and so does the Admission path" (downgradeAdm.startsWith "refused 401") downgradeAdm
  let store ← ReplayStore.new
  match dpopNotesRoute k store with
  | .error why => check "the DPoP route's target is an absolute URI" false why
  | .ok dr =>
    let dhandler : Std.Http.Server.StatelessHandler :=
      { onRequest := Ndugueo.handle (dpopApp dr) .silent, onFailure := fun _ => pure () }
    let dserver ← Std.Async.Async.block
      (Std.Http.Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) dhandler)
    let some (.v4 daddr) := dserver.localAddr | check "the DPoP server has a local IPv4 address" false
    let htu := endpoint.origin ++ dpopPath
    let at_ (hs : List (String × String)) := dispatchWith daddr.port dpopPath hs
    let dpopAuth (tok : String) := ("authorization", s!"DPoP {tok}")
    -- Figure 17: no credential, both challenges, no error.
    let anonD ← at_ []
    check "no credential: 401, both challenges, Bearer naming the metadata and DPoP its algs (Figure 17)"
      (anonD.startsWith "refused 401" && (anonD.splitOn "DPoP algs=\"ES256\"").length > 1
        && (anonD.splitOn "resource_metadata").length > 1 && (anonD.splitOn "error=").length == 1) anonD
    -- §7.1: the right key.
    let p1 ← proofFor dk htu now "jti-1" (some (Oauth.DPoP.athOf boundTok))
    let ok1 ← at_ [dpopAuth boundTok, ("dpop", p1)]
    check "DPoP with the bound key: 200, admitted as DPoP (§7.1)"
      (ok1 == "{\"owner\":\"42 (DPoP)\",\"notes\":[\"buy milk\"]}") ok1
    -- §11.1: the same proof again.
    let replay ← at_ [dpopAuth boundTok, ("dpop", p1)]
    check "the same proof again: 401 invalid_dpop_proof (§11.1)"
      (replay.startsWith "refused 401" && (replay.splitOn "invalid_dpop_proof").length > 1) replay
    check "the store remembers the one proof it accepted" ((← store.size) == 1)
    -- §7.1, §6: another key.
    let other ← Crypto.Es256.generate
    let p2 ← proofFor other htu now "jti-2" (some (Oauth.DPoP.athOf boundTok))
    let wrongKey ← at_ [dpopAuth boundTok, ("dpop", p2)]
    check "DPoP with another key: 401 invalid_token, key binding (§7.1, Figure 16)"
      (wrongKey.startsWith "refused 401" && (wrongKey.splitOn "error=\"invalid_token\"").length > 1
        && (wrongKey.splitOn "key binding").length > 1) wrongKey
    -- The generic sender-constraint rules, end to end, each
    -- attack on these real tokens and proofs run through the shipped decision
    -- and through its Spec's counter (`Oauth.SenderConstraint.Specs`): the
    -- shipped one refuses, the counter admits — so the protection is what
    -- refuses it. (A product mutation of either rule does not reach this
    -- suite: `refuseBound_ok`/`matchBinding_ok` refuse it at build time —
    -- R1/R2 in formality-oauth's table.)
    match dpopTarget? endpoint dpopPath with
    | none => check "the DPoP target is an absolute URI" false
    | some target =>
      let tc := Oauth.AccessToken.verifyAccessToken k.keys expected
      -- SC-1: a stolen bound token presented with no constraint's check.
      let shipped1 := Oauth.SenderConstraint.unconstrained tc boundTok now
      let counter1 := Oauth.SenderConstraint.Specs.ignoringCnf tc boundTok now
      check "SC-1 attack (stolen bound token, no proof): the generic rule refuses it, boundToKey"
        (match shipped1 with | .error .boundToKey => true | _ => false)
      check "…and the downgradeSpec counter (cnf never read) admits the same token"
        (match counter1 with | .ok _ => true | _ => false)
      -- SC-3: the stolen bound token with a valid proof under the attacker's key.
      let pa ← proofFor other htu now "jti-attack" (some (Oauth.DPoP.athOf boundTok))
      let pc := Oauth.DPoP.liftCheck (Oauth.DPoP.proofCheck dpopPolicy)
      let shipped3 := Oauth.DPoP.senderConstraint.constrained tc pc ⟨"GET", target⟩ now {} boundTok pa
      let counter3 := Oauth.SenderConstraint.Specs.ignoringBinding Oauth.DPoP.senderConstraint tc pc
        ⟨"GET", target⟩ now {} boundTok pa
      check "SC-3 attack (stolen bound token, proof by the attacker's key): the generic rule refuses it, keyMismatch"
        (match shipped3 with | .error .keyMismatch => true | _ => false)
      check "…and the keyBindingSpec counter (bindings never compared) admits it"
        (match counter3 with | .ok _ => true | _ => false)
      let shippedMint := Oauth.DPoP.DPoPAccess.verify k.keys expected dpopPolicy "GET" target now {} boundTok pa
      check "…and the native mint, built on the same rule, refuses it too"
        (match shippedMint with | .error .keyMismatch => true | _ => false)
      -- The generic certificate's one mint (`ConstrainedAccess.ofJwt`)
      -- at DPoP, natively. The attack is refused; the holder of the bound key is
      -- admitted, with the binding the token carries. (Removing the binding
      -- comparison — R2 — does not reach this suite: the certificate's `bound`
      -- field then has no proof, and `ofJwt` does not compile.)
      let generic := Oauth.DPoP.constrainedVerify k.keys expected dpopPolicy "GET" target now {} boundTok pa
      check "SC-3 attack through the generic certificate (ConstrainedAccess at DPoP): refused, keyMismatch"
        (match generic with | .error .keyMismatch => true | _ => false)
      let pg ← proofFor dk htu now "jti-generic" (some (Oauth.DPoP.athOf boundTok))
      let genericOk := Oauth.DPoP.constrainedVerify k.keys expected dpopPolicy "GET" target now {} boundTok pg
      check "…and the key's holder is admitted by it, bound to the token's cnf"
        (match genericOk with | .ok c => decide (c.binding = jkt) && decide (c.access.claims.cnf = some c.binding) | _ => false)
    -- §7, §4.3 step 12: a proof made for another token.
    let p3 ← proofFor dk htu now "jti-3" (some (Oauth.DPoP.athOf unboundTok))
    let wrongAth ← at_ [dpopAuth boundTok, ("dpop", p3)]
    check "a proof whose ath names another token: 401 invalid_dpop_proof (§4.3 step 12)"
      (wrongAth.startsWith "refused 401" && (wrongAth.splitOn "invalid_dpop_proof").length > 1) wrongAth
    -- §4.3 step 9: a proof for the Bearer route's URI.
    let p4 ← proofFor dk (endpoint.origin ++ endpoint.mountPath) now "jti-4" (some (Oauth.DPoP.athOf boundTok))
    let wrongHtu ← at_ [dpopAuth boundTok, ("dpop", p4)]
    check "a proof naming another URI: 401 invalid_dpop_proof (§4.3 step 9)"
      (wrongHtu.startsWith "refused 401" && (wrongHtu.splitOn "invalid_dpop_proof").length > 1) wrongHtu
    -- §7.1: an unbound token under DPoP.
    let p5 ← proofFor dk htu now "jti-5" (some (Oauth.DPoP.athOf unboundTok))
    let unbound ← at_ [dpopAuth unboundTok, ("dpop", p5)]
    check "an unbound token under DPoP, its proof valid: 401 invalid_token (§7.1)"
      (unbound.startsWith "refused 401" && (unbound.splitOn "error=\"invalid_token\"").length > 1) unbound
    -- §7.1, §4.3 step 1: no proof, two proofs.
    let noProof ← at_ [dpopAuth boundTok]
    check "DPoP with no DPoP header: 400 invalid_request"
      (noProof.startsWith "refused 400" && (noProof.splitOn "invalid_request").length > 1) noProof
    let p6 ← proofFor dk htu now "jti-6" (some (Oauth.DPoP.athOf boundTok))
    let p7 ← proofFor dk htu now "jti-7" (some (Oauth.DPoP.athOf boundTok))
    -- This tree's HTTP client refuses to send a field twice (RFC 9110 §5.3),
    -- so the two-field request is dispatched in-process: the structural
    -- refusal precedes the clock, so the missing reading does not matter.
    let twoProofs ← Std.Async.Async.block <| Std.Async.ContextAsync.run <|
      dr.run () Ndugueo.Effect.Caps.none
        { fieldLines := fieldLinesOf [(authorizationFieldName, s!"DPoP {boundTok}"), (dpopFieldName, p6), (dpopFieldName, p7)] }
    let twoProofs := match twoProofs with
      | .ok r => r.body
      | .error e => s!"refused {e.status.toCode}" ++ String.join (e.wireHeaders.map fun (k, v) => s!" [{k}: {v}]")
    check "two DPoP headers: 400 invalid_request (§4.3 step 1)"
      (twoProofs.startsWith "refused 400" && (twoProofs.splitOn "invalid_request").length > 1) twoProofs
    -- §7.2 at the dual route; an unbound Bearer token admitted.
    let bearerBound ← at_ [("authorization", s!"Bearer {boundTok}")]
    check "the dual route refuses a bound token as Bearer, the error in the Bearer challenge (§7.2, Figure 18)"
      (bearerBound.startsWith "refused 401" && (bearerBound.splitOn "Bearer resource_metadata").length > 1
        && (bearerBound.splitOn "DPoP-bound").length > 1) bearerBound
    let bearerOk ← at_ [("authorization", s!"Bearer {unboundTok}")]
    check "…and admits an unbound token as Bearer"
      (bearerOk == "{\"owner\":\"42 (Bearer)\",\"notes\":[\"buy milk\"]}") bearerOk
    -- A fresh proof under the right key is admitted after all the refusals.
    let p8 ← proofFor dk htu now "jti-8" (some (Oauth.DPoP.athOf boundTok))
    let ok8 ← at_ [dpopAuth boundTok, ("dpop", p8)]
    check "a fresh proof under the bound key is admitted" (ok8 == ok1) ok8
    check "…and the store holds the two proofs accepted, no refused one" ((← store.size) == 2)
  let (passed, failed) ← c.get
  Check.reportCounts "resource-server role (rstest)" passed failed
