-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import HttpClient.Credential
import Mcp
import McpAuthz.Core
import McpAuthz.Protected
import McpAuthz.Served
import McpAuthz.Surface
import McpHttpClient
import Mints
import ModuleView.Fixture.Mint
import McpToolSurface
import McpDelegation
import ImportGuard
import ImportGuard.Analysis

/-!
# Compile-time refusals, pinned

Building this file IS running these checks: each `#guard_msgs` asserts that a
definition a careless author might write is REJECTED by the elaborator, with
the expected message. If a refactor makes one of them compile — say, `ToolName`
loses its validity proof — the message changes and this file stops building.
-/

open Lean Mcp

namespace McpGuards

structure Flat where
  ok : Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure Nested where
  inner : Flat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure NatArgs where
  count : Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-! A tool name with a space. -/
/--
error: Tactic `decide` proved that the proposition
  ToolName.validChars "bad name".toList = true
is false
-/
#guard_msgs in
example : ToolName := ⟨"bad name", by decide⟩

/-! A tool whose input is not an object. -/
/--
error: Type mismatch
  rfl
has type
  ?m.8 = ?m.8
but is expected to have type
  (Json.Schema.schemaOf String).type = [Json.Schema.InstanceType.object]
-/
#guard_msgs in
example : Tool Id :=
  { In := String, returns := .content, name := ⟨"s", by decide⟩, title := none
    description := none, annotations := none, objectInput := rfl
    handler := fun _ _ => .complete (.ok []) }

/-! An elicitation form over a nested type. -/
/--
error: Tactic `decide` proved that the proposition
  Flat.isFlat (Json.Schema.schemaOf Nested) = true
is false
-/
#guard_msgs in
example : Question Nested := { key := "k", message := "m", flat := by decide }

/-! Two input requests under one key. -/
/--
error: Tactic `decide` proved that the proposition
  (List.map Prod.fst [("k", InputRequest.listRoots), ("k", InputRequest.listRoots)]).Nodup
is false
-/
#guard_msgs in
example : InputRequests := ⟨[("k", .listRoots), ("k", .listRoots)], by simp, by decide⟩

/-! A prompt whose argument is not a string. -/
/--
error: Tactic `decide` proved that the proposition
  PromptArgs.allStrings (Json.Schema.schemaOf NatArgs) = true
is false
-/
#guard_msgs in
example : Prompt Id :=
  { Args := NatArgs, name := "p", title := none, description := none
    stringArgs := by decide, get := fun _ _ => .complete { description := none, messages := [] } }

/-! An application error code inside the JSON-RPC reserved range — e.g. the
retired `-32002`. -/
/--
error: Tactic `decide` proved that the proposition
  -32002 < -32768 ∨ -32000 < -32002
is false
-/
#guard_msgs in
example : AppCode := ⟨-32002, by decide⟩

/-! ## Authorization

**Token passthrough has no representation.** A server is built from the
certificate (`McpHttp.protectedRoute`), and the certificate certifies claims
without carrying the bearer string — so a tool cannot forward it (MCP: "MUST
NOT pass through the token it received"). -/
/--
error: Invalid field `token`: The environment does not contain `Oauth.AccessToken.VerifiedAccessOf.token`, so it is not possible to project the field `token` from an expression
  v
of type
  Oauth.AccessToken.VerifiedAccessOf Oauth.Cnf.jkt jwks x
-/
#guard_msgs in
example (jwks : Jose.JwkSet) (x : Oauth.AccessToken.Expected)
    (v : Oauth.AccessToken.VerifiedAccess jwks x) : String := v.token

/-! **And it cannot become an outbound credential.** Since 2026-11-20 a bearer
token a route read out of a request is not a thing the HTTP client accepts: the
server presents a token it minted for the upstream (`HttpClient.Upstream`), and
`HttpClient.Material.bearer` takes one of those and nothing else. So the MCP
rule — "The MCP server MUST NOT pass through the token it received from the MCP
client" (authorization, §access-token-privilege-restriction) — is a compilation
failure at the one expression the violation was, not a review note. -/
/--
error: Application type mismatch: The argument
  t
has type
  AuthHeaders.Authorization.BearerToken
but is expected to have type
  HttpClient.Upstream
in the application
  HttpClient.Material.bearer t
-/
#guard_msgs in
example (field : AuthHeaders.Authorization.Credentials) : Option HttpClient.Material :=
  match field with
  | .bearer t => some (HttpClient.Material.bearer t)
  | _ => none

/-! The property, as a value: deleting it is a build error, and it is the one
the standards catalogue cites for this row. -/
example : Formality.Spec (HttpClient.Held → Option HttpClient.Held) := HttpClient.noPassthroughSpec

/-! **An authorized tool has no handler.** Its effects are a body for the PEP;
there is no field in which to write `IO`. -/
/--
error: `handler` is not a field of structure `McpAuthz.AuthorizedTool`
-/
#guard_msgs in
example : McpAuthz.AuthorizedTool Authz.roomie :=
  { In := Flat, returns := .content, name := ⟨"t", by decide⟩, title := none, description := none
    annotations := none, objectInput := rfl, footprint := []
    plan := fun _ _ => .complete fun _ => .done (.ok [])
    handler := fun _ _ => (pure (.complete (.ok [])) : IO _) }

end McpGuards

/-! ## The axiom audit

Every declaration in the `Mcp` namespace that can carry a proof — theorems AND
definitions, since a `def` with a `sorry`ed field is as unsound as a theorem —
rests on nothing beyond `propext`, `Quot.sound` and
`Classical.choice`. A walk over the elaborated environment, not a grep. The
count is NOT pinned: what the pin guarded against is guarded without a number.
A partial population (the module view) is refused by `refuseInModule` and, by
name, by the four AEAD theorems the audit requires; an empty one by an
explicit error. "A deleted theorem is noticed" was the pin's other claim, and
in practice it did not hold — every branch re-pinned the census as routine
(30 times in five weeks), so a deletion would have been re-pinned with the
rest; a theorem a standard rests on is held by the workspace's requirements
check, which refuses a citation that no longer resolves. Verified to fail on a planted
`sorry`.

**One named exception**: the `aeadSeal_*` corollaries (three, plus the
principal-binding `aeadSeal_boundTo_refuses_other_principal`) rest on
`Crypto.Aead.Raw.opensslLawful`, the stated assumption that OpenSSL's AEAD
satisfies the two functional AEAD laws. They are listed BY NAME below: any
other declaration reaching that axiom fails the audit, and so does any of the
three ceasing to (a corollary that no longer needs it is no longer about the
production seal). Everything else in section 15 — including both `Spec`s — is
proved for every lawful AEAD and rests on the standard axioms only. -/

open Lean Elab Command in
/-- The census and axiom audit, as a named command so that the module-view
control below runs it unchanged.

**Inside a `module` it refuses**. It walks `env.constants` for
the proof-carrying declarations under three prefixes (`Mcp`, `McpAuthz`,
`McpHttpClient`; the binding's `McpHttp`, `McpProgram` and its share of
`McpAuthz` are audited by ndugueo-mcp's `McpNdugueoGuards` since the
split). At the exported level an
imported theorem arrives as an axiom (so it is not proof-carrying and drops out
of the census), a non-`@[expose]`d `def` the same, and `private` declarations
are absent: the audit would examine a fraction of the population and print its
clean line. A census that pinned a count would catch the first such run, but a
re-pin would make the partial view the new truth. So it refuses first, through the
rule every body-walking tool uses (`Formality.ModuleView.refuseInModule`).

**What the refusal does not change:** `collectAxioms` reads each imported
declaration's pre-computed axiom summary in ANY file, module or not
(`Lean/Util/CollectAxioms.lean`). That summary is an inexact cyclic
cache, so what this audit adds to the gate's (no
non-standard axiom outside the four AEAD theorems; the AEAD axiom exactly on
them) rests on that cache. The axiom audit's sorry census does not: it reads
its own certified table, so this placement check is not on it. -/
def McpGuards.axiomAudit : CommandElabM Unit := do
  Formality.ModuleView.refuseInModule "McpGuards' axiom audit"
    "an imported theorem, or an imported `def` that is not `@[expose]`d, is an \
axiom with no value and falls out of the census, and imported `private` \
declarations are absent, so most of the population is never examined"
  let env ← getEnv
  let standard := [``propext, ``Quot.sound, ``Classical.choice]
  let aeadAxiom := ``Crypto.Aead.Raw.opensslLawful
  -- OpenSSL's verifier axioms are not admitted here: the native
  -- bearer guard that rested on them is ndugueo-mcp's, audited there.
  let aeadAllowed := [``Mcp.Theory.aeadSeal_verify_mint, ``Mcp.Theory.aeadSeal_refuses_other_binding,
    ``Mcp.Theory.aeadSeal_accepts_only_mints,
    -- Principal binding on the production seal, through the same axiom.
    ``Mcp.aeadSeal_boundTo_refuses_other_principal]
  let mut onAead : Array Name := #[]
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  let mut stated : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, ci) in env.constants.toList do
    unless [`Mcp, `McpAuthz, `McpHttpClient].any (·.isPrefixOf n) do continue
    if n.isInternal then continue
    let isProofCarrying := match ci with
      | .thmInfo _ | .defnInfo _ => true
      | _ => false
    unless isProofCarrying do continue
    decls := decls + 1
    if ci.isTheorem then theorems := theorems + 1
    -- Hand-written results: `Mcp.Theory.<name>`, three components, as opposed
    -- to generated equation lemmas (`Mcp.Theory.<name>.eq_1`).
    if ci.isTheorem && (`Mcp.Theory).isPrefixOf n && n.getNumParts == 3 then
      stated := stated + 1
    let axs ← liftCoreM (collectAxioms n)
    let foreign := axs.filter (fun a => !standard.contains a)
    if aeadAllowed.contains n then
      if foreign == #[aeadAxiom] then onAead := onAead.push n
      else bad := bad.push (n, foreign)
    else unless foreign.isEmpty do bad := bad.push (n, foreign)
  for (n, axs) in bad do
    logError m!"{n} depends on {axs.toList}"
  for n in aeadAllowed do
    unless onAead.contains n do logError m!"{n} was expected to rest on exactly {aeadAxiom}"
  -- Vacuity, without a committed number (2026-11-09): the population is not
  -- empty and holds the four named AEAD theorems (checked just above), so an
  -- environment that lost the package — the module view, a wrong import —
  -- is refused by name. The census is no longer pinned: it was re-pinned 30
  -- times in five weeks, mechanically, by every branch that touched the
  -- package, and routed green branches back in the merge queue.
  if decls == 0 || theorems == 0 || stated == 0 then
    logError m!"the audit examined {decls} declarations ({theorems} theorems, {stated} stated in Mcp.Theory): an empty population is not a pass"
  logInfo m!"audited the Mcp, McpAuthz and McpHttpClient declarations: {bad.size} rest on a non-standard axiom; {onAead.size} rest on the stated AEAD axiom"

/- Re-pinned 2026-10-26 for the module conversion, from 2922/785,
diffed name by name against the plain build: +8 helpers no longer `private`
(exposed bodies name them: `envelope`, `sendOnce`, `fieldsOfCall`,
`mapOutcome`, `ContentBlock.opt`, McpAuthz's three fixtures) with their
matchers, +27 `toJsonClosed` from the deriving handler under `module`, matcher
and derived-`Repr` reshuffles; -1 theorem, `AuthMachine.authorizeFor.eq_1`, an
equation lemma no longer realized at the exported level since `authorizeFor`
is `@[no_expose]` (it builds the private-constructor `Ask`). No stated
theorem moved: still 63 in Mcp.Theory.

Re-pinned 2026-10-30, 2954 -> 2953, when the base64 codecs moved to
formality-rfc4648: the same one-declaration drop the plain
build showed on that branch (2922 -> 2921); theorems unchanged.

Re-pinned 2026-10-30, 2953/784 -> 3027/822, for RFC 3986: the
endpoint parser `McpHttpClient.Url` rebuilt on formality-rfc3986
(`EndpointError` and its derived instances, `schemeTransport`,
`requestTarget`, `dialable`, `Endpoint.ofTarget`/`ofUri`/`parseE`/`parseWith`,
`Endpoint.shape`; theorems `parseE_ok`, `parseE_userinfo`, `parseE_ipvFuture`,
`parseWith_port`, `parseWith_path_as_written` and thirteen kernel-checked
`shape_*` examples, with their equation and auxiliary lemmas), and the Origin
loopback filter on host values (`Origin.loopbackHost`, `portOk` over
`Option String`, `loopbackComponents`; `loopbackComponents_hostValue`,
`isLoopback_examples`) replacing `stripScheme`, `isLoopbackChars` and the
`List Char` `portOk`. No stated theorem moved: still 63 in Mcp.Theory.

Re-pinned 2026-11-07, 3027/822 -> 3132/858, for the handshake-era front
: `Mcp.Legacy` (`versions`, `negotiate`, `Phase`, `liftMeta`,
`liftParams`, `Options`, `capabilities`, `initializeResult`, `Action`,
`step`; theorems `negotiate_mem`, `negotiate_same`, `step_discover`,
`step_fresh_no_dispatch`, `step_dispatch`, `capabilities_tools`,
`capabilities_resources`, with their equation and auxiliary lemmas) and
`Mcp.StdioLegacy` (`Push`, `Config`, `Writer`, `handleLine`, `run`). None
rests on a non-standard axiom; no Mcp.Theory theorem moved.

Re-pinned 2026-11-07, 3132/858 -> 3134/860, for RFC 9112 §3.2.1
: `McpHttpClient.requestTarget_empty_path` and its auxiliary
lemma. Rests on no non-standard axiom.

Re-pinned 2026-11-07, 3161/864 -> 3206/885, for the handshake era over
Streamable HTTP (claude.ai's connector): `Mcp.Http.Era`, `declaresModernVersion`,
`eraOf`, `legacyCheckHeaders`, `legacyStatus`, `admitLegacy`, `Era.respond`
(theorems `eraOf_legacy_mem`, `eraOf_modern_header`, `eraOf_absent_modern`,
`legacyStatus_refusal`, `Era.respond_same`, `Era.respond_refusal_status`),
`Legacy.assumedVersion` (+ `assumedVersion_mem`, `step_initialize`), with their
equation and auxiliary lemmas; and five stated in Mcp.Theory (63 -> 68):
`http_legacy_check_refuses`, `legacyCheckHeaders_name`,
`handleParsed_dispatch`, `admitParsed_modern`, `admitParsed_legacy`. None
rests on a non-standard axiom.

**Unpinned 2026-11-09**: this line was the merge queue's most frequent
collision — every branch touching the package changed it. The audit's header
says what replaced it. -/
/--
info: audited the Mcp, McpAuthz and McpHttpClient declarations: 0 rest on a non-standard axiom; 4 rest on the stated AEAD axiom
-/
#guard_msgs in
run_cmd McpGuards.axiomAudit

/-! The refusal, seen: the same command in an environment Lean assembled at the
exported level from formality-core's `module` fixture
(`Formality.ModuleView.importAsModule`, the method of `Mints.SelfTest` §5; a
`module` cannot import this package today). Delete the `refuseInModule` line
and this block fails: the population is empty, and the four AEAD
expectations are unmet because the fixture holds none of this package (when
the census was pinned it printed `audited 0 declarations`). In a real converted
test file the population would be partial rather than empty; the four named AEAD theorems
are then the count-free witness, and `refuseInModule` the rule. -/
/--
error: McpGuards' axiom audit refuses to run inside a `module`. Here the environment is built at the exported level, so an imported theorem, or an imported `def` that is not `@[expose]`d, is an axiom with no value and falls out of the census, and imported `private` declarations are absent, so most of the population is never examined; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make McpGuards' axiom audit module-aware first and lift this refusal in the same change.
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  Formality.ModuleView.withEnvironment env McpGuards.axiomAudit

/-! ## The client's scope requests come only from its `AuthMachine`

`Auth.authorize` takes an `AuthMachine.Ask`, whose constructor is private. The
only declaration that makes one is the machine's authorization decision, so
the channel cannot ask for scopes the machine did not decide on — the scopes
`keepsSpec` and `authoritativeSpec` are about are the scopes the flow sends. A
new mint anywhere this file imports changes this output and stops the build. -/

/--
info: mints of McpHttpClient.AuthMachine.Ask (constructor private to McpHttpClient.AuthMachine):
  McpHttpClient.AuthMachine.authorizeFor
-/
#guard_msgs in
#mints McpHttpClient.AuthMachine.Ask

/-! ## A refresh asks only what the machine decided, with the token it held

`Auth.refresh` takes an `AuthMachine.RefreshAsk` — the token and the scope —
whose constructor is private. Its mints are the machine's refresh decision
(`refreshFor`: the token it moved out of `held`, the granted scope) and
`refreshNarrowSpec`'s counter, which exists to be refuted and is applied by
that Spec alone (the `#uses` below). So the token a refresh presents is one
the machine took out of custody, and its scope is the granted one
(`refresh_scope_granted`). A new mint changes this output and stops the
build. -/

/--
info: mints of McpHttpClient.AuthMachine.RefreshAsk (constructor private to McpHttpClient.AuthMachine):
  McpHttpClient.AuthMachine.refreshAsksRequested
  McpHttpClient.AuthMachine.refreshFor
-/
#guard_msgs in
#mints McpHttpClient.AuthMachine.RefreshAsk

/-! A tool's published effects document is a certificate for its handler
(`Mcp.Tool.Published`): minted only from a specified `Program` body, served
behind its precondition — never written by hand, so no tool can list a footprint its body
does not have. -/
/--
info: mints of Mcp.Tool.Published (constructor private to Mcp.Tool):
  Mcp.Tool.Published.ofSpec
  Mcp.Tool.Published.ofSpecAround
  Mcp.Tool.Published.ofSpecWeaken
-/
#guard_msgs in
#mints Mcp.Tool.Published

/-! `ofSpecAround` certifies a body served inside the server's own bookkeeping,
which it cannot inspect: only the mandate's ledger may use it. -/
/--
info: uses of Mcp.Tool.Published.ofSpecAround (declarations whose value applies it; theorems excluded):
  Mcp.MandatedTools.compileOne  [Mcp.Mandated]
-/
#guard_msgs in
#uses Mcp.Tool.Published.ofSpecAround

/-! ## A mandate's ledger is minted only by the framework

`Mcp.Ledger`'s constructor is private. A ledger is what a mandated tool's
certificate (`ofSpecAround`, above) is issued around: a caller-written one — a
`history` that always answers `[]`, a `record` that drops its letter — would let
a "certified" tool escape the mandate its document states. Its mints are the
IO ledger over a reference (`Ledger.ofRef`), a principal's ledger in a store
(`LedgerStore.ledger`), the model's ledger the theorems are stated over
(`modelLedger`), and the ledger that keeps nothing, minted only behind
`budgetFree` (`toolSetAnonymous`; a public `Ledger.none` served a budgeted
mandate with its budget unenforced, proof audit 2026-11-29 A3). A new mint
changes this output and stops the build. -/
/--
info: mints of Mcp.Ledger (constructor private to Mcp.Mandated):
  Mcp.Ledger.ofRef
  Mcp.LedgerStore.ledger
  Mcp.MandatedTools.toolSetAnonymous
  Mcp.modelLedger
-/
#guard_msgs in
#mints Mcp.Ledger

/--
info: uses of McpHttpClient.AuthMachine.refreshAsksRequested (declarations whose value applies it; theorems excluded):
  McpHttpClient.AuthMachine.refreshNarrowSpec  [McpHttpClient.AuthMachine]
-/
#guard_msgs in
#uses McpHttpClient.AuthMachine.refreshAsksRequested

/-! ## A client opens its refresh token only to present it to its token endpoint

`Oauth.ClientRefreshToken` is private to formality-oauth with one
eliminator, `presented`: the value of a refresh request's `refresh_token`.
These are every declaration in the two clients that apply it. A logger, a
`Repr`, a persisted store writing it out — each would be a new line here, and
stops the build until it is reviewed. -/

/--
info: uses of Oauth.ClientRefreshToken.presented (declarations whose value applies it; theorems excluded):
  Oauth.ClientAuth.refreshRequest  [Oauth.Rfc.Rfc8707]
-/
#guard_msgs in
#uses Oauth.ClientRefreshToken.presented

/-! ## A flow-obtained token is presented only from a `Grant` the flow minted (MCP-AUTHORIZATION-MATRIX M8)

`McpHttpClient.Auth.Grant`'s constructor is private and carries
`issuer_mem`: the issuer is one of the protected-resource metadata's
`authorization_servers`. The only declaration that makes one is
`Auth.authorize`, which proves it from the metadata it fetched — so every
token the channel takes from a grant was issued by the server's authorization
server (MCP "Token Handling"). Since 2026-11-12 `Auth.refresh` mints one
too — from a grant, carrying its binding (issuer, resource, token endpoint,
client) over and replacing only the token, its granted scope and its
expiry. A new mint changes this output and stops the build. -/

/--
info: mints of McpHttpClient.Auth.Grant (constructor private to McpHttpClient.Auth):
  McpHttpClient.Auth.authorize
  McpHttpClient.Auth.refresh
-/
#guard_msgs in
#mints McpHttpClient.Auth.Grant

/-! ## A static credential names one resource (MCP-AUTHORIZATION-MATRIX `token/client-own-as-only`)

The other way this client holds a token: the operator's, for one MCP server.
`McpHttpClient.Auth.StaticCredential`'s constructor is private to
`McpHttpClient.Auth` and takes the resource the token is for (RFC 8707 §2), so
there is no credential that does not say which server it may be sent to; the
one way an operator makes one is `StaticCredential.ofEndpointUrl?`, which parses
the endpoint URL into that resource, and `presentedToken` hands it to that
resource and no other (`StaticCredential.tokenIf`, `presentedToken_static_other`;
`staticBindingSpec`'s counter is the client that sent its token anywhere, which
that property refuses). Until 2026-11-21 `connect` took a bare `BearerToken`
here and the channel presented it to whatever endpoint it had been pointed at.

A new mint — an app building a credential by hand — or a new reader of
`tokenIf` changes this output and stops the build. -/

/--
info: mints of McpHttpClient.Auth.StaticCredential (constructor private to McpHttpClient.Auth):
  McpHttpClient.Auth.StaticCredential.ofEndpointUrl?
-/
#guard_msgs in
#mints McpHttpClient.Auth.StaticCredential

/--
info: uses of McpHttpClient.Auth.StaticCredential.tokenIf (declarations whose value applies it; theorems excluded):
  McpHttpClient.Auth.presentedToken  [McpHttpClient.Auth]
-/
#guard_msgs in
#uses McpHttpClient.Auth.StaticCredential.tokenIf

/-! ## The channel builds its one request with `exchangeRequest`, and sends it
with the one presenter

OAuth 2.1 §5.1.1 and RFC 6750 §2's one method: the token the channel holds
reaches the wire as the request's `Authorization` field and nowhere else. The
field is a theorem about the request the channel builds (`attempt_credentials`,
`attempt_wire`); that the loop builds every attempt with `exchangeRequest` and
presents it with `Http.Bearer.send` is a call site, which is as far as a
function being called can be pinned: a property of a result cannot distinguish
an implementation that calls it. A second sender, or a request built another
way, stops the build. -/

/--
info: uses of McpHttpClient.exchangeRequest (declarations whose value applies it; theorems excluded):
  McpHttpClient.channelWith  [McpHttpClient]
-/
#guard_msgs in
#uses McpHttpClient.exchangeRequest

/--
info: uses of Http.Bearer.send (declarations whose value applies it; theorems excluded):
  McpHttpClient.channelWith  [McpHttpClient]
-/
#guard_msgs in
#uses Http.Bearer.send


/-! ## A client opens its access token only to present it (RFC 9068 §6)

RFC 9068 §6: "The client MUST NOT inspect the content of the access token."
Both clients hold their token as `Oauth.ClientAccessToken`, whose
representation is private to formality-oauth and whose one eliminator is
`credential` — the `BearerToken` the presenter writes into `Authorization`.
These are every declaration in the two clients (this file imports the MCP
client and the relying party's `Auth.Flow`) that open one: the MCP client's one
token chooser (`McpHttpClient.Auth.presentedToken`, which the channel presents
whatever it returns), its property and counter (which name the credential to
state the property), and `TokenResponse.accessToken`, which the relying party's
`AccessTokenUse.ofReading` applies to hand the token to UserInfo. A new
reader — a refresh decision on the token's `exp`, a scope read from its
payload — changes this output and stops the build. -/

/--
info: uses of Oauth.ClientAccessToken.credential (declarations whose value applies it; theorems excluded):
  McpHttpClient.Auth.BoundToResource  [McpHttpClient.Auth]
  McpHttpClient.Auth.presentedToken  [McpHttpClient.Auth]
  McpHttpClient.Auth.sendsAnywhere  [McpHttpClient.Auth]
  Oauth.TokenResponse.accessToken  [Oauth.Rfc.Rfc6749]
-/
#guard_msgs in
#uses Oauth.ClientAccessToken.credential


/-! ## A refusal is read once, and never as JSON-RPC

`McpHttpClient.classify` is the channel's one reading of a response
(`McpHttpClient.Response`). The theorems there are about the classifier; that
the channel uses it is pinned here as far as it can be: the channel is its
only user besides `refusalSpec` (its `impl`), and the old body reader is
reached only through it (and as `refusalSpec`'s counter). A second reading of a response — a `refusedOf`
beside it, consulted on one path and not the other, which is the defect this
replaced — changes this output and stops the build. -/

/--
info: uses of McpHttpClient.classify (declarations whose value applies it; theorems excluded):
  McpHttpClient.channelWith  [McpHttpClient]
  McpHttpClient.refusalSpec  [McpHttpClient.Response]
-/
#guard_msgs in
#uses McpHttpClient.classify

/--
info: uses of McpHttpClient.bodyOf (declarations whose value applies it; theorems excluded):
  McpHttpClient.classify  [McpHttpClient.Response]
  McpHttpClient.refusalSpec  [McpHttpClient.Response]
-/
#guard_msgs in
#uses McpHttpClient.bodyOf

namespace RefusalVectors
open McpHttpClient

def resp (status : Nat) (hs : Array (String × String)) (body : String) : _root_.Http.Response :=
  { status, headers := hs, body }

/-- A resource server's refusal of a delegated sub-agent's token (the drive's
P3). -/
def deployment401 : _root_.Http.Response :=
  resp 401 #[("WWW-Authenticate", "Bearer resource_metadata=\"https://resource.example/.well-known/oauth-protected-resource/mcp\", error=\"invalid_token\", error_description=\"token expired\"")]
    "{\"error\":\"invalid_token\",\"error_description\":\"token expired\"}"

-- A static-bearer client's report of it: the status, the code, the description.
#guard match classify deployment401 with
  | .refused r => (ClientError.refused r "").describe ==
      "refused by server (HTTP 401): invalid_token — token expired"
  | _ => false
#guard match classify deployment401 with
  | .refused r => r.error? == some .invalidToken
  | _ => false

-- `insufficient_scope` carries the scope the server named; the machine acts on it.
def scope403 : _root_.Http.Response :=
  resp 403 #[("www-authenticate", "Bearer error=\"insufficient_scope\", scope=\"catalogue:write cards:read\"")]
    "{\"jsonrpc\":\"2.0\",\"id\":3,\"error\":{\"code\":-32001,\"message\":\"forbidden\"}}"
#guard match classify scope403 with
  | .refused r => r.status == 403 && r.error? == some .insufficientScope &&
      r.scope == ["catalogue:write", "cards:read"] &&
      (AuthMachine.Refusal.ofHttp? r matches some (.insufficientScope _))
  | _ => false

-- The Origin screen's 403: no challenge, a JSON-RPC error with `id: null` —
-- a refusal the machine cannot act on.
def origin403 : _root_.Http.Response :=
  resp 403 #[("content-type", "application/json")]
    "{\"jsonrpc\":\"2.0\",\"id\":null,\"error\":{\"code\":-32600,\"message\":\"Origin not allowed\"}}"
#guard match classify origin403 with
  | .refused r => r == ⟨403, none⟩ && (AuthMachine.Refusal.ofHttp? r).isNone
  | _ => false

-- RFC 9470: a 401 naming insufficient_user_authentication is a step-up.
def stepUp401 : _root_.Http.Response :=
  resp 401 #[("WWW-Authenticate", "Bearer error=\"insufficient_user_authentication\", acr_values=\"phr\", max_age=\"60\"")] ""
#guard match classify stepUp401 with
  | .refused r => (AuthMachine.Refusal.ofHttp? r matches some (.userAuthentication _))
  | _ => false

-- A 400 with a Bearer challenge is RFC 6750 §3.1 `invalid_request`…
def bearer400 : _root_.Http.Response :=
  resp 400 #[("WWW-Authenticate", "Bearer error=\"invalid_request\"")] ""
#guard match classify bearer400 with
  | .refused r => r.error? == some .invalidRequest && (AuthMachine.Refusal.ofHttp? r).isNone
  | _ => false

-- …and the MCP binding's own 400 (no challenge) still reaches the caller as
-- the peer's JSON-RPC error.
def binding400 : _root_.Http.Response :=
  resp 400 #[("content-type", "application/json")]
    "{\"jsonrpc\":\"2.0\",\"id\":1,\"error\":{\"code\":-32020,\"message\":\"header mismatch\"}}"
#guard classify binding400 matches .messages [_]

-- A 202 is accepted; a non-JSON 200 is malformed, not a refusal.
#guard classify (resp 202 #[] "") matches .accepted
#guard classify (resp 200 #[] "<html>") matches .malformed 200 _

end RefusalVectors

/-! ## Every `tools/call` sent is checked

`Mcp.Core.outgoing` builds a `tools/call` only when its arguments validate
against the `inputSchema` read for the tool (`outgoing_toolsCall`,
`sendsOnlyCheckedSpec`). What a theorem cannot say is that the client sends
nothing else: these pins say it as far as it can be said. The message
builder `Core.request` is applied only by `outgoing` (and by the Spec's
counter, which exists to be refuted, and its property, which names the
message a call must be); `outgoing` only by `Connection.send`
(and the Spec's `impl`); and the channel's `exchange` only by
`Connection.send`. A second path from a caller to the wire — a `sendRaw`, a
retry that rebuilds the message, a helper that calls the channel — changes
one of these outputs and stops the build until it is reviewed. -/

/--
info: uses of Mcp.Core.request (declarations whose value applies it; theorems excluded):
  Mcp.Core.SendsOnlyChecked  [Mcp.Client]
  Mcp.Core.outgoing  [Mcp.Client]
  Mcp.Core.sendsUnchecked  [Mcp.Client]
-/
#guard_msgs in
#uses Mcp.Core.request

/--
info: uses of Mcp.Core.outgoing (declarations whose value applies it; theorems excluded):
  Mcp.Connection.send  [Mcp.Client]
  Mcp.Core.sendsOnlyCheckedSpec  [Mcp.Client]
-/
#guard_msgs in
#uses Mcp.Core.outgoing

/--
info: uses of Mcp.Channel.exchange (declarations whose value applies it; theorems excluded):
  Mcp.Connection.send  [Mcp.Client]
-/
#guard_msgs in
#uses Mcp.Channel.exchange

/--
info: uses of Mcp.Core.checkResult (declarations whose value applies it; theorems excluded):
  Mcp.Connection.send  [Mcp.Client]
-/
#guard_msgs in
#uses Mcp.Core.checkResult

/-! ## The table is a whole listing's; a refused call re-lists once

`Listing.listPages_chain`, `requests_bounded`, `requests_nodup` and
`relistOnce_trace` are about the drivers; these pins say the client runs
them, and nothing else: the table is replaced only by `learn`, which only
`Connection.listTools` applies; `listPages` is applied only by `listTools`
(and by the statements about it); `relistOnce` only by `Connection.call`
(and its Spec). A second way to fill the table — a page learned on its own —
or a retry outside `relistOnce` changes one of these outputs. -/

/--
info: uses of Mcp.Connection.learn (declarations whose value applies it; theorems excluded):
  Mcp.Connection.listTools  [Mcp.Client]
-/
#guard_msgs in
#uses Mcp.Connection.learn

/--
info: uses of Mcp.Listing.listPages (declarations whose value applies it; theorems excluded):
  Mcp.Connection.listTools  [Mcp.Client]
  Mcp.Listing.pagesSpec  [Mcp.ClientListing]
  Mcp.Listing.requests  [Mcp.ClientListing]
-/
#guard_msgs in
#uses Mcp.Listing.listPages

/--
info: uses of Mcp.Listing.relistOnce (declarations whose value applies it; theorems excluded):
  Mcp.Connection.call  [Mcp.Client]
  Mcp.Listing.relistOnceSpec  [Mcp.ClientListing]
-/
#guard_msgs in
#uses Mcp.Listing.relistOnce

namespace ToolCheckVectors
open Mcp
open Rfc8259 (JsonValue)

-- Params naming a member twice, or carrying `_meta`, are not sent
--. Until then `request`'s `Json.mkObj` kept the last member of
-- a name, and `Core.lastValue` read the call's tool as it did.
#guard (Core.paramsProblem? [("a", .null), ("a", .bool true)]).isSome
#guard (Core.paramsProblem? [(MetaKey.field, .obj [])]).isSome
#guard (Core.paramsProblem? [("a", .null), ("b", .null)]).isNone
-- …so the first member of a name is the only one, and `callOf` reads it.
#guard Core.callOf [("name", .str "t"), ("arguments", .obj [])] == some ("t", .obj [])
#guard Core.callOf [("name", .str "t")] == some ("t", .obj [])

-- Pagination: the empty string is a cursor, `null` and absence are the end,
-- anything else is refused (MCP, "Pagination").
#guard (ToolsPage.read (.obj [(nextCursorKey, .str "")])).toOption.map (·.next) == some (some "")
#guard (ToolsPage.read (.obj [(nextCursorKey, .null)])).toOption.map (·.next) == some none
#guard (ToolsPage.read (.obj [])).toOption.map (·.next) == some none
#guard (ToolsPage.read (.obj [(nextCursorKey, .bool false)])).toOption.isNone
-- Re-listing: on -32020 and -32602, and on nothing else.
#guard Core.relistsOn (.peer (-32020) "" none) && Core.relistsOn (.peer (-32602) "" none)
#guard !Core.relistsOn (.peer (-32601) "" none) && !Core.relistsOn (.peer (-32022) "" none)
#guard !Core.relistsOn (.protocol "x")

end ToolCheckVectors

/-! ## No `Lean*` module at run time

The run-time import closure of every library this package builds holds no
`Lean*` module — JSON is formality-rfc8259's `JsonValue`
and formality-json's codecs, and libLean is linked by none of them. Each module
also carries `#lean_free_at_runtime` (the compiler's own rule, per module);
these are the closures, walked from the roots an application imports. Every one
of them once reached `Lean.Data.Json` (MCP's JSON-RPC), and
`McpHttp`/`McpAuthz` also through formality-oauth-rs's `Oauth.ResourceServer` (a
stale import of formality-parse's Lean bridge) and `McpHttpClient` through
formality-oauth's RFC 7591 request (`Lean.Json`). The binding's libraries
(`McpNdugueo.*`) are pinned the same way in ndugueo-mcp's
`McpNdugueoGuards`. Seen failing (mutation L0 in
`tool/mutations-json.sh`: a `Lean` import in `Mcp.JsonRpc` with its own pin
removed) before passing. -/

/-- info: run-time import closure of Mcp clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from Mcp : Lean

/-- info: run-time import closure of McpHttpClient clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpHttpClient : Lean

/-- info: run-time import closure of McpAuthz.Core clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Core : Lean

/-- info: run-time import closure of McpAuthz.Surface clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Surface : Lean

/-- info: run-time import closure of McpToolSurface clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpToolSurface : Lean

/-- info: run-time import closure of McpDelegation clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from McpDelegation : Lean

/-! ## Authority is minted in one place

`McpDelegation.Authority`'s constructor is private, and its one mint is
`Authority.mint?`, which takes the evidence — a `VerifiedAccess` and the grant
table, or a signed introspection answer — and nothing else. A handler, a
tool or a later refactor that builds an authority by hand (E8 in
`McpAuthorityChecks`: "alice's authority, because I say so") is refused by the
elaborator below, and a second mint anywhere this file imports changes the
`#mints` listing and stops the build. Seen failing: with `private` removed
from the constructor, the `#guard_msgs` refusal below no longer matches; with
a planted second mint, the listing grows (`tool/mutations-auth.sh` D2, D3). -/

/--
error: Unknown constant `McpDelegation.Authority.mk`
-/
#guard_msgs in
example {D : Type} {dec : Oauth.Introspection.DetailsDecoder (List D)} {x : Oauth.AccessToken.Expected}
    (g : Authz.Granted dec x) : McpDelegation.Authority dec x :=
  McpDelegation.Authority.mk g

/--
error: Invalid `⟨...⟩` notation: Constructor for `McpDelegation.Authority` is marked as private
-/
#guard_msgs in
example {D : Type} {dec : Oauth.Introspection.DetailsDecoder (List D)} {x : Oauth.AccessToken.Expected}
    (g : Authz.Granted dec x) : McpDelegation.Authority dec x :=
  ⟨g⟩

/--
error: invalid {...} notation, constructor for `McpDelegation.Authority` is marked as private
-/
#guard_msgs in
example {D : Type} {dec : Oauth.Introspection.DetailsDecoder (List D)} {x : Oauth.AccessToken.Expected}
    (g : Authz.Granted dec x) : McpDelegation.Authority dec x :=
  { granted := g }

/--
info: mints of McpDelegation.Authority (constructor private to McpDelegation):
  McpDelegation.Authority.mint?
-/
#guard_msgs in
#mints McpDelegation.Authority

/-! The certificate's facts and the Specs rest on the standard axioms only —
no OpenSSL axiom, no `sorryAx`: they are about the evidence's TYPES, which
any host mints. -/

/-- info: 'McpDelegation.Authority.backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpDelegation.Authority.backed

/-- info: 'McpDelegation.Authority.mint?_never_widens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpDelegation.Authority.mint?_never_widens

/-- info: 'McpDelegation.Authority.grantor_is_the_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpDelegation.Authority.grantor_is_the_tables

/-- info: 'McpDelegation.viewSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpDelegation.viewSpec

/-- info: 'McpDelegation.narrowedSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpDelegation.narrowedSpec

/-- info: 'Authz.attenuatedSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Authz.attenuatedSpec

/-! ## A protected server is built only from authorized tools

`McpAuthz.ProtectedServer A` is what every protected route serves: its tools
are `AuthorizedTool A` (no handler), and it has no resource, prompt or
completion field. The two ways an app would put an effect of its own on a
protected server are refused by the elaborator, pinned here: a raw
`Mcp.Tool` among the tools, and a resource set. -/

/--
error: Application type mismatch: The argument
  rawTool
has type
  Tool IO
but is expected to have type
  McpAuthz.AuthorizedTool Authz.roomie
in the application
  List.cons rawTool
-/
#guard_msgs in
example (rawTool : Mcp.Tool IO) : McpAuthz.ProtectedServer Authz.roomie :=
  { info := { name := "x", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none, discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := [rawTool], unique := by simp
    listCache := { ttlMs := 0, cacheScope := .«private» }, stateTtl := 0 }

/--
error: `resources` is not a field of structure `McpAuthz.ProtectedServer`
-/
#guard_msgs in
example (rs : Mcp.ResourceSet IO) : McpAuthz.ProtectedServer Authz.roomie :=
  { info := { name := "x", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none, discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := [], unique := by simp
    listCache := { ttlMs := 0, cacheScope := .«private» }, stateTtl := 0
    resources := some rs }

/-! The property, as a value, and its axioms. -/

example : Formality.Spec (McpAuthz.ServerBuilder Authz.roomie) := McpAuthz.protectedSpec

/-- info: 'McpAuthz.serverWith_pepOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpAuthz.serverWith_pepOnly

/-- info: 'McpAuthz.protectedSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpAuthz.protectedSpec

/-! ## What `Mcp.serve` does to a protected server's store

The lift onto the dispatcher's output rests on the standard axioms only. -/

/-- info: 'McpAuthz.serve_protected_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpAuthz.serve_protected_store

/-- info: 'McpAuthz.serve_protected_delegated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpAuthz.serve_protected_delegated

/-- info: 'McpAuthz.serve_protected_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms McpAuthz.serve_protected_certified

/-! **What a Worker can link.** The dispatcher and the buffered
endpoint (and, in ndugueo-mcp, the endpoint-as-a-program) reach no module whose compiled C names
a foreign symbol of this tree: not OpenSSL's AEAD (`Crypto.Aead.Openssl`, and
the production seal over it, `Mcp.State.Openssl`), not OpenSSL's RSA, ECDSA or
HMAC, not TLS, not SQLite. `Mcp.Server` once reached `lean_aead_seal` through
the `Nonce` in `serve`'s type. Seen failing (with
`Mcp.State` importing `Crypto.Aead` again) before passing. -/

/-- info: run-time import closure of Mcp.Http clear of [CryptoOpenssl.Aead.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls,
 SQLite] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Http : CryptoOpenssl.Aead.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls SQLite

/--
info: run-time import closure of McpAuthz.Core clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl.AsKeys,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 McpNdugueo,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Mcp.State.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Token,
 Tls,
 SQLite,
 OrmSqlite.Run,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Core : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl.AsKeys Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207 McpNdugueo
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl OauthOpenssl.Rfc.Rfc9068
  OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Mcp.State.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Tls SQLite
  OrmSqlite.Run Lean

/-!
# The MCP protocol core names no web framework

The protocol core — the message types, the tool definitions, the
dispatcher, the authorization core — is a framework's *client*, not part of one:
a framework that is not Ndugueo must be able to serve it, and tying the core to
one framework would make a competitor require that framework. These checks are what
keeps Ndugueo confined to the binding, which is its own package, ndugueo-mcp
(`McpNdugueo.*`, the examples, the servers' executables). This package's
manifest requires no framework (the workspace's package audit refuses
`ndugueo`, `ndugueo-native` and the sign-in glue); the checks below say the same of the
import graph, root by root, which is what a build that resolves modules across
the whole tree (Bazel) cannot be trusted to refuse on its own.

The positive control — that the walk sees Ndugueo where it is — moved with the
binding (`McpNdugueoGuards`, `#reaches`): nothing in this package reaches
Ndugueo, so no module here could serve as one.

Here, in the plain `McpGuards`, because `#forbid_runtime_imports` refuses inside a
`module` (`ImportGuard`); the checks read the import graph of the compiled
package. Building this file IS running them; each was seen to fail on a planted
import.

## What each check is, and what it is not

`#forbid_runtime_imports from M : Ndugueo` walks `M`'s run-time import closure
(the imports that are not `meta`; the walk refuses, rather than under-reports,
when a header it reaches is not loaded) and fails if any module under
`Ndugueo` is in it. That is **exact** for the modules below.

**The seam is gone (2026-11-19).** Until then `Mcp.Tool` published
a tool's schemas through `Ndugueo.Api.Direction.publish`, and four `Ndugueo.*`
modules that were not the framework (`Ndugueo.Api.Translate`, `Ndugueo.Api.Shape`,
`Ndugueo.Schema`, `Ndugueo.JsonText`) were in the core's closure, held by an
allowlist walk (`#ndugueo_closure_within`) that failed on any other Ndugueo
module and on a listed one no longer reached, so the list could only shrink.
It shrank to nothing: `Direction.publish` and the API-shape model are
formality-api-compat's, `Json.Schema.opened` is formality-json-schema's, and the
three checks are now the exact `#forbid_runtime_imports` below. The allowlist
command went with its last use.
-/

/-! ## The PEP names no database

The protocol release links no C, and the PEP's store is an interface
(`Authz.StoreBinding`), not SQLite: `McpAuthz.Core` runs the compiled tool's body
through `execLoaded`, which is generic over the binding. The pin is the second
belt, behind the manifest (which requires neither formality-orm nor
formality-authz-sqlite: a planted import does not resolve, so this pin has not
been seen failing here — `McpAuthz.Core`'s older pin above, against `OrmSqlite.Run`,
was). -/

/-- info: run-time import closure of McpAuthz.Core clear of [Orm, AuthzSqlite, SQLite] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Core : Orm AuthzSqlite SQLite

/-! ## The protocol core -/

/-- info: run-time import closure of Mcp clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp : Ndugueo

/-- info: run-time import closure of McpAuthz.Core clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Core : Ndugueo

/-- info: run-time import closure of Mcp.Respond clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Respond : Ndugueo

/-! **The tool surface is not a binding any more.** `McpToolSurface` (the
`tools/list` channel between releases) and `McpAuthz.Surface` reached Ndugueo
only through the API-shape model; with the model below Ndugueo they reach none
of it, and are pinned so. -/

/-- info: run-time import closure of McpToolSurface clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from McpToolSurface : Ndugueo

/-- info: run-time import closure of McpAuthz.Surface clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Surface : Ndugueo

/-! ## The package, at every root an application imports

Not only Ndugueo: nothing of its native host (`NdugueoNative`), of the binding
built on this package (`McpNdugueo`, which would be a cycle), or of the browser
sign-in glue (`Auth`, which requires Ndugueo at package level — the reason
`execCertified` waits in the binding for the resource-server split). -/

/-- info: run-time import closure of Mcp clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from Mcp : Ndugueo NdugueoNative McpNdugueo Auth

/-- info: run-time import closure of McpAuthz.Core clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Core : Ndugueo NdugueoNative McpNdugueo Auth

/-- info: run-time import closure of McpAuthz.Surface clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from McpAuthz.Surface : Ndugueo NdugueoNative McpNdugueo Auth

/-- info: run-time import closure of McpHttpClient clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from McpHttpClient : Ndugueo NdugueoNative McpNdugueo Auth

/-- info: run-time import closure of McpToolSurface clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from McpToolSurface : Ndugueo NdugueoNative McpNdugueo Auth

/-- info: run-time import closure of McpDelegation clear of [Ndugueo, NdugueoNative, McpNdugueo, Auth] -/
#guard_msgs in
#forbid_runtime_imports from McpDelegation : Ndugueo NdugueoNative McpNdugueo Auth

/-! ## Modules with no Ndugueo at all -/

/-- info: run-time import closure of Mcp.Types clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Types : Ndugueo

/-- info: run-time import closure of Mcp.Meta clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Meta : Ndugueo

/-- info: run-time import closure of Mcp.JsonRpc clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.JsonRpc : Ndugueo

/-- info: run-time import closure of Mcp.Error clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Error : Ndugueo

/-- info: run-time import closure of Mcp.Mrtr clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.Mrtr : Ndugueo

/-- info: run-time import closure of Mcp.State clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from Mcp.State : Ndugueo
