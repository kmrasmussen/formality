-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import CryptoOpenssl.Token
public import OauthRs.Bearer
public import OauthRs.Certified
public import OauthRs.Introspected
-- The local-verification admission calls `verifyPublishedBearer` (OpenSSL);
-- the module is the native half, exactly as `Auth.Bearer` (the umbrella this
-- used to import) re-exported it.
public import OauthRsOpenssl.Verified
public import HttpClient.Live.Http1
public import HttpClient.Live.Peer
public import Oauth.Rfc.Rfc7662
public import Oauth.Rfc.Rfc6749

public section
@[expose] section

/-!
# `Oauth.ResourceServer` (introspection) — a resource server that ASKS the authorization server

`Oauth.ResourceServer.verified` checks the bearer JWT itself (`VerifiedAccess`) and
leaves the grant to the application (formality-authz's `Loaded`, read in the
PEP's transaction): that needs the resource server to share the authorization
server's database. This module is the other deployment: the RS asks the AS
(RFC 7662, signed per RFC 9701) and acts on the signed answer
(`Oauth.Introspection.IntrospectedAccess`).

Moved here from `formality-mcp`'s `McpHttp.Introspection` on 2026-10-18, and
into the native host on 2026-11-22: the client
dials (`HttpClient.Live`) and the local admission verifies with OpenSSL, while
nothing here names a web framework. The Ndugueo half — the stage at the
request's time, the guard as a route's (`Admission.provide`), `admitThen` — is
ndugueo-mcp's `OauthRsNdugueo.Introspection`. The
route plumbing that remains in formality-mcp is the MCP-specific half (the
`Reply` envelope and binding the server's sealed state to the caller).

## The choice is deployment configuration, typed, with no default

`Admission x` is how the endpoint for resource `x` learns what a caller may
do. Whether the RS shares the AS's database is a fact about the deployment,
so this library does not choose it: there is no default constructor. What a
guarded handler receives is `Admitted adm` — indexed by the admission, so code
built for one cannot be handed evidence from the other.

## Two stages, because Ndugueo's guard is pure

Ndugueo's guard (`AnyRoute.provide`) is pure, deliberately: that is what
lets `run_refuses_before_handler` be a statement about values. Introspection
is a network round trip. So admission is split:

* `Admission.guard` — pure, in the route's guard. Under `localGrant` it does
  ALL the work (the token is verified before the body is parsed). Under
  `introspection` it checks that ONE well-formed bearer credential was sent,
  with the same challenges as `admit`.
* `Pending.establish` — in `IO`, at the top of the handler. Under `localGrant`
  it returns what the guard already established; under `introspection` it asks.

The consequence, stated rather than hidden: under introspection a caller with
a well-formed but bogus token gets its BODY parsed before it is refused. A
framework gap: Ndugueo has no effectful guard stage.

## What the RS sends, and to whom

The bearer token goes to exactly one place: the AS's introspection endpoint
named in the configuration — its issuer, the token's own. That is not token
passthrough: RFC 7662 §2.1 is the issuer reading its own token.

Where it goes and how are ONE field, `peer : Tls.Peer` (2026-11-09, audit
finding RFC9700 F9 / MCP F1): verifying TLS, or plaintext to a host written
as loopback (a `127.0.0.0/8` literal or `localhost`, by `Url.LoopbackHost`)
whose every resolved address is checked loopback at each dial
(`Tls.Confidential.loopback`). Until then the client held `transport` and `host`
side by side, and its producers chose plaintext by the URL's `http://` prefix
whatever the host — a request carrying a caller's token and this RS's client
secret could go in the clear to any machine, under a reason saying
"loopback". `Tls.Peer.plaintextLoopbackSpec` pins the rule; this structure
has no other way to reach a host.

## Caching: none

Every request introspects. `AnswerWindow` still bounds how long an answer may
be acted on (`Fresh`, required by formality-authz's runner), so a cache added
later cannot widen the revocation window.
-/

open Oauth Oauth.AccessToken Oauth.Introspection

namespace Oauth.ResourceServer

/-- **The resource server's introspection client.** -/
structure IntrospectionClient {D : Type} (dec : DetailsDecoder D) where
  /-- Who this RS is to the AS: issuer, its resource, its client id, clock skew. -/
  identity : RsIdentity
  /-- The client secret (`client_secret_basic`, RFC 6749 §2.3.1). -/
  secret : String
  /-- The AS's key set: the answers are signed with it (RFC 9701). -/
  jwks : Jose.JwkSet
  /-- Where the AS is reached, and over what: verifying TLS, or plaintext
  only to loopback, written and resolved (`Tls.Peer`). -/
  peer : Tls.Peer
  /-- The AS's SIGNED introspection path (RFC 9701). -/
  path : String
  /-- How long an answer may be acted on (`Oauth.Introspection.Fresh`). -/
  window : AnswerWindow

/-- The certificate this client produces. -/
abbrev Introspected {D : Type} {dec : DetailsDecoder D} (c : IntrospectionClient dec) :=
  IntrospectedAccess c.jwks c.identity dec

/-- The request body (RFC 7662 §2.1) — formality-oauth's, one definition for
every host since 2026-11-13. -/
abbrev introspectionBody (token : String) : String := Oauth.Introspection.requestBody token

/-- `client_secret_basic` (RFC 6749 §2.3.1): id and secret form-encoded, then
joined and base64-encoded — `Oauth.clientSecretBasic`, rendered: the one
construction, which a Worker's introspection request sends too. -/
def basicHeader (id secret : String) : String :=
  AuthHeaders.Authorization.render (.basic (Oauth.clientSecretBasic id secret))

/-- **Ask the AS about a token.** `askedAt` is read BEFORE the request is sent,
so the answer was computed after it (the causality `Authz.AsTruthful` uses). -/
def IntrospectionClient.ask {D : Type} {dec : DetailsDecoder D} (c : IntrospectionClient dec) (token : String) :
    IO (Except IntrospectionError (Introspected c)) := do
  let askedAt ← Crypto.unixNow
  let headers := #[("authorization", basicHeader c.identity.client.wire c.secret),
                   ("accept", jwtMediaType)]
  match ← c.peer.post c.path (introspectionBody token) requestContentType headers with
  | .error e => return .error (.malformed s!"introspection request failed: {Http.HttpError.toString e}")
  | .ok r =>
    if r.status != 200 then return .error (.malformed s!"introspection endpoint answered {r.status}")
    else return IntrospectedAccess.ofResponse c.jwks c.identity dec r.body.trimAscii.toString askedAt

/-! ## The admission, as configuration -/

/-- **How the endpoint for resource `x` establishes a caller's authority.** -/
inductive Admission {D : Type} (dec : DetailsDecoder D) (x : Expected) where
  /-- Verify the JWT here, with the keys the authorization server publishes
  (RFC 9068 §4: `AsKeys x.issuer`, so another issuer's do not elaborate); the
  application reads the grant row itself. Requires the RS to share the AS's
  database. A bare `Jose.JwkSet` until 2026-11-11. -/
  | localGrant (k : AsKeys x.issuer)
  /-- Ask the AS; act on its signed answer, within a window. -/
  | introspection (c : IntrospectionClient dec) (hx : c.identity.expected = x)

/-- **What an admission trusts**: the authorization server's published keys
for its resource (local verification), or the introspection client's
identity, answer-signing keys and window. -/
def Admission.trust {D : Type} {dec : DetailsDecoder D} {x : Expected} : Admission dec x → Trust dec
  | .localGrant k => .verifying x k.keys
  | .introspection c _ => .introspecting c.identity c.jwks c.window

/-- The resource a trust admits callers to is the admission's. -/
theorem Admission.trust_expected {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) :
    adm.trust.expected = some x := by
  cases adm with
  | localGrant _ => rfl
  | introspection c hx => simp [Admission.trust, Trust.expected, hx]

/-- **The issuer a local grant's keys belong to** — the accession an operator
or an audit has on the admission, `none` under introspection (whose answers
come from the client's own identity). -/
def Admission.localIssuer? {D : Type} {dec : DetailsDecoder D} {x : Expected} :
    Admission dec x → Option Oauth.Issuer
  | .localGrant k => some k.metadata.issuer
  | .introspection _ _ => none

/-- **RFC 9068 §4, stated on the admission's own value**: whatever issuer a
local grant's keys claim, it is the resource's expected one. It holds by the
index (`AsKeys x.issuer` carries `bound`), and it is stated so that relaxing
that index is an *unsatisfied proof* — the property — rather than merely a
type error somewhere downstream. Mutation R14 in `tool/mutations.sh` relaxes
the index and this proof stops closing.

TheoDD-comment-required: regression theorem added — `Admission.localIssuer?_eq_issuer`,
killed by mutation R14 (`tool/mutations.sh`, run with `--bazel`, checked). -/
theorem Admission.localIssuer?_eq_issuer {D : Type} {dec : DetailsDecoder D} {x : Expected}
    {adm : Admission dec x} {i : Oauth.Issuer} (h : adm.localIssuer? = some i) : i = x.issuer := by
  cases adm with
  | localGrant k =>
    simp only [Admission.localIssuer?, Option.some.injEq] at h
    rw [← h]
    exact k.bound
  | introspection _ _ => simp [Admission.localIssuer?] at h

/-- **A caller, admitted under `adm`** — a minted certificate under the trust
the admission configures, and only that (`Certified`). Until 2026-11-13 an
inductive of its own, constructor for constructor the same;
now one type with the evidence a Worker's route admits
(`OauthRs.Certified`), so `.verified v`, `.introspected i` and the
accessors (`identity`, `authn`, `scope`, `expiresAt`) are `Certified`'s. -/
abbrev Admitted {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) : Type :=
  Certified adm.trust

/-- The guard's half under introspection: the request must carry ONE
well-formed bearer credential, else the same challenges as the local guard
(`admit`, with the token itself as the "verification"). -/
def bearerOnly (e : Endpoint) (now : Nat) (f : AuthHeaders.Authorization.Presentation) : Except BearerChallenge String :=
  admit (fun t _ => .ok t) e now f

/-- What the pure guard hands the handler: either a caller already admitted
(local verification), or a presented token still to be asked about. The
`ask` constructor exists only at an introspection admission. -/
inductive Pending {D : Type} {dec : DetailsDecoder D} {x : Expected} : Admission dec x → Type where
  | done {adm : Admission dec x} (a : Admitted adm) : Pending adm
  | ask {c : IntrospectionClient dec} {hx : c.identity.expected = x} (token : String) :
      Pending (.introspection c hx)

/-- **The pure stage**, for any route declaring `Authorization`. -/
def Admission.guard {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x)
    (e : Endpoint) (now : Nat) (f : AuthHeaders.Authorization.Presentation) : Except BearerChallenge (Pending adm) :=
  match adm with
  | .localGrant k => (admit (VerifiedAccess.verifyPublishedBearer x k) e now f).map (.done ∘ .verified)
  | .introspection _ _ => (bearerOnly e now f).map .ask

/-- **The effectful stage.** An introspection answer that does not admit —
inactive, another audience, unsigned, stale, expired — is `401 invalid_token`:
`judgeIntrospected`, the judge a Worker's introspecting admission applies too
(`OauthRs.Introspected`). -/
def Pending.establish {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    (e : Endpoint) : Pending adm → IO (Except BearerChallenge (Admitted adm))
  | .done a => pure (.ok a)
  | .ask (c := c) t => do
    return judgeIntrospected e (← c.ask t)

/-- **Every refusal of either stage points at the metadata.** -/
theorem Admission.guard_challenge_points {D : Type} {dec : DetailsDecoder D} {x : Expected}
    {adm : Admission dec x} {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : adm.guard e now f = .error c) : c.resourceMetadata = some e.metadataUrl := by
  cases adm with
  | localGrant k =>
    simp only [Admission.guard] at h
    cases ha : admit (VerifiedAccess.verifyPublishedBearer x k) e now f <;> rw [ha] at h <;> cases h
    exact admit_challenge_points ha
  | introspection _ _ =>
    simp only [Admission.guard] at h
    cases ha : bearerOnly e now f <;> rw [ha] at h <;> cases h
    exact admit_challenge_points ha


/-- **Under local verification the pure guard decides everything**: what it
admits is a verified token, and the effectful stage only hands it over. -/
theorem Admission.guard_local {D : Type} {dec : DetailsDecoder D} {x : Expected} {k : AsKeys x.issuer}
    {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {p : Pending (dec := dec) (Admission.localGrant (x := x) k)}
    (h : (Admission.localGrant (dec := dec) (x := x) k).guard e now f = .ok p) :
    ∃ v : VerifiedAccess k.keys x, p = .done (.verified v) ∧
      ∃ t, f = .present (.bearer t) ∧ VerifiedAccess.verifyPublishedBearer x k t.value now = .ok v := by
  simp only [Admission.guard] at h
  cases ha : admit (VerifiedAccess.verifyPublishedBearer x k) e now f with
  | error _ => rw [ha] at h; cases h
  | ok v =>
    rw [ha] at h; cases h
    exact ⟨v, rfl, admit_ok ha⟩

end Oauth.ResourceServer
