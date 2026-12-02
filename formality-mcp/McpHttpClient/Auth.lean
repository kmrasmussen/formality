-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpHttpClient.Url
public import McpHttpClient.AuthMachine
public import Oauth.Rfc.Rfc7591
public import Oauth.Rfc.Cimd
public import Oauth.RedirectUri
public import Rfc9396.Oauth
public import Oauth.TokenEndpoint
public import Mcp.Client
-- `jsonText`: the registration request's text (RFC 7591, formality-oauth's
-- `JsonValue`); formality-parse's printer.
public import Rfc8259.JsonText

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient.Auth` — the MCP client's authorization flow

MCP 2026-07-28 "Authorization Flow Steps", for a client: from a `401` (or a
`403 insufficient_scope`) to an access token for THIS server.

1. **Protected-resource metadata** (RFC 9728) from the challenge's
   `resource_metadata`, else the well-known URLs in order
   (`Discovery.prmCandidates`). A document whose `resource` is not the expected
   identifier is NOT used, and the flow stops there (`Oauth.parseResourceMetadata`,
   the one self-identifier rule) — it is not "try the next candidate", because
   the server told us where to look and what it told us is wrong.
2. **Authorization-server metadata** (RFC 8414 or OIDC Discovery, in MCP's
   order), issuer bound and S256 required (`Oauth.parseAsMetadata`).
3. **A client identity at that issuer**, in MCP's "Client Registration"
   priority order: pre-registered credentials keyed by issuer (MCP
   "Authorization Server Binding"); else a Client ID Metadata Document, if the
   AS advertises `client_id_metadata_document_supported` and this client has
   a document URL (`Config.clientIdMetadataUrl`) — the `client_id` IS that URL;
   else dynamic registration (RFC 7591, deprecated). The document this client
   publishes is `Config.metadataDocument`, rendered by
   `Oauth.Cimd.ClientMetadata.render` — the same value the client presents,
   so the file and the client cannot disagree on the redirect URI.
4. **PKCE S256 + `resource` + `state`**, one `Oauth.PendingAuthorization`
   recording the validated issuer; the user agent visits the URL.
5. **The response**: repeats, then `iss`, then `state`, then code or error
   (`PendingAuthorization.readResponse`; `readResponseSpec`).
6. **The token request** from the same record (`resource_consistent`).
7. **Refreshing** (RFC 6749 §6, since 2026-11-12): a client
   configured for offline access (`Config.offline`) asks for `offline_access`
   when the authorization server advertises it (`offlineScopes`), holds the
   refresh token the token response carries — if it carries one: MCP "MUST
   NOT assume refresh tokens will be issued" — in its `AuthMachine`, and
   renews the access token with `refresh`, at the token endpoint the grant
   was obtained at (`Grant.tokenEndpoint_of`), authenticated as the code's
   redemption was (`Oauth.ClientAuth.authenticate`). `invalid_grant` is the
   one answer that sends the client back to the full flow
   (`refreshVerdict_reauthorize`, `fallbackSpec`).

The user agent is a parameter: the conformance client follows the AS's redirect
headlessly (the suite's mock AS approves without a person), an interactive
client prints the URL and reads the redirect back.

## What is bound to what (MCP-AUTHORIZATION-MATRIX, 2026-11-10)

* **The token to the server's authorization server** (MCP "Token Handling":
  clients "MUST NOT send tokens to the MCP server other than ones issued by the
  MCP server's authorization server"). Two kinds, and each names what it is
  for. A `Grant` — the only thing the channel presents a flow-obtained token
  from — has a private constructor, minted only by `authorize` (or `refresh`
  from one), and carries the protected-resource metadata's
  `authorization_servers` it was obtained under with a proof that its issuer
  is one of them (`Grant.issuer_mem`), and that issuer is the one the AS
  metadata was bound to (`AsBound`, from `Oauth.parseAsMetadata_issuer`). A
  **`StaticCredential`** — the operator's, for a server this client runs no
  discovery for — has a private constructor taking the **resource** it is for
  (RFC 8707 §2), and `presentedToken` hands it to that resource and no other
  (`tokenIf_other`; `staticBindingSpec`'s counter is the client that sent it
  anywhere, until 2026-11-21). `presentedToken` is the one chooser: the
  channel has no second way to pick a token.
* **Credentials to their issuer** (MCP "Authorization Server Binding"):
  pre-registered credentials are used only at the issuer they are keyed by
  (`chooseRegistration_preRegistered_mem`), and when the server's
  authorization server is one none of them is for, the flow stops with
  `registrationMismatch` instead of registering elsewhere silently
  (`chooseRegistration_mismatch`, `bindingSpec`).
* **`application_type` to the declared kind** (MCP "Application Type and
  Redirect URI Constraints"): `Config.kind`, checked against the redirect URI
  (`kindFits`; `registrationSpec`).
* **Every URL a server chose is dialled as a peer's**: the `resource_metadata`
  of a challenge, the authorization server of a protected-resource document,
  and every endpoint of its metadata go through `Tls.connectVetted (.peer
  cfg.peerAddresses)` — no special-use address unless the operator relaxed it
  to loopback (`Fetch.AddressPolicy.allowLoopback`, with a reason). The URLs
  this client constructs from the endpoint the operator configured are the
  operator's.
-/

namespace McpHttpClient.Auth

open Oauth McpHttpClient.Discovery

/-! **This module's SHA-256 is the pure backend** (`Crypto.Sha256.Backend.pure`,
FIPS 180-4's definition), chosen locally because the protocol code it calls
now takes `[Crypto.Sha256.Backend]` and this package has not moved
onto the interface. Not `.openssl`: OpenSSL's backend carries the axiom
`sha256_standard` as its proof, so every theorem stated here would rest on it;
the pure backend's proof is `rfl`. The cost is speed — ~5 µs for a 32-byte
message natively against ~0.6 µs pure — on
PKCE/`ath`/`jkt`/`at_hash`, never bulk data. Replacing this line with a
`[Crypto.Sha256.Backend]` binder, and the choice with the executable's, is
the migration this package has not had. -/
attribute [local instance] Crypto.Sha256.Backend.pure

/-- How the user is taken to the authorization server: visit this URL, return
the URL the authorization server redirected back to. -/
structure UserAgent where
  visit : String → IO (Except String String)
  /-- **MCP Client Registration, step 4**: "Prompt the user to enter the client
  information if no other option is available." Given the issuer, ask the
  person for a client identifier registered there. `none`: this user agent
  cannot ask (a headless one), and the flow stops with an error instead. -/
  askClientId : Option (String → IO (Except String String)) := none

/-- **A client identifier URL this client PUBLISHES**: a `ClientIdUrl` whose
path is not `/` (CIMD §3: a path of `/` is "NOT RECOMMENDED"). Refused on the
producer side only — `Oauth.Cimd.ClientIdUrl` still admits `https://example.com/`,
because an authorization server must keep accepting what a conforming peer
sends (careful in what we refuse), while this client is strict in what it
produces. Built by `parse?` / `ofUrl`, never by hand: the proof is a field. -/
structure PublishedClientId where
  id : Oauth.Cimd.ClientIdUrl
  path_nonroot : id.path ≠ "/"

namespace PublishedClientId

/-- The URL as written. -/
def url (p : PublishedClientId) : String := p.id.url

/-- The smart constructor: a root path is refused. -/
def ofUrl (u : Oauth.Cimd.ClientIdUrl) : Option PublishedClientId :=
  if h : u.path = "/" then none else some ⟨u, h⟩

/-- Parse a string: a client identifier URL (CIMD §3) with a non-root path. -/
def parse? (s : String) : Option PublishedClientId :=
  (Oauth.Cimd.ClientIdUrl.parse? s).bind ofUrl

theorem ofUrl_id {u : Oauth.Cimd.ClientIdUrl} {p : PublishedClientId} (h : ofUrl u = some p) : p.id = u := by
  unfold ofUrl at h
  split at h
  · cases h
  · cases h; rfl

/-- **The root path is refused**, for every identifier URL — stated over the
smart constructor rather than evaluated on a literal (`#guard`s on URL
literals ran the parser at elaboration). -/
theorem ofUrl_root {u : Oauth.Cimd.ClientIdUrl} (h : u.path = "/") : ofUrl u = none := by
  unfold ofUrl
  rw [dite_eq_left h]

/-- **…and any other path is kept, as it is.** -/
theorem ofUrl_nonroot {u : Oauth.Cimd.ClientIdUrl} (h : u.path ≠ "/") : ∃ p, ofUrl u = some p ∧ p.id = u := by
  unfold ofUrl
  rw [dite_eq_right h]
  exact ⟨_, rfl, rfl⟩

end PublishedClientId

structure Config where
  /-- Registered redirect URI (pre-registered, in the metadata document, or
  sent at DCR): `https`, or `http` to this machine, by type (`Oauth.RedirectUri`
  — MCP "All redirect URIs MUST be either `localhost` or use HTTPS"). -/
  redirectUri : Oauth.RedirectUri
  clientName : String
  /-- **What kind of client this is** (OIDC Registration `application_type`):
  `native` for a desktop application, mobile app, CLI tool or a locally
  hosted web application reached on `localhost`; `web` for a remote
  browser-based application. Required: "appropriate" is the client's to say,
  and `kindFits` checks it against the redirect URI. -/
  kind : Oauth.ApplicationType
  /-- **Which addresses a URL the server chose may reach** — the
  `resource_metadata` of a challenge, the authorization server its metadata
  names, and that server's endpoints. `publicOnly` (the default): no
  special-use address (RFC 6890) at all. `allowLoopback reason`: also this
  machine's loopback, for a development setup whose servers name
  `http://localhost` URLs (the conformance suite, the in-process drives) —
  never a private network. -/
  peerAddresses : Fetch.AddressPolicy := .publicOnly
  /-- This client's Client ID Metadata Document URL (draft-ietf-oauth-client-id-metadata-document-02
  §3), if it publishes one. Portable across authorization servers (MCP: "No
  re-registration is needed when the authorization server changes"). The
  document served there must be `metadataDocument` rendered. -/
  clientIdMetadataUrl : Option PublishedClientId := none
  /-- Pre-registered client credentials, by issuer. Used only at that issuer. -/
  preRegistered : List (String × ClientAuth) := []
  userAgent : UserAgent
  /-- RFC 9396 `authorization_details`, if the client asks for them: TYPED
  entries (every one with its `type`, §2), sent through the base's extension
  slot (`Rfc9396.Oauth.parameter`). Until 2026-11-29 an `Option String` sent
  verbatim, so `[{}]` went out; a caller with JSON text reads it at the edge
  with `Rfc9396.Oauth.Details.parseText`, which refuses an untyped entry. -/
  authorizationDetails : Option Rfc9396.Oauth.Details := none
  /-- **The scopes this client starts by asking for**, when it knows it needs
  less than the server offers (least privilege: a quiz agent asks for
  `catalogue:read` only). It SEEDS the client's requested set
  (`AuthMachine.init`); every challenge is added to it, never overridden by
  it — MCP makes the challenged scopes authoritative
  (`AuthMachine.authoritativeSpec`). `none`: MCP's default choice — the
  challenge's `scope`, else the metadata's `scopes_supported`. -/
  scopes : Option (List String) := none
  /-- MCP: "SHOULD implement retry limits" for step-up, tracked "per resource
  and operation". At most this many authorizations per (resource, operation)
  between two successes of it (`AuthMachine.authorizations_bounded`). Three:
  the first authorization and two step-ups, the budget this client had per
  request before 2026-10-20. -/
  maxAuthorizations : Nat := 3
  /-- **Ask for offline access** — a refresh token, so a long-running client
  (`relay follow`) renews its token instead of asking the person again every
  token lifetime. MCP: clients "MAY add `offline_access` to the `scope`
  parameter of the authorization and token requests when the Authorization
  Server metadata contains it in `scopes_supported`" (`offlineScopes`), and
  "SHOULD include `refresh_token` in their `grant_types` client metadata"
  (`registrationRequest`, `metadataDocument`). Off by default: offline access
  is authority over the authorization server the person consents to on its
  own line (a server-side policy decision), so a client asks for it only when
  it needs it. -/
  offline : Bool := false
  /-- **How early to renew**, in seconds: the access token is treated as
  expired this long before its `expires_in` runs out (RFC 6749 §5.1), so it
  is not presented as it expires in flight. A client with a refresh token
  then refreshes before sending (`AuthMachine.onExpiry`); one without sends
  and lets the server's `401` decide. -/
  refreshMargin : Nat := 10
  log : String → IO Unit := fun _ => pure ()

/-- How a URL the server chose is dialled. -/
def Config.peers (cfg : Config) : Tls.Provenance := .peer cfg.peerAddresses

inductive AuthError where
  /-- The endpoint URL is not a resource identifier (RFC 8707 §2: absolute, no
  fragment; `https`, or `http` to loopback). -/
  | notResource (endpoint : String) (e : IdentifierRefusal)
  /-- Unreachable since 2026-11-22: the RFC 9728 reader refuses a non-issuer
  `authorization_servers` entry (`MetadataError.notIdentifier`), so no
  `Grant`'s server can fail to parse here. Left declared so a caller matching
  on `AuthError` need not change; nothing constructs it. -/
  | notIssuer (issuer : String) (e : IdentifierRefusal)
  | noMetadata (why : String)
  | metadata (url : String) (e : MetadataError)
  /-- No candidate URL of step 2 answered with authorization-server metadata
  (every candidate tried). A protected-resource document naming no server is
  not reachable: its `authorization_servers` member is an
  `Oauth.AuthorizationServers`, which names at least one by its type
  (2026-11-28). -/
  | noAuthorizationServer
  /-- The metadata's `authorization_endpoint` cannot have a request built on
  it (RFC 6749 §3.1): its query already names a parameter the request sends.
  (Its `https`-or-loopback placement and its freedom from a fragment are the
  identifier's, `Oauth.HttpsIdentifier` — OIDC Core §3.1.2 — since 2026-11-22,
  so they are not refusals here.) A query of its own is retained, not refused
  (until 2026-11-21 it was refused, as `notBare`). -/
  | endpoint (endpoint : String) (e : EndpointRefusal)
  | registration (why : String)
  /-- The server's authorization server is `issuer`; the pre-registered
  credentials are for `registeredAt` only (MCP "Authorization Server Binding":
  surfaced, not silently replaced by another registration). -/
  | registrationMismatch (issuer : String) (registeredAt : List String)
  | userAgent (why : String)
  | response (e : ResponseError)
  /-- The AS refused (RFC 6749 §4.1.2.1) — read only after `iss` and `state` checked. -/
  | refused (error : String) (description : Option String)
  | token (e : TokenResponseError)
  | transport (why : String)

def AuthError.describe : AuthError → String
  | .notResource u e => s!"{u} is not a resource identifier: {e.describe}"
  | .notIssuer u e => s!"authorization server {u} is not an issuer identifier: {e.describe}"
  | .noMetadata w => s!"no protected-resource metadata: {w}"
  | .metadata u e => s!"metadata at {u} refused: {repr e}"
  | .noAuthorizationServer => "no authorization server metadata answered"
  | .endpoint ep e => s!"authorization endpoint {ep}: {e.describe}"
  | .registration w => s!"client registration: {w}"
  | .registrationMismatch i rs =>
    s!"the server's authorization server is {i}, but this client's pre-registered credentials are for {", ".intercalate rs}: re-register at {i}, or configure credentials for it"
  | .userAgent w => s!"user agent: {w}"
  | .response e => s!"authorization response refused: {repr e}"
  | .refused e d => s!"authorization refused: {e}{(d.map (" — " ++ ·)).getD ""}"
  | .token e => s!"token response refused: {repr e}"
  | .transport w => s!"transport: {w}"

/-- **What a completed flow leaves the client holding**: a token, and what it
is bound to. The constructor is private — `authorize` is its only mint
(`#mints`, `test/McpGuards.lean`) — so every `Grant` the channel presents a
token from was obtained by the flow, and says from which authorization
server: `issuer`, which is one of the protected-resource metadata's
`authorization_servers` (`issuer_mem`) — MCP's "tokens … issued by the MCP
server's authorization server", carried by type. -/
structure Grant where
  private mk ::
  /-- The issuer of the authorization server that issued the token: the
  validated metadata's (`AsBound`). -/
  issuer : Issuer
  /-- The protected-resource metadata's `authorization_servers` when the
  token was obtained — an `Oauth.AuthorizationServers`, which names at least
  one server by its type (2026-11-28). -/
  authorizationServers : AuthorizationServers
  issuer_mem : issuer ∈ authorizationServers.toList
  /-- The resource the token was requested for (RFC 8707). -/
  resource : ResourceIndicator
  /-- What the authorization request asked for. -/
  requested : List String
  /-- What the token response says was granted (`Discovery.grantedScopes`). -/
  scopes : List String
  /-- The access token, **opaque** (RFC 9068 §6: "The client MUST NOT inspect
  the content of the access token"): `Oauth.ClientAccessToken`, whose one
  eliminator is the credential the channel presents
  (`ClientAccessToken.credential`, its callers pinned by `#uses` in
  `test/McpGuards.lean`). -/
  accessToken : ClientAccessToken
  /-- **The token endpoint the token was obtained at**: the validated metadata
  of `issuer` named it (`tokenEndpoint_of`). A refresh is sent there and
  nowhere else — RFC 6749 §1.5: refresh tokens "are intended for use only
  with authorization servers", and only the one that issued it can redeem
  it. -/
  tokenEndpoint : TokenEndpoint
  tokenEndpoint_of : ∃ md : AsMetadata, md.issuer = issuer ∧ md.tokenEndpoint = tokenEndpoint
  /-- How this client authenticated at that endpoint: a refresh authenticates
  the same way (RFC 6749 §6, `Oauth.ClientAuth.authenticate`). -/
  client : ClientAuth
  /-- When this client's monotonic clock (`IO.monoMsNow`, milliseconds) says
  the access token expires, if the token response gave `expires_in`. -/
  expiresAt : Option Nat

/-- **A grant's token was issued by one of the server's authorization
servers**, by type. -/
theorem Grant.issued_by_listed (g : Grant) : g.issuer ∈ g.authorizationServers.toList :=
  g.issuer_mem

/-! ## A static credential is for one resource (MCP "Token Handling")

MCP "Token Handling": clients "MUST NOT send tokens to the MCP server other
than ones issued by the MCP server's authorization server". A flow-obtained
token is a `Grant`'s — minted only by `authorize`, carrying the
protected-resource metadata's `authorization_servers` with a proof
(`Grant.issued_by_listed`). The other kind is the operator's: a token an
operator already holds for one server, which `McpHttpClient.connect` presents
instead of running the flow.

Until 2026-11-21 that one was a bare `AuthHeaders.Authorization.BearerToken`,
handed to `channelWith` and sent to whatever endpoint the channel had been
pointed at — so the same configured token could be presented to a different
server, and nothing in the type said otherwise. It is **`StaticCredential`**
now: a resource identifier (RFC 8707 §2, the value the flow puts in
`resource`) and the token, with a private constructor, so there is no
credential that does not say which server it is for; `tokenIf` hands it to
that resource and to no other; `connect` refuses one naming another endpoint
before the first request. The requirement's AS half for this kind stays the
operator's assertion — the client has no metadata to check it against without
running discovery, which is the thing the static path exists to avoid — and
what rejects a token from another authorization server is the server's own
audience check (MCP-AUTHORIZATION-MATRIX `token/audience`, PROVED at
`Oauth.ResourceServer`). -/

/-- **A token the operator says was issued for one MCP server.** -/
structure StaticCredential where
  private mk ::
  /-- The resource it is for (RFC 8707 §2) — the MCP endpoint's URL, parsed as
  the flow parses it (`Auth.authorize`). -/
  resource : ResourceIndicator
  /-- The token, opaque as a flow's is: opened by `presentedToken` alone. -/
  token : ClientAccessToken

namespace StaticCredential

/-- **A credential for the MCP endpoint `url`**: `none` when the URL is not a
resource identifier (RFC 8707 §2) — then there is nothing a credential could
name, and `connect` refuses to use one. The one way an operator makes one. -/
@[no_expose] def ofEndpointUrl? (url : String) (token : ClientAccessToken) : Option StaticCredential :=
  (HttpsIdentifier.parse url).toOption.map fun r => mk r token

/-- **The token, for this resource only**: the credential's own resource gets
it; any other — and a run with no resource at all — gets nothing. -/
def tokenIf (c : StaticCredential) (r : Option ResourceIndicator) : Option ClientAccessToken :=
  if r = some c.resource then some c.token else none

theorem tokenIf_own (c : StaticCredential) : c.tokenIf (some c.resource) = some c.token := by
  simp [tokenIf]

theorem tokenIf_other {c : StaticCredential} {r : ResourceIndicator} (h : r ≠ c.resource) :
    c.tokenIf (some r) = none := by
  simp [tokenIf, h]

theorem tokenIf_unknown (c : StaticCredential) : c.tokenIf none = none := by
  simp [tokenIf]

end StaticCredential

/-- **The token this client presents**: the grant's, else the operator's static
credential's for this resource, else none. One function, so the channel has no
second way to choose a token, and a static credential reaches no other server. -/
def presentedToken (static : Option StaticCredential) (resource : Option ResourceIndicator)
    (grant : Option Grant) : Option AuthHeaders.Authorization.BearerToken :=
  (match grant with
   | some g => some g.accessToken
   | none => static.bind fun c => c.tokenIf resource).map ClientAccessToken.credential

theorem presentedToken_grant (static : Option StaticCredential) (resource : Option ResourceIndicator)
    (g : Grant) : presentedToken static resource (some g) = some g.accessToken.credential := rfl

theorem presentedToken_static_own (c : StaticCredential) :
    presentedToken (some c) (some c.resource) none = some c.token.credential := by
  simp [presentedToken, StaticCredential.tokenIf]

theorem presentedToken_static_other {c : StaticCredential} {r : ResourceIndicator}
    (h : r ≠ c.resource) : presentedToken (some c) (some r) none = none := by
  simp [presentedToken, StaticCredential.tokenIf, h]

theorem presentedToken_static_unknown (c : StaticCredential) :
    presentedToken (some c) none none = none := by
  simp [presentedToken, StaticCredential.tokenIf]

/-! ### With teeth: the client that sent its token anywhere

A `Formality.Spec` over token choices: the property is that every token
`presentedToken` returns is a grant's or a static credential's **for this
resource**; the counter is this client before 2026-11-21, whose static branch
was `s.map (·.token)` and so answered with the token at any resource. -/

abbrev CredentialChoice := Option StaticCredential → Option ResourceIndicator → Option Grant →
  Option AuthHeaders.Authorization.BearerToken

/-- **The property**: a presented token is the flow's, or a static credential's
for the resource the request is for. -/
def BoundToResource (f : CredentialChoice) : Prop :=
  ∀ s r g t, f s r g = some t →
    (∃ g', g = some g' ∧ t = g'.accessToken.credential) ∨
    (∃ c, s = some c ∧ r = some c.resource ∧ t = c.token.credential)

/-- **The plausible wrong choice**: the static credential's token at whatever
resource the channel asks for — `connect`'s `bearer` argument until
2026-11-21. -/
def sendsAnywhere : CredentialChoice := fun s _ g =>
  match g with
  | some g' => some g'.accessToken.credential
  | none => s.map fun c => c.token.credential

/-- The one mint, answering for a URL that is a resource identifier — the
credential `staticBindingSpec`'s refutation is stated about, obtained the way
an operator obtains one rather than by a second, test-only constructor (which
`#mints` would list beside `ofEndpointUrl?`, and which any importer could use
to hold a credential for a server it never named; one existed until
2026-11-21). The kernel evaluates the mint here; the proof term holds no
constructor. -/
theorem ofEndpointUrl?_example_isSome :
    (StaticCredential.ofEndpointUrl? "https://a.example/mcp"
      (ClientAccessToken.ofBearer ⟨"static-token", by decide⟩)).isSome = true := by
  kernel_decide

/-- **The binding, with teeth**: the counter sends the credential's token to
`https://b.example/mcp` as well, which `BoundToResource` refuses. -/
def staticBindingSpec : Formality.Spec CredentialChoice where
  prop := BoundToResource
  impl := presentedToken
  satisfies := by
    intro s r g t h
    cases g with
    | some g' =>
      rw [presentedToken_grant] at h
      cases h
      exact Or.inl ⟨g', rfl, rfl⟩
    | none =>
      cases s with
      | none => simp [presentedToken] at h
      | some c =>
        cases r with
        | none => simp [presentedToken, StaticCredential.tokenIf] at h
        | some r =>
          by_cases hr : r = c.resource
          · rw [hr, presentedToken_static_own] at h
            cases h
            exact Or.inr ⟨c, rfl, by rw [hr], rfl⟩
          · rw [presentedToken_static_other hr] at h
            cases h
  counter := sendsAnywhere
  rejects := by
    intro h
    -- A credential from the one mint, and a resource it is not for: of two
    -- distinct identifiers, at least one is not its resource.
    let c := (StaticCredential.ofEndpointUrl? "https://a.example/mcp"
      (ClientAccessToken.ofBearer ⟨"static-token", by decide⟩)).get ofEndpointUrl?_example_isSome
    let a := HttpsIdentifier.ofLiteral "https://a.example/mcp"
    let b := HttpsIdentifier.ofLiteral "https://b.example/mcp"
    have hab : a ≠ b := by
      intro he
      have hs : a.toString = b.toString := congrArg HttpsIdentifier.toString he
      simp [a, b] at hs
    obtain ⟨r, hr⟩ : ∃ r : ResourceIndicator, r ≠ c.resource := by
      by_cases hc : a = c.resource
      · exact ⟨b, fun he => hab (hc.trans he.symm)⟩
      · exact ⟨a, hc⟩
    rcases h (some c) (some r) none c.token.credential rfl with ⟨g, hg, -⟩ | ⟨c', hc', hr', -⟩
    · cases hg
    · cases hc'
      exact hr (Option.some.inj hr')

/-- When a token response's `expires_in` (seconds) runs out, on the clock
reading `now` (milliseconds) at which it arrived. -/
def expiryOf (now : Nat) (expiresIn : Metadata.OptionalMember Nat) : Option Nat :=
  match expiresIn with
  | .value s => some (now + s * 1000)
  -- RFC 6749 §5.1's `expires_in` is RECOMMENDED; without one the client
  -- does not know the lifetime and the server's `401` decides (`Grant.expired`).
  | .absent => none
  -- A member that is not a JSON number states no lifetime this client can
  -- read: the same "unknown", by decision — not "expired now", which would
  -- refresh before every request from a server that always sends one
  -- (Azure AD v1 writes `"expires_in":"3599"`), and not a guess at the
  -- string's number. Until 2026-11-21 the reader made this choice silently
  -- (the OAuth farm's T1); it is made here, where the clock is.
  | .malformed _ => none

/-- **Has the access token expired, as this client counts?** At `now`, with
`margin` seconds to spare. A token without `expires_in` never has, by the
client's clock: the server's `401` decides. -/
def Grant.expired (g : Grant) (now margin : Nat) : Bool :=
  match g.expiresAt with
  | some t => t ≤ now + margin * 1000
  | none => false

/-- **What a completed flow hands the client**: the grant, and the refresh
token the token response carried — kept apart, because the refresh token
goes into the `AuthMachine`'s custody and the grant does not hold it. -/
structure Obtained where
  grant : Grant
  refresh : Option ClientRefreshToken

/-- **What a metadata step may do on the network: `GET` a URL**, dialled as
the provenance says. RFC 8414 §3.1 and RFC 9728 §3.1: the document "MUST be
queried using an HTTP GET request". A step that holds only a `MetadataGet`
cannot send another method, a body or a header — the type has no argument for
one; the flow hands its steps `McpHttpClient.get` (`fetchResourceMetadata`,
`fetchAsMetadata`), whose request is a `GET` with neither (`get_eq`). -/
abbrev MetadataGet := Tls.Provenance → String → IO (Except String Http.Response)

/-- The `GET` the flow hands its metadata steps. -/
def metadataGet : MetadataGet := fun prov url => get prov url

theorem metadataGet_eq (prov : Tls.Provenance) (url : String) :
    metadataGet prov url = request prov .get url [] none {} := rfl

/-- Step 1: the RFC 9728 document, from the first candidate that exists, and
the identifier it was bound to — the `resource` the flow sends (it equals the
document's, `Oauth.parseResourceMetadata_resource`, and is typed). Fetched
through `fetch` alone (`MetadataGet`). -/
def fetchResourceMetadataWith (fetch : MetadataGet) (cfg : Config) (endpoint : ResourceIndicator)
    (challenge : Option BearerChallenge) : IO (Except AuthError (ResourceMetadata × ResourceIndicator)) := do
  for c in prmCandidates endpoint challenge do
    -- A URL from a challenge is the server's choice; one built from the
    -- endpoint is the operator's (`prmCandidates_serverChosen`).
    match ← fetch (if c.serverChosen then cfg.peers else .operator) c.url with
    | .error w => cfg.log s!"prm {c.url}: {w}"
    | .ok r =>
      if r.status == 200 then
        match parseResourceMetadata c.expected r.body with
        | .ok md => return .ok (md, c.expected)
        -- Fetched, and wrong: not used, and no other candidate is consulted.
        | .error e => return .error (.metadata c.url e)
      else cfg.log s!"prm {c.url}: HTTP {r.status}"
  return .error (.noMetadata s!"no candidate answered for {endpoint}")

/-- Step 1, over the network: `fetchResourceMetadataWith metadataGet`. -/
def fetchResourceMetadata (cfg : Config) (endpoint : ResourceIndicator) (challenge : Option BearerChallenge) :
    IO (Except AuthError (ResourceMetadata × ResourceIndicator)) :=
  fetchResourceMetadataWith metadataGet cfg endpoint challenge

/-- **Step 1 fetches with `GET` only** — stated, so a flow handing its step
anything but `metadataGet` changes this equation. -/
theorem fetchResourceMetadata_get :
    fetchResourceMetadata = fetchResourceMetadataWith metadataGet := rfl

/-- Authorization-server metadata, with the issuer it was bound to (RFC 8414
§3.3, `Oauth.parseAsMetadata_issuer`) carried as a proof. -/
abbrev AsBound (issuer : Issuer) := { md : AsMetadata // md.issuer = issuer }

/-- Step 2: the authorization server's metadata, from the first URL in MCP's
order that answers. Every candidate is built from an issuer the server's
metadata named, so it is dialled as a peer's. Fetched through `fetch` alone
(`MetadataGet`). -/
def fetchAsMetadataWith (fetch : MetadataGet) (cfg : Config) (issuer : Issuer) :
    IO (Except AuthError (AsBound issuer)) := do
  for u in asMetadataCandidates issuer do
    match ← fetch cfg.peers u with
    | .error w => cfg.log s!"as metadata {u}: {w}"
    | .ok r =>
      if r.status == 200 then
        match h : parseAsMetadata issuer r.body with
        | .ok md => return .ok ⟨md, parseAsMetadata_issuer h⟩
        | .error e => return .error (.metadata u e)
      else cfg.log s!"as metadata {u}: HTTP {r.status}"
  return .error .noAuthorizationServer

/-- Step 2, over the network: `fetchAsMetadataWith metadataGet`. -/
def fetchAsMetadata (cfg : Config) (issuer : Issuer) : IO (Except AuthError (AsBound issuer)) :=
  fetchAsMetadataWith metadataGet cfg issuer

/-- **Step 2 fetches with `GET` only**, as step 1. -/
theorem fetchAsMetadata_get : fetchAsMetadata = fetchAsMetadataWith metadataGet := rfl

/-- **The grant types this client uses**: the code, and the refresh when it
asks for offline access (MCP: "SHOULD include `refresh_token` in their
`grant_types` client metadata"). -/
def Config.grantTypes (cfg : Config) : List String :=
  ["authorization_code"] ++ (if cfg.offline then ["refresh_token"] else [])

/-- **The document this client publishes at `u`**: its identifier, its name and
its one redirect URI, a public client (draft §4.1: no secret), and the grant
types it uses. -/
def Config.metadataDocument (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) : Oauth.Cimd.ClientMetadata :=
  { clientId := u.url, clientName := cfg.clientName, redirectUris := [cfg.redirectUri.uri]
    grantTypes := cfg.grantTypes }

/-! ### What the client publishes, and where (MCP `reg/client-id-url`, `reg/client-document`)

MCP "Client Registration" → "Implementation Requirements": a client that uses
Client ID Metadata Documents "MUST host their metadata document at an HTTPS URL
following RFC requirements" and "MUST ensure the `client_id` value in the
metadata matches the document URL exactly". The stack fixes three things and
this section states them:

* **which URLs a client can be configured with** — `Oauth.Cimd.ClientIdUrl`,
  one proof field per rule of the CIMD draft's §3 (`scheme_https`, a path, no
  query, no fragment, no userinfo, no dot segments, a usable port), so an
  identity that is not one has no inhabitant;
* **what the document at that URL says** — `client_id` is that URL, byte for
  byte (`metadataDocument_clientId`), `client_name` is the configured name
  (`metadataDocument_clientName`), the three members MCP requires are in its
  JSON (`metadataDocument_required`), and the redirect URI is the one the
  client registers and sends (`metadataDocument_redirectUris`);
* **that the file and the client cannot disagree** — the bytes `render` writes
  are what the authorization server's own reader (`Oauth.Cimd.validate`)
  accepts, as that document, bound to that URL
  (`metadataDocument_validated`, from `Oauth.Cimd.validate_render`).

What no theorem here can state: that the operator served those bytes at that
URL (a deployment fact, MCP's own "MUST host"). `ClientIdUrl` is what fixes the
URL and `CIMD-MATRIX.md`'s `3/document-available` records the serving. -/

/-- **The document published at `u` names `u` as its `client_id`** — the same
string the authorization request carries (`Registration.document u`), so the
document and the client cannot disagree about the identity. -/
theorem Config.metadataDocument_clientId (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) :
    (cfg.metadataDocument u).clientId = u.url := rfl

/-- **The client id this client publishes is not a root path** (CIMD §3, `3/root-path`):
whatever URL the configuration names as its client id has a path other than `/`.
Stated over the `PublishedClientId` alone: `Config.clientIdMetadataUrl` holds one,
so the claim needs no hypothesis about which configuration it came from. -/
theorem Config.clientId_path_nonroot (p : PublishedClientId) : p.id.path ≠ "/" :=
  p.path_nonroot

/-- **…and its one redirect URI is the client's**, registered, published and
sent as one value (`Oauth.RedirectUri`). -/
theorem Config.metadataDocument_redirectUris (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) :
    (cfg.metadataDocument u).redirectUris = [cfg.redirectUri.uri] := rfl

/-- **…and it is published under the configured name**, not an empty string: the
round trip above proves a `client_name` is *written*, this proves which one.
The distinction is what `formality-mcp/tool/mutations-auth.sh`'s G3 breaks (an
empty name still round-trips — MCP requires the member, not its content — so
without this the mutation would be silent). -/
theorem Config.metadataDocument_clientName (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) :
    (cfg.metadataDocument u).clientName = cfg.clientName := rfl

/-- **The document includes the three properties MCP requires** (MCP "Client
Registration" → "Implementation Requirements": "The metadata document MUST
include at least the following properties: `client_id`, `client_name`,
`redirect_uris`"), as the JSON members it carries, the `client_id` being the
URL it is served at. The type makes the three fields non-optional; that the
publisher writes each is formality-oauth's `Oauth.Cimd.ClientMetadata.toJson_required`
(with `Oauth.Cimd.requiredMembersSpec`), and this says it for the document
THIS client serves. -/
theorem Config.metadataDocument_required (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) :
    (cfg.metadataDocument u).toJson.lookup "client_id" = some (.str u.url) ∧
    (cfg.metadataDocument u).toJson.lookup "client_name" = some (.str cfg.clientName) ∧
    (cfg.metadataDocument u).toJson.lookup "redirect_uris"
      = some (.arr [.str cfg.redirectUri.uri]) := by
  obtain ⟨h1, h2, h3⟩ := Oauth.Cimd.ClientMetadata.toJson_required (cfg.metadataDocument u)
  refine ⟨?_, ?_, ?_⟩
  · rwa [Config.metadataDocument_clientId] at h1
  · rwa [Config.metadataDocument_clientName] at h2
  · rw [Config.metadataDocument_redirectUris] at h3
    simpa using h3

/-- **What this client publishes, the stack's reader reads back as that
document**, bound to the URL it was fetched from — for every configuration and
every `ClientIdUrl`. This is the client's half of CIMD §4's
self-identification and MCP `reg/client-document`, with the reader's half
(`Oauth.Cimd.validate_selfIdentified`, `Oauth.Cimd.validate_mismatch`) on the
other side of the same statement. -/
theorem Config.metadataDocument_validated (cfg : Config) (u : Oauth.Cimd.ClientIdUrl) :
    ∃ d, Oauth.Cimd.validate u (cfg.metadataDocument u).render = .ok d ∧
      d.url = u ∧ d.metadata = cfg.metadataDocument u :=
  Oauth.Cimd.validate_render rfl (by simp [Config.metadataDocument]) rfl rfl
    (by simp [Config.metadataDocument, Config.grantTypes]) (by simp [Config.metadataDocument])
    rfl rfl

/-- **The property, over a publisher**: whatever it serves at a URL, the
authorization server's reader accepts, and the accepted document is that
publisher's, bound to that URL. -/
def PublishesAtUrl (p : Config → Oauth.Cimd.ClientIdUrl → Oauth.Cimd.ClientMetadata) : Prop :=
  ∀ cfg u, ∃ d, Oauth.Cimd.validate u (p cfg u).render = .ok d ∧ d.url = u

/-- **The plausible wrong publisher**: a `client_id` taken from a field at hand
rather than from the URL the document is published at — here, nothing at all,
which is what a configuration that never set an identity produces. Every
authorization server refuses such a document, at the first authorization, and
the client's only report is the refusal. -/
def publishesNoIdentity (cfg : Config) (_u : Oauth.Cimd.ClientIdUrl) :
    Oauth.Cimd.ClientMetadata :=
  { clientId := "", clientName := cfg.clientName, redirectUris := [cfg.redirectUri.uri]
    grantTypes := cfg.grantTypes }

/-- **MCP `reg/client-id-url` / `reg/client-document`, with teeth**: a client of
this stack cannot publish a document its own reader would not bind to the URL it
is published at. The counter is the slip the rule exists for — the document's
`client_id` not being the URL — and the reader refuses it
(`Oauth.Cimd.validate_mismatch`), so the `#guard`-free statement is the row's
whole content. -/
def documentHostSpec :
    Formality.Spec (Config → Oauth.Cimd.ClientIdUrl → Oauth.Cimd.ClientMetadata) where
  prop := PublishesAtUrl
  impl := Config.metadataDocument
  satisfies := fun cfg u => by
    obtain ⟨d, h1, h2, _⟩ := Config.metadataDocument_validated cfg u
    exact ⟨d, h1, h2⟩
  counter := publishesNoIdentity
  rejects := by
    intro h
    let cfg : Config :=
      { redirectUri := .ofLiteral "http://127.0.0.1:28480/callback", clientName := "spec"
        kind := .native, userAgent := ⟨fun _ => pure (.error "no user agent"), none⟩ }
    let u : Oauth.Cimd.ClientIdUrl :=
      Oauth.Cimd.ClientIdUrl.ofLiteral "https://app.example.com/client-metadata.json"
    obtain ⟨d, hd, _⟩ := h cfg u
    have hp : Oauth.Cimd.parseFields (publishesNoIdentity cfg u).render =
        .ok (publishesNoIdentity cfg u) :=
      Oauth.Cimd.ClientMetadata.parseFields_render rfl rfl
        (by simp [publishesNoIdentity, Config.grantTypes]) (by simp [publishesNoIdentity]) rfl rfl
    have hne : (publishesNoIdentity cfg u).clientId ≠ u.url := by
      simp [publishesNoIdentity, u, Oauth.Cimd.ClientIdUrl.ofLiteral_url]
    rw [Oauth.Cimd.validate_mismatch hp hne] at hd
    cases hd

/-! ### Offline access — asked when advertised, beside a scope, never assumed -/

/-- **`offline_access`, when this client may ask for it**: it wants offline
access, and the authorization server's metadata lists the scope (MCP:
"when the Authorization Server metadata contains it in `scopes_supported`" —
discovered, not assumed). Whether a refresh token was ISSUED is read from the
token response alone (`Oauth.TokenResponse.refreshToken`). -/
def offlineScopes (cfg : Config) (as : AsMetadata) : List String :=
  if cfg.offline && as.scopesSupported.contains Oauth.offlineAccess.val then [Oauth.offlineAccess.val] else []

/-- **The scope an authorization request carries**: the resource scopes the
machine decided, and `offline_access` beside them when `offlineScopes` allows
it — never alone. A request with no resource scope keeps its scope omitted
(MCP's scope selection: "omit the scope parameter" when nothing names one);
`offline_access` alone would ask for a refresh token for a token with no
authority, which a conforming authorization server refuses, per
`Oauth.Rfc.Rfc6749`'s scope rules. -/
def requestScopes (cfg : Config) (as : AsMetadata) (scopes : List String) : List String :=
  if scopes.isEmpty then [] else scopes ++ (offlineScopes cfg as).filter (!scopes.contains ·)

/-- **`offline_access` is asked only when configured AND advertised.** -/
theorem requestScopes_offline {cfg : Config} {as : AsMetadata} {scopes : List String}
    (h : Oauth.offlineAccess.val ∈ requestScopes cfg as scopes) (hn : Oauth.offlineAccess.val ∉ scopes) :
    cfg.offline = true ∧ Oauth.offlineAccess.val ∈ as.scopesSupported ∧ scopes ≠ [] := by
  unfold requestScopes at h
  split at h
  · simp at h
  · rename_i he
    rcases List.mem_append.mp h with h | h
    · exact absurd h hn
    · have h' := (List.mem_filter.mp h).1
      unfold offlineScopes at h'
      split at h'
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        exact ⟨hc.1, hc.2, fun e => he (by simp [e])⟩
      · simp at h'

/-- **…and the resource scopes are all asked**, in order: offline access is
added, never substituted. -/
theorem requestScopes_keeps (cfg : Config) (as : AsMetadata) (scopes : List String) :
    ∀ s ∈ scopes, s ∈ requestScopes cfg as scopes := by
  intro s hs
  unfold requestScopes
  split
  · rename_i he; simp_all
  · exact List.mem_append_left _ hs

/-- How this client is identified at an AS, by MCP's priority order. Pure, so
the order is a checked fact rather than the shape of an `IO` block. -/
inductive Registration where
  | preRegistered (auth : ClientAuth)
  | document (u : Oauth.Cimd.ClientIdUrl)
  /-- RFC 7591 at the metadata's `registration_endpoint`: an identifier
  (`https`, or `http` to loopback), as the reader typed it. -/
  | dynamic (endpoint : HttpsIdentifier)
  /-- Pre-registered credentials exist, none for this issuer: the server's
  authorization server is not the one they were registered with. -/
  | mismatch (registeredAt : List String)
  /-- Nothing else applies, and the user agent can ask the person (step 4). -/
  | prompt
  | none

/-- Steps 2–3 of MCP's order, for a client with no pre-registration: a
document identity if the AS accepts one, else dynamic registration if it
offers it. -/
def unregistered (cfg : Config) (as : AsMetadata) : Registration :=
  match cfg.clientIdMetadataUrl with
  | some u => if as.clientIdMetadataDocumentSupported then .document u.id else fallback
  | none => fallback
where fallback := match as.registrationEndpoint with
  | some r => .dynamic r
  | none => if cfg.userAgent.askClientId.isSome then .prompt else .none

/-- **MCP's order, with the binding.** Pre-registered credentials for this
issuer first. If there are pre-registered credentials and none is for this
issuer, the server's authorization server changed (or was never the one the
operator registered with): MCP "SHOULD surface an error rather than silently
attempting to use mismatched credentials", and this client does — it neither
uses them nor registers somewhere new behind the operator's back. A
**Formality strengthening**, declared: MCP would permit falling back to a
portable metadata document there; we surface instead, because an
authorization server that changed under a configured client is the event a
mix-up attack produces, and a client with no pre-registration falls back
exactly as MCP orders. -/
def chooseRegistration (cfg : Config) (as : AsMetadata) : Registration :=
  match cfg.preRegistered.find? (·.1 == as.issuer.toString) with
  | some (_, auth) => .preRegistered auth
  | none => if cfg.preRegistered.isEmpty then unregistered cfg as else .mismatch (cfg.preRegistered.map (·.1))

/-- **MCP's order**: a pre-registered client for this issuer is used even when a
document would be accepted. -/
theorem chooseRegistration_preRegistered {cfg : Config} {as : AsMetadata} {auth : ClientAuth}
    (h : cfg.preRegistered.find? (·.1 == as.issuer.toString) = some (as.issuer.toString, auth)) :
    ∃ a, chooseRegistration cfg as = .preRegistered a := by
  simp [chooseRegistration, h]

/-- **Pre-registered credentials are used only at their own issuer** (MCP:
credentials "keyed by the authorization server's `issuer` identifier"). -/
theorem chooseRegistration_preRegistered_mem {cfg : Config} {as : AsMetadata} {a : ClientAuth}
    (h : chooseRegistration cfg as = .preRegistered a) : (as.issuer.toString, a) ∈ cfg.preRegistered := by
  unfold chooseRegistration at h
  split at h
  · rename_i iss a' hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have he := List.find?_some hf
    simp only [beq_iff_eq] at he
    subst he
    exact hm
  · split at h
    · unfold unregistered unregistered.fallback at h
      split at h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h

/-- **No silent fallback**: with pre-registered credentials, none for this
issuer, the outcome is the mismatch — never a document identity, never a new
registration. -/
theorem chooseRegistration_mismatch {cfg : Config} {as : AsMetadata}
    (hne : cfg.preRegistered ≠ []) (h : cfg.preRegistered.find? (·.1 == as.issuer.toString) = none) :
    chooseRegistration cfg as = .mismatch (cfg.preRegistered.map (·.1)) := by
  have : cfg.preRegistered.isEmpty = false := by simpa [List.isEmpty_iff] using hne
  simp [chooseRegistration, h, this]

/-- A document identity is presented only to an AS that advertised support
(MCP "Advertising CIMD Support"; draft §6). -/
theorem chooseRegistration_document {cfg : Config} {as : AsMetadata} {u : Oauth.Cimd.ClientIdUrl}
    (h : chooseRegistration cfg as = .document u) : as.clientIdMetadataDocumentSupported = true := by
  unfold chooseRegistration at h
  split at h
  · cases h
  · split at h
    · unfold unregistered unregistered.fallback at h
      split at h
      · split at h
        · assumption
        · split at h
          · cases h
          · split at h <;> cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h

/-- **Dynamic registration is the fallback** (step 3): only with no
pre-registration at all, no document identity the AS accepts, and a
`registration_endpoint`. -/
theorem chooseRegistration_dynamic {cfg : Config} {as : AsMetadata} {r : HttpsIdentifier}
    (h : chooseRegistration cfg as = .dynamic r) :
    cfg.preRegistered = [] ∧ as.registrationEndpoint = some r ∧
      ¬ (cfg.clientIdMetadataUrl.isSome ∧ as.clientIdMetadataDocumentSupported = true) := by
  unfold chooseRegistration at h
  split at h
  · cases h
  · split at h
    · rename_i he
      have hnil : cfg.preRegistered = [] := List.isEmpty_iff.mp he
      unfold unregistered unregistered.fallback at h
      split at h
      · rename_i u hu
        split at h
        · cases h
        · rename_i hs
          split at h
          · rename_i r' hr; cases h; exact ⟨hnil, hr, fun ⟨_, h2⟩ => hs h2⟩
          · split at h <;> cases h
      · rename_i hu
        split at h
        · rename_i r' hr; cases h; exact ⟨hnil, hr, fun ⟨h1, _⟩ => by simp [hu] at h1⟩
        · split at h <;> cases h
    · cases h

/-- **Asking the person is the last resort** (step 4): only with no
pre-registration, no document identity the AS accepts, and no
`registration_endpoint`. -/
theorem chooseRegistration_prompt {cfg : Config} {as : AsMetadata}
    (h : chooseRegistration cfg as = .prompt) :
    cfg.preRegistered = [] ∧ as.registrationEndpoint = none ∧
      ¬ (cfg.clientIdMetadataUrl.isSome ∧ as.clientIdMetadataDocumentSupported = true) := by
  unfold chooseRegistration at h
  split at h
  · cases h
  · split at h
    · rename_i he
      have hnil : cfg.preRegistered = [] := List.isEmpty_iff.mp he
      unfold unregistered unregistered.fallback at h
      split at h
      · rename_i u hu
        split at h
        · cases h
        · rename_i hs
          split at h
          · cases h
          · rename_i hr; exact ⟨hnil, hr, fun ⟨_, h2⟩ => hs h2⟩
      · rename_i hu
        split at h
        · cases h
        · rename_i hr; exact ⟨hnil, hr, fun ⟨h1, _⟩ => by simp [hu] at h1⟩
    · cases h

/-- An implementation of the registration choice. -/
abbrev Chooser := Config → AsMetadata → Registration

/-- **The binding, as a property**: pre-registered credentials exist and none
is for this issuer ⇒ the choice is the mismatch. -/
def SurfacesMismatch (f : Chooser) : Prop :=
  ∀ cfg as, cfg.preRegistered ≠ [] → cfg.preRegistered.find? (·.1 == as.issuer.toString) = none →
    ∃ l, f cfg as = .mismatch l

/-- **This client until 2026-11-10, the counter**: the pre-registration lookup,
then the document or dynamic registration whenever it missed — a client
configured for one authorization server registered itself at whichever one
the server's metadata named next, and said nothing. -/
def silentFallback : Chooser := fun cfg as =>
  match cfg.preRegistered.find? (·.1 == as.issuer.toString) with
  | some (_, auth) => .preRegistered auth
  | none => unregistered cfg as

/-- A user agent for the fixtures below; never run. -/
def noUserAgent : UserAgent := { visit := fun _ => pure (.error "no user agent") }

/-- A client pre-registered at `auth.example.com`. -/
def preRegisteredClient : Config :=
  { redirectUri := .ofLiteral "http://127.0.0.1/callback", clientName := "fixture", kind := .native
    preRegistered := [("https://auth.example.com", .publicClient "fixture")], userAgent := noUserAgent }

/-- An authorization server that is not that one, offering registration. -/
def otherAs : AsMetadata :=
  { issuer := .ofLiteral "https://other.example", authorizationEndpoint := .ofLiteral "https://other.example/authorize"
    tokenEndpoint := .ofLiteral "https://other.example/token", jwksUri := none
    registrationEndpoint := some (.ofLiteral "https://other.example/register"), scopesSupported := []
    responseTypes := ["code"], grantTypes := ["authorization_code"], codeChallengeMethods := ["S256"]
    tokenEndpointAuthMethods := ["none"], authorizationDetailsTypes := []
    issParameterSupported := true, clientIdMetadataDocumentSupported := false
    introspectionEndpoint := none, introspectionAuthMethods := [], introspectionSigningAlgs := [] }

/-- **The binding, with teeth**: the counter registers at `other.example`. -/
def bindingSpec : Formality.Spec Chooser where
  prop := SurfacesMismatch
  impl := chooseRegistration
  satisfies := fun _ _ hne h => ⟨_, chooseRegistration_mismatch hne h⟩
  counter := silentFallback
  rejects := by
    intro h
    obtain ⟨l, hl⟩ := h preRegisteredClient otherAs (by simp [preRegisteredClient]) (by decide)
    cases hl

/-! ### `application_type`, from the declared kind -/

/-- **Does the declared kind fit the redirect URI?** MCP's own definitions: a
web application is "served from a non-local host", so its redirect is `https`
to a host that is not loopback; a native one ("desktop applications, mobile
apps, CLI tools, and locally-hosted web applications accessed via
`localhost`") may redirect to loopback or, as RFC 8252 §7.2's claimed `https`
redirect, to `https`. -/
def kindFits : Oauth.ApplicationType → Oauth.RedirectTarget → Bool
  | .web, .https h => !Url.LoopbackHost.isLoopback h
  | .web, .loopback _ => false
  | .native, _ => true

/-- **The registration request**: the redirect URI, the name, and the declared
kind as `application_type` — refused, before anything is sent, when the kind
does not fit the redirect URI (a "web" client redirecting to this machine is
not one). -/
def registrationRequest (cfg : Config) : Except AuthError ClientRegistrationRequest :=
  if kindFits cfg.kind cfg.redirectUri.target then
    .ok { redirectUris := [cfg.redirectUri.uri], clientName := cfg.clientName, applicationType := cfg.kind
          grantTypes := cfg.grantTypes }
  else .error (.registration
    s!"a {cfg.kind.wire} client cannot redirect to {cfg.redirectUri.uri}: a web application is served from a non-local host (MCP, application_type)")

/-- **Appropriate**: the `application_type` sent is the declared kind, and it
fits the redirect URI sent. -/
def Appropriate (f : Config → Except AuthError ClientRegistrationRequest) : Prop :=
  ∀ cfg r, f cfg = .ok r → r.applicationType = cfg.kind ∧ kindFits r.applicationType cfg.redirectUri.target = true

theorem registrationRequest_appropriate : Appropriate registrationRequest := by
  intro cfg r h
  unfold registrationRequest at h
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

/-- **A loopback redirect registers as `native`** (MCP: locally-hosted
applications "SHOULD use `application_type: \"native\"`"). -/
theorem registrationRequest_loopback_native {cfg : Config} {r : ClientRegistrationRequest}
    {l : Url.LoopbackHost} (hl : cfg.redirectUri.target = .loopback l) (h : registrationRequest cfg = .ok r) :
    r.applicationType = .native := by
  obtain ⟨he, hf⟩ := registrationRequest_appropriate cfg r h
  rw [hl] at hf
  cases ha : r.applicationType
  · rfl
  · rw [ha] at hf; cases hf

/-- **A `web` registration redirects off this machine** (MCP: web applications
are "served from a non-local host"). -/
theorem registrationRequest_web_remote {cfg : Config} {r : ClientRegistrationRequest}
    (h : registrationRequest cfg = .ok r) (hw : r.applicationType = .web) :
    ∃ hv, cfg.redirectUri.target = .https hv ∧ Url.LoopbackHost.isLoopback hv = false := by
  have hf := (registrationRequest_appropriate cfg r h).2
  rw [hw] at hf
  cases ht : cfg.redirectUri.target with
  | https hv => rw [ht] at hf; exact ⟨hv, rfl, by simpa [kindFits] using hf⟩
  | loopback l => rw [ht] at hf; cases hf

/-- **This client until 2026-11-10, the counter**: every registration
`native`, the RFC 7591 request's old default. -/
def alwaysNative : Config → Except AuthError ClientRegistrationRequest := fun cfg =>
  .ok { redirectUris := [cfg.redirectUri.uri], clientName := cfg.clientName, applicationType := .native }

/-- A remote web client. -/
def webClient : Config :=
  { redirectUri := .ofLiteral "https://app.example.com/oauth/callback", clientName := "fixture"
    kind := .web, userAgent := noUserAgent }

/-- **`application_type` is the declared kind, with teeth**: the counter
registers the remote web client as native. -/
def registrationSpec : Formality.Spec (Config → Except AuthError ClientRegistrationRequest) where
  prop := Appropriate
  impl := registrationRequest
  satisfies := registrationRequest_appropriate
  counter := alwaysNative
  rejects := by
    intro h
    have := (h webClient _ rfl).1
    cases this

/-! ## A client id before the request, from one of MCP's mechanisms (D-6)

MCP "Client Registration": "Before initiating the authorization flow, MCP
clients MUST obtain a client ID through one of three registration mechanisms:
Client ID Metadata Documents, pre-registration, or Dynamic Client
Registration" (and, last, the person's own entry, step 4). `Oauth.ClientAuth`
is any identity, so it cannot say how it was obtained. `IdentifiedBy cfg as a`
says it — an inductive proposition whose every constructor demands the
evidence of one mechanism — and `Identified` is an identity paired with it.
`clientFor` returns only an `Identified`, and `authorizeRequest`, the pure
builder of the authorization request, takes only an `Identified`: a request
with a client id nobody obtained is not constructible. -/

/-- **How a client identity at this issuer was obtained.** -/
inductive IdentifiedBy (cfg : Config) (as : AsMetadata) : ClientAuth → Prop where
  /-- Pre-registration: credentials the operator keyed by THIS issuer. -/
  | preRegistered {a : ClientAuth} : (as.issuer.toString, a) ∈ cfg.preRegistered → IdentifiedBy cfg as a
  /-- A Client ID Metadata Document identity, chosen by `chooseRegistration`
  (so the server advertised support). -/
  | document {u : Oauth.Cimd.ClientIdUrl} :
      chooseRegistration cfg as = .document u → IdentifiedBy cfg as (.publicClient u.url)
  /-- Dynamic Client Registration: a response `readRegistration` accepted as this
  issuer's registration, at the endpoint `chooseRegistration` named. -/
  | dynamic {r : HttpsIdentifier} {a : ClientAuth} {c : RegisteredClient} (status : Nat) (body : String) :
      chooseRegistration cfg as = .dynamic r →
      readRegistration as.issuer.toString status body = .ok c →
      c.authFor as.issuer.toString = .ok a → IdentifiedBy cfg as a
  /-- MCP step 4: the person entered it; reached only when nothing else applies. -/
  | prompted {id : String} : chooseRegistration cfg as = .prompt → IdentifiedBy cfg as (.publicClient id)

/-- **A client identity, and how it was obtained.** -/
structure Identified (cfg : Config) (as : AsMetadata) where
  auth : ClientAuth
  how : IdentifiedBy cfg as auth

set_option maxHeartbeats 100000 in
/-- **What an identity's evidence says**, unfolded: pre-registration at this
issuer, an accepted document, an accepted registration response, or the
person's entry once nothing else applied. -/
theorem IdentifiedBy.mechanism {cfg : Config} {as : AsMetadata} {a : ClientAuth}
    (h : IdentifiedBy cfg as a) :
    (as.issuer.toString, a) ∈ cfg.preRegistered
    ∨ (∃ u, chooseRegistration cfg as = .document u ∧ a = .publicClient u.url
        ∧ as.clientIdMetadataDocumentSupported = true)
    ∨ (∃ r status body c, chooseRegistration cfg as = .dynamic r
        ∧ readRegistration as.issuer.toString status body = .ok c
        ∧ c.authFor as.issuer.toString = .ok a)
    ∨ (chooseRegistration cfg as = .prompt ∧ cfg.preRegistered = [] ∧ as.registrationEndpoint = none) := by
  cases h with
  | preRegistered hm => exact Or.inl hm
  | document hc => exact Or.inr (Or.inl ⟨_, hc, rfl, chooseRegistration_document hc⟩)
  | dynamic status body hc hr ha => exact Or.inr (Or.inr (Or.inl ⟨_, status, body, _, hc, hr, ha⟩))
  | prompted hc =>
    obtain ⟨h1, h2, _⟩ := chooseRegistration_prompt hc
    exact Or.inr (Or.inr (Or.inr ⟨hc, h1, h2⟩))

/-- **A registration response, read** (RFC 7591 §3.2; the status is half the
answer, `Oauth.readRegistration_created`): a registration made at this issuer is
an `Identified`; anything else is an `AuthError.registration`. -/
def readIdentified (cfg : Config) (as : AsMetadata) (reg : HttpsIdentifier)
    (hr : chooseRegistration cfg as = .dynamic reg) (status : Nat) (body : String) :
    Except AuthError (Identified cfg as) :=
  match h : readRegistration as.issuer.toString status body with
  | .error e => .error (.registration s!"HTTP {status}: {repr e}")
  | .ok c =>
    match ha : c.authFor as.issuer.toString with
    | .error e => .error (.registration (repr e |>.pretty))
    | .ok a => .ok ⟨a, .dynamic status body hr h ha⟩

set_option maxHeartbeats 100000 in
/-- A response that is not a registration is an error value. -/
theorem readIdentified_refused {cfg : Config} {as : AsMetadata} {reg : HttpsIdentifier}
    {hr : chooseRegistration cfg as = .dynamic reg} {status : Nat} {body : String}
    (he : ∃ e, readRegistration as.issuer.toString status body = .error e) :
    ∃ e, readIdentified cfg as reg hr status body = .error e := by
  obtain ⟨e, he⟩ := he
  unfold readIdentified
  split
  · exact ⟨_, rfl⟩
  · rename_i c h; rw [he] at h; cases h

/-- **Dynamic registration, once** (RFC 7591 §3): build the request, send it
through `send` ONE time, read the answer. `send` is the transport — `(status,
body)` of the response, or why there was none — abstracted so the number of
sends is a statement about this function (`registration_refused_no_retry`),
not a reading of an `IO` block; `clientFor` instantiates it with `post`.
A refused registration is a value: `AuthError.registration` or `.transport`. -/
def registerVia {m : Type → Type} [Monad m] (cfg : Config) (as : AsMetadata) (reg : HttpsIdentifier)
    (hr : chooseRegistration cfg as = .dynamic reg)
    (send : String → String → m (Except String (Nat × String))) :
    m (Except AuthError (Identified cfg as)) := do
  match registrationRequest cfg with
  | .error e => return .error e
  | .ok req =>
    match ← send reg.toString (Rfc8259.jsonText req.toJson) with
    | .error w => return .error (.transport w)
    | .ok (status, body) => return readIdentified cfg as reg hr status body

/-- Step 3: a client identity at this issuer, with the evidence of the mechanism
that gave it (`Identified`). Registration and token requests go to endpoints
the authorization server's metadata named: a peer's. -/
def clientFor (cfg : Config) (as : AsMetadata) : IO (Except AuthError (Identified cfg as)) := do
  match h : chooseRegistration cfg as with
  | .preRegistered auth => return .ok ⟨auth, .preRegistered (chooseRegistration_preRegistered_mem h)⟩
  -- A CIMD client is public: PKCE is its proof of possession (draft §4.1).
  | .document u =>
    cfg.log s!"client_id {u.url} (client ID metadata document)"
    return .ok ⟨.publicClient u.url, .document h⟩
  | .mismatch rs => return .error (.registrationMismatch as.issuer.toString rs)
  | .prompt =>
    match cfg.userAgent.askClientId with
    | none => return .error (.registration "no way to ask for a client identifier")
    | some ask =>
      match ← ask as.issuer.toString with
      | .ok id => return .ok ⟨.publicClient id, .prompted h⟩
      | .error w => return .error (.userAgent w)
  | .none => return .error (.registration s!"no pre-registered client for {as.issuer.toString}, no client ID metadata document it accepts, and no registration_endpoint")
  | .dynamic reg =>
    registerVia cfg as reg h fun url body => do
      match ← post cfg.peers url body "application/json" with
      | .error w => return .error w
      | .ok r => return .ok (r.status, r.body)

/-! ### A refused registration is final (MCP "MUST be prepared to handle registration failures") -/

/-- An implementation of the registration step, over a counting transport. -/
abbrev Registrar := (cfg : Config) → (as : AsMetadata) → (reg : HttpsIdentifier) →
  chooseRegistration cfg as = .dynamic reg →
  (String → String → StateM Nat (Except String (Nat × String))) →
  StateM Nat (Except AuthError (Identified cfg as))

/-- A transport that counts its sends and answers each with `(status, body)`. -/
def countingSend (status : Nat) (body : String) :
    String → String → StateM Nat (Except String (Nat × String)) :=
  fun _ _ => do modify (· + 1); pure (.ok (status, body))

/-- **A refused registration**: whenever the answer is not a registration
(`readRegistration` is an error), the step ends in an `AuthError` after at most
ONE send — never a second attempt. -/
def RefusalIsFinal (f : Registrar) : Prop :=
  ∀ cfg as reg hr status body,
    (∃ e, readRegistration as.issuer.toString status body = .error e) →
    ((f cfg as reg hr (countingSend status body)).run 0).2 ≤ 1 ∧
    ∃ e, ((f cfg as reg hr (countingSend status body)).run 0).1 = .error e

set_option maxHeartbeats 100000 in
theorem registerVia_refusal_final : RefusalIsFinal (fun cfg as reg hr send => registerVia cfg as reg hr send) := by
  intro cfg as reg hr status body he
  obtain ⟨e, he'⟩ := readIdentified_refused (hr := hr) he
  simp only [registerVia]
  cases hrq : registrationRequest cfg with
  | error e' =>
    simp [pure, StateT.pure, StateT.run]
  | ok req =>
    simp [countingSend, he', bind, pure, StateT.bind, StateT.pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]

/-- **The plausible wrong client**: a refused registration is tried once more
(the "transient failure" reflex), a second POST to an endpoint that has just
said no. -/
def retryOnce : Registrar := fun cfg as reg hr send => do
  match ← registerVia cfg as reg hr send with
  | .error (.registration _) => registerVia cfg as reg hr send
  | r => pure r

set_option maxHeartbeats 100000 in
/-- **The counter sends twice** whenever the request can be built and the
answer is not a registration: stated over any configuration, proved by
unfolding the steps, so the Spec below needs no evaluation of the flow on a
fixture (a `rfl` over `retryOnce` on the fixtures did that, and its build
outgrew 8 GiB). -/
theorem retryOnce_refused_twice {cfg : Config} {as : AsMetadata} {reg : HttpsIdentifier}
    (hr : chooseRegistration cfg as = .dynamic reg) {req : ClientRegistrationRequest}
    (hreq : registrationRequest cfg = .ok req) {status : Nat} {body : String}
    {e : Oauth.RegistrationError} (he : readRegistration as.issuer.toString status body = .error e) :
    ((retryOnce cfg as reg hr (countingSend status body)).run 0).2 = 2 := by
  have hri : readIdentified cfg as reg hr status body
      = .error (.registration s!"HTTP {status}: {repr e}") := by
    unfold readIdentified
    split
    · rename_i e' h'
      rw [he] at h'
      cases h'
      rfl
    · rename_i c h'
      rw [he] at h'
      cases h'
  simp [retryOnce, registerVia, hreq, countingSend, hri, bind, pure, StateT.bind, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]

/-- A refusing authorization server: it offers registration, the client has
nothing else, and it answers `500`. -/
def refusingAs : AsMetadata := otherAs

set_option maxHeartbeats 100000 in
/-- **A refused registration is final, with teeth**: the counter retries, and
sends twice. -/
def registrationSpec' : Formality.Spec Registrar where
  prop := RefusalIsFinal
  impl := fun cfg as reg hr send => registerVia cfg as reg hr send
  satisfies := registerVia_refusal_final
  counter := retryOnce
  rejects := by
    intro h
    have hr : chooseRegistration webClient refusingAs = .dynamic (.ofLiteral "https://other.example/register") := rfl
    -- The fixture's redirect URI fits a web client: decided by the kernel, as
    -- every `RedirectUri.ofLiteral` already is, not unfolded by `rfl`.
    have hk : kindFits webClient.kind webClient.redirectUri.target = true := by kernel_decide
    have hreq : registrationRequest webClient = .ok
        { redirectUris := [webClient.redirectUri.uri], clientName := webClient.clientName
          applicationType := webClient.kind, grantTypes := webClient.grantTypes } := by
      rw [registrationRequest, ite_eq_left hk]
    have he : readRegistration refusingAs.issuer.toString 500 "" = .error (.unexpectedStatus 500) := by
      simp [readRegistration]
    have := (h webClient refusingAs _ hr 500 "" ⟨_, he⟩).1
    rw [retryOnce_refused_twice hr hreq he] at this
    omega

/-- The decoded query of a URL (after `?`, before `#`). -/
def queryOf (url : String) : Option (List (String × String)) :=
  match url.splitOn "?" with
  | [_, q] => parseQuery ((q.splitOn "#").headD "")
  | _ => none

/-! ## The token request, sent as it is typed (RFC 6749 §3.2, §2.3.1)

Until 2026-11-11 the flow posted `p.redeem code`'s body to the metadata's
`token_endpoint` *string*, which `post` parsed again — so "the token request
goes to the registered endpoint, query kept, credentials only in the body"
was a theorem about `Oauth.TokenHttpRequest` (`uri_registered`,
`uri_request_independent`) and a reading of this line. Now the flow builds
the `TokenHttpRequest` (`PendingAuthorization.redeemAt`) and `postToken`
sends *that value*: dialled at its endpoint's own URI — one parse, the
`HttpsIdentifier`'s — with its request target (`tokenEndpointOf_target`),
its body and its headers. -/

/-- **Where a token request is dialled**: its endpoint's URI, through the
dereference checks every URL of the flow takes (`Endpoint.ofUri`). -/
def tokenEndpointOf (ports : Rfc3986.PortPolicy) (t : TokenHttpRequest) : Except EndpointError Endpoint :=
  Endpoint.ofUri ports t.endpoint.uri.toUri

/-- **The two origin-form functions agree**: `McpHttpClient.requestTarget` of
an identifier's URI is `HttpsIdentifier.requestTarget` — the path (`/` when
empty) and the query, as written. (One function over two URI types; both
belong in formality-rfc3986, where they would be stated once.) -/
theorem requestTarget_identifier (i : HttpsIdentifier) : requestTarget i.uri.toUri = i.requestTarget := by
  simp only [requestTarget, Rfc3986.Uri.pathAndQuery, HttpsIdentifier.requestTarget,
    HttpsIdentifier.originForm, HttpsIdentifier.path, HttpsIdentifier.query, HttpsIdentifier.components]
  cases hq : i.uri.toComponents.query <;>
    by_cases hp : i.uri.toComponents.path = "" <;>
    simp [hp, Rfc3986.delimited, HttpsIdentifier.queryPart, String.isEmpty_iff, String.ofList_append]

/-- **RFC 6749 §3.2, at the dial**: the request line of the token request the
flow sends is the token endpoint's own path and query — the registered
endpoint's, query retained (`TokenHttpRequest.target_registered`). -/
theorem tokenEndpointOf_target {ports : Rfc3986.PortPolicy} {t : TokenHttpRequest} {e : Endpoint}
    (h : tokenEndpointOf ports t = .ok e) : e.path = t.target :=
  (Endpoint.ofUri_path h).trans (requestTarget_identifier t.endpoint)

/-- **Send a token request**: `POST` its form body and its headers to its
endpoint, as a peer's URL (the metadata named it). Nothing but the
`TokenHttpRequest` is consulted, so the URI is its endpoint's for every
client authentication and every secret (`Oauth.PendingAuthorization.redeemAt_uri_client`). -/
def postToken (prov : Tls.Provenance) (t : TokenHttpRequest) (ports : Rfc3986.PortPolicy := {}) :
    IO (Except String Http.Response) := do
  match tokenEndpointOf ports t with
  | .error e => return .error s!"refused token endpoint {t.uri}: {e}"
  | .ok e =>
    request.requestAt prov e .post (("content-type", "application/x-www-form-urlencoded") :: t.headers)
      (some t.body.toUTF8)

/-- `postToken` is `requestAt` at `tokenEndpointOf`, with the request's body
and headers — stated, so a sender that dialled another URL or sent another
body changes this equation. -/
theorem postToken_eq (prov : Tls.Provenance) (t : TokenHttpRequest) (ports : Rfc3986.PortPolicy) :
    postToken prov t ports = (do
      match tokenEndpointOf ports t with
      | .error e => return .error s!"refused token endpoint {t.uri}: {e}"
      | .ok e =>
        request.requestAt prov e .post (("content-type", "application/x-www-form-urlencoded") :: t.headers)
          (some t.body.toUTF8)) := rfl

/-- **The authorization request, built purely** (RFC 6749 §4.1.1) from the
client's configuration, the server's validated metadata, and the `Identified`
client. Every input the flow generates (`state`, `verifier`) or decides
(`requested`, `ask`) is an argument, so what the request says is a property of
this function's output (`clientFor_requires_clientId`,
`authorizeRequest_redirect_registered`), not of an `IO` block's order. -/
def authorizeRequest (cfg : Config) (as : AsMetadata) (issuer : Issuer)
    (ep : AuthorizationEndpoint PendingAuthorization.requiredKeys) (client : Identified cfg as)
    (requested : List String) (state : StateToken) (verifier : CodeVerifier)
    (resource : ResourceIndicator) (ext : Ext PendingAuthorization.keys) (ask : AuthMachine.Ask)
    (noClash : ∀ kv ∈ ep.params,
      paramRefusal (PendingAuthorization.sentNames requested ask.acrValues ask.maxAge ext) kv.1 = none) : PendingAuthorization :=
  { issuer, issParameterSupported := as.issParameterSupported, endpoint := ep
    client := client.auth, redirectUri := cfg.redirectUri, scopes := requested, state, verifier, resource
    extra := ext
    -- RFC 9470 §4: what a step-up challenge asked of the authentication.
    acrValues := ask.acrValues, maxAge := ask.maxAge, noClash }

set_option maxHeartbeats 100000 in
/-- **No authorization request without a client id obtained by one of MCP's
mechanisms** (client-registration MUST): the `client` of every request
`authorizeRequest` builds is `IdentifiedBy` pre-registration, a document, a
registration response, or the person's entry — and `client_id` on the wire is
its identifier. Its only argument that can fill the field is an `Identified`,
which `clientFor` alone returns. -/
theorem clientFor_requires_clientId (cfg : Config) (as : AsMetadata) (issuer : Issuer)
    (ep : AuthorizationEndpoint PendingAuthorization.requiredKeys) (client : Identified cfg as)
    (requested : List String) (state : StateToken) (verifier : CodeVerifier)
    (resource : ResourceIndicator) (ext : Ext PendingAuthorization.keys) (ask : AuthMachine.Ask) (noClash) :
    let p := authorizeRequest cfg as issuer ep client requested state verifier resource ext ask noClash
    IdentifiedBy cfg as p.client
      ∧ ("client_id", percentEncode p.client.clientId) ∈ p.params := by
  intro p
  refine ⟨client.how, ?_⟩
  -- `client_id` is the base's second pair (`PendingAuthorization.baseParams`),
  -- named by position: no simp over the rendered list.
  show _ ∈ PendingAuthorization.baseParams p ++ p.extra.render
  unfold PendingAuthorization.baseParams
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

set_option maxHeartbeats 100000 in
/-- **The `redirect_uri` sent is the one registered** (open-redirection MUST:
"MCP clients MUST have redirect URIs registered with the authorization
server"): the request carries the configuration's redirect URI, and that is the
one a registration request sends (`registrationRequest`) and the metadata
document publishes (`Config.metadataDocument`). -/
theorem authorizeRequest_redirect_registered (cfg : Config) (as : AsMetadata) (issuer : Issuer)
    (ep : AuthorizationEndpoint PendingAuthorization.requiredKeys) (client : Identified cfg as)
    (requested : List String) (state : StateToken) (verifier : CodeVerifier)
    (resource : ResourceIndicator) (ext : Ext PendingAuthorization.keys) (ask : AuthMachine.Ask) (noClash) :
    let p := authorizeRequest cfg as issuer ep client requested state verifier resource ext ask noClash
    p.redirectUri = cfg.redirectUri
    ∧ ("redirect_uri", percentEncode cfg.redirectUri.uri) ∈ p.params
    ∧ (∀ r, registrationRequest cfg = .ok r → r.redirectUris = [cfg.redirectUri.uri])
    ∧ (∀ u, (cfg.metadataDocument u).redirectUris = [cfg.redirectUri.uri]) := by
  intro p
  refine ⟨rfl, ?_, ?_, fun u => rfl⟩
  · -- `redirect_uri` is the base's third pair, by position.
    show _ ∈ PendingAuthorization.baseParams p ++ p.extra.render
    unfold PendingAuthorization.baseParams
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  · intro r h
    unfold registrationRequest at h
    split at h
    · cases h; rfl
    · cases h

/-- **The flow.** The scopes it asks for are `ask`'s — a decision of the
client's `AuthMachine`, the only maker of an `Ask` — or, when `ask` names
none, MCP's default selection (`initialScopes`). The `Grant` it returns is
bound to the issuer the protected-resource metadata named (`Grant.issuer_mem`);
the token request is the `Oauth.TokenHttpRequest` redeeming the code at that
issuer's validated metadata's `token_endpoint`, sent by `postToken`.

The authorization endpoint is the metadata's own `Oauth.HttpsIdentifier` (RFC
8414 §2, 2026-11-21), passed to `Oauth.AuthorizationEndpoint` as the value it
is (OIDC Core §3.1.2, 2026-11-22) — no string round trip. -/
@[no_expose] def authorize (cfg : Config) (endpoint : String) (challenge : Option BearerChallenge)
    (ask : AuthMachine.Ask) : IO (Except AuthError Obtained) := do
  let resource ← match HttpsIdentifier.parse endpoint with
    | .ok r => pure r | .error e => return .error (.notResource endpoint e)
  let (prm, resource) ← match ← fetchResourceMetadata cfg resource challenge with
    | .ok m => pure m | .error e => return .error e
  -- RFC 9728 §7.6 leaves the choice among several to the client; the first.
  -- Each entry is an `Oauth.Issuer` since the reader typed the member
  -- (2026-11-22), and there is one: the member is an
  -- `Oauth.AuthorizationServers` (2026-11-28), so the old `head?`/`none`
  -- path — "the document named no authorization server" — has no state here.
  let issuer := prm.authorizationServers.head
  have hlisted : issuer ∈ prm.authorizationServers.toList :=
    prm.authorizationServers.head_mem
  let ⟨as, has⟩ ← match ← fetchAsMetadata cfg issuer with
    | .ok m => pure m | .error e => return .error e
  -- `as.issuer` IS the issuer the metadata was fetched for and the protected
  -- resource's document named (`AsBound`, RFC 8414 §3.3), so the grant below
  -- is bound to a listed server.
  let scopes := ask.scopes.getD (initialScopes challenge prm)
  let requested := requestScopes cfg as scopes
  -- `authorization_details` is the RFC 9396 extension's, not the base's
  --: its owned name is in `sentNames` through `extra`.
  let ext : Ext PendingAuthorization.keys := match cfg.authorizationDetails with
    | some d => Rfc9396.Oauth.parameter d
    | none => Ext.none PendingAuthorization.keys
  -- The names **this** record sends (RFC 6749 §3.1; D2): the optional ones
  -- (`scope`, `acr_values`, `max_age`, and the extension's own) are checked
  -- against the endpoint only when the record carries them, so a provider
  -- presetting one we do not send keeps its query. The always-sent names are
  -- refused where the endpoint is read (`requiredKeys`).
  let names := PendingAuthorization.sentNames requested ask.acrValues ask.maxAge ext
  let ep ← match AuthorizationEndpoint.ofIdentifier PendingAuthorization.requiredKeys
      as.authorizationEndpoint with
    | .ok ep => pure ep
    | .error e => return .error (.endpoint as.authorizationEndpoint.toString e)
  -- The per-request collision check, before any secret is minted or any client
  -- is registered: the endpoint's query may preset a name this record does not
  -- send, and that query is retained.
  match h : ep.clashWith names with
  | some r => return .error (.endpoint as.authorizationEndpoint.toString r)
  | none =>
    -- The token endpoint the token request is sent to (RFC 6749 §3.2): the
    -- validated metadata's, an identifier since the reader typed it (RFC 8414,
    -- 2026-11-21: an `http://` one to another host was refused at the reader).
    let tokenEp := as.tokenEndpoint
    let client ← match ← clientFor cfg as with
      | .ok c => pure c | .error e => return .error e
    let state ← generateState
    let verifier ← generateVerifier
    let p := authorizeRequest cfg as issuer ep client requested state verifier resource ext ask
      ((AuthorizationEndpoint.clashWith_none_iff ep names).mp h)
    let back ← match ← cfg.userAgent.visit p.url with
      | .ok u => pure u | .error w => return .error (.userAgent w)
    let some pairs := queryOf back | return .error (.userAgent "the redirect carries no query")
    let code ← match p.readResponse pairs with
      | .ok (.code c) => pure c
      | .ok (.refused e d) => return .error (.refused e d)
      | .error e => return .error (.response e)
    match ← postToken cfg.peers (p.redeemAt tokenEp code) with
    | .error w => return .error (.transport w)
    | .ok r =>
      match readTokenResponse r.body with
      | .error e => return .error (.token e)
      | .ok tr =>
        let now ← IO.monoMsNow
        return .ok
          { grant := { issuer, authorizationServers := prm.authorizationServers
                       issuer_mem := hlisted, resource, requested := scopes
                       scopes := grantedScopes scopes tr.scope, accessToken := tr.token
                       tokenEndpoint := tokenEp, tokenEndpoint_of := ⟨as, has, rfl⟩, client := client.auth
                       expiresAt := expiryOf now tr.expiresIn }
            -- A `refresh_token` this client cannot hold (not `1*VSCHAR`, or not a
            -- string) is not held: the same as none issued, by decision — the
            -- flow's access token is still good, and a refresh needs a token
            -- the client can present.
            refresh := tr.refreshToken.value? }

/-! ## Refreshing (RFC 6749 §6)

The machine decides WHEN and with WHAT (`AuthMachine.refreshFor`: the token
it held, the granted scope); this sends it, to the grant's own token endpoint,
authenticated as the grant's code was, and says what the answer means. -/

/-- **What a refresh's answer means** (RFC 6749 §5.1, §5.2, §6). -/
inductive RefreshVerdict where
  /-- `200` and a token response: a new access token (and perhaps a new
  refresh token). -/
  | renewed (tr : TokenResponse)
  /-- `invalid_grant` (§5.2: "The provided authorization grant … or refresh
  token is invalid, expired, revoked, … or was issued to another client"):
  the refresh token is dead, and the client authorizes again. -/
  | reauthorize (description : Option String)
  /-- Anything else: surfaced, typed; the refresh token is not used again. -/
  | failed (f : Mcp.AuthorizationFailure)

/-- **The reading of a refresh's answer**: a token response only with `200`,
an error only with `400` or `401` (§5.2), and `invalid_grant` the one error
that sends the client back to the full flow.

The error's OPTIONAL `error_description` is read three ways by
`Oauth.TokenResponse.ofLookup`; here it is shown only in the log line, so a
malformed one is not shown (`OptionalMember.value?`) — a stated choice for a
diagnostic field, and the `error` code, not the description, decides the
verdict. -/
def refreshVerdict (status : Nat) : Except TokenResponseError TokenResponse → RefreshVerdict
  | .ok tr => if status == 200 then .renewed tr
              else .failed (.refreshUnanswered s!"HTTP {status} carrying a token response")
  | .error (.errorResponse e d _) =>
    let d := d.value?
    if status == 400 || status == 401 then
      if e == "invalid_grant" then .reauthorize d else .failed (.refreshRefused e d)
    else .failed (.refreshUnanswered s!"HTTP {status} carrying error {e}")
  | .error e => .failed (.refreshUnanswered s!"HTTP {status}: {repr e}")

/-- **The full flow again only on `invalid_grant`** (RFC 6749 §5.2): a
verdict to re-authorize comes from an error response naming exactly that. -/
theorem refreshVerdict_reauthorize {status : Nat} {x : Except TokenResponseError TokenResponse}
    {d : Option String} (h : refreshVerdict status x = .reauthorize d) :
    ∃ (d' u : Metadata.OptionalMember String),
      x = .error (.errorResponse "invalid_grant" d' u) ∧ d'.value? = d := by
  unfold refreshVerdict at h
  split at h
  · split at h <;> cases h
  · rename_i e d' u'
    split at h
    · split at h
      · rename_i he
        cases h
        simp only [beq_iff_eq] at he
        subst he
        exact ⟨d', u', rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- An implementation of the reading. -/
abbrev RefreshReader := Nat → Except TokenResponseError TokenResponse → RefreshVerdict

/-- **The property**: only `invalid_grant` sends the client back to the flow. -/
def FallsBackOnlyOnInvalidGrant (f : RefreshReader) : Prop :=
  ∀ st x d, f st x = .reauthorize d →
    ∃ (d' u : Metadata.OptionalMember String),
      x = .error (.errorResponse "invalid_grant" d' u) ∧ d'.value? = d

/-- **The plausible wrong reading**: any refused refresh re-authorizes — which
turns a misconfigured client (`invalid_client`) or a wider scope
(`invalid_scope`) into a consent screen the person cannot explain, and hides
the error. -/
def reauthorizeOnAnyError : RefreshReader := fun st x =>
  match x with
  | .error (.errorResponse _ d _) => .reauthorize d.value?
  | x => refreshVerdict st x

/-- **The fallback, with teeth**: the counter re-authorizes on `invalid_client`. -/
def fallbackSpec : Formality.Spec RefreshReader where
  prop := FallsBackOnlyOnInvalidGrant
  impl := refreshVerdict
  satisfies := fun _ _ _ h => refreshVerdict_reauthorize h
  counter := reauthorizeOnAnyError
  rejects := by
    intro h
    obtain ⟨d', u, hx, _⟩ := h 401 (.error (.errorResponse "invalid_client" .absent .absent)) none rfl
    simp at hx

/-- **The refresh request for a grant**: to the grant's token endpoint, as its
client, presenting the token and the scope the machine decided, for the
grant's resource (RFC 8707: in every token request — MCP). -/
def refreshRequestFor (g : Grant) (ask : AuthMachine.RefreshAsk) : TokenHttpRequest :=
  g.client.refreshAt g.tokenEndpoint ask.token ask.scope g.resource

/-- **A refresh goes to the token endpoint of the authorization server that
issued the grant** — the one its validated metadata named. -/
theorem refreshRequestFor_endpoint (g : Grant) (ask : AuthMachine.RefreshAsk) :
    (refreshRequestFor g ask).endpoint = g.tokenEndpoint ∧
      ∃ md : AsMetadata, md.issuer = g.issuer ∧ md.tokenEndpoint = (refreshRequestFor g ask).endpoint :=
  ⟨rfl, g.tokenEndpoint_of⟩

/-- **…presenting the machine's token, once, and asking exactly the machine's
scope** (which `AuthMachine.refresh_scope_granted` bounds by the granted). -/
theorem refreshRequestFor_wire (g : Grant) (ask : AuthMachine.RefreshAsk) :
    (refreshRequestFor g ask).request.params.filter (·.1 == "refresh_token") = [("refresh_token", ask.token.presented)] ∧
      (refreshRequestFor g ask).request.params.filter (·.1 == "scope")
        = if ask.scope.isEmpty then [] else [("scope", String.intercalate " " ask.scope)] :=
  ⟨ClientAuth.refresh_token_once .., ClientAuth.refresh_scope ..⟩

/-- **What a refresh came to.** -/
inductive Refreshed where
  /-- A new access token, in a grant with the same binding, and the refresh
  token the answer carried (`none`: not rotated). -/
  | renewed (o : Obtained)
  | reauthorize (description : Option String)
  | failed (f : Mcp.AuthorizationFailure)

/-- **Refresh** (RFC 6749 §6): send `refreshRequestFor g ask` as a peer's URL
(the metadata named it) and read the answer with `refreshVerdict`. The new
grant is the old one with the new access token, its granted scope
(`Discovery.grantedScopes`: the response's `scope`, else the scope asked)
and its expiry — the binding (issuer, resource, token endpoint, client)
carried over. -/
@[no_expose] def refresh (cfg : Config) (g : Grant) (ask : AuthMachine.RefreshAsk) : IO Refreshed := do
  match ← postToken cfg.peers (refreshRequestFor g ask) with
  | .error w => return .failed (.refreshUnanswered w)
  | .ok r =>
    match refreshVerdict r.status (readTokenResponse r.body) with
    | .renewed tr =>
      let now ← IO.monoMsNow
      return .renewed { grant := { g with scopes := grantedScopes ask.scope tr.scope, accessToken := tr.token
                                          expiresAt := expiryOf now tr.expiresIn }
                        refresh := tr.refreshToken.value? }
    | .reauthorize d => return .reauthorize d
    | .failed f => return .failed f

/-! ## User agents -/

/-- Headless: request the authorization URL and take the redirect it answers
with. For an authorization server that approves without a person (the
conformance suite's mock). The URL is the authorization server's endpoint, so
it is dialled as a peer's, under `addresses`. -/
def followRedirect (addresses : Fetch.AddressPolicy) : UserAgent where
  visit url := do
    match ← get (.peer addresses) url with
    | .error w => return .error w
    | .ok r =>
      if r.status / 100 == 3 then
        match r.header? "location" with
        | some l => return .ok l
        | none => return .error s!"HTTP {r.status} without Location"
      else return .error s!"authorization endpoint answered HTTP {r.status}, not a redirect"

/-- Interactive: print the URL, read the redirect URL back from stdin. -/
def promptUser : UserAgent where
  visit url := do
    IO.println s!"AUTHORIZE {url}"
    (← IO.getStdout).flush
    let line ← (← IO.getStdin).getLine
    let l := line.trimAscii.toString
    if l.isEmpty then return .error "no redirect URL entered" else return .ok l
  askClientId := some fun issuer => do
    IO.println s!"CLIENT_ID for {issuer} (no pre-registration, no metadata document it accepts, no dynamic registration):"
    (← IO.getStdout).flush
    let l := ((← (← IO.getStdin).getLine).trimAscii).toString
    if l.isEmpty then return .error "no client identifier entered" else return .ok l

end McpHttpClient.Auth
