-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import Oauth.SenderConstraint
public import Oauth.Rfc.Rfc6750
public import Oauth.Rfc.Rfc9728
public import Oauth.Identifier
public import AuthHeaders.Presentation

public section
@[expose] section

/-!
# `OauthRs.Bearer` — who is calling, when the caller is a PROGRAM

**This module is the role's rules, with no host and no framework**
(no web framework): the
endpoint, its challenges, the pure bearer decision (`admit`, `presented`,
`Endpoint.unstamped`), the judge over a signature check (`judgeBearer`) and
the RFC 9728 document, over the certificate's core module
(`Oauth.Rfc.Rfc9068.Core`) and a classified `Authorization` field
(`AuthHeaders.Authorization.Presentation`). The guard at the request's time,
the challenge as a framework refusal and the metadata route belong to a
framework layer above this package, as does the native guard.

A web app answers "who is calling" in two ways. For a browser it is a sign-in
flow and a session cookie. For a program — an agent, an MCP client, a script
holding an access token — it is this module: the `Authorization: Bearer`
credential, checked into a certificate, or the RFC 6750 challenge. The two
roles are different packages because they are different roles: a sign-in flow
names an ID-token validator, this does not.

A resource server is a ROLE a web app plays, not a protocol MCP owns: nothing
below mentions MCP, and a plain JSON route is protected by the same guard.

| the rule | here |
|---|---|
| RFC 9728: the resource publishes its metadata at the well-known path | `metadataRoute`, at `Endpoint.metadataPath` |
| RFC 9728 §5.1: a `401` names the metadata in `resource_metadata` | every refusal of `admit` (`admit_challenge_points`) |
| RFC 8707: the token was issued for THIS resource | `admit` over `VerifiedAccess.verify` (`audienceAdmitSpec`, with teeth) |
| RFC 6750 §3.1: a request without credentials gets no `error` code | `admit`'s `.absent` case |
| "Invalid or expired tokens MUST receive a HTTP 401" (MCP; RFC 6750 §3.1) | `admit_invalid_is_401` |
| the app never sees the bearer string | the certificate is `VerifiedAccess`, which has no token field |
| RFC 9068 §4: "MUST use the keys provided by the authorization server" | `verified` takes `AsKeys x.issuer` and verifies through `VerifiedAccess.verifyPublished`; another issuer's keys do not elaborate (`OauthRs.All`, `#guard_msgs`) |

## The canonical URI is the endpoint

The token's audience, the RFC 9728 document's `resource` and the route's
mount path are one string and functions of it (`Endpoint`). An endpoint whose
path, audience and published `resource` disagree has no representation.

## The web framework stays OAuth-free

A framework provides the generic mechanism — a declared `Authorization` read,
a pure guard, the refusal-before-handler theorems. This module instantiates
it for bearer tokens, as a session module instantiates it for cookies.
Nothing here is imported by the framework.
-/

open Oauth Oauth.AccessToken

namespace Oauth.ResourceServer

/-! ## The endpoint's identity -/

/-- **A scope set a protected resource may advertise**: one without
`offline_access` — MCP authorization, §refresh-tokens: "MCP Servers
(Protected Resources) SHOULD NOT include `offline_access` in
`WWW-Authenticate` scope or Protected Resource Metadata `scopes_supported`, as
refresh tokens are not a resource requirement". A refresh token is the
client's business with its AUTHORIZATION server; a resource that names the
scope invites every client to hold a long-lived credential the resource never
needed. A type, not a check at each use: `Endpoint.ofResource` refuses a
configured set naming it; any other construction carries the proof.

The set may be empty, and that is a gap, not a choice: MCP's "Scope
Selection Strategy" says a server SHOULD send `scope` in its 401, and two
resources may advertise none today (one whose authorization is RAR alone,
for instance). A non-empty set by type would change this type and reach every
such resource, outside this package; whether to require one is an open
question. -/
structure AdvertisedScopes where
  scopes : Oauth.ScopeSet
  noOfflineAccess : Oauth.offlineAccess ∉ scopes

/-- Advertise none. -/
instance : EmptyCollection AdvertisedScopes := ⟨⟨∅, Oauth.ScopeSet.not_mem_empty _⟩⟩

/-- The advertised scope tokens, as a challenge and a document carry them. -/
def AdvertisedScopes.strings (a : AdvertisedScopes) : List String := a.scopes.strings

/-- **No advertisement names `offline_access`**, as the strings sent. -/
theorem AdvertisedScopes.not_mem_strings (a : AdvertisedScopes) :
    Oauth.offlineAccess.val ∉ a.strings := by
  simp only [AdvertisedScopes.strings, Oauth.ScopeSet.strings, List.mem_map, not_exists, not_and]
  intro t ht hv
  exact a.noOfflineAccess (Oauth.ScopeToken.ext hv ▸ ht)

/-- The advertisement for a configured set, or `none` when it names
`offline_access`. -/
def AdvertisedScopes.ofScopeSet? (s : Oauth.ScopeSet) : Option AdvertisedScopes :=
  if h : Oauth.offlineAccess ∈ s then none else some ⟨s, h⟩

/-- A protected resource's identity: its resource identifier (RFC 8707,
RFC 9728), parsed — origin, path and metadata URL are functions of it. -/
structure Endpoint where
  /-- The canonical URI: the audience tokens must name, the `resource` the
  metadata publishes, and — by its path — where the endpoint is mounted. An
  `Oauth.ResourceIndicator` (absolute, no fragment, `https` or loopback `http`). -/
  resource : Oauth.ResourceIndicator
  /-- A route is mounted at a path; a query cannot be routed. RFC 8707 §2
  says a resource identifier "SHOULD NOT include a query component", and one
  this tree produces has none (strict in what we produce; a client in this
  tree still accepts a peer's, `Oauth.Identifier`). -/
  noQuery : resource.query = none
  /-- The scopes this endpoint's `401` challenge advertises (MCP authorization,
  "Scope Selection Strategy": servers SHOULD send `scope` in the 401 so a client
  asks for the minimal set and gains the rest by step-up). Required, no default:
  every resource states it, `∅` meaning "advertise none" (`AdvertisedScopes`
  says why that is still admitted). Never `offline_access`, by its type. A 403
  is unaffected — it names the operation's missing scopes
  (`McpHttp.refusalChallenge`). -/
  advertisedScopes : AdvertisedScopes

/-- `scheme://authority` of the resource. -/
def Endpoint.origin (e : Endpoint) : String := e.resource.origin

/-- The path of the resource (`""` for a root resource). -/
def Endpoint.path (e : Endpoint) : String := e.resource.path

/-- The resource identifier, as tokens and documents carry it. -/
def Endpoint.uri (e : Endpoint) : String := e.resource.toString

/-- **The endpoint for a resource identifier**: parsed by formality-rfc3986
(`Oauth.HttpsIdentifier.parse`), with no query, in MCP's canonical form
(lower-case scheme and host — the form an authorization server of this tree
records and puts in `aud`, `OauthAs.authorize_resource_canonical`), advertising
no `offline_access` (`AdvertisedScopes`). -/
def Endpoint.ofIdentifier (advertised : Oauth.ScopeSet) (r : Oauth.ResourceIndicator) : Except String Endpoint :=
  match h : r.query with
  | some _ => .error s!"{r}: a resource server's identifier has no query (RFC 8707 §2 SHOULD NOT; a route cannot be mounted at one)"
  | none =>
    if r.canonicalString = r.toString then
      match AdvertisedScopes.ofScopeSet? advertised with
      | none => .error s!"{r}: a protected resource does not advertise offline_access (MCP authorization §refresh-tokens SHOULD NOT: refresh tokens are not a resource requirement; a client asks its authorization server for one)"
      | some adv => .ok ⟨r, h, adv⟩
    else .error s!"{r}: a resource server's identifier is in canonical form, lower-case scheme and host (MCP); write {r.canonicalString}"

/-- **The endpoint for a resource identifier written as a string**: parsed
once (`Oauth.HttpsIdentifier.parse`), then `ofIdentifier`. A caller that holds
an identifier already — one built by `HttpsIdentifier.withPath`, say — uses
`ofIdentifier` and never re-reads a string. -/
def Endpoint.ofResource (advertised : Oauth.ScopeSet) (resource : String) : Except String Endpoint :=
  match Oauth.HttpsIdentifier.parse resource with
  | .error e => .error s!"{resource}: {e.describe}"
  | .ok r => Endpoint.ofIdentifier advertised r

def Endpoint.ofResource? (advertised : Oauth.ScopeSet) (resource : String) : Option Endpoint :=
  (Endpoint.ofResource advertised resource).toOption

/-- **An endpoint is the identifier it was made from**, in canonical form,
advertising the scopes it was given. -/
theorem Endpoint.ofResource_uri {a : Oauth.ScopeSet} {r : String} {e : Endpoint}
    (h : Endpoint.ofResource a r = .ok e) :
    e.uri = r ∧ e.resource.canonicalString = e.uri ∧ e.advertisedScopes.scopes = a := by
  unfold Endpoint.ofResource at h
  split at h
  · cases h
  · rename_i i hi
    unfold Endpoint.ofIdentifier at h
    split at h
    · cases h
    · split at h
      · rename_i hc
        split at h
        · cases h
        · rename_i adv hadv
          cases h
          refine ⟨Oauth.HttpsIdentifier.toString_parse hi, hc, ?_⟩
          unfold AdvertisedScopes.ofScopeSet? at hadv
          split at hadv
          · cases hadv
          · cases hadv; rfl
      · cases h

theorem Endpoint.ofResource?_uri {a : Oauth.ScopeSet} {r : String} {e : Endpoint}
    (h : Endpoint.ofResource? a r = some e) :
    e.uri = r ∧ e.resource.canonicalString = e.uri ∧ e.advertisedScopes.scopes = a := by
  unfold Endpoint.ofResource? at h
  cases hr : Endpoint.ofResource a r with
  | error => simp [hr, Except.toOption] at h
  | ok e' => simp [hr, Except.toOption] at h; subst h; exact Endpoint.ofResource_uri hr

/-- **A configured set naming `offline_access` refuses the endpoint** — a
deployment that lists it learns so at boot, with the reason, instead of
publishing it (MCP authorization §refresh-tokens). -/
theorem Endpoint.ofResource_offlineAccess {a : Oauth.ScopeSet} (r : String) (h : Oauth.offlineAccess ∈ a) :
    ∃ why, Endpoint.ofResource a r = .error why := by
  cases hr : Endpoint.ofResource a r with
  | error w => exact ⟨w, rfl⟩
  | ok e => exact absurd ((Endpoint.ofResource_uri hr).2.2 ▸ h) e.advertisedScopes.noOfflineAccess

/-- An endpoint written in code, checked by the kernel at elaboration
(`kernel_decide`: a refused literal — a malformed identifier, or an advertised
`offline_access` — fails fast, `Oauth.HttpsIdentifier.ofLiteral`). -/
def Endpoint.ofLiteral (resource : String) (advertised : Oauth.ScopeSet := ∅)
    (h : (Endpoint.ofResource advertised resource).toBool = true := by kernel_decide) : Endpoint :=
  match Endpoint.ofResource advertised resource, h with
  | .ok ep, _ => ep
  | .error _, h => absurd h (by simp [Except.toBool])

/-- Where the protected route is mounted: the resource's path (`/` for a root). -/
def Endpoint.mountPath (e : Endpoint) : String := if e.path.isEmpty then "/" else e.path

/-- RFC 9728 §3.1: the well-known suffix inserted between authority and path —
`Oauth.wellKnownPath`, the construction every client and server in the tree
uses. -/
def Endpoint.metadataPath (e : Endpoint) : String :=
  Oauth.wellKnownPath "oauth-protected-resource" e.path

/-- The absolute metadata URL — what `resource_metadata` names. -/
def Endpoint.metadataUrl (e : Endpoint) : String := e.origin ++ e.metadataPath

/-- **The URL a challenge points to is the one `Oauth.HttpsIdentifier.wellKnownUrl`
builds for the resource** — the construction a client uses to
find the same document without a challenge (MCP's well-known fallback). For
every endpoint: no hypothesis on a terminating `/`, which the construction
removes (a hypothesis on it would let a resource ending in `/` be served at a
path the client did not compute). -/
theorem Endpoint.metadataUrl_wellKnown (e : Endpoint) :
    e.resource.wellKnownUrl "oauth-protected-resource" = e.metadataUrl := by
  simp [Oauth.HttpsIdentifier.wellKnownUrl, Endpoint.metadataUrl, Endpoint.metadataPath, Endpoint.origin,
    Endpoint.path, e.noQuery, Oauth.HttpsIdentifier.queryPart]

/-! ## Admission: the token, checked, or the challenge -/

/-- The challenge for a refusal at this endpoint. -/
def Endpoint.challenge (e : Endpoint) (error : Option BearerError) (why : Option String) :
    BearerChallenge :=
  { resourceMetadata := some e.metadataUrl, scope := e.advertisedScopes.strings, error, errorDescription := why }

/-- **Every challenge the guard sends names the endpoint's advertised scopes**
— the 401 a client first sees carries them (MCP "Scope Selection Strategy"). -/
theorem Endpoint.challenge_scope (e : Endpoint) (error : Option BearerError) (why : Option String) :
    (e.challenge error why).scope = e.advertisedScopes.strings := rfl

/-- **No challenge the guard sends names `offline_access`** (MCP
authorization, §refresh-tokens: SHOULD NOT "include `offline_access` in
`WWW-Authenticate` scope"). For every endpoint, by its type. -/
theorem Endpoint.challenge_no_offlineAccess (e : Endpoint) (error : Option BearerError) (why : Option String) :
    Oauth.offlineAccess.val ∉ (e.challenge error why).scope :=
  e.advertisedScopes.not_mem_strings

/-- **The guard's decision**, pure: the request's `Authorization` field and the
instant, to a verified caller or the challenge to send. `verify` is the token
check — `VerifiedAccess.verify jwks x` in `verified`; a parameter so its wrong
versions can be exhibited (`audienceAdmitSpec`).

* no credential, or another scheme — one the route did not declare, `DPoP`
  at a guard that takes `Bearer` only (`Oauth.ResourceServer.DPoP` takes both), or one
  the parser does not know (`Digest`, `Negotiate`) — `401` with no
  `error` (RFC 6750 §3.1: a request that "lacks any authentication
  information (e.g., … attempted using an unsupported authentication method)"
  gets no error code; `LacksBearer`, `noErrorWithoutBearerSpec`);
* a malformed or repeated `Authorization` — `400 invalid_request`;
* a token that does not verify — `401 invalid_token`. -/
def admit {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) : AuthHeaders.Authorization.Presentation → Except BearerChallenge α
  | .present (.bearer t) =>
    match verify t.value now with
    | .ok a => .ok a
    | .error err => .error (e.challenge (some .invalidToken) (some err.describe))
  | .present (.basic _) | .present (.dpop _) | .undeclaredScheme _ | .absent | .invalid .unsupportedScheme =>
    .error (e.challenge none none)
  | .invalid _ => .error (e.challenge (some .invalidRequest) (some "malformed Authorization header"))
  | .repeated _ => .error (e.challenge (some .invalidRequest) (some "Authorization header sent more than once"))

/-- Whatever `admit` lets through came out of `verify` for the presented token. -/
theorem admit_ok {α : Type} {verify : String → Nat → Except AccessTokenError α} {e : Endpoint}
    {now : Nat} {f : AuthHeaders.Authorization.Presentation} {a : α} (h : admit verify e now f = .ok a) :
    ∃ t, f = .present (.bearer t) ∧ verify t.value now = .ok a := by
  unfold admit at h
  split at h
  · rename_i t
    split at h
    · rename_i a' ha; cases h; exact ⟨t, rfl, ha⟩
    · cases h
  all_goals cases h

/-- **Every refusal points at the metadata** (RFC 9728 §5.1, MCP's MUST). -/
theorem admit_challenge_points {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : admit verify e now f = .error c) : c.resourceMetadata = some e.metadataUrl := by
  unfold admit at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  all_goals (cases h; rfl)

/-- **An expired, forged or foreign token is a `401`** (RFC 6750 §3.1; MCP:
"Invalid or expired tokens MUST receive a HTTP 401 response"). -/
theorem admit_invalid_is_401 {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {t : AuthHeaders.Authorization.BearerToken} {err : AccessTokenError}
    (h : verify t.value now = .error err) :
    ∃ c, admit verify e now (.present (.bearer t)) = .error c ∧ c.status = 401 := by
  exact ⟨e.challenge (some .invalidToken) (some err.describe), by simp [admit, h], rfl⟩

/-- **No credential at all is a `401` with no error code** (RFC 6750 §3.1). -/
theorem admit_absent {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) : admit verify e now .absent = .error (e.challenge none none) := rfl

/-! ### RFC 6750 §2.1 and §3.1, on the guard's decision -/

/-- **§2.1: "Resource servers MUST support this method."** A bearer token in
the `Authorization` field that verifies is admitted, as what `verify` made of
it — the completeness half of `admit_ok`. -/
theorem admit_bearer_ok {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {t : AuthHeaders.Authorization.BearerToken} {a : α}
    (h : verify t.value now = .ok a) : admit verify e now (.present (.bearer t)) = .ok a := by
  simp [admit, h]

/-- **§3: a token that failed authentication gets the `error` attribute** —
`invalid_token`, with `error_description` saying why (§3: "SHOULD include the
\"error\" attribute"; "MAY include the \"error_description\" attribute"). -/
theorem admit_invalid_token {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {t : AuthHeaders.Authorization.BearerToken} {err : AccessTokenError}
    (h : verify t.value now = .error err) :
    admit verify e now (.present (.bearer t)) =
      .error (e.challenge (some .invalidToken) (some err.describe)) := by
  simp [admit, h]

/-- RFC 6750 §3.1's request that "lacks any authentication information (e.g.,
the client was unaware that authentication is necessary or attempted using an
unsupported authentication method)", for a guard that takes `Bearer`: no
`Authorization` field, or one under any other scheme — `Basic`, a scheme the
route did not declare, or a scheme the parser does not know at all. A field
that names `Bearer` but is malformed is not here: that is `invalid_request`. -/
def LacksBearer : AuthHeaders.Authorization.Presentation → Prop
  | .absent => True
  | .present (.basic _) => True
  | .present (.dpop _) => True
  | .undeclaredScheme _ => True
  | .invalid .unsupportedScheme => True
  | _ => False

/-- **§3.1: no error code for a request without bearer credentials.** -/
theorem admit_lacks {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) {f : AuthHeaders.Authorization.Presentation} (h : LacksBearer f) :
    admit verify e now f = .error (e.challenge none none) := by
  match f, h with
  | .absent, _ => rfl
  | .present (.basic _), _ => rfl
  | .present (.dpop _), _ => rfl
  | .undeclaredScheme _, _ => rfl
  | .invalid .unsupportedScheme, _ => rfl

/-- The property, over guards: a request lacking bearer credentials is refused
with a challenge that carries no `error`. -/
def NoErrorWithoutBearer (g : Endpoint → Nat → AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) : Prop :=
  ∀ e now f, LacksBearer f → ∃ c, g e now f = .error c ∧ c.error = none

/-- The guard of a naive implementation: an `Authorization` field the parser refuses is "malformed", so a
client offering `DPoP` or `Digest` got `400 invalid_request` — an error code
§3.1 says not to send, and a status an MCP client does not start
authorization on. -/
def admitUnsupportedIsMalformed (e : Endpoint) (now : Nat) : AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit
  | .invalid _ => .error (e.challenge (some .invalidRequest) (some "malformed Authorization header"))
  | f => admit (fun _ _ => .ok ()) e now f

/-- **§3.1's SHOULD NOT, with teeth.** The counter is the guard before the fix
(`admitUnsupportedIsMalformed`). TheoDD-comment-required: regression theorem
added — `noErrorWithoutBearerSpec`; reverting `admit`'s
`.invalid .unsupportedScheme` case breaks `admit_lacks` and with it
`satisfies` (checked). -/
def noErrorWithoutBearerSpec :
    Formality.Spec (Endpoint → Nat → AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) where
  prop := NoErrorWithoutBearer
  impl := admit (fun _ _ => .ok ())
  satisfies := fun e now _ h => ⟨_, admit_lacks _ e now h, rfl⟩
  counter := admitUnsupportedIsMalformed
  rejects := by
    intro h
    obtain ⟨c, hc, he⟩ := h (.ofLiteral "https://rs.example/mcp") 0
      (.invalid .unsupportedScheme) trivial
    simp only [admitUnsupportedIsMalformed, Except.error.injEq] at hc
    subst hc; cases he

/-- **§3.1: a malformed request is `400 invalid_request`** — an `Authorization`
field that does not parse under a known scheme, or more than one field. -/
theorem admit_malformed {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) {f : AuthHeaders.Authorization.Presentation}
    (h : (∃ err, f = .invalid err ∧ err ≠ .unsupportedScheme) ∨ ∃ n, f = .repeated n) :
    ∃ c, admit verify e now f = .error c ∧ c.error = some .invalidRequest ∧ c.status = 400 := by
  rcases h with ⟨err, rfl, hne⟩ | ⟨n, rfl⟩
  · cases err <;> first | exact absurd rfl hne | exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

/-- **§3: every challenge the guard sends has at least one auth-param** — it
names the metadata (`admit_challenge_points`). -/
theorem admit_challenge_params {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : admit verify e now f = .error c) : c.params ≠ [] :=
  BearerChallenge.params_ne_nil_of_resourceMetadata (admit_challenge_points h)

/-- **RFC 6749 §7.2: a failed resource access request informs the client of the
error, and the parameter is named `error`.** Every refusal of the guard is one
of two: it names no error at all — a request that carried no bearer credential
(RFC 6750 §3.1's SHOULD NOT, `admit_lacks`), where there is no token failure to
report — or it carries the code in the challenge's `error` parameter, under
that exact name. The client therefore always learns what the resource server
refused, by the parameter name the RFC fixes. -/
theorem admit_informs_error {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : admit verify e now f = .error c) :
    c.error = none ∨ ∃ err, c.error = some err ∧ ⟨"error".toList, Oauth.clean err.wire⟩ ∈ c.params := by
  unfold admit at h
  split at h
  · split at h
    · cases h
    · cases h
      exact Or.inr ⟨_, rfl, Oauth.BearerChallenge.params_error rfl⟩
  all_goals
    first
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr ⟨_, rfl, Oauth.BearerChallenge.params_error rfl⟩)

/-! ### The audience rule, on the guard's output, with teeth -/

/-- The property: whatever decode stage produced the claims, a caller the
guard admits holds a token naming this endpoint as its audience. -/
def AdmitsOnlyAudience (a : AudienceCheck) : Prop :=
  ∀ (decode : String → Except AccessTokenError Decoded) (x : Expected) (e : Endpoint) now f c,
    admit (verifyWith a decode x) e now f = .ok c → Oauth.Audience.ofResource x.resource ∈ c.aud

private def sampleEndpoint : Endpoint := .ofLiteral "https://rs.example/mcp"

theorem admit_audience : AdmitsOnlyAudience audienceContains := by
  intro decode x e now f c h
  obtain ⟨_, _, hv⟩ := admit_ok h
  exact (verifyWith_ok hv).1.1

private def sampleToken : AuthHeaders.Authorization.BearerToken := ⟨"t", by decide⟩

/-- **The audience MUST, on the endpoint's guard, with teeth.** The counter
admits any token the authorization server issued — a token minted for another
resource server, replayed here (the confused deputy RFC 8707 exists for). -/
def audienceAdmitSpec : Formality.Spec AudienceCheck where
  prop := AdmitsOnlyAudience
  impl := audienceContains
  satisfies := admit_audience
  counter := fun _ _ => true
  rejects := by
    intro h
    have := h (fun _ => .ok (sampleDecoded atJwtTyp "https://other.example/mcp")) sampleExpected
      sampleEndpoint 0 (.present (.bearer sampleToken))
      (sampleDecoded atJwtTyp "https://other.example/mcp").claims (by rfl)
    revert this; decide

/-! ## The instant a token is judged at: the request's, or none

A guard that took `nowOf : Env → Nat`, supplied by every application from a
field `now : Nat := 0` that a per-request `refresh` overwrote, would be unsafe.
The field needs its default so the boot environment can be built, and the
default is the Unix epoch: lose the `refresh` line and every token's `exp` is
in the future, so **every token is admitted, forever, silently**.

Instead the instant is the dispatcher's reading for the request
(a framework's `RequestTime`, carried in the request context). A `RequestTime`
has a private constructor and no default, so an application cannot hold one at
boot; a context the dispatcher did not stamp carries `none`, and the guard
answers `none` with a refusal (`admitAt_ok`, `unstampedSpec`). A wiring defect
is now loud and closed instead of silent and open.

TheoDD-comment-required: made unrepresentable — the guard's clock is
`Option RequestTime`, which no application can default; `nowOf : Env → Nat` is
gone from `verified` and `Admission.provide`, so the default-zero field cannot
be passed to them. Regression theorems `admitAt_ok` and `verified_unstamped`,
and `unstampedSpec` whose counter is the default-zero application clock
(each mutation observed failing). -/

/-- **The presented bearer token**, with `admit`'s refusals for every request
that does not present exactly one well-formed one — and no verification, so no
clock. `admit` is this, then `verify` (`presented_eq_admit`). -/
def presented (e : Endpoint) : AuthHeaders.Authorization.Presentation → Except BearerChallenge AuthHeaders.Authorization.BearerToken
  | .present (.bearer t) => .ok t
  | .present (.basic _) | .present (.dpop _) | .undeclaredScheme _ | .absent | .invalid .unsupportedScheme =>
    .error (e.challenge none none)
  | .invalid _ => .error (e.challenge (some .invalidRequest) (some "malformed Authorization header"))
  | .repeated _ => .error (e.challenge (some .invalidRequest) (some "Authorization header sent more than once"))

/-- `presented` refuses exactly what `admit` refuses before it consults
`verify`, at every instant: the two cannot drift. -/
theorem presented_eq_admit (e : Endpoint) (now : Nat) (f : AuthHeaders.Authorization.Presentation) :
    (presented e f).map (·.value) = admit (fun t _ => .ok t) e now f := by
  unfold presented admit
  split <;> rfl

/-- Why a presented token is refused when the request has no time: its
lifetime (`exp`, `nbf`, `iat`) cannot be checked. -/
def noRequestTime : String :=
  "the server took no reading of the clock for this request, so the token's lifetime cannot be checked"

/-- **The refusal for a request with no time.** The structural refusals are
`admit`'s (RFC 6750 §3.1 still holds: no credential, no `error` code —
`unstamped_lacks`); a presented token is `401 invalid_token` — "invalid for
other reasons", RFC 6750 §3.1 — because nothing it carries can be checked
against an instant that was not read. Never `.ok`, for any `α`. -/
def Endpoint.unstamped {α : Type} (e : Endpoint) (f : AuthHeaders.Authorization.Presentation) : Except BearerChallenge α :=
  (presented e f).bind fun _ => .error (e.challenge (some .invalidToken) (some noRequestTime))

theorem Endpoint.unstamped_ne_ok {α : Type} (e : Endpoint) (f : AuthHeaders.Authorization.Presentation) (a : α) :
    e.unstamped f ≠ .ok a := by
  unfold Endpoint.unstamped
  cases presented e f <;> simp [Except.bind]

/-- Every refusal of a request with no time points at the metadata (RFC 9728
§5.1), as `admit`'s do. -/
theorem Endpoint.unstamped_points {α : Type} {e : Endpoint} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : (e.unstamped f : Except BearerChallenge α) = .error c) : c.resourceMetadata = some e.metadataUrl := by
  unfold Endpoint.unstamped presented at h
  split at h <;> (simp [Except.bind] at h; subst h; rfl)

/-- **RFC 6750 §3.1, without a time**: a request lacking bearer credentials
still gets the challenge with no `error` code. -/
theorem Endpoint.unstamped_lacks {α : Type} (e : Endpoint) {f : AuthHeaders.Authorization.Presentation} (h : LacksBearer f) :
    (e.unstamped f : Except BearerChallenge α) = .error (e.challenge none none) := by
  match f, h with
  | .absent, _ => rfl
  | .present (.basic _), _ => rfl
  | .present (.dpop _), _ => rfl
  | .undeclaredScheme _, _ => rfl
  | .invalid .unsupportedScheme, _ => rfl


/-! ## The bearer guard's verdict on a verified JWT, wherever it was verified

`VerifiedAccess.verifyPublishedBearer` (the native host's check, `OauthOpenssl`) is
three steps: RFC 7515 §5.2 (`Jose.verify`, OpenSSL), RFC 9068's policy
(`VerifiedAccess.ofJwt`), and RFC 9449 §7.2's refusal of a DPoP-bound token
presented as a bearer token. Only the first evaluates a primitive.
`judgeBearer` is the other two, over the signature check's result however it
was produced — natively (`verifyPublishedBearer_judge`, a regression theorem
in the native host package), or by a crypto host through `Jose.verifyByPrim`
(a Worker's admission). So the policy a Worker applies is not a restatement
of the native one: it is the same function. -/

/-- **RFC 9068 §4 and RFC 9449 §7.2 on a signature check's result**: its
failure as an access-token error, the access-token policy at `now`, and a
token bound to a key (`cnf`) refused as a bearer token. -/
def judgeBearer {keys : Jose.JwkSet} (x : Expected) (r : Except Jose.JwtError (Jose.VerifiedJwt keys))
    (now : Nat) : Except AccessTokenError (VerifiedAccess keys x) :=
  match r with
  | .error e => .error (AccessTokenError.ofJwt e)
  | .ok vj => Oauth.SenderConstraint.refuseBound (fun v => v.claims.cnf) .boundToKey (VerifiedAccess.ofJwt x vj now)

/-- **What the judge admits carries no binding** (RFC 9449 §7.2) — SC-1,
`Oauth.SenderConstraint.refuseBound`, the one rule every bearer path runs. -/
theorem judgeBearer_unbound {keys : Jose.JwkSet} {x : Expected} {r : Except Jose.JwtError (Jose.VerifiedJwt keys)}
    {now : Nat} {v : VerifiedAccess keys x} (h : judgeBearer x r now = .ok v) : v.claims.cnf = none := by
  unfold judgeBearer at h
  split at h
  · cases h
  · exact (Oauth.SenderConstraint.refuseBound_ok h).2

/-- **The refusal a judged token is sent with** — `admit`'s, word for word:
`401 invalid_token`, the error's description. -/
def Endpoint.judgedChallenge (e : Endpoint) (err : AccessTokenError) : BearerChallenge :=
  e.challenge (some .invalidToken) (some err.describe)

/-- `admit` refuses a token its check refuses with `judgedChallenge`. -/
theorem admit_judged {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) (t : AuthHeaders.Authorization.BearerToken) (err : AccessTokenError) (h : verify t.value now = .error err) :
    admit verify e now (.present (.bearer t)) = .error (e.judgedChallenge err) := by
  simp [admit, h, Endpoint.judgedChallenge]

/-- A scope list with `offline_access` removed — what an endpoint's document
may say of the scopes it was handed (MCP authorization §refresh-tokens). -/
def withoutOfflineAccess (scopes : List String) : List String :=
  scopes.filter (· != Oauth.offlineAccess.val)

theorem not_mem_withoutOfflineAccess (scopes : List String) :
    Oauth.offlineAccess.val ∉ withoutOfflineAccess scopes := by
  simp [withoutOfflineAccess]

/-- …and nothing else is removed. -/
theorem mem_withoutOfflineAccess {s : String} {scopes : List String} (hs : s ≠ Oauth.offlineAccess.val) :
    s ∈ withoutOfflineAccess scopes ↔ s ∈ scopes := by
  simp [withoutOfflineAccess, hs]

/-- The RFC 9728 document for an endpoint: `resource` IS the endpoint's
canonical URI (§3.3), bearer tokens in the header only (MCP and RFC 9700:
not in the URI query string). `resourceName` is §2's RECOMMENDED display
name; an MCP server passes its `Implementation.title`, so the name a user sees
in the client and the one the metadata publishes are one value.

`authorizationServers` is an `Oauth.AuthorizationServers` — **non-empty by its
type**, so a protected resource whose document names no authorization server
has no inhabitant here (MCP authorization, "Authorization Server Location":
the document "MUST include the `authorization_servers` field containing at least
one authorization server"; 2026-11-28). Until then this argument was a `List`
with a defaulted `≠ []` proof, a rule every call site had to discharge; its
entries are `Oauth.Issuer`s (RFC 9728 §2: "authorization server issuer
identifiers, as defined in [RFC8414]"), read once by the caller, so the
document cannot name an issuer that is not one. `scopesSupported` is published
without `offline_access` (MCP §refresh-tokens SHOULD NOT; the same rule
`AdvertisedScopes` makes a type for the challenge): the list is the
caller's, so the producer filters it rather than refusing — this function is
total, and the scope is never one a resource needs. -/
def Endpoint.metadata (e : Endpoint) (resourceName : Option String)
    (authorizationServers : Oauth.AuthorizationServers)
    (authorizationDetailsTypes scopesSupported : List String) : ResourceMetadata :=
  { resource := e.resource, resourceName, authorizationServers, bearerMethods := ["header"]
  , authorizationDetailsTypes, scopesSupported := withoutOfflineAccess scopesSupported }

/-- **What every endpoint's published document says**, as a client reads it
(RFC 9728 §2, §3.2, §3.3): `resource` is the endpoint's identifier; bearer
tokens go in the header; `authorization_servers` is always published — the
list is non-empty by the producer's type — as the issuers' strings; the other
lists are published exactly when non-empty — an endpoint enforcing no RAR type
publishes no `authorization_details_types_supported` (F1); `scopes_supported`
is the given list without `offline_access`; `resource_name` exactly when
given. Over `ResourceMetadata.toJson`, the object the metadata route serves. -/
theorem Endpoint.metadata_published (e : Endpoint) (name : Option String)
    (servers : Oauth.AuthorizationServers) (types scopes : List String) :
    let j := (e.metadata name servers types scopes).toJson
    j.lookup "resource" = some (.str e.uri)
      ∧ j.lookup "resource_name" = name.map Jose.JsonValue.str
      ∧ j.lookup "bearer_methods_supported" = some (Oauth.Metadata.strArray ["header"])
      ∧ j.lookup "authorization_servers"
          = some (Oauth.Metadata.strArray servers.toStrings)
      ∧ j.lookup "authorization_details_types_supported"
          = (if types = [] then none else some (Oauth.Metadata.strArray types))
      ∧ j.lookup "scopes_supported"
          = (if withoutOfflineAccess scopes = [] then none
             else some (Oauth.Metadata.strArray (withoutOfflineAccess scopes))) := by
  have m := fun (n : String) (l : List String)
      (h : Oauth.Metadata.Member.strs n l ∈ (e.metadata name servers types scopes).members) =>
    ResourceMetadata.toJson_strs _ h
  refine ⟨ResourceMetadata.toJson_resource _, ResourceMetadata.toJson_resourceName _,
    (m "bearer_methods_supported" ["header"] (by simp [ResourceMetadata.members, Endpoint.metadata])).trans rfl,
    (m "authorization_servers" servers.toStrings
      (by simp [ResourceMetadata.members, Endpoint.metadata])).trans
      (by simp [servers.toStrings_ne_nil]),
    m "authorization_details_types_supported" types (by simp [ResourceMetadata.members, Endpoint.metadata]),
    m "scopes_supported" (withoutOfflineAccess scopes) (by simp [ResourceMetadata.members, Endpoint.metadata])⟩

/-- **Every endpoint's document names at least one authorization server**, on
the wire: the `authorization_servers` member is a non-empty array of the
issuers' strings. The non-emptiness is the producer's type's
(`Oauth.AuthorizationServers.toStrings_ne_nil`); this states the member, so a
producer that dropped it, or defaulted one when it had none, changes this
equation. MCP asd§authorization-server-location. -/
theorem Endpoint.metadata_servers (e : Endpoint) (name : Option String)
    (servers : Oauth.AuthorizationServers) (types scopes : List String) :
    ∃ l : List String, l ≠ [] ∧
      (e.metadata name servers types scopes).toJson.lookup "authorization_servers"
        = some (Oauth.Metadata.strArray l) :=
  ⟨servers.toStrings, servers.toStrings_ne_nil,
    (Endpoint.metadata_published e name servers types scopes).2.2.2.1⟩

/-- **No endpoint's document advertises `offline_access`**, whatever list
its caller hands it (MCP authorization §refresh-tokens: SHOULD NOT include it
in "Protected Resource Metadata `scopes_supported`"). With
`Endpoint.challenge_no_offlineAccess`, both places the rule names. -/
theorem Endpoint.metadata_no_offlineAccess (e : Endpoint) (name : Option String)
    (servers : Oauth.AuthorizationServers) (types scopes : List String) :
    Oauth.offlineAccess.val ∉ (e.metadata name servers types scopes).scopesSupported :=
  not_mem_withoutOfflineAccess scopes

/-- A document producer, as `Formality.Spec` quantifies over: the endpoint
and the caller's lists to the record served. -/
abbrev MetadataProducer :=
  Endpoint → Option String → Oauth.AuthorizationServers → (types scopes : List String) →
    ResourceMetadata

/-- The property: whatever the caller passes, the document names no
`offline_access`. -/
def NoOfflineAccessPublished (produce : MetadataProducer) : Prop :=
  ∀ e name servers types scopes, Oauth.offlineAccess.val ∉ (produce e name servers types scopes).scopesSupported

/-- A naive producer: the caller's list, published as
given — what a resource server that wants its clients to hold refresh tokens
would configure, and the mistake MCP's SHOULD NOT names. -/
def metadataPassingScopes : MetadataProducer := fun e name servers types scopes =>
  { resource := e.resource, resourceName := name, authorizationServers := servers
  , bearerMethods := ["header"], authorizationDetailsTypes := types, scopesSupported := scopes }

/-- **MCP §refresh-tokens on the document, with teeth.** TheoDD-comment-required:
regression theorem added — `noOfflineAccessSpec`; removing the filter from
`Endpoint.metadata` breaks `satisfies` (the counter is that producer). -/
def noOfflineAccessSpec : Formality.Spec MetadataProducer where
  prop := NoOfflineAccessPublished
  impl := fun e name servers types scopes => e.metadata name servers types scopes
  satisfies := fun e name servers types scopes => e.metadata_no_offlineAccess name servers types scopes
  counter := metadataPassingScopes
  rejects := fun h =>
    h (.ofLiteral "https://rs.example/mcp") none (.singleton (.ofLiteral "https://as.example")) [] [Oauth.offlineAccess.val]
      (List.mem_singleton_self _)


end Oauth.ResourceServer
