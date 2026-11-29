-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization
public import Url.Query
public import Oauth.ClientAccessToken
public import Oauth.ClientRefreshToken
public import Oauth.State
public import Jose.Json
public import Std.Http.Data.URI
public import Spec
public import Oauth.RedirectUri
public import Oauth.Identifier
public import Oauth.MetadataReader
public import Oauth.Extension
public import Oauth.Rfc.Rfc6749Abnf
public import Oauth.ClientSecretBasic
public meta import KernelDecide
import Std.Data.DTreeMap.Internal.Operations
-- `List.splitOn`'s body, which Init does not expose: the literal endpoints
-- below (`b2cEndpointUrl`, `collidingEndpointUrl`) are decided by kernel
-- reduction of `Url.existingParams`, which splits the query with it.
import all Init.Data.List.SplitOn.Basic

public section
@[expose] section

/-!
# The authorization-code flow as pure functions

Authorization-URL construction (RFC 6749 §4.1.1) and callback parsing
(§4.1.2 / §4.1.2.1), with no I/O. The HTTP redirect and the token-endpoint POST
belong to the framework this package is used from.

## Percent-encoding

A URL is built here, so encoding is our problem. `percentEncode` below encodes
everything outside RFC 3986's unreserved set. That is stricter than necessary
and deliberately so: an under-encoder is how a `&` inside a `state` value turns
into an extra parameter, and over-encoding is always safe.

## The OIDC residue in this module — stated, not yet separated

This package is OAuth 2.x and imports nothing from the OpenID Connect layer
above it. This module is
the relying party's login flow, and that flow still carries OpenID Connect's
parameters in OAuth's types: `AuthorizationRequest.nonce` and
`PendingLogin.nonce` (OIDC Core §3.1.2.1, §3.1.3.7 clause 11), the
`code id_token` / `id_token` response types and `redirectUriOkFor` (OIDC Core
§3, §3.1.2.1), `extractIdToken`, and `openid` in the scopes. Separating an OIDC
*authentication* request from an OAuth *authorization* request is a change to
the request type whose wire form `queryParams_url` proves and whose RFC 9700
derivation the sign-in layer states — a design, not a move — so it is a named
follow-up. Until then the rule is only that no
`Oidc.*` *code* is reachable from here (`#forbid_imports` in `Oauth.lean`).
-/

namespace Oauth

open Jose (JsonValue)

/-! ## Percent-encoding (RFC 3986 §2.1) -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n - 10)

/-! `percentEncode` is `Oauth.ClientSecretBasic`'s since 2026-11-13:
a resource server on a Worker form-encodes its client credentials with it,
and this module reaches the relying party's state store. Same name, same
definition. -/

/-- Decode a percent-encoded query-string value.

Delegates to `Url.percentDecode?` with `PlusMode.space`, so `+` decodes
to a space — correct here because a browser submitting the callback as a form
POST (`response_mode=form_post`) uses form encoding, and in a plain query string
a literal `+` arrives as `%2B`.

Returns `none` on a malformed escape, on bytes that are not valid UTF-8, and on
`%00` (`Url.text?`, RFC 3986 §7.3: a NUL *"should be rejected if the
application is not expecting to receive raw data"* — a credential is text).
Rejecting rather than repairing matters: a lenient decoder that drops a bad `%`
lets two encodings map to one string, and a `state` comparison could then be
bypassed.

**This is stricter than the implementation it replaced**, and the difference was
found by running both over the same inputs: the old decoder accepted a *raw
space*, which is not legal in a URI query. Fifteen of sixteen probe cases agreed;
that was the sixteenth. -/
def percentDecode (s : String) : Option String :=
  (Url.percentDecode? s.toUTF8 Url.isUnreserved .space).bind Url.text?

/-- How a client authenticates at the token endpoint (RFC 6749 §2.3, OIDC Core
§9).

**This is provider metadata, not a client preference.** A provider advertises
`token_endpoint_auth_methods_supported`, and sending the wrong one is rejected —
the OpenID conformance suite's `ExtractClientCredentialsFromBasicAuthorizationHeader`
fails a client that puts credentials in the body when the provider expects HTTP
Basic, with exactly that message.

Modelled as a type rather than a boolean so a third method (`private_key_jwt`,
`client_secret_jwt`) is an added constructor whose call sites the compiler finds,
rather than a second flag that some call site forgets to read. -/
inductive TokenEndpointAuth where
  /-- §2.3.1: id and secret in an `Authorization: Basic` header. The default a
  provider advertises when it advertises nothing, and what OIDC Core §9 names
  first. -/
  | clientSecretBasic
  /-- §2.3.1 also permits the body, "only if the client cannot use HTTP Basic".
  Widely accepted in practice. -/
  | clientSecretPost
  deriving DecidableEq, Repr

/-- Which flow to run (OIDC Core §3, RFC 6749 §3.1.1).

Modelled as a type rather than a string because the choice determines *where the
ID token arrives* and therefore which validation applies — and getting that wrong
is not a formatting error but a missing security check. In `code` the token comes
back over TLS from the token endpoint; in `codeIdToken` and `idToken` it arrives
in the redirect, where `c_hash`/`at_hash` are what bind it to the rest of the
response (OIDC Core 1.0 §3.3.2.11, in the OpenID Connect layer above this package).

A string would let a caller write `"code idtoken"` and get a runtime rejection
from the provider; a constructor cannot be misspelled. -/
inductive ResponseType where
  /-- Authorization code flow. The ID token never touches the browser. -/
  | code
  /-- Hybrid: a code *and* an ID token in the redirect. `c_hash` REQUIRED. -/
  | codeIdToken
  /-- Implicit: an ID token only, no code, no token-endpoint call. -/
  | idToken
  deriving DecidableEq, Repr

def ResponseType.render : ResponseType → String
  | .code => "code"
  | .codeIdToken => "code id_token"
  | .idToken => "id_token"

/-- Does this flow return the ID token in the redirect rather than from the
token endpoint? The question that decides whether the hash binding applies. -/
def ResponseType.tokenInRedirect : ResponseType → Bool
  | .code => false
  | .codeIdToken | .idToken => true

/-- Does this flow produce a code to exchange? -/
def ResponseType.hasCode : ResponseType → Bool
  | .code | .codeIdToken => true
  | .idToken => false

/-- **Exactly the flows that skip the token endpoint put the token in the
redirect.** Stated because the two properties are easy to conflate, and
conflating them means either checking `c_hash` where there is none or skipping
it where it is REQUIRED. -/
theorem tokenInRedirect_iff_not_code (rt : ResponseType) :
    rt.tokenInRedirect = true ↔ rt ≠ .code := by
  cases rt <;> simp [ResponseType.tokenInRedirect]

/-! ## Response modes: how the authorization response comes back

OAuth 2.0 Multiple Response Type Encoding Practices §2.1 defines the
`response_mode` request parameter and two modes, `query` and `fragment`; OAuth
2.0 Form Post Response Mode §2 defines a third, `form_post` (texts vendored in
`spec/`).

**Which mode a front-channel response uses decides whether it can reach this
client at all.** `code id_token` and `id_token` default to the fragment
(Multiple Response Types §3, §5; OIDC Core §3.2.2.5, §3.3.2.7), and a browser
never sends a fragment to a server. A relying party that serves no page to
relay it gets an answer nobody can receive from a front-channel request that
does not ask for `form_post`; this package therefore never builds one.

TheoDD-comment-required: made unrepresentable — `AuthorizationRequest` has no
mode field; its parameters derive `response_mode` from the response type
(`ResponseType.responseMode`), so a front-channel request without `form_post`
has no inhabitant. Pinned on the wire by `AuthorizationRequest.formPostSpec`,
whose counter is the builder that omitted the mode (checked: restoring it fails
`satisfies`). A provider that does not advertise `form_post` is refused before
the request exists (`OAuthConfig.startable`). The classification — widely
regarded best practice (RFC 9700 §4.2.4, §4.3.1), not a strengthening of
the standard. -/

/-- A response mode (Multiple Response Types §2.1, Form Post §2). -/
inductive ResponseMode where
  /-- Parameters in the redirect's query string. -/
  | query
  /-- Parameters in the redirect's fragment — which the browser keeps. -/
  | fragment
  /-- Parameters in an auto-submitted HTML form, POSTed to the redirect URI. -/
  | formPost
  deriving DecidableEq, Repr

/-- The `response_mode` value, as Multiple Response Types §2.1 and Form Post §2
spell it. Sent as is, like `S256`: a literal of ours, every character
unreserved (`ResponseMode.render_no_delims`). -/
def ResponseMode.render : ResponseMode → String
  | .query => "query"
  | .fragment => "fragment"
  | .formPost => "form_post"

/-- **The mode a provider uses when the request names none** — a fact of the
standards, not a choice of ours. `code`: query (Multiple Response Types §2.1;
RFC 6749 §4.1.2). `id_token`: fragment, "and the query encoding MUST NOT be
used" (§3). `code id_token`: the same (§5). -/
def ResponseType.defaultMode : ResponseType → ResponseMode
  | .code => .query
  | .codeIdToken | .idToken => .fragment

/-- **The mode this client asks for.** The default where the default reaches a
server (`code`: the query), and `form_post` wherever a token is in the
response — never the fragment, which would need a relay page. -/
def ResponseType.responseMode : ResponseType → ResponseMode
  | .code => .query
  | .codeIdToken | .idToken => .formPost

/-- **The `response_mode` parameter a request carries**: none when the mode is
the response type's default, since Multiple Response Types §2.1 makes naming
the default "NOT RECOMMENDED"; otherwise the mode. Derived, never chosen per
request — the reason this is a function of the response type alone. -/
def ResponseType.responseModeParams (rt : ResponseType) : List (String × String) :=
  if rt.responseMode = rt.defaultMode then []
  else [("response_mode", rt.responseMode.render)]

/-- **No response this client asks for comes back in the fragment** — the
property that declining a relay page rests on. -/
theorem ResponseType.responseMode_ne_fragment (rt : ResponseType) :
    rt.responseMode ≠ .fragment := by
  cases rt <;> simp [ResponseType.responseMode]

/-- **A response carrying a token is asked for by `form_post`.** -/
theorem ResponseType.responseMode_of_tokenInRedirect {rt : ResponseType}
    (h : rt.tokenInRedirect = true) : rt.responseMode = .formPost := by
  cases rt <;> simp_all [ResponseType.tokenInRedirect, ResponseType.responseMode]

/-- **What is asked for is a mode the standards allow for the response type**:
the query for `code`; for `id_token` and `code id_token` anything but the
query, which Multiple Response Types §3 and §5 say "MUST NOT be used". -/
theorem ResponseType.responseMode_allowed (rt : ResponseType) :
    rt.tokenInRedirect = true → rt.responseMode ≠ .query := by
  cases rt <;> simp [ResponseType.tokenInRedirect, ResponseType.responseMode]

/-- No rendered mode contains a query delimiter, so it can go on the wire
unencoded (`AuthorizationRequest.queryParams_url`). -/
theorem ResponseMode.render_no_delims (m : ResponseMode) :
    '&' ∉ m.render.toList ∧ '#' ∉ m.render.toList := by
  cases m <;> decide

/-- **The parameter, exactly**: `response_mode=form_post` for a response type
that puts a token in the redirect, nothing for `code`. -/
theorem ResponseType.responseModeParams_eq (rt : ResponseType) :
    rt.responseModeParams =
      if rt.tokenInRedirect then [("response_mode", "form_post")] else [] := by
  cases rt <;> simp [ResponseType.responseModeParams, ResponseType.responseMode,
    ResponseType.defaultMode, ResponseType.tokenInRedirect, ResponseMode.render]

/-- `response_modes_supported` when a provider's metadata omits it: RFC 8414
§2 ("If omitted, the default is `["query", "fragment"]`") and OpenID Connect
Discovery 1.0 §3 ("If omitted, the default for Dynamic OpenID Providers is
`["query", "fragment"]`"). **`form_post` is not in it**: a provider that does
not say it supports `form_post` does not. -/
def defaultResponseModesSupported : List String := ["query", "fragment"]

theorem form_post_not_default_supported :
    "form_post" ∉ defaultResponseModesSupported := by decide

/-- **Read `response_modes_supported` from provider metadata** (RFC 8414 §2,
OIDC Discovery 1.0 §3), with the default for an absent member. A member that is
present but not an array reads as absent, and an entry that is not a string is
skipped: in both cases the direction in which a malformed document cannot
*create* support it did not state — the reasoning `issParameterSupported`
(RFC 9207) applies to its own member. -/
def responseModesSupported (metadata : JsonValue) : List String :=
  match metadata.lookup "response_modes_supported" with
  | some (.arr items) => items.filterMap JsonValue.asString?
  | _ => defaultResponseModesSupported

/-- An absent member is the default, so it does not advertise `form_post`. -/
theorem responseModesSupported_absent (metadata : JsonValue)
    (h : metadata.lookup "response_modes_supported" = none) :
    "form_post" ∉ responseModesSupported metadata := by
  simp [responseModesSupported, h, defaultResponseModesSupported]

/-- A published list of strings is read back as published. -/
theorem responseModesSupported_strs (metadata : JsonValue) (l : List String)
    (h : metadata.lookup "response_modes_supported" = some (.arr (l.map .str))) :
    responseModesSupported metadata = l := by
  simp only [responseModesSupported, h, List.filterMap_map]
  clear h
  induction l with
  | nil => rfl
  | cons a t ih => simp [JsonValue.asString?] at ih ⊢; exact ih

/-- Is a redirect URI acceptable for this flow (OIDC Core §3.1.2.1)?

**A plaintext redirect is only survivable when nothing secret comes back through
it.** In the code flow the redirect carries an authorization code that is useless
without the client secret, so `http://localhost` is permitted for development. In
hybrid and implicit the ID token itself travels in the redirect — over the
network, in a URL, through the browser's history and any proxy on the path — so
`http` there hands the token to anyone watching.

The conformance suite enforces this and says so plainly:

> redirect_uri is one of the registered uris but uses http scheme which is not
> allowed when application_type is web and response type is not code

Encoded here rather than discovered per-deployment, because the rule is not
about *this* client: it follows from what the flow puts on the wire.

**Not consulted by any login (found 2026-11-10).** Nothing calls this
function: the rule in force is `OAuthConfig.startable`'s, which reads the
redirect URI as an `Oauth.RedirectUri` (`https`, or `http` to this machine) for
every flow, and so is stricter than this one for `code`. This one's `https`
requirement for a front-channel token is OIDC Core §3.2.2.1's (with its
native-client loopback exception) and is not yet applied at login — the OIDC
residue named in this module's header. Kept as the statement
`redirectUri_http_ok_for_code`, whose gap the type now closes. -/
def redirectUriOkFor (rt : ResponseType) (uri : String) : Bool :=
  if rt.tokenInRedirect then uri.startsWith "https://" else true

/-- The code flow accepts a plaintext redirect; the others do not. Both
directions, because a rule that only ever says "yes" is not a check. -/
theorem redirectUri_http_ok_for_code (uri : String) :
    redirectUriOkFor .code uri = true := rfl

/-- These two use `native_decide` rather than `decide`, and the reason is not
laziness: `String.startsWith` is `@[extern]` and has no kernel reduction, so
`decide` gets stuck on the instance rather than on anything about redirects.
They are the only compiler-trusted theorems in this package, and the axiom audit
caps the count so a third has to be deliberate. -/
theorem redirectUri_http_rejected_for_hybrid :
    redirectUriOkFor .codeIdToken "http://localhost:8099/callback" = false := by native_decide

theorem redirectUri_https_ok_for_hybrid :
    redirectUriOkFor .codeIdToken "https://app.example/callback" = true := by native_decide

/-- The request target of an absolute `http(s)://host[:port]/path?query` URL:
its path (`/` when empty) and its query, as written (RFC 9112 §3.2.1's
origin-form, `HttpsIdentifier.originForm`).

Needed because the HTTP client takes host and path separately while discovery
returns whole URLs — so a client that fetches discovery and then keeps using its
*configured* path is ignoring the document it just validated. That is not a
cosmetic inconsistency: the conformance suite's
`oidcc-client-test-discovery-jwks-uri-keys` fails it with "Got unexpected HTTP
call to jwks", because the client hit an endpoint the test did not publish.

Returns `none` for anything that is not an `http` or `https` absolute URI
(RFC 3986 §4.3: so no fragment) with an authority and no userinfo, rather
than guessing — a wrong path here means fetching keys from somewhere the
provider did not name.

**Read by formality-rfc3986 since 2026-11-11** (`urlPath?_target`). Until then
this split the string on `/` after the scheme, and RFC 6749 §3.2's "MUST be
retained" failed on two shapes of token endpoint: `https://as.example?tenant=a`
was requested as `/` (the query dropped), and `https://as.example?r=/a/b` as
`/a/b` (the query read as the path). A fragment was sent in the request target
(`/t#f`) and a userinfo silently dropped (RFC 9110 §4.2.4: a recipient SHOULD
treat it as an error).
TheoDD-comment-required: regression theorem added — `urlPath?_target` (the
target is the URL's own path and query, `originForm`) and the kernel-checked
`urlPath?_query_root` / `urlPath?_query_slash` on the two shapes; restoring the
splitter fails both (checked, `tool/mutations.sh` O14). -/
def urlPath? (url : String) : Option String :=
  match Rfc3986.AbsoluteUri.parse? url with
  | none => none
  | some u =>
    let sch := Rfc3986.Normalize.lowerString (u.toComponents.scheme.getD "")
    if (sch = "https" ∨ sch = "http") ∧ u.toComponents.authority.map (·.userinfo) = some none then
      some (HttpsIdentifier.originForm u.toComponents.path u.toComponents.query)
    else none

/-- An absolute URI is its scheme and authority, its path and its query, as
written (RFC 3986 §5.3 with no fragment, which §4.3's grammar has none of). -/
theorem absoluteUri_split (u : Rfc3986.AbsoluteUri) :
    u.toString = String.ofList (Rfc3986.schemePart u.toComponents.scheme ++
      Rfc3986.authorityPart u.toComponents.authority) ++ u.toComponents.path ++
        HttpsIdentifier.queryPart u.toComponents.query := by
  have hf := u.fragment_none
  simp only [Rfc3986.AbsoluteUri.toString, Rfc3986.Uri.toString, Rfc3986.UriReference.toString,
    Rfc3986.Components.recompose, Rfc3986.Components.toChars] at hf ⊢
  rw [hf]
  cases hq : u.toComponents.query <;>
    simp [Rfc3986.delimited, HttpsIdentifier.queryPart, String.ofList_append, String.append_assoc]

/-- **RFC 6749 §3.2 / RFC 9112 §3.2.1: the target is the URL's own path and
query.** Whatever `urlPath?` returns is `originForm` of the path and query
formality-rfc3986 read from the very URL — which is that URL's scheme and
authority, then that path, then that query: nothing dropped, nothing read
from another component, no fragment. -/
theorem urlPath?_target {url p : String} (h : urlPath? url = some p) :
    ∃ u : Rfc3986.AbsoluteUri, Rfc3986.AbsoluteUri.parse? url = some u
      ∧ url = String.ofList (Rfc3986.schemePart u.toComponents.scheme ++
          Rfc3986.authorityPart u.toComponents.authority) ++ u.toComponents.path ++
            HttpsIdentifier.queryPart u.toComponents.query
      ∧ p = HttpsIdentifier.originForm u.toComponents.path u.toComponents.query := by
  unfold urlPath? at h
  split at h
  · cases h
  · rename_i u hu
    dsimp only at h
    split at h
    · cases h
      exact ⟨u, hu, by rw [← absoluteUri_split, Rfc3986.AbsoluteUri.toString_parse? hu], rfl⟩
    · cases h

/-- **Regression: a query after an empty path is retained**, not dropped. -/
theorem urlPath?_query_root : urlPath? "https://as.example?tenant=a" = some "/?tenant=a" := by
  kernel_decide

/-- **Regression: a `/` in the query is the query's**, not the path's. -/
theorem urlPath?_query_slash : urlPath? "https://as.example?r=/a/b" = some "/?r=/a/b" := by
  kernel_decide

/-- A fragment is never sent: such a URL has no request target here. -/
theorem urlPath?_fragment : urlPath? "https://as.example/t#f" = none := by kernel_decide

/-- A userinfo is refused, not dropped (RFC 9110 §4.2.4). -/
theorem urlPath?_userinfo : urlPath? "https://u:p@as.example/t" = none := by kernel_decide

/-! ### Endpoints as host + port + path

`urlPath?` above answers half the question. The other half went missing for a
while, and the gap is worth recording because it is invisible against a
single-host provider and fatal against a real one.

A test provider may serve authorization, token, UserInfo and JWKS from one
host, so a client can carry a single `providerHost` and work perfectly. A
deployed provider need not:

```
authorization   login.idp.example
token           api.idp.example          <- different host
JWKS            keys.idp.example         <- different host again
UserInfo        profile.idp.example      <- and again
```

A client with one host field sends the token request — carrying the client
secret — to whichever host it happened to be configured with. That is the same
class of defect as the hardcoded `/jwks` path this module already documents: a
field that is right for the provider you tested against and wrong for the next
one.

`Endpoint` therefore carries host, port and path together, parsed from the one
URL the provider published, so the three cannot be assembled from different
sources. Parsing is `Std.Http.URI.parse?` rather than another hand-rolled URL
splitter — RFC 3986 authority parsing is exactly the thing not to write twice,
and the standard library's version is `sorry`-free (only its `ToString`
instances are not). -/

/-- Where one endpoint lives: the pieces an HTTP client needs, kept together so
they cannot be mixed between providers. -/
structure Endpoint where
  /-- Host from the URL's authority. -/
  host : String
  /-- Port, or `none` for the scheme default (443 for https). -/
  port : Option UInt16
  /-- The request target: path (with its leading `/`) and query, as written
  (`parseEndpoint?_path`). -/
  path : String
deriving Repr, DecidableEq, Inhabited

/-- Split an absolute URL into host, port and path.

`none` rather than a guess for anything without an authority, for the same
reason `urlPath?` returns `none`: a wrong host here means sending a client
secret somewhere the provider did not name.

A bare `host:` with no digits (`URI.Port.empty`) is rejected rather than treated
as the default — it is malformed, and reading it as "default port" is the kind
of lenient guess that makes two implementations disagree. -/
def parseEndpoint? (url : String) : Option Endpoint := do
  let uri ← Std.Http.URI.parse? url
  let auth ← uri.authority
  let host ← match auth.host with
    | .name n => some n
    | _ => none
  let port ← match auth.port with
    | .omitted => some none
    | .value n => some (some n)
    | .empty => none
  let path ← urlPath? url
  some { host, port, path }

/-- The port to dial: the explicit one, or 443. -/
def Endpoint.dialPort (e : Endpoint) : UInt16 := e.port.getD 443

/-- **The endpoint's request target is the URL's own path and query**
(`urlPath?_target`): RFC 6749 §3.2's query retained, for every endpoint this
parses. The host and port are `Std.Http.URI`'s reading of the same string —
two readers of one URL, each for its own components (the endpoint should
become an `HttpsIdentifier`, one reader). -/
theorem parseEndpoint?_path {url : String} {e : Endpoint} (h : parseEndpoint? url = some e) :
    urlPath? url = some e.path := by
  unfold parseEndpoint? at h
  cases hp : urlPath? url with
  | none =>
    simp [hp] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · split at h <;> cases h
    · cases h
  | some p =>
    simp [hp] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · split at h <;> cases h <;> rfl
    · cases h

/-- The OAuth client secret.

    A one-field structure deriving **no `Repr` and no `ToString`**, exactly like
    `OpenRouter.ApiKey` — `#eval`-ing one or interpolating it is a compile error
    rather than a disclosure. `grep -rn '\.secret'` enumerates every place the
    raw value is used, and there should be exactly one: the token request. -/
structure ClientSecret where
  secret : String
  -- NO deriving Repr, NO ToString. Deliberate.

/-- Static configuration for the relying party. -/
structure OAuthConfig where
  /-- The client identifier (RFC 6749 §2.2). Public — it appears in the authorization URL. -/
  clientId : String
  /-- The client secret (RFC 6749 §2.3.1). Never logged, never in a URL; used only to
      authenticate the token request. -/
  clientSecret : ClientSecret
  /-- Our callback URL, registered with the provider. RFC 9700 §2.1 requires the
      authorization server to match this **exactly**; we must send the identical
      string in both the authorization request and the token request.

      An `Oauth.RedirectUri` — absolute, no fragment (RFC 6749 §3.1.2), `https`
      or `http` to this machine (RFC 9700 §2.6) — since 2026-11-10, so a
      configuration that names any other redirect URI has no inhabitant: the
      string is read through `RedirectUri.parse` where the deployment builds
      its configuration (at boot), not at each login. Until then a `String`,
      checked by `OAuthConfig.startable` at every login start. -/
  redirectUri : RedirectUri
  -- **No endpoints here.** An endpoint is the SERVER's, so it is either
  -- configured beside its siblings or adopted from the server's discovery
  -- document, and both are the relying party's (the sign-in layer's provider
  -- configuration). A field here would make a client that discovers its
  -- provider name an authorization URL nothing reads; `startable` takes the
  -- endpoint as its argument, so a configuration has no endpoint to be inert.
  -- The rest of this structure is
  -- **what the client registered** — and the issuer, provider metadata that
  -- RFC 8414 §2's discovery (§4.3) holds every endpoint to.
  --
  -- A token endpoint or JWKS URI held here would be a second fact beside the
  -- one dialled: one endpoint, one value.
  -- The endpoint the argument names is an `Oauth.HttpsIdentifier` (so `https`,
  -- or `http` to a loopback host — OIDC Core §3.1.2's TLS MUST), an endpoint
  -- whose query is retained, and — per request — one
  -- whose query names none of the parameters the login will send: the
  -- always-sent names are refused where the endpoint is read
  -- (`AuthorizationEndpoint.ofIdentifier` over `requiredKeys`), the optional
  -- ones only for a login that sends them (`OAuthConfig.startable` over
  -- `sentNames`).
  /-- The provider's issuer identifier, for `iss` validation.

      An `Oauth.Issuer` — `https` with a host, or loopback `http`, and no query
      (RFC 8414 §2). A `String`
      would be checked nowhere: a deployment could be configured with an issuer that is
      not an issuer identifier, and every `iss` comparison then refused a
      conforming provider (fail-closed) while discovery had to take
      the fetched URL as a `String` to be comparable with it. The string is read
      through `Issuer.parse` where the deployment builds its configuration (at
      boot), not at each login.

      TheoDD-comment-required: made unrepresentable — `Oauth.Issuer`, so a
      configuration whose issuer is `idp.example` (no scheme), an
      `http://` issuer to another machine, or one with a query has no
      inhabitant; the value is read through `Issuer.parse` at the single place
      a deployment builds its configuration (a provider package's configuration,
      `Auth.Mock.provider`, `Rp.Settings`). No theorem: the defect was that a
      `String` could be one at all, and the type is what refuses it. -/
  issuer : Issuer
  /-- Scopes to request. `openid` is REQUIRED for OIDC (OIDC §3.1.2.1); `email`
      and `profile` are the usual standard scopes beyond it (OIDC Core §5.4). -/
  scopes : List String
  /-- How this provider expects the client to authenticate at the token
      endpoint. Provider metadata, not a client preference — see
      `TokenEndpointAuth`. -/
  tokenEndpointAuth : TokenEndpointAuth := .clientSecretBasic
  /-- Which flow to run. `code` unless the provider or the deployment needs
      the ID token in the redirect. -/
  responseType : ResponseType := .code
  /-- Whether this AS puts `iss` in its authorization responses (RFC 9207 §3,
      `authorization_response_iss_parameter_supported`). When `true`, a
      response WITHOUT `iss` is refused (`Oauth.checkIssParam_missing`, inside
      `Oauth.attributeResponse`); a response whose `iss` names another server
      is refused either way (`Oauth.checkIssParam_foreign`).

      Provider metadata, like `tokenEndpointAuth`: discovery sets it from the
      document (`Auth.ProviderConfig.withDiscovered` can only turn it on), and
      for a provider configured statically RFC 9207 §2.4 says the deployment
      decides ("clients MUST use deployment-specific ways (for example, a
      static configuration)"). The default is §3's own: "If omitted, the
      default value is false" — not a leniency of ours. -/
  issParameterSupported : Bool := false
  /-- The provider's `response_modes_supported` (RFC 8414 §2, OIDC Discovery
      1.0 §3), as published. Provider metadata like the two above: discovery
      replaces it with the document's (`Auth.ProviderConfig.withDiscovered`),
      and a provider configured statically states it or gets the standards'
      default for an absent member, `defaultResponseModesSupported` — which
      has no `form_post`. Read by `startable`: a request naming a mode the
      provider does not list is refused before it is built. -/
  responseModesSupported : List String := defaultResponseModesSupported

/-- Configuration for an arbitrary OpenID Provider, given the client's
registration there.

A provider package supplies the issuer and scopes for one provider. The
distinction matters for conformance testing: the OpenID Foundation suite stands
up its *own* provider at a per-test issuer URL, so nothing about the client may
assume one provider. Anything that did would pass against that provider and fail
certification.

**No endpoints** (2026-11-22): the provider's are configured or discovered
beside this (`Auth.ProviderConfig.source`), and `startable`/`beginLogin` take
the authorization endpoint as an argument. -/
def providerConfig (clientId : String) (clientSecret : ClientSecret)
    (redirectUri : RedirectUri) (issuer : Issuer)
    (scopes : List String := ["openid"]) : OAuthConfig :=
  { clientId, clientSecret, redirectUri, issuer, scopes }

/-! ## Building the authorization request -/

/-- Join query parameters, percent-encoding every value. -/
def buildQuery (params : List (String × String)) : String :=
  String.intercalate "&" (params.map fun (k, v) => s!"{percentEncode k}={percentEncode v}")

/-- **A token request** (RFC 6749 §4.1.3; RFC 7636 §4.5 and RFC 8707 §2.2 add
parameters): its form parameters and headers, together — client
authentication picks both at once (§2.3.1 forbids two methods in one request).

Both clients build one: the relying party (`Oauth.TokenRequest.ofConfig`) and
the resource client (`Oauth.PendingAuthorization.redeem`). It lives here,
beside RFC 6749's own request, rather than with the resource client's
(`Oauth.Rfc8707`), so the relying party's token request does not import the
resource client's names (`Oauth.ClientAuth` collided with an authorization
server's). -/
structure TokenRequest where
  params : List (String × String)
  headers : List (String × String)

/-- The form body. -/
def TokenRequest.body (t : TokenRequest) : String := buildQuery t.params

/-! ## The authorization endpoint (RFC 6749 §3.1, OIDC Core §3.1.2)

RFC 6749 §3.1: "The endpoint URI MAY include an
"application/x-www-form-urlencoded" formatted (per Appendix B) query component
([RFC3986] Section 3.4), which MUST be retained when adding additional query
parameters. The endpoint URI MUST NOT include a fragment component." OIDC
Discovery 1.0 §3 says the same of a discovered one: the URL "MAY contain port,
path, and query parameter components". Azure AD B2C is the common real shape:
`https://<tenant>.b2clogin.com/<tenant>/oauth2/v2.0/authorize?p=B2C_1_signin`,
the user flow named in the query.

A refusal of an endpoint with a query would exclude `?` by the type, so a
conforming provider of that shape could not be used — an
undeclared-in-effect refusal of a conforming peer. The query is therefore
**retained**: `AuthorizationEndpoint.withParams` adds the request's
parameters with `Url.appendParams`, which keeps the endpoint byte for byte as
a prefix (`withParams_retains`) and is read by a server as the endpoint's
parameters followed by the request's (`queryParams_withParams`).

### `https`, or this machine — the TLS rule in the type

OIDC Core §3.1.2: "The Authorization Endpoint MUST utilize TLS." An
authorization endpoint holds an `Oauth.HttpsIdentifier` — the same type as the
token, UserInfo, JWKS and metadata endpoints — so it is `https` with a host, or
`http` to a loopback host, and nothing else (`HttpsIdentifier.place_cases`).
Two of §3.1's own MUSTs follow from that one field rather than from checks: a
fragment has no reading as an `absolute-URI`, so the URL cannot carry one
(`HttpsIdentifier.toString_noHash`, `AuthorizationEndpoint.parse_fragment`),
and a plain `http://` endpoint to another host has no inhabitant
(`AuthorizationEndpoint.plainHttp_refused`, and `endpointSpec`'s counter — the
acceptor that was in force before this change).

Until 2026-11-22 the endpoint was a `String`
(`OAuthConfig.authorizationEndpoint`), checked only for `#` and for the
collision rule: a configuration or a document naming
`http://idp.example/…` put the authorization request — and the code
the resource server then trusts — in the clear for anyone on the path. It is
built from the identifier now (`AuthorizationEndpoint.ofIdentifier`), so the
TLS rule is not a check a caller can forget; a string becomes one only through
`AuthorizationEndpoint.parse`, where `HttpsIdentifier.parse` refuses.

### The collision rule, per request

§3.1 also says "Request and response parameters MUST NOT be included more than
once." If the endpoint's query already names a parameter **the request sends**
(`?client_id=…`, `?response_type=…`), the two MUSTs cannot both be met:
retaining it and adding ours sends it twice, and dropping or overriding the
endpoint's breaks retention. There is no conforming request on such an
endpoint, so that request is **refused**, with the name that collided
(`EndpointRefusal.collides`).

**Which names, and when, is a decision — and checking against every name
the request family could carry is too strict.** Against *every* name (the
family's `keys`), an endpoint presetting an **optional** parameter —
`?login_hint=…`, `?scope=…` for an MCP request with none,
`?response_mode=query` for a `code` request — would be refused for *every*
request, including the ones that would never send it, and that refuses a
conforming peer. The rule is the one the standard states, and it has two
halves:

* **Every request sends these.** `response_type`, `client_id`, `redirect_uri`,
  `scope`, `state`, `nonce`, `code_challenge`, `code_challenge_method` (the
  relying party) and `response_type`, `client_id`, `redirect_uri`, `state`,
  `code_challenge`, `code_challenge_method`, `resource` (the MCP client). An
  endpoint presetting one of them has **no conforming request**, so it is
  refused at configuration/discovery time — `AuthorizationEndpoint.ofIdentifier`
  over `requiredKeys`, before any secret is minted.
* **These depend on the request.** `login_hint` only when the caller has one,
  `response_mode` only when the response type puts a token in the redirect
  (`sentNames`); an MCP record's `scope`, `authorization_details`,
  `acr_values` and `max_age` only when the record carries them. They are
  checked against **that request's** names (`AuthorizationEndpoint.clashWith`),
  at the login/MCP step and still before any secret is minted. A preset the
  request does not send is retained, as §3.1 says — not a clash.

The check is a **proof field on the request** (`noClash`): a request whose
endpoint's query names one of its own parameters has no inhabitant, so the
wire theorems (`queryParams_url`, `nodup_url_iff`) stay about every request
and `withParams` stays total. `OAuthConfig.startable` is the relying party's
entry point; the MCP client checks before it builds its `PendingAuthorization`.

**Names are compared decoded.** A server reads `client%5Fid` as `client_id`
(`application/x-www-form-urlencoded`, WHATWG URL §5.1; RFC 6749 Appendix B), so
a raw comparison would let an over-encoded name through and the server would
read the parameter twice. The endpoint's names are decoded the way the media
type says — `+` is a space, then RFC 3986 §2.1 percent-decoding
(`formName?`) — and a name that does not decode strictly (`%zz`, `%u005F`,
a non-ASCII character) is refused (`EndpointRefusal.undecodableName`): it is
not `application/x-www-form-urlencoded` (§3.1 says the query is), and a
lenient server's reading of it (IIS decodes `%u005F` to `_`) is exactly the
parser differential a collision check must not depend on. Only names are
checked: a value is the provider's own, retained as published, and no reading
of it can make a parameter appear twice.

**Repeats inside the endpoint's own query are retained, not refused.** OAuth
2.1 §3.1 scopes the rule: "Request and response parameters *defined by this
specification* MUST NOT be included more than once" — and a name the request
sends is never among the endpoint's. What the wire carries twice is therefore
exactly what the endpoint itself carries twice
(`nodup_withParams_iff`, and `nodup_url_iff` for each client): the provider's
choice about its own parameters.

TheoDD-comment-required: made unrepresentable — a request is built only on an
`AuthorizationEndpoint requiredKeys`, whose `id` is an `HttpsIdentifier` (so
`https` or loopback `http`, and no fragment by the grammar) and whose other
field excludes every endpoint-query name that (decoded or raw) is one of the
names **every** request sends; a record additionally carries `noClash`, the
same exclusion for the names **this** request sends. So neither the fragment,
nor a plaintext-to-another-host endpoint, nor the doubled parameter (required
or optional) has an inhabitant. The refuse-a-query defect this replaced is
pinned by `AuthorizationEndpoint.readerSpec`, whose counter is that reader, and
the builder that would drop the query by `AuthorizationRequest.retainSpec`;
the family-wide over-refusal is pinned by `AuthorizationEndpoint.perRequestSpec`
(counter `familyWide`), rejected on an endpoint presetting `login_hint`, and
`OAuthConfig.startable_optional_preset` (mutations O63 and O64). The placement
rule the type rests on is pinned by `AuthorizationEndpoint.endpointSpec` and
`AuthorizationEndpoint.plainHttp_refused` (mutations O53 and O54). -/

/-- Every key an authorization request (this module's, the relying party's) can
carry. The *family*: `Ext.fresh` keeps an extension out of all of it, and
`params_shape` shows the request sends nothing outside it. What the endpoint
must not preset is narrower — `requiredKeys` at configuration time and
`sentNames` for one request (the per-request collision rule). -/
def AuthorizationRequest.keys : List String :=
  [ "response_type", "client_id", "redirect_uri", "scope", "state", "nonce"
  , "code_challenge", "code_challenge_method", "response_mode", "login_hint" ]

/-- **The names every request of this family sends**, whatever its shape: an
endpoint whose query already names one of them has no conforming request at
all, so it is refused where the endpoint is read. The rest of `keys`
(`response_mode`, `login_hint`) depends on the request and is checked against
`sentNames` (RFC 6749 §3.1). -/
def AuthorizationRequest.requiredKeys : List String :=
  [ "response_type", "client_id", "redirect_uri", "scope", "state", "nonce"
  , "code_challenge", "code_challenge_method" ]

/-- **The parameter names one request of this shape sends**: `requiredKeys`,
plus the optional ones this shape carries — `response_mode` when the response
type puts a token in the redirect, `login_hint` when the caller has one, and an
extension's owned names. The argument to the per-request collision check
(`AuthorizationEndpoint.clashWith`). -/
def AuthorizationRequest.sentNames (rt : ResponseType) (loginHint : Option String)
    (extra : Ext AuthorizationRequest.keys) : List String :=
  AuthorizationRequest.requiredKeys
    ++ (if rt.tokenInRedirect then ["response_mode"] else [])
    ++ (match loginHint with
        | some _ => ["login_hint"]
        | none => [])
    ++ extra.owned.map (·.wire)

/-- `requiredKeys` is a prefix of what any request sends. -/
theorem AuthorizationRequest.requiredKeys_subset_sentNames (rt : ResponseType)
    (loginHint : Option String) (extra : Ext AuthorizationRequest.keys) {k : String}
    (hk : k ∈ AuthorizationRequest.requiredKeys) :
    k ∈ AuthorizationRequest.sentNames rt loginHint extra := by
  unfold AuthorizationRequest.sentNames
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hk))

/-- **A parameter name as an `application/x-www-form-urlencoded` reader reads
it**: `+` is a space, then RFC 3986 §2.1 percent-decoding, strictly
(`Rfc3986.Percent.decode`: a malformed escape or a non-ASCII character is
`none`). The octets, not text: names are compared as octets. -/
def formName? (k : String) : Option (List UInt8) :=
  Rfc3986.Percent.decode (k.toList.map fun c => if c = '+' then ' ' else c)

/-- A key of ours as octets. Our keys are ASCII literals (`keys_plain`). -/
def asciiName (k : String) : List UInt8 := k.toList.map (·.toNat.toUInt8)

/-- Why a request cannot be built on an endpoint. -/
inductive EndpointRefusal where
  /-- Not an `Oauth.HttpsIdentifier`: not an RFC 3986 `absolute-URI` (so no
  scheme, or a fragment — §3.1's MUST NOT), or `http` to a host that is not
  this machine (OIDC Core §3.1.2's TLS MUST, `IdentifierRefusal.place`). -/
  | identifier (r : IdentifierRefusal)
  /-- The endpoint's query names (raw, or once decoded) a parameter the
  request sends: retaining both would send it twice (§3.1). -/
  | collides (name : String)
  /-- A name in the endpoint's query is not strictly percent-decodable ASCII:
  not `application/x-www-form-urlencoded`, and its meaning to a server cannot
  be decided.

  **Unreachable from a parsed endpoint since 2026-11-22** (`id :
  HttpsIdentifier`): RFC 3986 §3.4's `query` is `*( pchar / "/" / "?" )`, so a
  name it carries is a run of ASCII characters and `%XX` triplets, all of
  which `Rfc3986.Percent.decode` decodes — the `%u005F` differential is refused
  by `HttpsIdentifier.parse` (`.notAbsolute`) before any name is read. Stated,
  not proved: the lemma would read `Grammar.query`'s `Lang` down through
  `pchar`'s alternatives into `Percent.decode`, which is RFC 3986 §3.4 + §2.1
  as a case analysis rather than a fact this module's code decides. The arm
  stays because `paramRefusal` is total over *arbitrary* names
  (`paramRefusal_eq_none_iff`), which is what a caller of it reads. -/
  | undecodableName (name : String)
  deriving Repr, DecidableEq

def EndpointRefusal.describe : EndpointRefusal → String
  | .identifier r => r.describe
  | .collides n =>
    s!"the authorization endpoint's query already names {n}, which the request sends: \
      retaining both would send it twice (RFC 6749 §3.1)"
  | .undecodableName n =>
    s!"the authorization endpoint's query has a parameter name that is not \
      application/x-www-form-urlencoded: {n}"

instance : ToString EndpointRefusal := ⟨EndpointRefusal.describe⟩

/-- The verdict on one name of an endpoint's query, given the names a request
may add. -/
def paramRefusal (keys : List String) (k : String) : Option EndpointRefusal :=
  match formName? k with
  | none => some (.undecodableName k)
  | some n =>
    if keys.contains k || keys.any (fun r => asciiName r == n) then some (.collides k)
    else none

/-- **The specification of a retainable name**, independent of `paramRefusal`'s
control flow: it decodes, and neither it nor its decoding is a key. -/
def NameRetainable (keys : List String) (k : String) : Prop :=
  k ∉ keys ∧ ∃ n, formName? k = some n ∧ ∀ r ∈ keys, asciiName r ≠ n

theorem paramRefusal_eq_none_iff (keys : List String) (k : String) :
    paramRefusal keys k = none ↔ NameRetainable keys k := by
  unfold paramRefusal NameRetainable
  cases h : formName? k with
  | none => simp
  | some n =>
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · intro hr
      split at hr
      · cases hr
      · next hc =>
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq,
          not_or, not_exists, not_and] at hc
        exact ⟨hc.1, fun r hr he => hc.2 r hr he⟩
    · rintro ⟨hk, hn⟩
      split
      · next hc =>
        exfalso
        simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hc
        rcases hc with hc | ⟨r, hr, he⟩
        · exact hk hc
        · exact hn r hr he
      · rfl

/-- **An endpoint a request of the family `keys` can be built on**
(RFC 6749 §3.1, OIDC Core §3.1.2): an `Oauth.HttpsIdentifier` — an RFC 3986
`absolute-URI`, so no fragment, `https` with a host or `http` to a loopback
host — whose query is retained, and every name it already carries retainable.
A query is allowed, and kept. -/
structure AuthorizationEndpoint (keys : List String) where
  /-- Where the browser is sent: `https`, or `http` to this machine. -/
  id : HttpsIdentifier
  retainable : ∀ kv ∈ Url.existingParams id.toString, paramRefusal keys kv.1 = none

/-- **The endpoint's URL**, as configured or discovered, byte for byte — RFC
3986 §5.3's recomposition of the identifier parsed, which is the string parsed
(`HttpsIdentifier.toString_parse`). -/
def AuthorizationEndpoint.url {keys : List String} (e : AuthorizationEndpoint keys) : String :=
  e.id.toString

/-- **The specification `parse` is checked against**: what RFC 6749 §3.1 and
OIDC Core §3.1.2 let a request be built on, given the names it adds — an
`Oauth.HttpsIdentifier` (so `https` or loopback `http`, no fragment) whose query
names nothing of the request's. -/
def AuthorizationEndpoint.Conforming (keys : List String) (s : String) : Prop :=
  (∃ i : HttpsIdentifier, HttpsIdentifier.parse s = .ok i) ∧
    ∀ kv ∈ Url.existingParams s, NameRetainable keys kv.1

/-- **An endpoint from an identifier**: the collision rule (§3.1) is the only
question left — the identifier carries the rest (no fragment, by RFC 3986
§4.3's grammar; `https` or loopback `http`, by its `place`; absolute, by its
type). -/
def AuthorizationEndpoint.ofIdentifier (keys : List String) (i : HttpsIdentifier) :
    Except EndpointRefusal (AuthorizationEndpoint keys) :=
  match hf : (Url.existingParams i.toString).findSome? (fun kv => paramRefusal keys kv.1) with
  | some r => .error r
  | none => .ok ⟨i, fun kv hkv => List.findSome?_eq_none_iff.mp hf kv hkv⟩

/-- Read an endpoint from a string: as an `Oauth.HttpsIdentifier`
(`HttpsIdentifier.parse`, so a non-`https`, non-loopback one is refused), then
by the collision rule. Refused with the reason, never repaired. -/
def AuthorizationEndpoint.parse (keys : List String) (s : String) :
    Except EndpointRefusal (AuthorizationEndpoint keys) :=
  match _hi : HttpsIdentifier.parse s with
  | .error r => .error (.identifier r)
  | .ok i => AuthorizationEndpoint.ofIdentifier keys i

/-- `parse`, as an `Option`. -/
def AuthorizationEndpoint.ofString? (keys : List String) (s : String) :
    Option (AuthorizationEndpoint keys) :=
  (AuthorizationEndpoint.parse keys s).toOption

/-- The parameters the endpoint's query already carries, as a server reads them
(`Url.existingParams`). -/
def AuthorizationEndpoint.params {keys : List String} (e : AuthorizationEndpoint keys) :
    List (String × String) :=
  Url.existingParams e.url

/-- **The URL a request with parameters `ps` is sent to**: the endpoint,
retained, with `ps` added (`Url.appendParams`). -/
def AuthorizationEndpoint.withParams {keys : List String} (e : AuthorizationEndpoint keys)
    (ps : List (String × String)) : String :=
  Url.appendParams e.url ps

namespace AuthorizationEndpoint

variable {keys : List String}

/-- **What `ofIdentifier` accepts leaves its identifier alone**, and demands
the collision rule of it. -/
theorem ofIdentifier_ok {i : HttpsIdentifier} {e : AuthorizationEndpoint keys}
    (h : ofIdentifier keys i = .ok e) :
    e.id = i ∧ ∀ kv ∈ Url.existingParams i.toString, paramRefusal keys kv.1 = none := by
  unfold ofIdentifier at h
  split at h
  · cases h
  · next hf =>
    cases h
    exact ⟨rfl, fun kv hkv => List.findSome?_eq_none_iff.mp hf kv hkv⟩

/-- **`ofIdentifier` accepts exactly the identifiers whose query names nothing
the request sends** — the collision rule as a specification over identifiers. -/
theorem ofIdentifier_ok_iff (i : HttpsIdentifier) :
    (∃ e, ofIdentifier keys i = .ok e) ↔
      ∀ kv ∈ Url.existingParams i.toString, NameRetainable keys kv.1 := by
  constructor
  · rintro ⟨e, h⟩ kv hkv
    exact (paramRefusal_eq_none_iff keys kv.1).mp ((ofIdentifier_ok h).2 kv hkv)
  · intro hn
    unfold ofIdentifier
    split
    · next r hf =>
      exfalso
      obtain ⟨kv, hkv, hr⟩ := List.exists_of_findSome?_eq_some hf
      rw [(paramRefusal_eq_none_iff keys kv.1).mpr (hn kv hkv)] at hr
      cases hr
    · exact ⟨_, rfl⟩

/-- **The per-request collision check**: does the endpoint's query name any of
`names`? `none` exactly when it does not — the specification is
`paramRefusal`. This is what `startable` and the MCP client ask with the names
the request they are about to build will send (`sentNames`), not the family's
`keys` (RFC 6749 §3.1). -/
def clashWith {keys : List String}
    (e : AuthorizationEndpoint keys) (names : List String) : Option EndpointRefusal :=
  e.params.findSome? fun kv => paramRefusal names kv.1

/-- **`clashWith` accepts exactly the endpoints whose query names none of
`names`** — the per-request collision rule as a specification. -/
theorem clashWith_none_iff {keys : List String}
    (e : AuthorizationEndpoint keys) (names : List String) :
    e.clashWith names = none ↔ ∀ kv ∈ e.params, paramRefusal names kv.1 = none := by
  unfold clashWith
  exact List.findSome?_eq_none_iff

/-- **The admission, over an identifier**: what `ofIdentifier` decides, as a
`Bool` — the request builder's question, stated so a `Spec` can be about it. -/
def admits? (names : List String) (i : HttpsIdentifier) : Bool :=
  (ofIdentifier names i).isOk

/-- **`admits?` is `ofIdentifier`'s verdict**, by definition. -/
theorem ofIdentifier_isOk (names : List String) (i : HttpsIdentifier) :
    (ofIdentifier names i).isOk = admits? names i := rfl

/-- `admits?` says yes exactly when `ofIdentifier` yields an endpoint. -/
theorem admits?_eq_true_iff_exists (names : List String) (i : HttpsIdentifier) :
    admits? names i = true ↔ ∃ e, ofIdentifier names i = .ok e := by
  unfold admits?
  cases h : ofIdentifier names i with
  | error r => simp [Except.toBool]
  | ok e => simp [Except.toBool]

/-- **`admits?` is the collision rule** (`paramRefusal`): true exactly when the
endpoint's query names none of `names`. -/
theorem admits?_iff (names : List String) (i : HttpsIdentifier) :
    admits? names i = true ↔
      ∀ kv ∈ Url.existingParams i.toString, paramRefusal names kv.1 = none := by
  rw [admits?_eq_true_iff_exists, ofIdentifier_ok_iff]
  constructor
  · intro h kv hkv
    exact (paramRefusal_eq_none_iff names kv.1).mpr (h kv hkv)
  · intro h kv hkv
    exact (paramRefusal_eq_none_iff names kv.1).mp (h kv hkv)

/-- **What `parse` accepts is the string, unchanged** — the endpoint's URL is
the identifier's recomposition, which is the string parsed
(`HttpsIdentifier.toString_parse`). -/
theorem parse_url {s : String} {e : AuthorizationEndpoint keys} (h : parse keys s = .ok e) :
    e.url = s := by
  unfold parse at h
  split at h
  · cases h
  · next i hi =>
    show e.id.toString = s
    rw [(ofIdentifier_ok h).1, HttpsIdentifier.toString_parse hi]

/-- **`parse` accepts exactly the conforming endpoints.** -/
theorem parse_ok_iff (s : String) :
    (∃ e, parse keys s = .ok e) ↔ Conforming keys s := by
  unfold parse Conforming
  constructor
  · rintro ⟨e, he⟩
    split at he
    · cases he
    · next i hi =>
      refine ⟨⟨i, hi⟩, fun kv hkv => ?_⟩
      refine (ofIdentifier_ok_iff i).mp ⟨e, he⟩ kv ?_
      simpa [HttpsIdentifier.toString_parse hi] using hkv
  · rintro ⟨⟨i, hi⟩, hn⟩
    have hret : ∀ kv ∈ Url.existingParams i.toString, NameRetainable keys kv.1 := fun kv hkv =>
      hn kv (by simpa [HttpsIdentifier.toString_parse hi] using hkv)
    obtain ⟨e, he⟩ := (ofIdentifier_ok_iff i).mpr hret
    refine ⟨e, ?_⟩
    split
    · next r hr => rw [hi] at hr; cases hr
    · next j hj => rw [hi] at hj; cases hj; exact he

/-- **A fragment is refused** (RFC 6749 §3.1, MUST NOT): an authorization
endpoint is an RFC 3986 `absolute-URI`, which has no `#` anywhere
(`HttpsIdentifier.toString_noHash`), so a string carrying one has no reading as
an endpoint — whatever else it would have passed. -/
theorem parse_fragment {s : String} (h : '#' ∈ s.toList) (e : AuthorizationEndpoint keys) :
    parse keys s ≠ .ok e := by
  intro hp
  have hu : e.url = s := parse_url hp
  rw [← hu] at h
  exact HttpsIdentifier.toString_noHash e.id h

/-- **An identifier with no query is accepted**: an endpoint with no query of
its own has no name to collide with the request's, so a bare configuration
stays usable. -/
theorem parse_of_noQuery {s : String} {i : HttpsIdentifier}
    (hi : HttpsIdentifier.parse s = .ok i) (hq : '?' ∉ s.toList) :
    ∃ e, parse keys s = .ok e :=
  (parse_ok_iff s).mpr ⟨⟨i, hi⟩, by rw [Url.existingParams_of_bare s hq]; simp⟩

theorem ofString?_eq_some {s : String} {e : AuthorizationEndpoint keys} :
    ofString? keys s = some e ↔ parse keys s = .ok e := by
  unfold ofString?
  cases parse keys s <;> simp [Except.toOption]

/-- **Raw names**: none of the endpoint's parameters is spelled as a key. -/
theorem params_not_keys (e : AuthorizationEndpoint keys) :
    ∀ kv ∈ e.params, kv.1 ∉ keys :=
  fun kv hkv => ((paramRefusal_eq_none_iff keys kv.1).mp (e.retainable kv hkv)).1

/-- **Decoded names**: none of the endpoint's parameters decodes to a key —
`client%5Fid` is not a way around the collision rule. -/
theorem params_names_not_keys (e : AuthorizationEndpoint keys) :
    ∀ kv ∈ e.params, ∃ n, formName? kv.1 = some n ∧ ∀ r ∈ keys, asciiName r ≠ n :=
  fun kv hkv => ((paramRefusal_eq_none_iff keys kv.1).mp (e.retainable kv hkv)).2

/-- **The endpoint is retained byte for byte** (§3.1, "MUST be retained"): it
is a prefix of every URL built on it. -/
theorem withParams_retains (e : AuthorizationEndpoint keys) (ps : List (String × String)) :
    ∃ t, e.withParams ps = e.url ++ t :=
  Url.appendParams_retains e.url ps

/-- **What the server reads**: the endpoint's parameters, in order, then the
request's, in order. -/
theorem queryParams_withParams (e : AuthorizationEndpoint keys) (ps : List (String × String))
    (hne : ps ≠ [])
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) :
    Url.queryParams (e.withParams ps) = e.params ++ ps :=
  Url.queryParams_appendParams e.url ps hne (HttpsIdentifier.toString_noHash e.id) hk hv

/-- **A key's occurrences on the wire are the request's own**: the endpoint
contributes none. -/
theorem filter_withParams (e : AuthorizationEndpoint keys) (ps : List (String × String))
    (hne : ps ≠ [])
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList)
    {k : String} (hkey : k ∈ keys) :
    (Url.queryParams (e.withParams ps)).filter (·.1 == k) = ps.filter (·.1 == k) := by
  rw [e.queryParams_withParams ps hne hk hv, List.filter_append]
  have : e.params.filter (·.1 == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv he
    simp only [beq_iff_eq] at he
    exact e.params_not_keys kv hkv (he ▸ hkey)
  rw [this, List.nil_append]

/-- **No parameter appears twice, unless the endpoint itself repeats one**
(§3.1): for a request whose own names are distinct and never spell one of the
endpoint's (the disjointness `keys` gave before extensions), the names on the
wire are distinct exactly when the endpoint's own are.

Stated over the disjointness rather than over `∈ keys` since 2026-11-22: an *extension's* parameters are not `∈ keys` — `Ext.fresh`
says they are not — and they are equally never the endpoint's, so the same
proof goes through. `nodup_withParams_iff` is the `∈ keys` instance. -/
theorem nodup_withParams_iff_of_not_mem (e : AuthorizationEndpoint keys)
    (ps : List (String × String))
    (hne : ps ≠ [])
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList)
    (hdisj : ∀ a ∈ ps.map (·.1), a ∉ e.params.map (·.1))
    (hnd : (ps.map (·.1)).Nodup) :
    ((Url.queryParams (e.withParams ps)).map (·.1)).Nodup ↔ (e.params.map (·.1)).Nodup := by
  rw [e.queryParams_withParams ps hne hk hv, List.map_append, List.nodup_append]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, hnd, ?_⟩
    intro a ha b hb hab
    exact hdisj b hb (hab ▸ ha)

/-- **No parameter appears twice, unless the endpoint itself repeats one**
(§3.1): for a request whose names are distinct keys, the names on the wire are
distinct exactly when the endpoint's own are. -/
theorem nodup_withParams_iff (e : AuthorizationEndpoint keys) (ps : List (String × String))
    (hne : ps ≠ [])
    (hk : ∀ kv ∈ ps, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    (hv : ∀ kv ∈ ps, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList)
    (hkeys : ∀ kv ∈ ps, kv.1 ∈ keys) (hnd : (ps.map (·.1)).Nodup) :
    ((Url.queryParams (e.withParams ps)).map (·.1)).Nodup ↔ (e.params.map (·.1)).Nodup :=
  e.nodup_withParams_iff_of_not_mem ps hne hk hv (fun a ha hmem => by
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨kv', hkv', heq⟩ := List.mem_map.mp hmem
    exact e.params_not_keys kv' hkv' (heq.symm ▸ hkeys kv hkv)) hnd

end AuthorizationEndpoint

/--
**An authorization request, as a value** (RFC 6749 §4.1.1 + OIDC §3.1.2.1 +
RFC 7636 §4.3).

It used to exist only as the `String` `authorizationUrl` returned. As a string
it was unobservable to anything downstream: the `/login` route carried it in its
output, so a theorem about "every redirect `/login` sends carries PKCE" would
have had to quantify over an arbitrary string. As a value, the route carries
*this*, its envelope renders it with `url`, and `queryParams_url` says what any
server reading the result sees — for every request, not for the ones a test
built. That is what lets the sign-in layer's RFC 9700 clauses be stated over
the wire and still be provable.

| parameter | source |
|---|---|
| `response_type` | RFC 6749 §4.1.1 — REQUIRED |
| `client_id` | RFC 6749 §4.1.1 — REQUIRED |
| `redirect_uri` | RFC 6749 §4.1.1; RFC 9700 §2.1 wants it sent and exactly matched |
| `scope` | must contain `openid` (OIDC §3.1.2.1) |
| `state` | RFC 6749 §10.12 — CSRF defence |
| `nonce` | OIDC §3.1.2.1 — bound into the ID token, checked at §3.1.3.7 clause 11 |
| `code_challenge` | RFC 7636 §4.3 |
| `code_challenge_method=S256` | RFC 7636 §4.3; RFC 9700 §2.1.1. **Not a field**: there is no way to ask for `plain` |
| `response_mode=form_post` | Form Post §2, when the response type puts a token in the redirect. **Not a field**: derived from `responseType` (`ResponseType.responseModeParams`) |
| `login_hint` | OIDC §3.1.2.1, when the caller has one |

The method being absent from the structure is the point of that row: a
request whose challenge method is not S256 has no representation. The response
mode is absent for the same reason: a `code id_token` or `id_token` request
whose answer would come back in the fragment has no representation either
(`formPostSpec`).
-/
structure AuthorizationRequest where
  /-- Retained, query and all (RFC 6749 §3.1), naming none of the names every
  request of this family sends (`requiredKeys`; checked where the endpoint is
  read). The names **this** request sends are `noClash`. -/
  endpoint : AuthorizationEndpoint AuthorizationRequest.requiredKeys
  responseType : ResponseType
  clientId : String
  /-- RFC 6749 §3.1.2 by type: absolute, no fragment, `https` or loopback
  `http` (`RedirectUri.absolute`, `RedirectUri.httpsOrLoopback`). A `String`
  until 2026-11-10. -/
  redirectUri : RedirectUri
  scopes : List String
  state : StateToken
  /-- OIDC Core §3.1.2.1, always sent: an `OidcNonce`, the login's own
  (`AuthorizationRequest.of`). A `String` until 2026-11-14. -/
  nonce : OidcNonce
  challenge : CodeChallenge
  loginHint : Option String := none
  /-- **The parameters an extension adds** (RFC 6749 §8.2; the slot this
  request offers). `Ext.none keys`, the default,
  is a caller that uses no extension — byte-identical to the request this type
  sent before the field existed. -/
  extra : Ext AuthorizationRequest.keys := Ext.none AuthorizationRequest.keys
  /-- **The per-request collision rule** (RFC 6749 §3.1): the
  endpoint's query names none of the parameters **this** request sends
  (`sentNames`). A preset optional parameter the request does not send is
  retained, not refused. The proof is what makes `nodup_url_iff`
  unconditional; `AuthorizationRequest.of` gets it from `startable`. -/
  noClash : ∀ kv ∈ endpoint.params,
    paramRefusal (AuthorizationRequest.sentNames responseType loginHint extra) kv.1 = none

/-- **The base's parameters**, in order, as sent: keys are literals from the
unreserved set (so encoding them is the identity, and they are written as
such), and every value is `percentEncode`d. Everything the request sent before
it offered `extra`, unchanged. -/
def AuthorizationRequest.baseParams (r : AuthorizationRequest) : List (String × String) :=
  [ ("response_type", percentEncode r.responseType.render)
  , ("client_id", percentEncode r.clientId)
  , ("redirect_uri", percentEncode r.redirectUri.uri)
  , ("scope", percentEncode (String.intercalate " " r.scopes))
  , ("state", percentEncode r.state.value)
  , ("nonce", percentEncode r.nonce.value)
  , ("code_challenge", percentEncode r.challenge.value)
  , ("code_challenge_method", "S256") ]
  ++ r.responseType.responseModeParams
  ++ (match r.loginHint with
      | some h => [("login_hint", percentEncode h)]
      | none => [])

/-- **The request's parameters, as sent**: the base's, then the extension's, in
that order. Before `extra` existed this function was `baseParams`. -/
def AuthorizationRequest.params (r : AuthorizationRequest) : List (String × String) :=
  r.baseParams ++ r.extra.render

/-- **An extension cannot change what the base sends**: the base's pairs are a
prefix of the request's, in their original order — for every extension. -/
theorem AuthorizationRequest.params_base (r : AuthorizationRequest) :
    ∃ rest, r.params = r.baseParams ++ rest :=
  ⟨_, rfl⟩

/-- **The base's names are among the ones the request sends**: the eight
required, `response_mode` when the response type puts a token in the redirect,
and `login_hint` when the caller has one — exactly `sentNames`' base. -/
theorem AuthorizationRequest.baseParams_names (r : AuthorizationRequest) :
    ∀ kv ∈ r.baseParams,
      kv.1 ∈ AuthorizationRequest.sentNames r.responseType r.loginHint r.extra := by
  intro kv hkv
  unfold AuthorizationRequest.baseParams at hkv
  simp only [List.mem_append] at hkv
  unfold AuthorizationRequest.sentNames
  rcases hkv with (hkv | hkv) | hkv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [AuthorizationRequest.requiredKeys]
  · unfold ResponseType.responseModeParams at hkv
    split at hkv
    · simp at hkv
    · next h =>
      simp only [List.mem_singleton] at hkv
      subst hkv
      have htd : r.responseType.tokenInRedirect = true := by
        revert h
        cases r.responseType <;>
          simp [ResponseType.responseMode, ResponseType.defaultMode, ResponseType.tokenInRedirect]
      simp [htd]
  · split at hkv
    · next h =>
      simp only [List.mem_singleton] at hkv
      subst hkv
      simp
    · simp at hkv

/-- **Every name the request sends is in `sentNames`** — the completeness the
per-request collision proof rests on. -/
theorem AuthorizationRequest.params_names (r : AuthorizationRequest) :
    ∀ kv ∈ r.params, kv.1 ∈ AuthorizationRequest.sentNames r.responseType r.loginHint r.extra := by
  intro kv hkv
  rw [AuthorizationRequest.params, List.mem_append] at hkv
  rcases hkv with h | h
  · exact r.baseParams_names kv h
  · obtain ⟨n, hn, hw⟩ := List.mem_map.mp (r.extra.render_keys kv h)
    unfold AuthorizationRequest.sentNames
    exact List.mem_append_right _ (List.mem_map.mpr ⟨n, hn, hw⟩)

/-- The URL a browser is sent to: the endpoint, retained, with `params` added
(RFC 6749 §3.1; `AuthorizationEndpoint.withParams`). -/
def AuthorizationRequest.url (r : AuthorizationRequest) : String :=
  r.endpoint.withParams r.params

/-- The shape of `baseParams`: literal keys from `keys`, and every value either
the literal `S256` or a `percentEncode` output. -/
theorem AuthorizationRequest.baseParams_shape (r : AuthorizationRequest) :
    ∀ kv ∈ r.baseParams, kv.1 ∈ AuthorizationRequest.keys
      ∧ (kv.2 = "S256" ∨ (∃ m : ResponseMode, kv.2 = m.render)
          ∨ ∃ s, kv.2 = percentEncode s) := by
  intro kv hkv
  unfold AuthorizationRequest.baseParams at hkv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkv
  have hrest : ∀ kv ∈ (match r.loginHint with
      | some h => [("login_hint", percentEncode h)]
      | none => []), kv.1 ∈ AuthorizationRequest.keys
        ∧ (kv.2 = "S256" ∨ (∃ m : ResponseMode, kv.2 = m.render)
            ∨ ∃ s, kv.2 = percentEncode s) := by
    intro kv' hkv'
    split at hkv'
    · simp only [List.mem_singleton] at hkv'
      subst hkv'
      exact ⟨by simp [AuthorizationRequest.keys], Or.inr (Or.inr ⟨_, rfl⟩)⟩
    · simp at hkv'
  have hmode : ∀ kv ∈ r.responseType.responseModeParams, kv.1 ∈ AuthorizationRequest.keys
        ∧ (kv.2 = "S256" ∨ (∃ m : ResponseMode, kv.2 = m.render)
            ∨ ∃ s, kv.2 = percentEncode s) := by
    intro kv' hkv'
    unfold ResponseType.responseModeParams at hkv'
    split at hkv'
    · simp at hkv'
    · simp only [List.mem_singleton] at hkv'
      subst hkv'
      exact ⟨by simp [AuthorizationRequest.keys], Or.inr (Or.inl ⟨_, rfl⟩)⟩
  rcases hkv with ((h | h | h | h | h | h | h | h) | h) | h
  all_goals first
    | exact hrest kv h
    | exact hmode kv h
    | (subst h; exact ⟨by simp [AuthorizationRequest.keys], Or.inr (Or.inr ⟨_, rfl⟩)⟩)
    | (subst h; exact ⟨by simp [AuthorizationRequest.keys], Or.inl rfl⟩)

/-- **Every name on the wire is the base's or an owned one** (RFC 6749 §8.2;
`Ext.fresh` is what enforces the "MUST NOT" on a shared name). -/
theorem AuthorizationRequest.params_shape (r : AuthorizationRequest) :
    ∀ kv ∈ r.params, (kv.1 ∈ AuthorizationRequest.keys
        ∨ ∃ n ∈ r.extra.owned, n.wire = kv.1)
      ∧ (kv.2 = "S256" ∨ (∃ m : ResponseMode, kv.2 = m.render)
          ∨ ∃ s, kv.2 = percentEncode s) := by
  intro kv hkv
  rw [AuthorizationRequest.params, List.mem_append] at hkv
  rcases hkv with h | h
  · obtain ⟨hk, hv⟩ := r.baseParams_shape kv h
    exact ⟨Or.inl hk, hv⟩
  · obtain ⟨n, hn, hw⟩ := List.mem_map.mp (r.extra.render_keys kv h)
    exact ⟨Or.inr ⟨n, hn, hw⟩, Or.inr (Or.inr (r.extra.render_value h))⟩

/-- The conditions `Url.queryParams_appendParams` asks of `params`: not empty,
and no key or value carries a delimiter — every key is a delimiter-free
literal (`ParamName.no_delims` for an extension's), every value a
delimiter-free literal of ours (`S256`, a `ResponseMode`) or `percentEncode`d,
whose output has none (`Url.percentEncodeStr_no_delims`). -/
theorem AuthorizationRequest.params_wellFormed (r : AuthorizationRequest) :
    r.params ≠ []
    ∧ (∀ kv ∈ r.params, '&' ∉ kv.1.toList ∧ '=' ∉ kv.1.toList ∧ '#' ∉ kv.1.toList)
    ∧ (∀ kv ∈ r.params, '&' ∉ kv.2.toList ∧ '#' ∉ kv.2.toList) := by
  have henc : ∀ s : String, '&' ∉ (percentEncode s).toList ∧ '#' ∉ (percentEncode s).toList := by
    intro s
    unfold percentEncode
    exact ⟨fun h => (Url.percentEncodeStr_no_delims _ _ h).1 rfl,
           fun h => (Url.percentEncodeStr_no_delims _ _ h).2.2.1 rfl⟩
  have hkeys : ∀ k ∈ AuthorizationRequest.keys,
      '&' ∉ k.toList ∧ '=' ∉ k.toList ∧ '#' ∉ k.toList := by decide
  have hbase : r.baseParams ≠ [] := by simp [AuthorizationRequest.baseParams]
  refine ⟨by simp [AuthorizationRequest.params, hbase], ?_, ?_⟩
  · intro kv hkv
    rw [AuthorizationRequest.params, List.mem_append] at hkv
    rcases hkv with h | h
    · exact hkeys _ (r.baseParams_shape kv h).1
    · obtain ⟨n, _, hw⟩ := List.mem_map.mp (r.extra.render_keys kv h)
      rw [← hw]; exact n.no_delims
  · intro kv hkv
    rw [AuthorizationRequest.params, List.mem_append] at hkv
    rcases hkv with h | h
    · rcases (r.baseParams_shape kv h).2 with hh | ⟨m, hh⟩ | ⟨s, hh⟩
      · rw [hh]; decide
      · rw [hh]; exact ResponseMode.render_no_delims m
      · rw [hh]; exact henc s
    · exact (r.extra.render_no_delims).2 kv h

/-- **What the authorization server reads is the endpoint's query, then what
this request says** (RFC 6749 §3.1: the endpoint's query "MUST be retained
when adding additional query parameters").

`queryParams` (RFC 3986 §3.4, split on `&` and `=`, undecoded) of the URL is
the endpoint's own parameters, in order, followed by exactly `params`, in
order — for every request. Before 2026-11-21 it was `params` alone, because an
endpoint with a query could not be represented. -/
theorem AuthorizationRequest.queryParams_url (r : AuthorizationRequest) :
    Url.queryParams r.url = r.endpoint.params ++ r.params :=
  let ⟨hne, hk, hv⟩ := r.params_wellFormed
  r.endpoint.queryParams_withParams r.params hne hk hv

/-- **…and the endpoint is a prefix of it, byte for byte.** -/
theorem AuthorizationRequest.url_retains (r : AuthorizationRequest) :
    ∃ t, r.url = r.endpoint.url ++ t :=
  r.endpoint.withParams_retains r.params

/-- **Every name the request sends reads, on the wire, as the request's own**:
the endpoint's query contributes no occurrence of `k` — the per-request
collision proof, `noClash`, says so. -/
theorem AuthorizationRequest.filter_url (r : AuthorizationRequest) {k : String}
    (hk : k ∈ AuthorizationRequest.sentNames r.responseType r.loginHint r.extra) :
    (Url.queryParams r.url).filter (·.1 == k) = r.params.filter (·.1 == k) := by
  rw [r.queryParams_url, List.filter_append]
  have hnil : r.endpoint.params.filter (·.1 == k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro kv hkv he
    simp only [beq_iff_eq] at he
    have hnr := (paramRefusal_eq_none_iff _ _).mp (r.noClash kv hkv)
    exact hnr.1 (he ▸ hk)
  rw [hnil, List.nil_append]

/-- The base's own names are distinct. -/
theorem AuthorizationRequest.baseParams_nodup (r : AuthorizationRequest) :
    (r.baseParams.map (·.1)).Nodup := by
  unfold AuthorizationRequest.baseParams
  cases r.loginHint <;> cases r.responseType <;>
    simp [ResponseType.responseModeParams_eq, ResponseType.tokenInRedirect]

/-- **No name is on the wire twice** (RFC 6749 §3.1): the base's own names are
distinct and `Ext.fresh` keeps every extension name out of `keys`, so the two
lists cannot share a name. -/
theorem AuthorizationRequest.params_nodup (r : AuthorizationRequest) :
    (r.params.map (·.1)).Nodup := by
  rw [AuthorizationRequest.params, List.map_append, List.nodup_append]
  refine ⟨r.baseParams_nodup, r.extra.render_nodup, ?_⟩
  intro a ha b hb hab
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
  exact r.extra.render_names_fresh (hab ▸ hb) (r.baseParams_shape kv hkv).1

/-- **No parameter is included more than once** (RFC 6749 §3.1), unless the
endpoint's own query repeats one of its own.

Unconditional: the record's `noClash` proof says the
endpoint's query names none of the parameters this request sends — the
extension's included — so the disjointness that `Ext.fresh` alone could not
give is a field of the type. -/
theorem AuthorizationRequest.nodup_url_iff (r : AuthorizationRequest) :
    ((Url.queryParams r.url).map (·.1)).Nodup ↔ (r.endpoint.params.map (·.1)).Nodup := by
  have ⟨hne, hk, hv⟩ := r.params_wellFormed
  refine r.endpoint.nodup_withParams_iff_of_not_mem r.params hne hk hv ?_ r.params_nodup
  intro a ha hmem
  obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
  obtain ⟨kv', hkv', heq⟩ := List.mem_map.mp hmem
  have hnr := (paramRefusal_eq_none_iff _ _).mp (r.noClash kv' hkv')
  exact hnr.1 (heq ▸ r.params_names kv hkv)

/-- **PKCE S256 on the wire, for the relying party** (RFC 7636 §4.2, §4.3,
§7.2): every authorization request carries `code_challenge` exactly once and
`code_challenge_method` exactly once, as `S256`. The request type has no
method field, so there is nothing else it could say. -/
theorem AuthorizationRequest.pkce_sent (r : AuthorizationRequest) :
    (Url.queryParams r.url).filter (·.1 == "code_challenge")
        = [("code_challenge", percentEncode r.challenge.value)]
    ∧ (Url.queryParams r.url).filter (·.1 == "code_challenge_method")
        = [("code_challenge_method", "S256")] := by
  rw [r.filter_url (AuthorizationRequest.requiredKeys_subset_sentNames _ _ _ (by decide)),
    r.filter_url (AuthorizationRequest.requiredKeys_subset_sentNames _ _ _ (by decide))]
  have e1 : r.extra.render.filter (·.1 == "code_challenge") = [] :=
    r.extra.render_filter_base (k := "code_challenge") (by simp [AuthorizationRequest.keys])
  have e2 : r.extra.render.filter (·.1 == "code_challenge_method") = [] :=
    r.extra.render_filter_base (k := "code_challenge_method") (by simp [AuthorizationRequest.keys])
  rw [AuthorizationRequest.params, List.filter_append, List.filter_append, e1, e2,
    List.append_nil, List.append_nil]
  unfold AuthorizationRequest.baseParams
  constructor <;> cases r.loginHint <;> cases r.responseType <;>
    simp [ResponseType.responseModeParams_eq, ResponseType.tokenInRedirect]

/-! ### `response_mode=form_post`, for every front-channel request

The property is stated over the **parameter builder**, because that is where
the defect was: the builder this replaced listed eight parameters and a
`login_hint`, and nothing that put a token in the redirect ever said where the
redirect should carry it. -/

/-- A parameter builder: what `AuthorizationRequest.params` is one of. -/
abbrev ParamBuilder := AuthorizationRequest → List (String × String)

/-- **The property**: a builder sends `response_mode=form_post`, exactly once,
for every request whose response type puts a token in the redirect, and no
`response_mode` at all for `code` (whose default, the query, reaches the
server — Multiple Response Types §2.1 makes naming it "NOT RECOMMENDED"). -/
def FormPostForFrontChannel (build : ParamBuilder) : Prop :=
  ∀ r : AuthorizationRequest, (build r).filter (·.1 == "response_mode")
    = if r.responseType.tokenInRedirect then [("response_mode", "form_post")] else []

/-- **The builder this replaced, verbatim** (to 2026-11-10): no
`response_mode`, so `code id_token` and `id_token` were answered in the
fragment, which a browser never sends to a server. -/
def AuthorizationRequest.paramsOmittingMode (r : AuthorizationRequest) : List (String × String) :=
  [ ("response_type", percentEncode r.responseType.render)
  , ("client_id", percentEncode r.clientId)
  , ("redirect_uri", percentEncode r.redirectUri.uri)
  , ("scope", percentEncode (String.intercalate " " r.scopes))
  , ("state", percentEncode r.state.value)
  , ("nonce", percentEncode r.nonce.value)
  , ("code_challenge", percentEncode r.challenge.value)
  , ("code_challenge_method", "S256") ]
  ++ (match r.loginHint with
      | some h => [("login_hint", percentEncode h)]
      | none => [])

/-- A hybrid request, for the counter. The endpoint is a plain identifier with
no query — the property is about parameters, and a bare endpoint contributes
none. -/
def hybridWitness : AuthorizationRequest :=
  { endpoint := ⟨.ofLiteral "https://as.example/authorize", by kernel_decide⟩
  , responseType := .codeIdToken, clientId := "c"
  , redirectUri := .ofLiteral "https://rp.example/callback", scopes := ["openid"]
  , state := ⟨"s"⟩, nonce := ⟨"n"⟩, challenge := ⟨"x"⟩
  , noClash := by kernel_decide }

/-- **The `Spec`.** `params` has the property for every request; the builder
it replaced fails it on a `code id_token` request, where it sends no mode. -/
def AuthorizationRequest.formPostSpec : Formality.Spec ParamBuilder where
  prop := FormPostForFrontChannel
  impl := AuthorizationRequest.params
  satisfies := by
    intro r
    -- Unfolds the builder down to the definitions, not through
    -- `responseModeParams_eq`: a `Spec` that leant on a lemma would keep
    -- passing with the lemma broken (checked: mutating `responseModeParams`
    -- to emit nothing fails HERE, not only at the lemma).
    have e1 : r.extra.render.filter (·.1 == "response_mode") = [] :=
      r.extra.render_filter_base (k := "response_mode") (by simp [AuthorizationRequest.keys])
    rw [AuthorizationRequest.params, List.filter_append, e1, List.append_nil]
    unfold AuthorizationRequest.baseParams
    cases r.loginHint <;> cases r.responseType <;>
      simp [ResponseType.responseModeParams, ResponseType.responseMode,
        ResponseType.defaultMode, ResponseType.tokenInRedirect, ResponseMode.render]
  counter := AuthorizationRequest.paramsOmittingMode
  rejects := by
    intro h
    have := h hybridWitness
    simp [AuthorizationRequest.paramsOmittingMode, hybridWitness,
      ResponseType.tokenInRedirect] at this

/-- **On the wire**: what the authorization server reads from the URL carries
`response_mode=form_post` when the response type puts a token in the redirect
— for every request, not for the ones a test built.

A front-channel request *sends* `response_mode`, so `noClash` says the
endpoint presets none; when the response type is `code` the request sends no
mode, and an endpoint's own `?response_mode=…` is retained — which is why
the statement is about the front-channel case, the one the property is for. -/
theorem AuthorizationRequest.formPost_sent (r : AuthorizationRequest)
    (ht : r.responseType.tokenInRedirect = true) :
    (Url.queryParams r.url).filter (·.1 == "response_mode")
      = [("response_mode", "form_post")] := by
  rw [r.filter_url (by simp [AuthorizationRequest.sentNames, ht])]
  have hspec : r.params.filter (·.1 == "response_mode")
      = if r.responseType.tokenInRedirect then [("response_mode", "form_post")] else [] :=
    AuthorizationRequest.formPostSpec.satisfies r
  rw [hspec]
  simp [ht]

/-! ### The endpoint's query, retained

Two `Spec`s, one per half of the defect class: a reader that refuses what
§3.1 allows, and a builder that loses what §3.1 says to retain. Both are
witnessed on the Azure AD B2C shape, an endpoint naming its user flow in the
query. -/

/-- The Azure AD B2C shape: the policy (user flow) is a query parameter of the
authorization endpoint. -/
def b2cEndpointUrl : String := "https://login.example/tenant/oauth2/v2.0/authorize?p=B2C_1_signin"

/-- A reader of configured or discovered endpoints. -/
abbrev EndpointReader := String → Option (AuthorizationEndpoint AuthorizationRequest.requiredKeys)

/-- **The property**: the reader keeps the string it accepts, and accepts
exactly the endpoints RFC 6749 §3.1 lets **any** request of this family be
built on — the names every request sends (`requiredKeys`). -/
def ReadsConformingEndpoints (read : EndpointReader) : Prop :=
  (∀ s e, read s = some e → e.url = s)
    ∧ ∀ s, (read s).isSome ↔ AuthorizationEndpoint.Conforming AuthorizationRequest.requiredKeys s

theorem AuthorizationEndpoint.ofString?_reads :
    ReadsConformingEndpoints (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys) := by
  refine ⟨fun s e h => AuthorizationEndpoint.parse_url
      (AuthorizationEndpoint.ofString?_eq_some.mp h), fun s => ?_⟩
  rw [← AuthorizationEndpoint.parse_ok_iff]
  constructor
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨e, AuthorizationEndpoint.ofString?_eq_some.mp he⟩
  · rintro ⟨e, he⟩
    exact Option.isSome_iff_exists.mpr ⟨e, AuthorizationEndpoint.ofString?_eq_some.mpr he⟩

/-- **The reader this replaced, verbatim in effect** (to 2026-11-21): any `?`
refused. Its other half — no scheme question at all, since the endpoint was a
`String` — has no well-formed version left to write here: an
`AuthorizationEndpoint` holds an `HttpsIdentifier`, so this counter can only be
the query rule over the real reader. The TLS half is `endpointSpec` below. -/
def AuthorizationEndpoint.bareOnly : EndpointReader := fun s =>
  if '?' ∈ s.toList then none else AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys s

/-- **The merge nobody checked**: accept any query, refusing only a fragment —
the plausible fix for the defect above, which lets the endpoint's
`client_id` and ours both reach the server. Not an `AuthorizationEndpoint`
reader (its proof field would be false), so stated over URLs. -/
def AuthorizationEndpoint.anyQuery (s : String) : Bool := '#' ∉ s.toList

theorem b2cEndpoint_accepted :
    (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys b2cEndpointUrl).isSome = true := by
  kernel_decide

/-- **The `Spec` for reading.** `ofString?` accepts exactly the conforming
endpoints; the reader it replaced refuses the B2C endpoint, which conforms. -/
def AuthorizationEndpoint.readerSpec : Formality.Spec EndpointReader where
  prop := ReadsConformingEndpoints
  impl := AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys
  satisfies := AuthorizationEndpoint.ofString?_reads
  counter := AuthorizationEndpoint.bareOnly
  rejects := by
    intro h
    have hc := (AuthorizationEndpoint.ofString?_reads.2 b2cEndpointUrl).mp b2cEndpoint_accepted
    have := (h.2 b2cEndpointUrl).mpr hc
    revert this
    decide

/-- An endpoint presetting a name the request sends — over-encoded, so that
only a decoding comparison sees it. -/
def collidingEndpointUrl : String := "https://as.example/authorize?client%5Fid=evil"

/-- **The collision rule's `Spec`.** Over URL acceptors: `ofString?`'s
acceptance refuses an endpoint whose query names (decoded) a name every
request sends; the merge-anything acceptor lets it through. -/
def AuthorizationEndpoint.collisionSpec : Formality.Spec (String → Bool) where
  prop := fun accept => ∀ s, accept s = true →
    AuthorizationEndpoint.Conforming AuthorizationRequest.requiredKeys s
  impl := fun s => (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys s).isSome
  satisfies := fun s h => (AuthorizationEndpoint.ofString?_reads.2 s).mp h
  counter := AuthorizationEndpoint.anyQuery
  rejects := by
    intro h
    have hc := h collidingEndpointUrl (by decide)
    have hn : (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys collidingEndpointUrl).isSome
        = false := by kernel_decide
    rw [← Bool.not_eq_true, AuthorizationEndpoint.ofString?_reads.2] at hn
    exact hn hc

/-! ### The per-request rule, and the family-wide rule it replaced

The `Spec` below is the rule the **request builder** consults: given the names
one request sends (`sentNames`), does this endpoint's query clash? The impl is
`admits?`; the counter is the rule in force to 2026-11-22, which asked about
every name the family *may* send. Both are `List String → HttpsIdentifier →
Bool` questions, so the difference is exactly the one this issue is about. -/

/-- An admission of configured endpoints, given the names the request that will
use it sends. -/
abbrev EndpointAdmission := List String → HttpsIdentifier → Bool

/-- **The property**: an admission says yes exactly for endpoints whose query
names none of the names this request sends — §3.1's collision rule, per
request. -/
def AdmitsExactlyNoClash (admit : EndpointAdmission) : Prop :=
  ∀ names i, admit names i = true ↔
    ∀ kv ∈ Url.existingParams i.toString, paramRefusal names kv.1 = none

/-- **The family-wide rule the per-request rule replaces**: it
ignores the request's own names and refuses an endpoint naming any name the
request *family* may send. -/
def AuthorizationEndpoint.familyWide : EndpointAdmission := fun _ i =>
  ((Url.existingParams i.toString).findSome? fun kv =>
    paramRefusal AuthorizationRequest.keys kv.1).isNone

/-- An endpoint presetting the optional parameters a `code` request with no
hint does **not** send: `login_hint` and `response_mode=query`. -/
def optionalPresetUrl : String :=
  "https://as.example/authorize?login_hint=x&response_mode=query"

/-- The same endpoint as the value the admission takes. -/
def optionalPresetId : HttpsIdentifier := .ofLiteral optionalPresetUrl

/-- **`admits?` has the per-request property; the family-wide rule does not.**
On `optionalPresetUrl` for the `code` request's own names (`requiredKeys`:
neither `login_hint` nor `response_mode` is sent) the per-request rule
retains the query and `familyWide` refuses it. -/
def AuthorizationEndpoint.perRequestSpec : Formality.Spec EndpointAdmission where
  prop := AdmitsExactlyNoClash
  impl := AuthorizationEndpoint.admits?
  satisfies := AuthorizationEndpoint.admits?_iff
  counter := AuthorizationEndpoint.familyWide
  rejects := by
    intro h
    have hfalse : AuthorizationEndpoint.familyWide AuthorizationRequest.requiredKeys
        optionalPresetId = false := by kernel_decide
    have htrue : ∀ kv ∈ Url.existingParams optionalPresetId.toString,
        paramRefusal AuthorizationRequest.requiredKeys kv.1 = none := by kernel_decide
    have := (h AuthorizationRequest.requiredKeys optionalPresetId).mpr htrue
    rw [hfalse] at this
    simp at this

/-! ### The TLS rule (OIDC Core §3.1.2)

§3.1.2: "The Authorization Endpoint MUST utilize TLS." The endpoint's `id` is an
`Oauth.HttpsIdentifier`, so the value cannot be plain `http` to another host;
what a *reader* may admit is the question left, and it is stated over strings.
The counter is the acceptor that was in force while the endpoint was a `String`
— an authorization server's redirect rule (`RedirectUri.fragmentAndQueryOnly`), one
type over, which admits `http://evil.example/authorize`. -/

/-- **The property**: everything an acceptor admits is an `Oauth.HttpsIdentifier`
— `https` with a host, or `http` to this machine. -/
def AdmitsOnlyHttpsIdentifiers (accept : String → Bool) : Prop :=
  ∀ s, accept s = true → ∃ i, HttpsIdentifier.parse s = .ok i

/-- **A plain-`http` authorization endpoint to another host has no inhabitant**
(OIDC Core §3.1.2, "MUST utilize TLS"): `https`, or loopback `http`, is the
identifier's `place` (`HttpsIdentifier.place_cases`), so neither a configuration
nor a discovered document has a value for this one. Decided by the kernel, so a
regression is a compile error rather than a failing check — and the mutation
that restores the hole (O53: any `http` host classified as this machine) fails
exactly here. -/
theorem AuthorizationEndpoint.plainHttp_refused :
    (AuthorizationEndpoint.parse AuthorizationRequest.requiredKeys
      "http://evil.example/authorize").toBool = false := by
  kernel_decide

/-- **The TLS rule, with teeth.** `ofString?` admits only identifiers; the
counter is the acceptor before 2026-11-22, when the endpoint was a `String`
checked for `#` and `?` alone. -/
def AuthorizationEndpoint.endpointSpec : Formality.Spec (String → Bool) where
  prop := AdmitsOnlyHttpsIdentifiers
  impl := fun s => (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys s).isSome
  satisfies := by
    intro s h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    exact ((AuthorizationEndpoint.parse_ok_iff s).mp
      ⟨e, AuthorizationEndpoint.ofString?_eq_some.mp he⟩).1
  counter := fragmentAndQueryOnly
  rejects := by
    intro h
    obtain ⟨i, hi⟩ := h "http://evil.example/authorize" (by decide)
    have hf : (HttpsIdentifier.parse "http://evil.example/authorize").toBool = false := by
      kernel_decide
    rw [hi] at hf
    simp [Except.toBool] at hf

/-- A request built on the B2C endpoint. -/
def b2cWitness : AuthorizationRequest :=
  { endpoint := ⟨.ofLiteral b2cEndpointUrl, by kernel_decide⟩, responseType := .code, clientId := "c"
  , redirectUri := .ofLiteral "https://rp.example/callback", scopes := ["openid"]
  , state := ⟨"s"⟩, nonce := ⟨"n"⟩, challenge := ⟨"x"⟩
  , noClash := by kernel_decide }

/-- A URL builder: what `AuthorizationRequest.url` is one of. -/
abbrev UrlBuilder := AuthorizationRequest → String

/-- **The property**: what the server reads is the endpoint's parameters, then
the request's — the endpoint's query retained (§3.1). -/
def RetainsEndpointQuery (build : UrlBuilder) : Prop :=
  ∀ r : AuthorizationRequest, Url.queryParams (build r) = r.endpoint.params ++ r.params

/-- **The builder that drops the endpoint's query**: what "fixing" the doubled
`?` by cutting the endpoint at its `?` does. -/
def AuthorizationRequest.urlDroppingQuery (r : AuthorizationRequest) : String :=
  String.ofList (r.endpoint.url.toList.takeWhile (· != '?')) ++ "?" ++ Url.joinParams r.params

/-- **The `Spec` for building.** `url` retains the endpoint's query for every
request; the query-dropping builder loses `p=B2C_1_signin`. -/
def AuthorizationRequest.retainSpec : Formality.Spec UrlBuilder where
  prop := RetainsEndpointQuery
  impl := AuthorizationRequest.url
  satisfies := AuthorizationRequest.queryParams_url
  counter := AuthorizationRequest.urlDroppingQuery
  rejects := by
    intro h
    have hb := h b2cWitness
    obtain ⟨hne, hk, hv⟩ := b2cWitness.params_wellFormed
    have hd : Url.queryParams b2cWitness.urlDroppingQuery = b2cWitness.params := by
      unfold AuthorizationRequest.urlDroppingQuery
      apply Url.queryParams_render _ _ hne _ hk hv
      intro hm
      simp only [String.toList_ofList] at hm
      have := List.all_eq_true.mp (List.all_takeWhile (p := (· != '?'))
        (l := b2cWitness.endpoint.url.toList)) _ hm
      simp at this
    rw [hd] at hb
    have hp : b2cWitness.endpoint.params = [("p", "B2C_1_signin")] := by kernel_decide
    rw [hp] at hb
    have := congrArg List.length hb
    simp at this

/-- Why a login could not start. -/
inductive LoginStartError where
  /-- The configured authorization endpoint cannot have a request built on it
  (RFC 6749 §3.1): a query already naming a parameter the request sends. (Its
  `https`-or-loopback placement needs no check: the configuration's type answers
  it, OIDC Core §3.1.2.) -/
  | endpoint (refusal : EndpointRefusal)
  /-- The request would name a `response_mode` the provider does not list in
  its `response_modes_supported`: `form_post`, for a response type that puts a
  token in the redirect, at a provider that does not advertise it. -/
  | responseModeUnsupported (mode : ResponseMode)
  deriving Repr, DecidableEq

instance : ToString LoginStartError :=
  ⟨fun
    | .endpoint r => r.describe
    | .responseModeUnsupported m =>
        s!"the provider does not list response_mode={m.render} in its \
          response_modes_supported, and the response type needs it"⟩

/-- **What a configuration was checked to provide before a login starts**: an
authorization endpoint a URL can be built on, the login hint the start is for,
and the proof that the endpoint's query names none of the parameters this
login's request will send (`noClash`, the per-request rule). (Its redirect
URI needs no check here: `OAuthConfig.redirectUri` is an
`Oauth.RedirectUri`.) -/
structure LoginStart (cfg : OAuthConfig) where
  endpoint : AuthorizationEndpoint AuthorizationRequest.requiredKeys
  /-- The hint this start is for; the request built from it sends exactly this
  one (or none), so the per-request check and the wire agree. -/
  loginHint : Option String
  /-- **The per-request collision rule**: the endpoint's query names none of
  the names `sentNames` says this login sends. -/
  noClash : ∀ kv ∈ endpoint.params,
    paramRefusal (AuthorizationRequest.sentNames cfg.responseType loginHint
      (Ext.none AuthorizationRequest.keys)) kv.1 = none

/-- **Every start certificate carries the per-request collision proof**: its
endpoint names none of the names the login it is for sends. Only `startable`
mints a `LoginStart`, so a caller cannot get an endpoint past the check. -/
theorem LoginStart.noClash_endpoint {cfg : OAuthConfig} (s : LoginStart cfg) :
    ∀ kv ∈ s.endpoint.params,
      paramRefusal (AuthorizationRequest.sentNames cfg.responseType s.loginHint
        (Ext.none AuthorizationRequest.keys)) kv.1 = none :=
  s.noClash

/-- The request a configuration and a pending login describe. `state`, `nonce`,
the challenge **and the redirect URI** all come from the login, so the URL and
the stored login cannot disagree; the start certificate supplies the endpoint,
the login hint, and the per-request collision proof. -/
def AuthorizationRequest.of [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg)
    (login : PendingLogin) : AuthorizationRequest :=
  { endpoint := s.endpoint, responseType := cfg.responseType, clientId := cfg.clientId
  , redirectUri := login.redirectUri
  , scopes := cfg.scopes, state := login.state
  , nonce := login.nonce, challenge := challengeOf login.verifier
  , loginHint := s.loginHint, noClash := s.noClash }

/-- **The challenge a login's request carries is its verifier's S256
challenge** — the verifier `tokenRequest` later presents (`tokenRequest_verifier`). -/
theorem AuthorizationRequest.of_challenge [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg)
    (login : PendingLogin) :
    (AuthorizationRequest.of s login).challenge = challengeOf login.verifier := rfl

/-- **…and its redirect URI is the login's**, the one `tokenRequest` repeats
(`tokenRequest_params`). -/
theorem AuthorizationRequest.of_redirectUri [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg)
    (login : PendingLogin) :
    (AuthorizationRequest.of s login).redirectUri = login.redirectUri := rfl

/-- **…and its hint is the start's**: the parameter the per-request collision
check used is the one the request sends. -/
theorem AuthorizationRequest.of_loginHint [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg)
    (login : PendingLogin) :
    (AuthorizationRequest.of s login).loginHint = s.loginHint := rfl

/-- **The builder's output is clash-free, per request** (RFC 6749 §3.1):
the endpoint the start carries names none of the parameters the request sends.
This is the theorem `startable`'s per-request check exists to make true. The
family-wide rule it replaced refused an endpoint for names the request does
not send — `AuthorizationEndpoint.perRequestSpec` shows that rule is not the
standard's, and `startable_optional_preset` is a login it used to refuse. -/
theorem AuthorizationRequest.of_noClash [Crypto.Sha256.Backend] {cfg : OAuthConfig}
    (s : LoginStart cfg) (login : PendingLogin) :
    ∀ kv ∈ (AuthorizationRequest.of s login).endpoint.params,
      kv.1 ∉ (AuthorizationRequest.of s login).params.map (·.1) := by
  intro kv hkv
  have hnr := (paramRefusal_eq_none_iff _ _).mp ((AuthorizationRequest.of s login).noClash kv hkv)
  intro hmem
  obtain ⟨kv', hkv', heq⟩ := List.mem_map.mp hmem
  exact hnr.1 (heq ▸ (AuthorizationRequest.of s login).params_names kv' hkv')

/-- **Does the provider support the mode this request would name?** Asked only
when the request names one: a request in its response type's default mode
carries no `response_mode` (`ResponseType.responseModeParams`), so it is plain
RFC 6749 / OIDC Core and the provider's list is not consulted — refusing a
`code` login because a provider's list omits `query` would cost
interoperability and block no attack. -/
def OAuthConfig.responseModeOk (cfg : OAuthConfig) : Bool :=
  cfg.responseType.responseMode == cfg.responseType.defaultMode
    || cfg.responseModesSupported.contains cfg.responseType.responseMode.render

/-- **Whether a login can start under this configuration at
`authorizationEndpoint`**, decided before any secret is minted. Two
questions, both about the request *this* login will send:

* the endpoint's query (retained) names none of the names every request sends
  (`ofIdentifier` over `requiredKeys`) and none of the optional names this
  login sends (`clashWith` over `sentNames`, which is `cfg.responseType` plus
  `loginHint`);
* the provider supports the response mode the request will name.

The endpoint is built from an `Oauth.HttpsIdentifier` argument
(`AuthorizationEndpoint.ofIdentifier`), so OIDC Core §3.1.2's TLS MUST and
§3.1's no-fragment MUST are not questions here: the type has already
answered them. Pure, so a deployment can ask it at boot (`loginHint := none`)
and `beginLogin` asks the same question at every login, with the hint it
will send. (The redirect URI is not asked about: its type answers it.)

**The endpoint is an argument, not a field**: it is
one of the provider's, so the relying party has it either from its
configuration (a provider it knows statically) or from the provider's
discovery document — `Auth.ProviderInForce.authorizationEndpoint`. While it
was a field of this structure, a client that discovered its provider had to
name an authorization URL nothing read. -/
def OAuthConfig.startable (cfg : OAuthConfig) (authorizationEndpoint : HttpsIdentifier)
    (loginHint : Option String := none) :
    Except LoginStartError (LoginStart cfg) :=
  match AuthorizationEndpoint.ofIdentifier AuthorizationRequest.requiredKeys
      authorizationEndpoint with
  | .error r => .error (.endpoint r)
  | .ok ep =>
    match h : ep.clashWith (AuthorizationRequest.sentNames cfg.responseType loginHint
        (Ext.none AuthorizationRequest.keys)) with
    | some r => .error (.endpoint r)
    | none =>
      if cfg.responseModeOk then
        .ok ⟨ep, loginHint, fun kv hkv =>
          (AuthorizationEndpoint.clashWith_none_iff ep _).mp h kv hkv⟩
      else .error (.responseModeUnsupported cfg.responseType.responseMode)

/-- **A front-channel login at a provider that does not list `form_post` does
not start** — whatever else the configuration says, provided its endpoint is
usable and names none of the names this login sends. With the standards'
default for an absent member, that is every provider whose metadata says
nothing about response modes (`form_post_not_default_supported`). -/
theorem OAuthConfig.startable_refuses_without_form_post (cfg : OAuthConfig)
    (authorizationEndpoint : HttpsIdentifier) (loginHint : Option String)
    (ht : cfg.responseType.tokenInRedirect = true)
    (hs : "form_post" ∉ cfg.responseModesSupported)
    (ep : AuthorizationEndpoint AuthorizationRequest.requiredKeys)
    (he : AuthorizationEndpoint.ofIdentifier AuthorizationRequest.requiredKeys authorizationEndpoint
      = .ok ep)
    (hc : ep.clashWith (AuthorizationRequest.sentNames cfg.responseType loginHint
      (Ext.none AuthorizationRequest.keys)) = none) :
    cfg.startable authorizationEndpoint loginHint = .error (.responseModeUnsupported .formPost) := by
  have hm := ResponseType.responseMode_of_tokenInRedirect ht
  have hd : cfg.responseType.defaultMode = .fragment := by
    revert ht; cases cfg.responseType <;> simp [ResponseType.tokenInRedirect, ResponseType.defaultMode]
  unfold OAuthConfig.startable
  rw [he]
  dsimp only
  split
  · next r hr => rw [hc] at hr; cases hr
  · simp [OAuthConfig.responseModeOk, hm, hd, ResponseMode.render, hs]

/-- **…and a `code` login is never refused for its response mode**: the
check is not consulted when no mode is named. -/
theorem OAuthConfig.responseModeOk_code (cfg : OAuthConfig) (h : cfg.responseType = .code) :
    cfg.responseModeOk = true := by
  simp [OAuthConfig.responseModeOk, h, ResponseType.responseMode, ResponseType.defaultMode]

/-- A configuration for `optionalPresetUrl`: the endpoint presets the two
optional parameters a `code` login with no hint does not send
(`?login_hint=x&response_mode=query`). The endpoint is passed to `startable`, so it is named at the call below. -/
def optionalPresetConfig : OAuthConfig :=
  { clientId := "c", clientSecret := ⟨"s"⟩
  , redirectUri := .ofLiteral "https://rp.example/callback"
  , issuer := .ofLiteral "https://as.example"
  , scopes := ["openid"] }

/-- **Regression theorem (per request): an endpoint presetting
an optional parameter a login does not send is accepted.** A `code` login with
no hint sends neither `login_hint` nor `response_mode`, so the endpoint's query
is retained and the login starts. The family-wide rule this replaced refused
the endpoint for every request (mutation O63). -/
theorem OAuthConfig.startable_optional_preset :
    (optionalPresetConfig.startable (.ofLiteral optionalPresetUrl) none).toOption.isSome
      = true := by
  kernel_decide

/-- **…and the same endpoint is refused for the login that does send one**: the
per-request rule keeps the real conflict. The hint is what makes the preset
`login_hint` a clash (retaining both would send it twice, §3.1). -/
theorem OAuthConfig.startable_optional_preset_refused_with_hint :
    (optionalPresetConfig.startable (.ofLiteral optionalPresetUrl) (some "u@example")).toBool
      = false := by
  kernel_decide

/-- **A name every request sends is refused where the endpoint is read**,
whatever the login: `?client_id=evil` has no conforming request of this
family, so the configuration-time check (`ofIdentifier` over `requiredKeys`)
refuses it (mutation O40 keeps the decoded comparison it needs). -/
theorem AuthorizationEndpoint.required_preset_refused :
    (AuthorizationEndpoint.ofString? AuthorizationRequest.requiredKeys
      "https://as.example/authorize?client_id=evil").isSome = false := by
  kernel_decide

/-- **Every configuration redirects to `https`, or to this machine** — RFC
9700 §2.6 and RFC 6749 §3.1.2, for every value of the type, so for every login
any configuration starts. Until 2026-11-10 this was a fact about the
configurations `startable` admitted (`startable_httpsOrLoopback`, with
`startable_refuses_redirect` for the rest); the refusal is now
`RedirectUri.parse`'s, where the configuration is built. -/
theorem OAuthConfig.redirectUri_httpsOrLoopback (cfg : OAuthConfig) :
    HttpsOrLoopback cfg.redirectUri.uri :=
  cfg.redirectUri.httpsOrLoopback

/-- **Every authorization request is sent to `https`, or to this machine** —
OIDC Core §3.1.2 ("The Authorization Endpoint MUST utilize TLS"), RFC 8414 §2
and OIDC Discovery 1.0 §3, for every request any configuration builds: the same
rule the redirect URI has (`redirectUri_httpsOrLoopback`), and the one the
token, UserInfo and JWKS endpoints have by being `HttpsIdentifier`s. A field of
`OAuthConfig` until 2026-11-22 (a `String` until the day before), when the
endpoint became `startable`'s argument: what it was a theorem about is now the
argument's type, so the statement moved to the certificate the login carries —
`AuthorizationEndpoint.id_place` — and to `Auth.ProviderInForce`, whose
`authorizationEndpoint` is an `HttpsIdentifier`. -/
theorem AuthorizationEndpoint.id_place {keys : List String} (e : AuthorizationEndpoint keys) :
    ∃ sch a, e.id.components.scheme = some sch ∧
      e.id.components.authority = some a ∧ a.userinfo = none ∧
      ((Rfc3986.Normalize.lowerString sch = "https" ∧ a.host ≠ "") ∨
        (Rfc3986.Normalize.lowerString sch = "http" ∧
          Url.LoopbackHost.isLoopback a.hostValue = true)) :=
  e.id.place_cases

/-- **On the wire, for every request**: what the authorization server reads as
`redirect_uri` is the request's `RedirectUri` — absolute, without a fragment
(RFC 6749 §3.1.2), and `https` or loopback `http` (RFC 9700 §2.6). -/
theorem AuthorizationRequest.redirect_sent (r : AuthorizationRequest) :
    ("redirect_uri", percentEncode r.redirectUri.uri) ∈ Url.queryParams r.url
      ∧ HttpsOrLoopback r.redirectUri.uri
      ∧ (∃ u : Rfc3986.UriReference, Rfc3986.UriReference.parse? r.redirectUri.uri = some u ∧
          u.scheme.isSome ∧ u.fragment = none) := by
  refine ⟨?_, r.redirectUri.httpsOrLoopback, r.redirectUri.absolute⟩
  rw [r.queryParams_url]
  exact List.mem_append_right _ (List.mem_append_left _ (by simp [AuthorizationRequest.baseParams]))

/-- The pending login for a request built from `cfg` — pure, so what it
records about the server is a theorem (`pendingLoginFor_issuer`) rather than a
reading of `beginLogin`'s `do` block. -/
def pendingLoginFor (cfg : OAuthConfig) (state : StateToken) (verifier : CodeVerifier)
    (nonce : OidcNonce) (expiresAt : Nat) (returnTo : Option Url.LocalPath)
    : PendingLogin :=
  { state, verifier, nonce, redirectUri := cfg.redirectUri
  , issuer := cfg.issuer, issParameterRequired := cfg.issParameterSupported
  , expiresAt, returnTo }

/-- **A login and its request, from fresh secrets** — `beginLogin`'s pure
part, so what the two share is a theorem (`startLogin_redirect`). The login
hint is the one the start certificate was checked for, so the request sends
exactly what the per-request collision check saw. -/
def startLogin [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg) (state : StateToken)
    (verifier : CodeVerifier) (nonce : OidcNonce) (expiresAt : Nat)
    (returnTo : Option Url.LocalPath) :
    PendingLogin × AuthorizationRequest :=
  let login := pendingLoginFor cfg state verifier nonce expiresAt returnTo
  (login, AuthorizationRequest.of s login)

/--
Begin a login at `authorizationEndpoint`: generate the CSRF state, the nonce and
the PKCE verifier, and return the pending login together with the request to
redirect to.

The configuration is checked (`OAuthConfig.startable`) **before** any secret
is generated, so a misconfigured provider fails with nothing minted. The only
other `IO` is three CSPRNG reads. `ttlSeconds` bounds how long the attempt
stays valid — ten minutes is generous for a human completing a login and short
enough that a captured authorization URL goes stale quickly.

The endpoint comes from the relying party's configuration or its provider's
discovery document (`Auth.ProviderInForce.authorizationEndpoint`); the
configuration no longer carries one, so a login at a
discovered endpoint is the same value a static one is.

`returnTo` is a `LocalPath`: where to land after the login, and it cannot be
another site's (`Url.LocalPath`).

`authorizationUrl` (a configuration and *any* login to a URL) was removed on
2026-11-10: it had no caller, and with the redirect URI typed it could not
say where the login's redirect URI came from.
-/
def beginLogin [Crypto.Sha256.Backend] (cfg : OAuthConfig) (authorizationEndpoint : HttpsIdentifier)
    (now : Nat) (ttlSeconds : Nat := 600)
    (returnTo : Option Url.LocalPath := none) (loginHint : Option String := none)
    : IO (Except LoginStartError (PendingLogin × AuthorizationRequest)) := do
  let s ← match cfg.startable authorizationEndpoint loginHint with
    | .ok s => pure s
    | .error e => return .error e
  let state ← generateState
  let nonce ← generateNonce
  let verifier ← generateVerifier
  return .ok (startLogin s state verifier nonce (now + ttlSeconds) returnTo)

/-- **A login records the issuer of the configuration its request was built
from** (RFC 9700 §4.4.2: "store, for each authorization request, the issuer
they sent the authorization request to"). `beginLogin` builds the request and
the pending login from the one `cfg`, so the issuer the callback will hold the
response to is the issuer whose authorization endpoint the browser was sent to. -/
theorem pendingLoginFor_issuer (cfg : OAuthConfig) st v n e r :
    (pendingLoginFor cfg st v n e r).issuer = cfg.issuer := rfl

/-- …and whether that server promised `iss` (RFC 9207 §2.4, "retain state about
whether each authorization server supports the iss parameter"). -/
theorem pendingLoginFor_issRequired (cfg : OAuthConfig) st v n e r :
    (pendingLoginFor cfg st v n e r).issParameterRequired
      = cfg.issParameterSupported := rfl

/-! ## Parsing the callback -/

/-- **An authorization response that is not an error, as the client reads
it**: the parameters it recognises, each present at most once (RFC 6749 §3.1),
and nothing else — a parameter it does not recognise has no field to land in
(§4.1.2, "The client MUST ignore unrecognized response parameters").

* `state` — RFC 6749 §4.1.2, REQUIRED when the request carried one, which ours
  always does.
* `code` — §4.1.2; absent in an implicit (`id_token`) response, so optional
  here and required by the leg that redeems it.
* `iss` — RFC 9207 §2; compared with the issuer the request was sent to by
  whoever holds that (`checkIssParam`).
* `idToken` — OIDC Core §3.3.2.5, the hybrid and implicit flows' front-channel
  ID token. -/
structure CallbackResponse where
  state : StateToken
  code : Option String
  iss : Option String
  idToken : Option String

/-- **An error response, as the client reads it** (RFC 6749 §4.1.2.1): the
code, its description if it has a well-formed one, and the two parameters that
decide whether the response is this client's to act on at all — `state` and
`iss`.

Until 2026-11-11 the failure case was `failure (error : String) (state :
Option StateToken)`: no `iss`, an optional `state`, and an `error` of any
characters. The relying party reported it before looking at either
(RFC9207-MATRIX F1). Now both are carried, and an error response is attributed
to a request by the same `state`-then-`iss` gate as a success
(`Oauth.attributeResponse`).

* `error` — §A.7 `1*NQSCHAR` (`NqsText`); a value outside the set is not an
  error response (`CallbackError.malformedError`).
* `description` — §4.1.2.1 `error_description`, the same grammar; a value
  outside it is dropped, not refused: it is for display only, and a malformed
  description makes the response no less a refusal.
* `state` — §4.1.2.1: "REQUIRED if a "state" parameter was present in the
  client authorization request", and ours always carries one, so an error
  response without it does not answer any request of ours (`missingState`, as
  for a success).
* `iss` — RFC 9207 §2: "In authorization responses to the client, including
  error responses". -/
structure ErrorResponse where
  error : NqsText
  description : Option NqsText
  state : StateToken
  iss : Option String
  deriving DecidableEq

/-- What came back on the redirect (RFC 6749 §4.1.2 / §4.1.2.1). Exactly one of
    a response or an error arrives, and both carry the `state` and `iss` that
    attribute them to a request. -/
inductive CallbackParams where
  /-- Not an error: the recognised parameters (`CallbackResponse`). -/
  | success (response : CallbackResponse)
  /-- The authorization server refused (`ErrorResponse`). -/
  | failure (response : ErrorResponse)

/-- The `state` a response carries — success or error. -/
def CallbackParams.state : CallbackParams → StateToken
  | .success r => r.state
  | .failure r => r.state

/-- The `iss` a response carries — success or error (RFC 9207 §2). -/
def CallbackParams.iss : CallbackParams → Option String
  | .success r => r.iss
  | .failure r => r.iss

/-- Why a callback could not even be parsed. -/
inductive CallbackError where
  /-- No `code` where the leg needs one. Not raised by `readCallback` (an
      implicit response has none); the redeeming leg raises it. -/
  | notACallback
  /-- No `state`. RFC 6749 §4.1.2 and §4.1.2.1 require the server to return
      `state` when the request contained it — in a success and in an error —
      and we always send one, so its absence means this response does not
      correspond to any request we made. Rejected rather than tolerated; for an
      error response since 2026-11-11 (before, it was reported). -/
  | missingState
  /-- `error` was present but is not RFC 6749 §A.7's `1*NQSCHAR` (§4.1.2.1:
      "MUST NOT include characters outside the set"). Not an error response,
      so nothing is reported as the provider's. -/
  | malformedError
  /-- A parameter's percent-encoding was malformed. -/
  | badEncoding
  /-- A recognised parameter occurs more than once (RFC 6749 §3.1: "Request and
      response parameters MUST NOT be included more than once"). Refused, not
      resolved: two values are two claims, and picking one is picking which
      attacker to believe (`?code=good&code=evil`). -/
  | repeated (name : String)
  deriving Repr, DecidableEq, Inhabited

def CallbackError.toString : CallbackError → String
  | .notACallback => "callback has no code"
  | .missingState => "callback is missing the state parameter"
  | .malformedError => "callback error parameter is outside RFC 6749 §A.7's character set"
  | .badEncoding => "callback parameter is not valid percent-encoding"
  | .repeated n => s!"callback repeats the {n} parameter (RFC 6749 §3.1)"

instance : ToString CallbackError := ⟨CallbackError.toString⟩

/--
Split a raw query string (no leading `?`) into decoded key/value pairs.

A parameter with no `=` gets the empty string. A malformed escape anywhere makes
the whole parse fail rather than yielding a partly-decoded result.

**The FIRST occurrence of a repeated parameter wins**, and — as with duplicate
JSON claims — the security-relevant duplicates are rejected outright by
`parseCallback` rather than resolved by this rule. HTTP parameter pollution
(`?code=good&code=evil`) is exactly the same attack shape as a duplicate JSON
key, and it deserves the same answer.
-/
def parseQuery (query : String) : Option (List (String × String)) := do
  let parts := (query.splitOn "&").filter (fun p => !p.isEmpty)
  parts.foldrM (fun part acc => do
    let (k, v) := match part.splitOn "=" with
      | [k] => (k, "")
      | k :: rest => (k, String.intercalate "=" rest)
      | [] => ("", "")
    let k' ← percentDecode k
    let v' ← percentDecode v
    pure ((k', v') :: acc)) []

/-- First occurrence of `key`. -/
def lookupParam (params : List (String × String)) (key : String) : Option String :=
  (params.find? (fun p => p.1 == key)).map Prod.snd

/-- How many times `key` occurs. -/
def countParam (params : List (String × String)) (key : String) : Nat :=
  params.foldl (fun n p => if p.1 == key then n + 1 else n) 0

private theorem countParam_go (params : List (String × String)) (key : String) (n : Nat) :
    params.foldl (fun n p => if p.1 == key then n + 1 else n) n
      = n + (params.filter (·.1 == key)).length := by
  induction params generalizing n with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.filter_cons]
    split <;> simp_all <;> omega

/-- `countParam` is the number of pairs with that name. -/
theorem countParam_eq (params : List (String × String)) (key : String) :
    countParam params key = (params.filter (·.1 == key)).length := by
  have := countParam_go params key 0
  simp only [Nat.zero_add] at this
  exact this

/-! ### "The client MUST ignore unrecognized response parameters" (RFC 6749 §4.1.2)

The two primitives every callback reader in the stack is built from — this
module's, `Oauth.PendingAuthorization.readResponse`'s, and the sign-in
layer's callback planner — are blind to a parameter of another name, wherever it
is inserted. A reader that consults only `lookupParam` and `countParam` at a
list of names is therefore invariant under any parameter outside it. -/

/-- A pair named `k` changes no lookup of another name. -/
theorem lookupParam_insert (ps₁ ps₂ : List (String × String)) {k n : String} (v : String)
    (hk : k ≠ n) : lookupParam (ps₁ ++ (k, v) :: ps₂) n = lookupParam (ps₁ ++ ps₂) n := by
  have : (k == n) = false := by simpa using hk
  simp [lookupParam, List.find?_append, this]

/-- …and no count of another name. -/
theorem countParam_insert (ps₁ ps₂ : List (String × String)) {k n : String} (v : String)
    (hk : k ≠ n) : countParam (ps₁ ++ (k, v) :: ps₂) n = countParam (ps₁ ++ ps₂) n := by
  have : (k == n) = false := by simpa using hk
  simp [countParam_eq, List.filter_append, this]

/-- **The authorization-response parameters a client recognises** — every name
`readCallback` reads, and so every name refused when repeated (RFC 6749 §3.1).
A parameter outside this list is ignored wherever it appears
(`readCallback_ignores`). -/
def callbackNames : List String := ["code", "state", "error", "error_description", "iss", "id_token"]

/--
**The one reader of an authorization response's parameters**, for both
clients: the sign-in layer's callback planner and the resource client's
`Oauth.PendingAuthorization.readResponse` read through it, by way of `Oauth.attributeResponse` (`Oauth.Rfc9207`).

In order: a repeated recognised parameter is refused (`.repeated`, RFC 6749
§3.1 — HTTP parameter pollution, see `parseQuery`); `state` is required
(`.missingState`), in an error response as in a success (§4.1.2.1); an `error`
is the server's refusal (§4.1.2.1), its value held to §A.7's set
(`.malformedError`); otherwise the recognised parameters are returned as a
`CallbackResponse`. Nothing else is read, so an unrecognised parameter changes
nothing (`readCallback_ignores`, §4.1.2).

This only *reads*. **Nothing it returns is safe to act on or display** until
the response is attributed to a request: its `state` matched to a pending one
and its `iss` compared with the issuer that request was sent to (RFC 9207
§2.4: "For error responses, clients MUST NOT assume that the error originates
from the intended authorization server"). That is `Oauth.attributeResponse`, whose
certificate is the only thing either client acts on.

There is one reader, not two: the rules are RFC 6749's and RFC 9207's and
this package owns them. `code` is optional, because the implicit flow needs
that, and an error response carries `state` and `iss` too, so a response from
the wrong server is attributed before it is believed.
-/
def readCallback (params : List (String × String)) : Except CallbackError CallbackParams :=
  match callbackNames.find? (fun k => countParam params k > 1) with
  | some k => .error (.repeated k)
  | none =>
  match lookupParam params "state" with
  | none => .error .missingState
  | some st =>
  match lookupParam params "error" with
  | some err =>
    match NqsText.parse? err with
    | none => .error .malformedError
    | some e => .ok (.failure
        { error := e, description := (lookupParam params "error_description").bind NqsText.parse?
        , state := ⟨st⟩, iss := lookupParam params "iss" })
  | none => .ok (.success
      { state := ⟨st⟩, code := lookupParam params "code"
      , iss := lookupParam params "iss", idToken := lookupParam params "id_token" })

/-- **The `state` read is the response's** — the first and only occurrence. -/
theorem readCallback_state {ps : List (String × String)} {r : CallbackParams}
    (h : readCallback ps = .ok r) : lookupParam ps "state" = some r.state.value := by
  unfold readCallback at h
  split at h; · cases h
  split at h; · cases h
  rename_i st hst
  split at h
  · split at h; · cases h
    cases h; exact hst
  · cases h; exact hst

/-- **The `iss` read is the response's**, success or error. -/
theorem readCallback_iss {ps : List (String × String)} {r : CallbackParams}
    (h : readCallback ps = .ok r) : r.iss = lookupParam ps "iss" := by
  unfold readCallback at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    cases h; rfl
  · cases h; rfl

/-- **An error read is the response's `error`, and within §A.7's set.** -/
theorem readCallback_error {ps : List (String × String)} {r : ErrorResponse}
    (h : readCallback ps = .ok (.failure r)) :
    lookupParam ps "error" = some r.error.value := by
  unfold readCallback at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i err herr
    split at h; · cases h
    rename_i e he
    cases h
    rw [herr, ((NqsText.parse?_eq_some).mp he).2.2]
  · cases h

/-- **RFC 6749 §3.1 on receipt**: a response in which a recognised parameter
occurs more than once is refused — whichever one, wherever the copies are. -/
theorem readCallback_refuses_repeated {ps : List (String × String)} {n : String}
    (hn : n ∈ callbackNames) (hc : countParam ps n > 1) :
    ∃ k, readCallback ps = .error (.repeated k) := by
  unfold readCallback
  cases hf : callbackNames.find? (fun k => countParam ps k > 1) with
  | some k => exact ⟨k, rfl⟩
  | none =>
    have := List.find?_eq_none.mp hf n hn
    simp only [decide_eq_true_eq] at this
    exact absurd hc this

/-- Parse a raw callback query string (no leading `?`) and read it
(`readCallback`). A malformed percent-encoding anywhere is `.badEncoding`. -/
def parseCallback (query : String) : Except CallbackError CallbackParams :=
  match parseQuery query with
  | none => .error .badEncoding
  | some params => readCallback params

/-- **RFC 6749 §4.1.2, "The client MUST ignore unrecognized response
parameters"**: a parameter whose name is not in `callbackNames`, inserted
anywhere, changes nothing `readCallback` returns — success, error or
refusal. -/
theorem readCallback_ignores (ps₁ ps₂ : List (String × String)) {k : String} (v : String)
    (hk : k ∉ callbackNames) :
    readCallback (ps₁ ++ (k, v) :: ps₂) = readCallback (ps₁ ++ ps₂) := by
  have hv : ∀ n ∈ callbackNames,
      lookupParam (ps₁ ++ (k, v) :: ps₂) n = lookupParam (ps₁ ++ ps₂) n := fun n hn =>
    lookupParam_insert ps₁ ps₂ v (fun e => hk (e ▸ hn))
  have hc : ∀ n ∈ callbackNames,
      countParam (ps₁ ++ (k, v) :: ps₂) n = countParam (ps₁ ++ ps₂) n := fun n hn =>
    countParam_insert ps₁ ps₂ v (fun e => hk (e ▸ hn))
  simp (disch := decide) only [readCallback, callbackNames, List.find?_cons, List.find?_nil, hv, hc]

/-- …and so does `parseCallback`, for any two queries that parse to the same
parameters but for one unrecognised pair. (Stated over `parseQuery`'s output:
the string level is `String.splitOn`, which the kernel does not reason about —
a limit of the kernel's reasoning about `String` primitives, not of this
reader.) -/
theorem parseCallback_ignores {q q' : String} {ps₁ ps₂ : List (String × String)} {k v : String}
    (hq : parseQuery q = some (ps₁ ++ (k, v) :: ps₂)) (hq' : parseQuery q' = some (ps₁ ++ ps₂))
    (hk : k ∉ callbackNames) : parseCallback q = parseCallback q' := by
  simp only [parseCallback, hq, hq', readCallback_ignores ps₁ ps₂ v hk]

/-- A callback reader, as an implementation. -/
abbrev CallbackReader := List (String × String) → Except CallbackError CallbackParams

/-- A callback reader's tolerance of parameters outside `names`. -/
def IgnoresUnknownCallbackParams (names : List String) (rd : CallbackReader) : Prop :=
  ∀ ps₁ ps₂ k v, k ∉ names → rd (ps₁ ++ (k, v) :: ps₂) = rd (ps₁ ++ ps₂)

/-- **The plausible wrong reader**: the strict one, which refuses a response
carrying a parameter it did not ask for ("an unexpected parameter is an
attack"). Against a provider whose authorization responses carry extra
parameters (an `authuser` or `prompt`, say) it refuses every login. -/
def readCallbackStrict : CallbackReader := fun ps =>
  if ps.all (fun kv => decide (kv.1 ∈ callbackNames)) then readCallback ps
  else .error .badEncoding

/-- **RFC 6749 §4.1.2's "MUST ignore", with teeth, for the relying party**:
`readCallback` has it; the strict reader refuses a response carrying an
extra parameter (`code`, `state`, `authuser`) that `readCallback` reads as the code. -/
def readCallbackIgnoreSpec : Formality.Spec CallbackReader where
  prop := IgnoresUnknownCallbackParams callbackNames
  impl := readCallback
  satisfies := fun ps₁ ps₂ _ v hk => readCallback_ignores ps₁ ps₂ v hk
  counter := readCallbackStrict
  rejects := by
    intro h
    have := h [("code", "c"), ("state", "s")] [] "authuser" "0" (by decide)
    simp [readCallbackStrict, readCallback, callbackNames, lookupParam, countParam] at this

/-! ## The token request body

Building it is pure; sending it is the framework's job. -/

/-- The token request's parameters for `client_secret_post` (RFC 6749 §4.1.3,
§2.3.1; RFC 7636 §4.5), before form encoding. -/
def postParams (cfg : OAuthConfig) (login : PendingLogin) (code : String) : List (String × String) :=
  [ ("grant_type", "authorization_code")
  , ("code", code)
  , ("redirect_uri", login.redirectUri.uri)
  , ("client_id", cfg.clientId)
  , ("client_secret", cfg.clientSecret.secret)
  , ("code_verifier", login.verifier.secret) ]

/--
The form-encoded body of the token request (RFC 6749 §4.1.3, RFC 7636 §4.5).

`redirect_uri` must be **identical** to the one in the authorization request
(RFC 6749 §4.1.3), which is why it comes from the stored `PendingLogin` rather
than from configuration — if they could differ, they eventually would.

`code_verifier` is the PKCE secret (RFC 7636 §4.5).

**This function returns the client secret in its output.** That is unavoidable —
it is a form parameter — but it means the result is itself sensitive: it must be
sent over TLS, never logged, and never included in an error message. The return
type is a plain `String`, which cannot enforce that; it is flagged here.

A provider that lists `client_secret_post` among its discovery document's
`token_endpoint_auth_methods_supported` is served by this.
-/
def tokenRequestBody (cfg : OAuthConfig) (login : PendingLogin) (code : String) : String :=
  buildQuery (postParams cfg login code)

def noCredsParams (login : PendingLogin) (code : String) : List (String × String) :=
  [ ("grant_type", "authorization_code")
  , ("code", code)
  , ("redirect_uri", login.redirectUri.uri)
  , ("code_verifier", login.verifier.secret) ]

/-- The token request body **without** client credentials, for
`client_secret_basic` (§2.3.1).

RFC 6749 §2.3.1 says a server supporting HTTP Basic "MUST" accept it and that a
client "MUST NOT" use more than one authentication method per request — so
sending the secret in *both* the header and the body is a violation, not
belt-and-braces. That is why this is a separate function rather than
`tokenRequestBody` with the credentials optionally omitted: the two are different
requests and mixing them is the error the rule exists to prevent. -/
def tokenRequestBodyNoCreds (_cfg : OAuthConfig) (login : PendingLogin) (code : String)
    : String :=
  buildQuery (noCredsParams login code)

/-- The `Authorization` header value for `client_secret_basic` (§2.3.1).

**Both halves are form-urlencoded before base64**, which §2.3.1 requires and
which is easy to skip: with an alphanumeric id and secret the encoding is the
identity, so a naive implementation passes every test until a secret contains
`+`, `/` or `=` and then fails against a strict provider with an opaque 401.

**The base64 is RFC 4648 §4 — standard alphabet, padded** — as RFC 7617 §2
requires. Until 2026-09-27 this called `Crypto.Base64.encode` (deleted 2026-10-23), which is §5
base64url *without padding*: every client id/secret pair whose length is not a
multiple of three went out without its `=`, and any whose encoding has a `+` or
`/` went out with `-` or `_`. Lenient servers decode both; a strict one (and
`AuthHeaders.Authorization`, which is strict on purpose) refuses them.

Built with `AuthHeaders.Authorization.basicToken68Of`, the encoder the server-side
parser's round-trip theorem is proved against, so the client and the server
cannot be using two base64s again.

TheoDD-comment-required: regression theorem added — `basicAuthHeader_parses`:
  the header parses, under the strict server-side parser, to exactly the
  form-encoded id and secret, for every configuration. Restoring the base64url
  encoder breaks it (checked). It replaced `basicAuthHeader_token_decodes`,
  which never mentioned `basicAuthHeader` and so survived that mutation. -/
def basicAuthHeader (cfg : OAuthConfig) : String :=
  "Basic " ++ String.ofList
    (AuthHeaders.Authorization.basicToken68Of (percentEncode cfg.clientId)
      (percentEncode cfg.clientSecret.secret))

/-! The percent-encoded `Basic` halves (`percentEncoded_userIdOk`,
`percentEncoded_passwordOk`) are `Oauth.ClientSecretBasic`'s since 2026-11-13, beside `clientSecretBasic`, which a resource server's
introspection request uses without this module. -/

/-- The credential `basicAuthHeader` carries: the form-encoded id and secret —
`clientSecretBasic`, the one construction (a resource server's introspection
request uses it too). -/
def basicAuthCredentials (cfg : OAuthConfig) : AuthHeaders.Authorization.BasicCredentials :=
  clientSecretBasic cfg.clientId cfg.clientSecret.secret

/-- **Regression: the header the client builds is the credential a strict server
reads back** — for every configuration, under `AuthHeaders.Authorization.parse`, the
same RFC 7617 / RFC 4648 §4 parser the framework's typed `Authorization` uses. So
client and server agree by theorem, not by both happening to call base64.
Restoring the base64url encoder breaks it. -/
theorem basicAuthHeader_parses (cfg : OAuthConfig) :
    AuthHeaders.Authorization.parse (basicAuthHeader cfg)
      = .ok (.basic (basicAuthCredentials cfg)) :=
  AuthHeaders.Authorization.parse_render (.basic (basicAuthCredentials cfg))

/-- The credential-free body names only the four parameters §2.3.1 allows —
`client_secret` is not among them.

Stated as a property of the *parameter list* rather than of the rendered string:
the rendered form goes through `percentEncode`, which reaches `String.toUTF8`
and so has no kernel reduction, while the list is a literal the kernel evaluates
directly. The violation this guards against — sending credentials by two methods
at once — is invisible in a passing test against a lenient provider. -/
theorem noCredsParams_omit_secret (login : PendingLogin) (code : String) :
    (noCredsParams login code).all (fun p => p.1 != "client_secret") = true := by
  simp [noCredsParams]

theorem noCredsParams_omit_clientId (login : PendingLogin) (code : String) :
    (noCredsParams login code).all (fun p => p.1 != "client_id") = true := by
  simp [noCredsParams]

/-- The token request, as body **and** headers together.

One function returning both, rather than a body-builder and a header-builder a
caller must remember to pair correctly. §2.3.1 forbids using two authentication
methods in one request, so body and headers are not independent choices — a
caller that picks `clientSecretBasic` for the header and the credential-carrying
body has violated the RFC. Returning them together makes that unrepresentable.

The conformance suite tests this directly, and the failure message is explicit:
"This test expected the client to perform client_secret_basic client
authorization, but the incoming http request does not contain an authorization
header." -/
def tokenRequest (cfg : OAuthConfig) (login : PendingLogin) (code : String)
    : String × Array (String × String) :=
  match cfg.tokenEndpointAuth with
  | .clientSecretBasic =>
      (tokenRequestBodyNoCreds cfg login code, #[("Authorization", basicAuthHeader cfg)])
  | .clientSecretPost =>
      (tokenRequestBody cfg login code, #[])

/-- Basic auth puts the credentials in the header and **not** the body; post
puts them in the body and sends no header. The §2.3.1 "one method only" rule,
stated as the two facts that make it true. -/
theorem tokenRequest_basic_uses_header (cfg : OAuthConfig) (login : PendingLogin)
    (code : String) (h : cfg.tokenEndpointAuth = .clientSecretBasic) :
    (tokenRequest cfg login code).2.size = 1 := by
  simp [tokenRequest, h]

theorem tokenRequest_post_uses_no_header (cfg : OAuthConfig) (login : PendingLogin)
    (code : String) (h : cfg.tokenEndpointAuth = .clientSecretPost) :
    (tokenRequest cfg login code).2 = #[] := by
  simp [tokenRequest, h]

/-- **The verifier is sent at redemption** (RFC 7636 §4.5 "code_verifier
REQUIRED"), whichever client authentication the configuration chose: the body
is the form encoding of parameters that include the login's own verifier. -/
theorem tokenRequest_verifier (cfg : OAuthConfig) (login : PendingLogin) (code : String) :
    ∃ ps, (tokenRequest cfg login code).1 = buildQuery ps ∧ ("code_verifier", login.verifier.secret) ∈ ps := by
  unfold tokenRequest
  cases cfg.tokenEndpointAuth
  · exact ⟨noCredsParams login code, rfl, by simp [noCredsParams]⟩
  · exact ⟨postParams cfg login code, rfl, by simp [postParams]⟩

/-- **The token request is the RFC 6749 §4.1.3 request**, whichever client
authentication the configuration chose: its body is the form encoding of
parameters carrying `grant_type=authorization_code`, the code, the login's
`redirect_uri` and its PKCE verifier. -/
theorem tokenRequest_params (cfg : OAuthConfig) (login : PendingLogin) (code : String) :
    ∃ ps, (tokenRequest cfg login code).1 = buildQuery ps
      ∧ ("grant_type", "authorization_code") ∈ ps ∧ ("code", code) ∈ ps
      ∧ ("redirect_uri", login.redirectUri.uri) ∈ ps ∧ ("code_verifier", login.verifier.secret) ∈ ps := by
  unfold tokenRequest
  cases cfg.tokenEndpointAuth
  · exact ⟨noCredsParams login code, rfl, by simp [noCredsParams]⟩
  · exact ⟨postParams cfg login code, rfl, by simp [postParams]⟩

/-- **RFC 6749 §4.1.3, "their values MUST be identical"**: the `redirect_uri`
the token request repeats is the one the authorization request sent — for
every login `beginLogin` starts (`startLogin`), every code and every client
authentication. Both come from the one pending login; the theorem is that
nothing between them rewrites it. (The sign-in layer carries the login across
the redirect in a sealed cookie; its round trip is that layer's.) -/
theorem startLogin_redirect [Crypto.Sha256.Backend] {cfg : OAuthConfig} (s : LoginStart cfg) st v n e r (code : String) :
    let lr := startLogin s st v n e r
    ("redirect_uri", percentEncode lr.2.redirectUri.uri) ∈ Url.queryParams lr.2.url
      ∧ ∃ ps, (tokenRequest cfg lr.1 code).1 = buildQuery ps
          ∧ ("redirect_uri", lr.2.redirectUri.uri) ∈ ps := by
  intro lr
  refine ⟨(AuthorizationRequest.redirect_sent lr.2).1, ?_⟩
  obtain ⟨ps, h, -, -, hr, -⟩ := tokenRequest_params cfg lr.1 code
  exact ⟨ps, h, hr⟩

/-! ## The token response (RFC 6749 §5.1, §7.1) — one reader, two clients

Two token-response readers disagreeing on RFC 6749 §7.1 ("The client MUST NOT
use an access token if it does not understand the token type") would let a
client present a token of any type as `Bearer`: a reader that refuses any
`token_type` but `Bearer`, beside one (`extractAccessToken`) that reads
`access_token` alone. There is one reader, `readTokenResponse`.

TheoDD-comment-required: regression theorem added — `tokenTypeSpec`, whose
counter is the extractor this replaced (it reads `access_token` and nothing
else), and `extractAccessToken_bearer` / `readTokenResponse_bearer` over
response bodies; mutation-checked (removing the type check from
`bearerAccessToken?` fails `tokenTypeSpec.satisfies`; from
`TokenResponse.ofLookup`, fails `ofLookup_tokenType`).

**Both readers see the response through a `Metadata.Lookup`**
(`Oauth.MetadataReader`), so RFC 6749 §5.1's "The client MUST ignore
unrecognized value names in the response" is the same theorem the metadata
readers carry: `Metadata.ReadsOnly` over the names each reads
(`TokenResponse.ofLookup_readsOnly`, `bearerAccessToken?_readsOnly`,
`idTokenOf_readsOnly`), and `ReadsOnly.ignores` for the member list. -/

open Metadata (Lookup ReadsOnly IgnoresUnknown OptionalMember)

/-- **The access-token types this client understands** (RFC 6749 §7.1): one,
`Bearer` (RFC 6750). A second (`DPoP`, RFC 9449) is a constructor here, and
the compiler then lists every place a token is presented. -/
inductive TokenType where
  | bearer
  deriving DecidableEq, Repr

/-- Read a `token_type` value — RFC 6749 §5.1: "The value is case
insensitive". `none` for every type this client does not understand. -/
def TokenType.ofWire? (s : String) : Option TokenType :=
  if s.toList.map AuthHeaders.Authorization.lowerAscii = "bearer".toList then some .bearer else none

/-- A string member, through a lookup. -/
def Metadata.Lookup.str (get : Lookup) (k : String) : Option String :=
  get k >>= JsonValue.asString?

/-- **The access token a client may use, from a token response**: the
`access_token` member, only when `token_type` names a type this client
understands. The relying party's reader (`extractAccessToken`), and the rule
`TokenResponse.ofLookup` applies. -/
def bearerAccessToken? (get : Lookup) : Option String := do
  let tok ← get.str "access_token"
  let tt ← get.str "token_type"
  match TokenType.ofWire? tt with
  | some .bearer => some tok
  | none => none

/-- The members `bearerAccessToken?` reads. -/
def bearerAccessTokenNames : List String := ["access_token", "token_type"]

theorem bearerAccessToken?_readsOnly : ReadsOnly bearerAccessTokenNames bearerAccessToken? := by
  intro get get' h
  have e : ∀ n, n ∈ bearerAccessTokenNames → get n = get' n := h
  simp (disch := decide) only [bearerAccessToken?, Metadata.Lookup.str, e]

/-- **The property, over token readers**: whatever access token a reader
returns, the response named a token type this client understands. -/
def UsesOnlyUnderstoodTypes (rd : Lookup → Option String) : Prop :=
  ∀ get t, rd get = some t → ∃ tt, get.str "token_type" = some tt ∧ TokenType.ofWire? tt = some .bearer

/-- **The extractor this replaced, verbatim** (to 2026-11-10): `access_token`,
whatever the type. -/
def accessTokenIgnoringType (get : Lookup) : Option String := get.str "access_token"

/-- A response with a type this client does not understand (RFC 9449's). -/
def dpopResponse : Lookup := fun k =>
  if k = "access_token" then some (.str "t") else if k = "token_type" then some (.str "DPoP") else none

theorem bearerAccessToken?_understood : UsesOnlyUnderstoodTypes bearerAccessToken? := by
  intro get t h
  unfold bearerAccessToken? at h
  cases ha : get.str "access_token" with
  | none => simp [ha] at h
  | some tok =>
    cases ht : get.str "token_type" with
    | none => simp [ha, ht] at h
    | some tt =>
      cases hw : TokenType.ofWire? tt with
      | none => simp [ha, ht, hw] at h
      | some ty => cases ty; exact ⟨tt, rfl, hw⟩

/-- **RFC 6749 §7.1, with teeth.** The counter is the relying party's reader
before 2026-11-10; a `DPoP` response separates them. -/
def tokenTypeSpec : Formality.Spec (Lookup → Option String) where
  prop := UsesOnlyUnderstoodTypes
  impl := bearerAccessToken?
  satisfies := bearerAccessToken?_understood
  counter := accessTokenIgnoringType
  rejects := by
    intro h
    obtain ⟨tt, ht, hw⟩ := h dpopResponse "t" (by simp [accessTokenIgnoringType, dpopResponse,
      Metadata.Lookup.str, JsonValue.asString?])
    simp [Metadata.Lookup.str, dpopResponse, JsonValue.asString?] at ht
    subst ht
    revert hw; decide

/-- Pull `access_token` out of a token-endpoint response (RFC 6749 §5.1) —
**only when its `token_type` is one this client understands** (§7.1,
`bearerAccessToken?`). A response of another type yields `none`: the token is
not used.

Separate from `extractIdToken` because the two serve different purposes and one
should not imply the other: the ID token says *who the user is* and is validated
here; the access token is a bearer credential for calling the provider's APIs
and is **never** inspected for claims. Reading identity out of an access token
is a known confusion — it is not addressed to this client and may not even be a
JWT.

**No caller**: the sign-in layer reads the token response with
`readTokenResponse`, whose `unsupportedTokenType` it reports instead of a
silent `none`. Kept because `tokenTypeSpec` states §7.1 over
`bearerAccessToken?`; retiring both means restating that Spec over
`TokenResponse.ofLookup`. -/
def extractAccessToken (responseBody : String) : Option String := do
  let json ← Jose.Json.parse responseBody
  bearerAccessToken? json.lookup

/-- **§7.1 over response bodies**: an access token the relying party extracts
came from a response whose `token_type` it understands. -/
theorem extractAccessToken_bearer {body t : String} (h : extractAccessToken body = some t) :
    ∃ v, Jose.Json.parse body = some v ∧
      ∃ tt, (v.lookup "token_type" >>= JsonValue.asString?) = some tt ∧ TokenType.ofWire? tt = some .bearer := by
  unfold extractAccessToken at h
  cases hp : Jose.Json.parse body with
  | none => simp [hp] at h
  | some v =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨v, rfl, bearerAccessToken?_understood _ _ h⟩

/-- The `id_token` member's reader. -/
def idTokenOf (get : Lookup) : Option String := get.str "id_token"

theorem idTokenOf_readsOnly : ReadsOnly ["id_token"] idTokenOf := by
  intro get get' h
  simp [idTokenOf, Metadata.Lookup.str, h "id_token" (by simp)]

/-- Pull the `id_token` out of a token-endpoint response body.

    The response is JSON (RFC 6749 §5.1). We want only `id_token`: the access
    token is for calling the provider's APIs, which this package does not do, and
    ignoring it means it cannot be accidentally treated as an identity. OIDC
    §3.1.3.3 makes `id_token` REQUIRED in the response for the code flow. -/
def extractIdToken (responseBody : String) : Option String := do
  let json ← Jose.Json.parse responseBody
  idTokenOf json.lookup

/-- What a successful token response carries that the client uses. Its
OPTIONAL members (§5.1) are each read three ways — `absent`, `malformed`, or a
value (`Oauth.Metadata.OptionalMember`) — so "not there" and "not readable"
are two answers, and a caller says what it does with each. -/
structure TokenResponse where
  /-- The access token, **opaque** (RFC 9068 §6, `Oauth.ClientAccessToken`): a
  `token68`, so it can be sent as `Authorization: Bearer` (RFC 6750 §2.1), and
  nothing else — no claims accessor. -/
  token : ClientAccessToken
  /-- The type the response named, as one this client understands (RFC 6749
  §7.1): a response of any other type has no `TokenResponse`. -/
  tokenType : TokenType
  /-- §5.1 `expires_in`, RECOMMENDED: "The lifetime in seconds of the access
  token", a JSON number ("Numerical values are included as JSON numbers").
  Read **by value** (`Jose.JsonValue.asIntegralNat?`): `3600`, `3600.0` and
  `3.6E3` are one number to RFC 8259 §6 and all read as 3600 seconds.
  `malformed` for anything that is not a non-negative integral number —
  `"3600"`, `1.5`, `-5`, `true` — which until 2026-11-21 read as absent:
  "the server stated no lifetime" (farm T1). -/
  expiresIn : OptionalMember Nat
  /-- §5.1 `scope`: "OPTIONAL, if identical to the scope requested by the
  client; otherwise, REQUIRED." A JSON string; `malformed` for anything else,
  which until 2026-11-21 read as absent — "the scope requested" (farm T2). -/
  scope : OptionalMember String
  /-- Present only if the AS chose to issue one; never assumed (MCP). Held
  **opaque** (`Oauth.ClientRefreshToken`, one eliminator) and only as RFC 6749
  §A.17 permits one (`1*VSCHAR`): a member outside the grammar, or not a
  string, is `malformed` — not held, and not mistaken for "none issued"
  (farm T2) — and the access token beside it is still used. -/
  refreshToken : OptionalMember ClientRefreshToken

inductive TokenResponseError where
  | badJson
  /-- RFC 6749 §5.2: the server refused. `error` is the REQUIRED member and
  the code the client acts on; `error_description` and `error_uri` are the two
  OPTIONAL members, each read three ways (`Oauth.Metadata.OptionalMember`) —
  `absent` when the response does not carry it, `malformed` when it is there
  and is not a string, and the value.

  **A malformed `error_description` does not refuse the response.** §5.2 makes
  only `error` REQUIRED, and the description is diagnostic text; refusing the
  response over it would trade a usable error code for none, and §5.2's own
  example is an error response with neither OPTIONAL member. The malformation
  is visible (`malformed`, never collapsed to `absent`) and the code is kept
  (`ofLookup_errorCode_kept`, `errorCodeSpec`).

  Both are held as text: §5.2's `NQSCHAR` / URI-reference rules bind what the
  server sends, and neither is used to decide anything or navigate anywhere
  here, so a string is the value and a non-string is `malformed`. -/
  | errorResponse (error : String) (description : OptionalMember String)
      (uri : OptionalMember String)
  /-- RFC 6749 §5.2: the response has an `error` member, and it is not a
  string. It is not a success, whatever else the response carries: until
  2026-11-21 the reader fell through to `access_token` and returned the
  token (farm T3). -/
  | malformedError (value : JsonValue)
  | missingAccessToken
  /-- RFC 6749 §7.1: "The client MUST NOT use an access token if it does not
  understand the token type." -/
  | unsupportedTokenType (t : String)
  /-- Not sendable in an `Authorization: Bearer` header. -/
  | notToken68
  deriving Repr, DecidableEq

/-- The members a token response is read by (RFC 6749 §5.1, §5.2). -/
def TokenResponse.names : List String :=
  ["error", "error_description", "error_uri", "access_token", "token_type",
    "expires_in", "scope", "refresh_token"]

/-- A `refresh_token` member's value: a string that is `1*VSCHAR` (§A.17). -/
def TokenResponse.decodeRefreshToken (x : JsonValue) : Option ClientRefreshToken :=
  x.asString?.bind ClientRefreshToken.ofWire?

/-- **The success members** (§5.1), read once the response is known not to
be an error response. -/
def TokenResponse.ofSuccess (get : Lookup) : Except TokenResponseError TokenResponse :=
  match get.str "access_token" with
  | none => .error .missingAccessToken
  | some tok =>
    let tt := (get.str "token_type").getD ""
    match TokenType.ofWire? tt with
    | none => .error (.unsupportedTokenType tt)
    | some ty =>
      if h : AuthHeaders.Authorization.isToken68 tok.toList = true then
        .ok { token := .ofBearer ⟨tok, h⟩, tokenType := ty
              expiresIn := .read get "expires_in" JsonValue.asIntegralNat?
              scope := .read get "scope" JsonValue.asString?
              refreshToken := .read get "refresh_token" TokenResponse.decodeRefreshToken }
      else .error .notToken68

/-- **Read a token response's members.** Every member is consulted through
`get`, by name (`ofLookup_readsOnly`). A response with an `error` member is an
error response (§5.2) — a string one reported with its code, any other one
refused as `malformedError` — and is never read as a success
(`ofLookup_noError`). -/
def TokenResponse.ofLookup (get : Lookup) : Except TokenResponseError TokenResponse :=
  match get "error" with
  | none => TokenResponse.ofSuccess get
  | some (.str e) => .error (.errorResponse e
      (.read get "error_description" JsonValue.asString?)
      (.read get "error_uri" JsonValue.asString?))
  | some x => .error (.malformedError x)

/-- **The credential to present** — `token.credential`, the relying party's
one opening of the token (`AccessTokenUse.ofReading`, pinned by `#uses` in an
MCP client's tests). -/
def TokenResponse.accessToken (r : TokenResponse) : AuthHeaders.Authorization.BearerToken := r.token.credential

/-- Read a token-endpoint response body. -/
def readTokenResponse (body : String) : Except TokenResponseError TokenResponse :=
  match Jose.Json.parse body with
  | none => .error .badJson
  | some v => TokenResponse.ofLookup v.lookup

/-- **RFC 6749 §5.1, "The client MUST ignore unrecognized value names in the
response"**: the reader consults exactly `TokenResponse.names`. -/
theorem TokenResponse.ofLookup_readsOnly : ReadsOnly TokenResponse.names TokenResponse.ofLookup := by
  intro get get' h
  have e : ∀ n, n ∈ TokenResponse.names → get n = get' n := h
  simp (disch := decide) only [TokenResponse.ofLookup, TokenResponse.ofSuccess, Metadata.Lookup.str,
    OptionalMember.read, e]

/-- …so a member outside `names`, inserted anywhere in the response object,
changes nothing the client reads. -/
theorem TokenResponse.ignoresUnknown :
    IgnoresUnknown TokenResponse.names (fun f => TokenResponse.ofLookup (Metadata.Lookup.ofFields f)) :=
  TokenResponse.ofLookup_readsOnly.ignores

/-- **An error response's OPTIONAL members are read three ways** (RFC 6749
§5.2): `error_description` and `error_uri` are each `OptionalMember.read` of
the member — `absent` exactly when it is not there, `malformed` exactly when
it is there and not a string. Until 2026-11-22 both were read with
`Lookup.str`, so a non-string became `none`: "the server sent no description"
and "the server sent an unreadable one" were one value. -/
theorem TokenResponse.ofLookup_errorMembers {get : Lookup} {e : String}
    {d u : OptionalMember String}
    (h : TokenResponse.ofLookup get = .error (.errorResponse e d u)) :
    d = .read get "error_description" JsonValue.asString? ∧
      u = .read get "error_uri" JsonValue.asString? := by
  unfold TokenResponse.ofLookup at h
  cases he : get "error" with
  | none =>
    rw [he] at h
    unfold TokenResponse.ofSuccess at h
    cases ha : get.str "access_token" with
    | none => simp [ha] at h
    | some tok =>
      cases ht : TokenType.ofWire? ((get.str "token_type").getD "") with
      | none => simp [ha, ht] at h
      | some ty =>
        by_cases hk : AuthHeaders.Authorization.isToken68 tok.toList = true
        · simp [ha, ht, hk] at h
        · simp [ha, ht, hk] at h
  | some x =>
    rw [he] at h
    cases x with
    | str s => cases h; exact ⟨rfl, rfl⟩
    | null => simp at h
    | bool b => simp at h
    | num n => simp at h
    | arr xs => simp at h
    | obj fs => simp at h

/-- **A string `error` is the server's refusal, with its code** (RFC 6749
§5.2): whatever the OPTIONAL members carry — even a description that cannot be
read — the reader returns `errorResponse`, never a success and never a
refusal that loses the code. This is the decision the malformed-description
question asks for: §5.2 makes `error` REQUIRED and `error_description`
OPTIONAL, so an unreadable description cannot make the error unreadable. -/
theorem TokenResponse.ofLookup_errorCode_kept {get : Lookup} {e : String}
    (h : get "error" = some (.str e)) :
    ∃ d u, TokenResponse.ofLookup get = .error (.errorResponse e d u) := by
  unfold TokenResponse.ofLookup
  rw [h]
  exact ⟨_, _, rfl⟩

/-- **A malformed `error_description` is `malformed`, not `absent`, and the
code stays**: the three-way reading and the policy, together, on the exact
shape that used to collapse. -/
theorem TokenResponse.ofLookup_malformedDescription {get : Lookup} {e : String}
    {x : JsonValue} (he : get "error" = some (.str e))
    (hd : get "error_description" = some x) (hx : x.asString? = none) :
    ∃ u, TokenResponse.ofLookup get = .error (.errorResponse e (.malformed x) u) := by
  unfold TokenResponse.ofLookup
  rw [he]
  simp only [OptionalMember.read, hd, hx]
  exact ⟨_, rfl⟩

/-- **An accepted response has no `error` member, and is its success
members.** -/
theorem TokenResponse.ofLookup_success {get : Lookup} {r : TokenResponse}
    (h : TokenResponse.ofLookup get = .ok r) : get "error" = none ∧ TokenResponse.ofSuccess get = .ok r := by
  unfold TokenResponse.ofLookup at h
  cases he : get "error" with
  | none => rw [he] at h; exact ⟨rfl, h⟩
  | some x =>
    rw [he] at h
    cases x <;> simp at h

/-- **§7.1 for the resource client**: a token response it accepts named a type
it understands, and that is the type it records. -/
theorem TokenResponse.ofLookup_tokenType {get : Lookup} {r : TokenResponse}
    (h : TokenResponse.ofLookup get = .ok r) :
    ∃ tt, get.str "token_type" = some tt ∧ TokenType.ofWire? tt = some r.tokenType := by
  have h := (TokenResponse.ofLookup_success h).2
  unfold TokenResponse.ofSuccess at h
  cases ha : get.str "access_token" with
  | none => simp [ha] at h
  | some tok =>
    cases ht : get.str "token_type" with
    | none =>
      have hw : TokenType.ofWire? "" = none := by decide
      simp [ha, ht, hw] at h
    | some tt =>
      cases hw : TokenType.ofWire? tt with
      | none => simp [ha, ht, hw] at h
      | some ty =>
        refine ⟨tt, rfl, ?_⟩
        by_cases hk : AuthHeaders.Authorization.isToken68 tok.toList = true
        · simp [ha, ht, hw, hk] at h; rw [← h]; exact hw
        · simp [ha, ht, hw, hk] at h

/-- **The OPTIONAL members are read three ways** (§5.1): in an accepted
response, `expires_in`, `scope` and `refresh_token` are each
`OptionalMember.read` of the member — `absent` exactly when it is not there,
`malformed` exactly when it is there and not a JSON number / a string / a
`1*VSCHAR` string (`OptionalMember.read_absent_iff`, `read_malformed_iff`,
`read_value_iff`). -/
theorem TokenResponse.ofLookup_members {get : Lookup} {r : TokenResponse}
    (h : TokenResponse.ofLookup get = .ok r) :
    r.expiresIn = .read get "expires_in" JsonValue.asIntegralNat?
      ∧ r.scope = .read get "scope" JsonValue.asString?
      ∧ r.refreshToken = .read get "refresh_token" TokenResponse.decodeRefreshToken := by
  have h := (TokenResponse.ofLookup_success h).2
  unfold TokenResponse.ofSuccess at h
  cases ha : get.str "access_token" with
  | none => simp [ha] at h
  | some tok =>
    cases hw : TokenType.ofWire? ((get.str "token_type").getD "") with
    | none => simp [ha, hw] at h
    | some ty =>
      by_cases hk : AuthHeaders.Authorization.isToken68 tok.toList = true
      · simp [ha, hw, hk] at h; rw [← h]; exact ⟨rfl, rfl, rfl⟩
      · simp [ha, hw, hk] at h

/-- **A refresh token is held exactly when the response's `refresh_token`
member is a `1*VSCHAR` string** (RFC 6749 §A.17), and is what it wrote. -/
theorem TokenResponse.ofLookup_refreshToken {get : Lookup} {r : TokenResponse} {t : ClientRefreshToken}
    (h : TokenResponse.ofLookup get = .ok r) :
    r.refreshToken = .value t ↔ ∃ x, get "refresh_token" = some x ∧ TokenResponse.decodeRefreshToken x = some t := by
  rw [(TokenResponse.ofLookup_members h).2.2]
  exact OptionalMember.read_value_iff

/-- …over response bodies. -/
theorem readTokenResponse_bearer {body : String} {r : TokenResponse} (h : readTokenResponse body = .ok r) :
    ∃ v, Jose.Json.parse body = some v ∧
      ∃ tt, (v.lookup "token_type" >>= JsonValue.asString?) = some tt ∧ TokenType.ofWire? tt = some .bearer := by
  unfold readTokenResponse at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨tt, ht, hw⟩ := TokenResponse.ofLookup_tokenType h
    cases hty : r.tokenType
    exact ⟨v, hv, tt, ht, hty ▸ hw⟩

/-! ### The two defects the OAuth farm found, as `Spec`s (T1–T3, 2026-11-21)

A differential comparison against authlib found two readings of a malformed
response in which the malformation was dropped and the client acted on what
was left:

* **T3** — `{"error":1,"access_token":"t","token_type":"Bearer"}` was a
  success. §5.2 makes `error` a string; a response that carries one is an
  error response. The reader asked for `error` *as a string* and, finding
  none, read the success members.
* **T1, T2** — `"expires_in":"3600"` (or `1.5`, `-5`, `true`, `1e20`),
  `"scope":1`, a `refresh_token` outside `1*VSCHAR`: each read as absent, so
  "the server stated no lifetime" and "the server sent nothing" were the same
  value as "the server sent something unreadable".

TheoDD-comment-required: regression theorem added — `errorSpec` (T3) and
`absentSpec` (T1, T2), each with the reader this replaced as its counter
(`TokenResponse.ofLookupBefore`, verbatim but for its record now holding
`OptionalMember`s, which it fills by `OptionalMember.collapsing` — `Option`'s
reading); mutation-checked: restoring `get.str "error"` as the gate fails
`ofLookup_noError`, and restoring `collapsing` for any of the three members
fails `ofLookup_readsAbsence`. The farm's bodies are the regression tests
(the OpenSSL host package's `OauthTest`, §"token response"). -/

/-- A token reader, as an implementation. -/
abbrev TokenReader := Lookup → Except TokenResponseError TokenResponse

/-- **The reader before 2026-11-21**, its record transported to today's:
`error` consulted only as a string, so another value fell through to the
success members; every OPTIONAL member through `Option`, absent and
malformed alike `absent` (`OptionalMember.collapsing`) — the error response's
`error_description` and `error_uri` included. The counter of the `Spec`s
below. -/
def TokenResponse.ofLookupBefore (get : Lookup) : Except TokenResponseError TokenResponse :=
  match get.str "error" with
  | some e => .error (.errorResponse e
      (.collapsing get "error_description" JsonValue.asString?)
      (.collapsing get "error_uri" JsonValue.asString?))
  | none =>
    match get.str "access_token" with
    | none => .error .missingAccessToken
    | some tok =>
      let tt := (get.str "token_type").getD ""
      match TokenType.ofWire? tt with
      | none => .error (.unsupportedTokenType tt)
      | some ty =>
        if h : AuthHeaders.Authorization.isToken68 tok.toList = true then
          .ok { token := .ofBearer ⟨tok, h⟩, tokenType := ty
                expiresIn := .collapsing get "expires_in" JsonValue.asNat?
                scope := .collapsing get "scope" JsonValue.asString?
                refreshToken := .collapsing get "refresh_token" TokenResponse.decodeRefreshToken }
        else .error .notToken68

/-- **RFC 6749 §5.2, as a property of readers**: a response with an `error`
member — whatever its value — is never read as a success. -/
def RefusesErrorMember (rd : TokenReader) : Prop :=
  ∀ get r, rd get = .ok r → get "error" = none

theorem TokenResponse.ofLookup_noError : RefusesErrorMember TokenResponse.ofLookup :=
  fun _ _ h => (TokenResponse.ofLookup_success h).1

/-- The farm's T3 case: an `error` member that is not a string, beside a
well-formed success. -/
def malformedErrorResponse : Lookup :=
  Metadata.Lookup.ofFields [("error", .null), ("access_token", .str "t"), ("token_type", .str "Bearer")]

/-- **T3, with teeth.** The counter reads `malformedErrorResponse` as a
success. -/
def TokenResponse.errorSpec : Formality.Spec TokenReader where
  prop := RefusesErrorMember
  impl := TokenResponse.ofLookup
  satisfies := TokenResponse.ofLookup_noError
  counter := TokenResponse.ofLookupBefore
  rejects := by
    intro h
    have hok : (TokenResponse.ofLookupBefore malformedErrorResponse).toBool = true := by kernel_decide
    have hs : (malformedErrorResponse "error").isSome = true := by kernel_decide
    cases hc : TokenResponse.ofLookupBefore malformedErrorResponse with
    | error e => rw [hc] at hok; cases hok
    | ok r => rw [h _ _ hc] at hs; cases hs

/-- **"Absent" means absent, as a property of readers**: in every accepted
response, each OPTIONAL member is read `absent` exactly when the response
does not carry it. -/
def ReadsAbsenceExactly (rd : TokenReader) : Prop :=
  ∀ get r, rd get = .ok r →
    (r.expiresIn = .absent ↔ get "expires_in" = none)
      ∧ (r.scope = .absent ↔ get "scope" = none)
      ∧ (r.refreshToken = .absent ↔ get "refresh_token" = none)

theorem TokenResponse.ofLookup_readsAbsence : ReadsAbsenceExactly TokenResponse.ofLookup := by
  intro get r h
  obtain ⟨he, hs, hr⟩ := TokenResponse.ofLookup_members h
  rw [he, hs, hr]
  exact ⟨OptionalMember.read_absent_iff, OptionalMember.read_absent_iff, OptionalMember.read_absent_iff⟩

/-- The farm's T1 case: `expires_in` a string. -/
def stringLifetimeResponse : Lookup :=
  Metadata.Lookup.ofFields [("access_token", .str "t"), ("token_type", .str "Bearer"), ("expires_in", .str "3600")]

/-- **T1/T2, with teeth.** The counter reads `stringLifetimeResponse`'s
`expires_in` as absent. -/
def TokenResponse.absentSpec : Formality.Spec TokenReader where
  prop := ReadsAbsenceExactly
  impl := TokenResponse.ofLookup
  satisfies := TokenResponse.ofLookup_readsAbsence
  counter := TokenResponse.ofLookupBefore
  rejects := by
    intro h
    have hc' : (TokenResponse.ofLookupBefore stringLifetimeResponse).toOption.map
        (fun r => decide (r.expiresIn = .absent)) = some true := by kernel_decide
    have hs : (stringLifetimeResponse "expires_in").isSome = true := by kernel_decide
    cases hc : TokenResponse.ofLookupBefore stringLifetimeResponse with
    | error e => rw [hc] at hc'; cases hc'
    | ok r =>
      rw [hc] at hc'
      have ha : r.expiresIn = .absent := by simpa [Except.toOption] using hc'
      rw [((h _ _ hc).1).mp ha] at hs
      cases hs

/-! ### The error response's OPTIONAL members, and what a malformed one decides

`error_description` and `error_uri` are the two OPTIONAL members §5.2 defines
beside the REQUIRED `error`. Reading them with `Lookup.str` made a non-string
indistinguishable from an absent one. The decision the next paragraphs encode:

* **read three ways** — `absent`, `malformed`, `value` — so "the server sent
  no description" and "the server sent an unreadable one" are different
  answers (`errorMemberSpec`);
* **a malformed `error_description` does not refuse the response** — §5.2 makes
  `error` REQUIRED and the description OPTIONAL, and the description is
  diagnostic text; refusing the response over it would lose the code the
  client acts on (`errorCodeSpec`, `ofLookup_errorCode_kept`). The
  counter is the plausible wrong policy, a reader that answers
  `malformedError` when the description is not a string.

TheoDD-comment-required: made unrepresentable — the error response carries
`OptionalMember String` for each member, so a non-string has no inhabitant of
the "absent" reading; and the policy is a theorem, not a comment
(`ofLookup_errorCode_kept`, `errorCodeSpec`, whose counter is the
refuse-on-malformed-description reader). The regression test is the farm
body `{"error":"invalid_grant","error_description":1}` in
the OpenSSL host package's `OauthTest`. -/

/-- **An error response's OPTIONAL members are read three ways, as a property
of readers** (RFC 6749 §5.2). -/
def ReadsErrorMembersExactly (rd : TokenReader) : Prop :=
  ∀ get e d u, rd get = .error (.errorResponse e d u) →
    d = .read get "error_description" JsonValue.asString? ∧
      u = .read get "error_uri" JsonValue.asString?

theorem TokenResponse.ofLookup_readsErrorMembers :
    ReadsErrorMembersExactly TokenResponse.ofLookup :=
  fun _ _ _ _ h => TokenResponse.ofLookup_errorMembers h

/-- **The three-way reading, with teeth.** The counter is the reader before
this change, which collapsed a non-string member to `absent`; a response whose
description is a number separates them. -/
def TokenResponse.errorMemberSpec : Formality.Spec TokenReader where
  prop := ReadsErrorMembersExactly
  impl := TokenResponse.ofLookup
  satisfies := TokenResponse.ofLookup_readsErrorMembers
  counter := TokenResponse.ofLookupBefore
  rejects := by
    intro h
    let get : Lookup := Metadata.Lookup.ofFields
      [("error", .str "invalid_grant"), ("error_description", .num ⟨1, 0⟩)]
    have hb : TokenResponse.ofLookupBefore get
        = .error (.errorResponse "invalid_grant" .absent .absent) := by
      simp [TokenResponse.ofLookupBefore, get, Metadata.Lookup.ofFields, Metadata.Lookup.str,
        OptionalMember.collapsing, JsonValue.lookup_obj_cons, JsonValue.asString?]
    have hd : OptionalMember.read get "error_description" JsonValue.asString?
        = .malformed (.num ⟨1, 0⟩) := by
      simp [get, Metadata.Lookup.ofFields, OptionalMember.read, JsonValue.lookup_obj_cons,
        JsonValue.asString?]
    have hr := h get "invalid_grant" .absent .absent hb
    rw [hd] at hr
    cases hr.1

/-- **The policy §5.2 gives**: a response whose `error` is a string is the
server's refusal with that code, whatever the OPTIONAL members carry. -/
def KeepsErrorCode (rd : TokenReader) : Prop :=
  ∀ get e, get "error" = some (.str e) →
    ∃ d u, rd get = .error (.errorResponse e d u)

theorem TokenResponse.ofLookup_keepsErrorCode : KeepsErrorCode TokenResponse.ofLookup :=
  fun _ _ h => TokenResponse.ofLookup_errorCode_kept h

/-- **The plausible wrong policy**: refuse the whole response when the
description is not a string — the "refuse" arm of the decision. It loses the
code, which §5.2 does not require: the description is OPTIONAL. -/
def TokenResponse.refusesMalformedDescription (get : Lookup) :
    Except TokenResponseError TokenResponse :=
  match get "error" with
  | some (.str e) =>
    match get "error_description" with
    | some x =>
      match x.asString? with
      | some d => .error (.errorResponse e (.value d)
          (.read get "error_uri" JsonValue.asString?))
      | none => .error (.malformedError x)
    | none => .error (.errorResponse e .absent
        (.read get "error_uri" JsonValue.asString?))
  | some x => .error (.malformedError x)
  | none => TokenResponse.ofSuccess get

/-- **The policy, with teeth**: the counter refuses a response whose
`error_description` is a number, so it loses the `error` code; the
implementation keeps it. -/
def TokenResponse.errorCodeSpec : Formality.Spec TokenReader where
  prop := KeepsErrorCode
  impl := TokenResponse.ofLookup
  satisfies := TokenResponse.ofLookup_keepsErrorCode
  counter := TokenResponse.refusesMalformedDescription
  rejects := by
    intro h
    let get : Lookup := Metadata.Lookup.ofFields
      [("error", .str "invalid_grant"), ("error_description", .num ⟨1, 0⟩)]
    have he : get "error" = some (.str "invalid_grant") := by
      simp [get, Metadata.Lookup.ofFields, JsonValue.lookup_obj_cons]
    have hc : TokenResponse.refusesMalformedDescription get
        = .error (.malformedError (.num ⟨1, 0⟩)) := by
      simp [TokenResponse.refusesMalformedDescription, get, Metadata.Lookup.ofFields,
        JsonValue.lookup_obj_cons, JsonValue.asString?]
    obtain ⟨d, u, hd⟩ := h get "invalid_grant" he
    rw [hc] at hd
    cases hd

end Oauth
