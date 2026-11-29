-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc6749
public import Spec
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Oauth.TokenEndpoint` — the token request as it is sent: where, and what

RFC 6749 says two things about the URI a client sends its token request to,
and each is a theorem here:

* **§3.2** — "The endpoint URI MAY include an "application/x-www-form-urlencoded"
  formatted (per Appendix B) query component ([RFC3986] Section 3.4), which
  MUST be retained when adding additional query parameters."
  (`3.2/client-token-endpoint-query`), and "The endpoint URI MUST NOT include
  a fragment component."
* **§2.3.1** — client credentials "can only be transmitted in the request-body
  and MUST NOT be included in the request URI."
  (`2.3.1/client-no-credentials-in-uri`)

Both are facts about one value the stack did not have: the token request
*with* its URI. `Oauth.tokenRequest` (the relying party) returns a body and
headers, `Oauth.TokenRequest` (the resource client) parameters and headers,
and each client chose the URL beside them — so "the URI is the registered
endpoint" was true at each call site by reading, and stated nowhere.

## The type carries both rules

`TokenHttpRequest` is the endpoint and the request together. Its URI is a
**projection of the endpoint** (`uri`), and the endpoint is an
`HttpsIdentifier`: an RFC 3986 absolute URI (no fragment, §3.2's other MUST
by grammar), `https` or loopback `http` (§3.2's "MUST use TLS", with the declared loopback exception), parsed once and recomposed exactly (`HttpsIdentifier.toString_parse`).
So:

* the URI requested **is** the registered endpoint, query included, for every
  endpoint (`uri_registered`) — §3.2;
* nothing in the request reaches the URI: there is no field through which a
  parameter or a header could (`uri_request_independent`), so a client secret
  in the body, a secret in `Authorization`, or no secret at all give the same
  URI (`redeemAt_uri_client`) — §2.3.1, made unrepresentable rather than ruled
  out;
* the request line names the endpoint's own path and query
  (`target_registered`, RFC 9112 §3.2.1's origin-form).

Each rule has a `Formality.Spec` over "the URI a sender requests"
(`SendsToRegistered`), whose counter is the mistake someone would make:
requesting the endpoint's path without its query (what `Oauth.urlPath?` did
to `https://as.example?tenant=a` until 2026-11-11), and moving the body's
credentials into the query (the GET-shaped token request). The *request line*
has its own Spec (`SendsTarget`, `targetSpec`), because the URI and the target
are two separate projections here and a sender can keep one right while
getting the other wrong; its counter is the empty query read as no query.

## §3.2's two halves, and the one with no instance

* **Retention** is `uri_registered` and `target_registered`: the URI *is* the
  registered endpoint, and the request line is its own path and query, for
  every endpoint and every request. An empty query is a query (RFC 3986 §3.4;
  §6.2.3: `https://as.example/token?` "cannot be assumed to be equivalent" to
  `https://as.example/token`), so it is sent as `?`, not normalised away
  (`target_query_some`).
* **No fragment** has no inhabitant: a fragment is outside RFC 3986 §4.3's
  `absolute-URI` grammar, which is the type (`HttpsIdentifier.fragment_none`).
* **"when adding additional query parameters" has no instance in this tree.**
  A token request's parameters are the POST body (`TokenRequest.body`); the
  client adds no query parameter to a token endpoint, and that is stated rather
  than read off the code: the URI and the request line are functions of the
  endpoint alone (`uri_request_independent`, `target_request_independent`).
  So what §3.2 requires of us here is retention, and the conditional MUST is
  never exercised. If a future client ever adds one, the merge belongs in
  `Url.appendParams` (as §3.1's does) and the collision question becomes real.

**Unlike §3.1 there is no collision rule, and that is a decision.** An
authorization endpoint whose query already names a parameter the request sends
is refused (`Oauth.AuthorizationEndpoint.parse`, `EndpointRefusal.collides`),
because retaining it and adding ours would send the parameter twice. A token
endpoint is never *added* to, so `https://as.example/token?client_id=x` has no
parameter sent twice, and it is retained as it stands. Nor is an endpoint-query
*name* required to be strictly form-decodable: nothing on this path reads it,
so a name that a lenient server would decode differently cannot change what we
send, and refusing it would refuse a URL RFC 3986 admits for no attack blocked
(the symmetric `EndpointRefusal.undecodableName` exists only because §3.1's
collision check must know the name the server will read). Both are recorded as non-strengthenings so that the
§3.1 rules are not "symmetrised" onto this endpoint later without an attack.

## What "contains neither `client_secret` nor the secret's value" means here

The dispatch phrased §2.3.1 as "the URI contains neither `client_secret` nor
the secret's value". As a *substring* statement it is false of every client:
a secret `t` is a substring of every `https` URL. What the RFC forbids is the
client *including* the credential, and that is non-interference — the URI is
a function of the endpoint alone, the same for every secret
(`redeemAt_uri_client`). Stated so; the substring reading is rejected.

## Who sends it

Both clients. The relying party (the sign-in layer) sends this
module's `tokenHttpRequest`, dialled at the endpoint's own host and port; the
resource client (an MCP client) sends `PendingAuthorization.redeemAt`'s, its
request target this type's.

## Why the resource client's request is not here

`PendingAuthorization.redeemAt` is in `Oauth.Rfc8707`, beside
`PendingAuthorization.redeem`, and this module does not import that one: the
type both clients send is here, each client's request in its own module. So
the relying party (the sign-in layer), which imports this module, does not see
the resource client's names — `Oauth.ClientAuth` is ambiguous in
an authorization server that opens both `Oauth` and its own namespace.
`Oauth.TokenRequest` itself is RFC
6749's (`Oauth.Rfc6749`).
-/

namespace Oauth

/-- **A token endpoint** (RFC 6749 §3.2): an absolute URI — no fragment, by
RFC 3986 §4.3's grammar — `https` or loopback `http`, no userinfo, its query
allowed and kept. -/
abbrev TokenEndpoint := HttpsIdentifier

/-- **The token request, with where it goes.** -/
structure TokenHttpRequest where
  /-- The registered (or published) token endpoint. -/
  endpoint : TokenEndpoint
  /-- The form parameters and the headers (`Oauth.TokenRequest`). -/
  request : TokenRequest

namespace TokenHttpRequest

/-- The URI the request is sent to: the endpoint, as written. -/
def uri (r : TokenHttpRequest) : String := r.endpoint.toString

/-- The request target on the request line (RFC 9112 §3.2.1). -/
def target (r : TokenHttpRequest) : String := r.endpoint.requestTarget

/-- The form-encoded body. -/
def body (r : TokenHttpRequest) : String := r.request.body

/-- The headers. -/
def headers (r : TokenHttpRequest) : List (String × String) := r.request.headers

/-- **RFC 6749 §3.2 — the URI requested is the registered endpoint, query
included**, for every endpoint `HttpsIdentifier.parse` admits and every
request. -/
theorem uri_registered {url : String} {ep : TokenEndpoint} (h : HttpsIdentifier.parse url = .ok ep)
    (t : TokenRequest) : (TokenHttpRequest.mk ep t).uri = url :=
  HttpsIdentifier.toString_parse h

/-- **…and so is the request line**: the registered URL is its origin, its
path and its query, and the target sent is that path (`/` when empty) and
that query, as written. -/
theorem target_registered {url : String} {ep : TokenEndpoint} (h : HttpsIdentifier.parse url = .ok ep)
    (t : TokenRequest) :
    url = ep.origin ++ ep.path ++ HttpsIdentifier.queryPart ep.query ∧
      (TokenHttpRequest.mk ep t).target = HttpsIdentifier.originForm ep.path ep.query :=
  ⟨(HttpsIdentifier.toString_parse h).symm.trans ep.toString_split, rfl⟩

/-- **RFC 6749 §2.3.1, by type**: nothing in the request — parameters,
headers, credentials — reaches the URI. -/
theorem uri_request_independent (ep : TokenEndpoint) (t t' : TokenRequest) :
    (TokenHttpRequest.mk ep t).uri = (TokenHttpRequest.mk ep t').uri := rfl

/-- **RFC 6749 §2.3.1 on the request line too**: the target, like the URI, is a
projection of the endpoint and of nothing else, so no parameter, header or
credential of the request reaches it. This is the statement that makes §3.2's
"when adding additional query parameters" have no instance here: the one
placement a token request could be added to the query through does not exist. -/
theorem target_request_independent (ep : TokenEndpoint) (t t' : TokenRequest) :
    (TokenHttpRequest.mk ep t).target = (TokenHttpRequest.mk ep t').target := rfl

/-- **RFC 6749 §3.2 / RFC 3986 §3.4: the query is sent as written, the empty one
included.** The request line is the endpoint's path (`/` when empty) and `?`
followed by its query — so an endpoint ending in `?` is requested with the `?`,
which RFC 3986 §6.2.3 forbids normalising away ("Normalization should not
remove delimiters when their associated component is empty"; `…/token?`
"cannot be assumed to be equivalent" to `…/token`). -/
theorem target_query_some (ep : TokenEndpoint) (t : TokenRequest) {q : String}
    (h : ep.query = some q) :
    (TokenHttpRequest.mk ep t).target =
      (if ep.path = "" then "/" else ep.path) ++ "?" ++ q := by
  unfold TokenHttpRequest.target
  rw [HttpsIdentifier.requestTarget_query, h]
  simp [HttpsIdentifier.queryPart, String.append_assoc]

/-- **RFC 9112 §3.2.1 on the token request**: an endpoint with no path is
requested as `/` — before its query, when it has one, so
`https://as.example?tenant=a` is requested as `/?tenant=a` (the shape N7 got
wrong by splitting the URL on `/`). -/
theorem target_empty_path (ep : TokenEndpoint) (t : TokenRequest) (h : ep.path = "") :
    (TokenHttpRequest.mk ep t).target = "/" ++ HttpsIdentifier.queryPart ep.query := by
  unfold TokenHttpRequest.target
  rw [HttpsIdentifier.requestTarget_query, h]
  simp

end TokenHttpRequest

/-! ## The relying party's request -/

/-- `Oauth.tokenRequest`'s request as parameters and headers: credentials in
`Authorization` and not in the body (`client_secret_basic`), or in the body
and no header (`client_secret_post`). -/
def TokenRequest.ofConfig (cfg : OAuthConfig) (login : PendingLogin) (code : String) : TokenRequest :=
  match cfg.tokenEndpointAuth with
  | .clientSecretBasic => ⟨noCredsParams login code, [("Authorization", basicAuthHeader cfg)]⟩
  | .clientSecretPost => ⟨postParams cfg login code, []⟩

/-- **It is the request `Oauth.tokenRequest` builds**: the same body, the same
headers — so every theorem about that one is about this one. -/
theorem TokenRequest.ofConfig_tokenRequest (cfg : OAuthConfig) (login : PendingLogin) (code : String) :
    (TokenRequest.ofConfig cfg login code).body = (tokenRequest cfg login code).1 ∧
      (TokenRequest.ofConfig cfg login code).headers.toArray = (tokenRequest cfg login code).2 := by
  unfold TokenRequest.ofConfig tokenRequest
  cases cfg.tokenEndpointAuth <;> exact ⟨rfl, rfl⟩

/-- The relying party's token request redeeming `code` at `ep`. -/
def tokenHttpRequest (cfg : OAuthConfig) (ep : TokenEndpoint) (login : PendingLogin) (code : String) :
    TokenHttpRequest :=
  ⟨ep, TokenRequest.ofConfig cfg login code⟩

/-- §2.3.1 for the relying party: the URI is the same for every secret. -/
theorem tokenHttpRequest_uri_secret (cfg : OAuthConfig) (s : ClientSecret) (ep : TokenEndpoint)
    (login : PendingLogin) (code : String) :
    (tokenHttpRequest { cfg with clientSecret := s } ep login code).uri
      = (tokenHttpRequest cfg ep login code).uri := rfl

/-! ## The rules, with the implementations they reject -/

/-- **A sender sends a token request to the registered endpoint**: for every
registered URL and every request, the URI it requests is that URL. RFC 6749
§3.2 (nothing dropped from it) and §2.3.1 (nothing added to it) at once. -/
def SendsToRegistered (uriOf : TokenHttpRequest → String) : Prop :=
  ∀ url ep t, HttpsIdentifier.parse url = .ok ep → uriOf ⟨ep, t⟩ = url

/-- The sender that requests the endpoint's origin and path, and drops its
query — `Oauth.urlPath?` on `https://as.example?tenant=a` until 2026-11-11. -/
def withoutQuery (r : TokenHttpRequest) : String := r.endpoint.origin ++ r.endpoint.path

/-- The sender that moves the body's credentials into the query: the
GET-shaped token request. -/
def credentialsInQuery (r : TokenHttpRequest) : String :=
  r.uri ++ String.join ((r.request.params.filter fun kv => kv.1 == "client_id" || kv.1 == "client_secret").map
    fun kv => "&" ++ kv.1 ++ "=" ++ kv.2)

/-- A registered endpoint with a query (`TokenEndpoint` admits one, §3.2). -/
def sampleEndpointUrl : String := "https://as.example/token?tenant=a"

private theorem sample_parses : (HttpsIdentifier.parse sampleEndpointUrl).toBool = true := by kernel_decide

private theorem sample_query :
    (HttpsIdentifier.parse sampleEndpointUrl).toOption.map HttpsIdentifier.query = some (some "tenant=a") := by
  kernel_decide

/-- **RFC 6749 §3.2, with teeth**: the counter requests
`https://as.example/token`, dropping `?tenant=a`. -/
def queryRetainedSpec : Formality.Spec (TokenHttpRequest → String) where
  prop := SendsToRegistered
  impl := TokenHttpRequest.uri
  satisfies := fun _ _ t h => TokenHttpRequest.uri_registered h t
  counter := withoutQuery
  rejects := by
    intro h
    cases hp : HttpsIdentifier.parse sampleEndpointUrl with
    | error e => have := sample_parses; rw [hp] at this; cases this
    | ok ep =>
      have hq := sample_query
      rw [hp] at hq
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at hq
      have hw := h sampleEndpointUrl ep ⟨[], []⟩ hp
      have hs := (HttpsIdentifier.toString_parse hp).symm.trans ep.toString_split
      simp only [withoutQuery] at hw
      rw [hq] at hs
      have := congrArg String.length (hw.trans hs)
      simp [HttpsIdentifier.queryPart, String.length_append] at this

/-- **RFC 6749 §2.3.1, with teeth**: for a `client_secret_post` request, the
counter requests `…?tenant=a&client_secret=s`. -/
def credentialsNotInUriSpec : Formality.Spec (TokenHttpRequest → String) where
  prop := SendsToRegistered
  impl := TokenHttpRequest.uri
  satisfies := fun _ _ t h => TokenHttpRequest.uri_registered h t
  counter := credentialsInQuery
  rejects := by
    intro h
    cases hp : HttpsIdentifier.parse sampleEndpointUrl with
    | error e => have := sample_parses; rw [hp] at this; cases this
    | ok ep =>
      have hw := h sampleEndpointUrl ep ⟨[("client_secret", "s")], []⟩ hp
      simp only [credentialsInQuery, TokenHttpRequest.uri_registered hp] at hw
      have := congrArg String.length hw
      simp [String.length_append] at this

/-! ## The request line, with teeth

The URI and the request line are distinct projections of the endpoint, and a
sender can keep the URI right while getting the target wrong — so the target
gets its own property and its own counter. The counter is the *subtle* mistake:
an empty query read as no query, which RFC 3986 §6.2.3 forbids. The blunt one —
the whole query dropped — is `queryRetainedSpec`'s counter on the URI, and the
same property would reject it here too; a Spec exhibits one. -/

/-- **A sender sends the request line the endpoint names**: the origin-form of
its own path and query, for every registered URL and every request. -/
def SendsTarget (targetOf : TokenHttpRequest → String) : Prop :=
  ∀ url ep t, HttpsIdentifier.parse url = .ok ep →
    targetOf ⟨ep, t⟩ = HttpsIdentifier.originForm ep.path ep.query

/-- The plausible wrong target: an empty query normalised to no query. RFC 3986
§6.2.3 says not to — `https://as.example/token?` and
`https://as.example/token` are different URLs — and RFC 6749 §3.2 says the
query component is retained. -/
def normalizeEmptyQuery (r : TokenHttpRequest) : String :=
  HttpsIdentifier.originForm r.endpoint.path
    (if r.endpoint.query = some "" then none else r.endpoint.query)

/-- A token endpoint whose query is present and empty (RFC 3986 §3.4: `?` with
nothing after it is a query component). -/
def sampleEmptyQueryEndpoint : TokenEndpoint := .ofLiteral "https://as.example/token?"

private theorem sampleEmptyQuery_facts :
    (sampleEmptyQueryEndpoint.query == some "") = true ∧
      (sampleEmptyQueryEndpoint.path == "/token") = true := by
  kernel_decide

/-- **RFC 6749 §3.2 for the request line, with teeth**: the counter renders
`https://as.example/token?` as `/token`, dropping a delimiter the URL has. -/
def targetSpec : Formality.Spec (TokenHttpRequest → String) where
  prop := SendsTarget
  impl := TokenHttpRequest.target
  satisfies := fun url ep t h => (TokenHttpRequest.target_registered h t).2
  counter := normalizeEmptyQuery
  rejects := by
    intro h
    have hq : sampleEmptyQueryEndpoint.query = some "" := by
      simpa using sampleEmptyQuery_facts.1
    have hp := HttpsIdentifier.parse_toString sampleEmptyQueryEndpoint
    have hw := h sampleEmptyQueryEndpoint.toString sampleEmptyQueryEndpoint ⟨[], []⟩ hp
    simp only [normalizeEmptyQuery, hq] at hw
    have := congrArg String.length hw
    simp [HttpsIdentifier.originForm, HttpsIdentifier.queryPart, String.length_append] at this

end Oauth
