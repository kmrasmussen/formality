-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc8707
public import Rfc8259.Value

public section
@[expose] section

/-!
# RFC 7591 — Dynamic Client Registration (the client side)

MCP 2026-07-28 keeps DCR as a deprecated fallback ("retained for backwards
compatibility with authorization servers that do not support Client ID
Metadata Documents"), and a client SHOULD try it after pre-registration and
CIMD. It is here because most deployed MCP authorization servers — and the
official conformance suite's — still offer only it.

Only what a client needs: the registration request (§2, §3.1) and the response
(§3.2.1). The registered client becomes a `ClientAuth`, choosing the token
endpoint authentication method from what the server RETURNED, not from what
was asked: §3.2.1 lets the server substitute, and authenticating with the
method we asked for when the server registered another is a refused token
request the client cannot explain.

## Bound to the issuer that registered it

MCP's "Authorization Server Binding": credentials obtained here MUST be keyed
by the issuer that issued them and MUST NOT be reused at another.
`RegisteredClient.issuer` carries that key, and `ClientAuth` is produced only
for the issuer it was registered at (`RegisteredClient.authFor`).
-/

namespace Oauth

open Rfc8259 (JsonValue)

/-- **OpenID Connect Dynamic Client Registration 1.0 §2 `application_type`**:
the kind of client registering — `native` or `web`, the two values that
registration defines. MCP (Client Registration, "Application Type and Redirect
URI Constraints"): clients "MUST specify an appropriate `application_type`";
native applications ("desktop applications, mobile apps, CLI tools, and
locally-hosted web applications accessed via `localhost`") SHOULD use
`native`, web applications ("remote browser-based applications served from a
non-local host") SHOULD use `web`. A closed type, so the wire value is one of
the two and never a string a caller spelled. -/
inductive ApplicationType where
  | native
  | web
  deriving DecidableEq, Repr

def ApplicationType.wire : ApplicationType → String
  | .native => "native"
  | .web => "web"

/-- The metadata a client registers (§2). -/
structure ClientRegistrationRequest where
  redirectUris : List String
  clientName : String
  grantTypes : List String := ["authorization_code"]
  responseTypes : List String := ["code"]
  /-- `none` for a public client (the MCP default), proving possession with PKCE. -/
  tokenEndpointAuthMethod : String := "none"
  /-- OIDC Registration `application_type`. **Required, no default**: until
  2026-11-10 it defaulted to `native` and no caller set it, so a remote web
  client registered as native (MCP-AUTHORIZATION-MATRIX M9). The value is the
  registering client's to state. -/
  applicationType : ApplicationType
  scope : Option String := none

/-- The registration's members (§2), in order — the list `toJson` encodes,
so a property of the members is a property of the document sent. -/
def ClientRegistrationRequest.fields (r : ClientRegistrationRequest) : List (String × JsonValue) :=
  [ ("redirect_uris", .arr (r.redirectUris.map .str))
  , ("client_name", .str r.clientName)
  , ("grant_types", .arr (r.grantTypes.map .str))
  , ("response_types", .arr (r.responseTypes.map .str))
  , ("token_endpoint_auth_method", .str r.tokenEndpointAuthMethod)
  , ("application_type", .str r.applicationType.wire) ]
  ++ (match r.scope with | some s => [("scope", .str s)] | none => [])

/-- The document, as formality-rfc8259's value (not `Lean.Json`, whose map sorts
the members): the members of `fields`, in that order, each
name once. -/
def ClientRegistrationRequest.toJson (r : ClientRegistrationRequest) : JsonValue :=
  .obj r.fields

/-- **`application_type` is always sent, and it is the request's**: the
registration names the kind of client the caller declared — never omitted
(OIDC Registration's default, `web`, would then apply silently) and never a
constant — and it is named once. -/
theorem ClientRegistrationRequest.fields_applicationType (r : ClientRegistrationRequest) :
    r.fields.lookup "application_type" = some (.str r.applicationType.wire) ∧
    (r.fields.filter (·.1 == "application_type")).length = 1 := by
  cases hs : r.scope <;> simp [ClientRegistrationRequest.fields, hs, List.lookup]

/-- A client registered at an authorization server. -/
structure RegisteredClient where
  /-- The issuer this registration belongs to (MCP, "Authorization Server Binding"). -/
  issuer : String
  clientId : String
  clientSecret : Option ClientSecret
  /-- What the server registered (§3.2.1), defaulted per §2 when omitted. -/
  tokenEndpointAuthMethod : String

/-- **RFC 7591 §3.2.2's error codes.** "error REQUIRED. Single ASCII error
code string" — the four the RFC defines, and `other` for a code it does not:
the "OAuth Extensions Error Registry" (RFC 6749 §11.4) can add codes for this
endpoint, so an unknown code is still an error response, carried rather than
refused (careful in what we refuse). `ofWire` maps the four spellings to their
constructors, so a code the client recognises is never held as `other`
(`ofWire_wire`), and reading one loses nothing (`wire_ofWire`). -/
inductive RegistrationErrorCode where
  /-- "The value of one or more redirection URIs is invalid." -/
  | invalidRedirectUri
  /-- "The value of one of the client metadata fields is invalid and the
  server has rejected this request." -/
  | invalidClientMetadata
  /-- "The software statement presented is invalid." -/
  | invalidSoftwareStatement
  /-- "The software statement presented is not approved for use by this
  authorization server." -/
  | unapprovedSoftwareStatement
  /-- A code §3.2.2 does not define, as the server spelled it. -/
  | other (code : String)
  deriving Repr, DecidableEq

def RegistrationErrorCode.wire : RegistrationErrorCode → String
  | .invalidRedirectUri => "invalid_redirect_uri"
  | .invalidClientMetadata => "invalid_client_metadata"
  | .invalidSoftwareStatement => "invalid_software_statement"
  | .unapprovedSoftwareStatement => "unapproved_software_statement"
  | .other c => c

def RegistrationErrorCode.ofWire (s : String) : RegistrationErrorCode :=
  if s = "invalid_redirect_uri" then .invalidRedirectUri
  else if s = "invalid_client_metadata" then .invalidClientMetadata
  else if s = "invalid_software_statement" then .invalidSoftwareStatement
  else if s = "unapproved_software_statement" then .unapprovedSoftwareStatement
  else .other s

/-- **Reading a code loses nothing**: the code read is the code sent. -/
theorem RegistrationErrorCode.wire_ofWire (s : String) : (RegistrationErrorCode.ofWire s).wire = s := by
  unfold RegistrationErrorCode.ofWire
  repeat' split
  all_goals (first | (subst_vars; rfl) | rfl)

/-- **A code §3.2.2 defines is read as its constructor**, never as `other`. -/
theorem RegistrationErrorCode.ofWire_wire (c : RegistrationErrorCode)
    (h : ∀ s, c ≠ .other s) : RegistrationErrorCode.ofWire c.wire = c := by
  cases c with
  | other s => exact absurd rfl (h s)
  | _ => decide

/-- Why a registration was not obtained, or cannot be used here. -/
inductive RegistrationError where
  /-- A `201` or `400` whose body is not JSON. -/
  | badJson
  /-- **§3.2.2**: the server refused the registration — a `400` naming an
  `error` (or a `201` that names one: a server that says it failed is
  believed, the closed direction). -/
  | errorResponse (error : RegistrationErrorCode) (description : Option String)
  /-- **§3.2.2**: a `400` with no string `error` ("error REQUIRED"). Not a
  registration whatever else it carries — the F2 reader took a `400` with a
  `client_id` for one. -/
  | errorWithoutCode
  /-- **§3.2.1**: a `201` with no string `client_id` ("client_id REQUIRED"). -/
  | missingClientId
  /-- **§3.2**: neither §3.2.1's `201 Created` nor §3.2.2's `400`. This
  client sends no initial access token, so §3.2.2's "error response
  appropriate to the OAuth 2.0 token type" (a `401` for a refused one) is
  among these too, and so is a `200`: a server answering a registration with
  it does not conform, and its body is not read. -/
  | unexpectedStatus (status : Nat)
  /-- The server registered a method this client does not implement. -/
  | unsupportedAuthMethod (m : String)
  /-- **MCP, "Authorization Server Binding"**: the registration belongs to
  `registeredAt` and was asked for at `askedAt`. Its own variant since
  2026-11-11 (RFC7591-MATRIX F4): reported as `unsupportedAuthMethod` before,
  a caller matching on the error could not tell a binding violation from a
  method it lacks. -/
  | otherIssuer (registeredAt askedAt : String)
  deriving Repr, DecidableEq

open Metadata (Lookup ReadsOnly IgnoresUnknown)

/-- The members a successful registration response is read by (§3.2.1; and
`error`, `error_description`, whose presence refuses it). -/
def RegisteredClient.names : List String :=
  ["error", "error_description", "client_id", "client_secret", "token_endpoint_auth_method"]

/-- **Read a `201`'s members** (§3.2.1), as the registration made at
`issuer`. Every member through `get`, by name (`ofLookup_readsOnly`); what
§3.2.1's "MAY contain additional fields" adds is not read. -/
def RegisteredClient.ofLookup (issuer : String) (get : Lookup) : Except RegistrationError RegisteredClient :=
  match get.str "error" with
  | some e => .error (.errorResponse (.ofWire e) (get.str "error_description"))
  | none =>
    match get.str "client_id" with
    | none => .error .missingClientId
    | some cid =>
      let secret := (get.str "client_secret").map (⟨·⟩)
      -- §2: "If unspecified or omitted, the default is client_secret_basic" —
      -- but a server that issued no secret cannot mean that.
      let method := (get.str "token_endpoint_auth_method").getD
        (if secret.isSome then "client_secret_basic" else "none")
      .ok { issuer, clientId := cid, clientSecret := secret, tokenEndpointAuthMethod := method }

/-- The members a `400` is read by (§3.2.2). -/
def RegistrationError.names : List String := ["error", "error_description"]

/-- **Read a `400`'s members** (§3.2.2): its `error`, and `error_description`
if any. "Other members MAY also be included and, if they are not understood,
they MUST be ignored" — `ofLookup_readsOnly`. Always an error: a `400` is
never a registration, `client_id` or not. -/
def RegistrationError.ofLookup (get : Lookup) : RegistrationError :=
  match get.str "error" with
  | some e => .errorResponse (.ofWire e) (get.str "error_description")
  | none => .errorWithoutCode

/-- **Read a registration response's status and members** (§3.2): `201` is
§3.2.1's success, `400` §3.2.2's error, and nothing else is either. -/
def readRegistrationFields (issuer : String) (status : Nat) (get : Lookup) :
    Except RegistrationError RegisteredClient :=
  if status = 201 then RegisteredClient.ofLookup issuer get
  else if status = 400 then .error (RegistrationError.ofLookup get)
  else .error (.unexpectedStatus status)

/-- **Read a registration response** from the server at `issuer`: its HTTP
status and its body. Until 2026-11-11 the status was not an argument
(RFC7591-MATRIX F2), so the reader decided from half the response, and a
`400` carrying a `client_id` and no `error` was a registration. The status is
looked at first: a body is parsed only for the two statuses §3.2 gives one. -/
def readRegistration (issuer : String) (status : Nat) (body : String) :
    Except RegistrationError RegisteredClient :=
  if status = 201 ∨ status = 400 then
    match Jose.Json.parse body with
    | none => .error .badJson
    | some v => readRegistrationFields issuer status v.lookup
  else .error (.unexpectedStatus status)

/-! ### What the reader means -/

/-- **RFC 7591 §3.2.1 / §3.2.2: only a `201` is a registration.** The
regression theorem for F2: a reader that ignores the status (the one before
2026-11-11) accepts a `400` with a `client_id`, and this fails for it
(`registrationStatusSpec`, mutation O22). -/
theorem readRegistrationFields_created {issuer : String} {status : Nat} {get : Lookup}
    {c : RegisteredClient} (h : readRegistrationFields issuer status get = .ok c) : status = 201 := by
  unfold readRegistrationFields at h
  split at h
  · assumption
  · split at h <;> cases h

/-- …over the response as received. -/
theorem readRegistration_created {issuer body : String} {status : Nat} {c : RegisteredClient}
    (h : readRegistration issuer status body = .ok c) : status = 201 := by
  unfold readRegistration at h
  split at h
  · split at h
    · cases h
    · exact readRegistrationFields_created h
  · cases h

/-- **A registration has a `client_id`, is the issuer's, and its body named
no `error`** (§3.2.1 "client_id REQUIRED"; §3.2.2: an `error` member is
never a registration). -/
theorem RegisteredClient.ofLookup_ok {issuer : String} {get : Lookup} {c : RegisteredClient}
    (h : RegisteredClient.ofLookup issuer get = .ok c) :
    c.issuer = issuer ∧ get.str "client_id" = some c.clientId ∧ get.str "error" = none := by
  unfold RegisteredClient.ofLookup at h
  split at h
  · cases h
  · rename_i he
    split at h
    · cases h
    · rename_i cid hc
      cases h
      exact ⟨rfl, hc, he⟩

/-- **§3.2.1, "client_secret OPTIONAL"**: a registration holds a secret
exactly when the response carried one, and it is that one — a server that
issued none leaves a public client, never an empty secret. -/
theorem RegisteredClient.ofLookup_secret {issuer : String} {get : Lookup} {c : RegisteredClient}
    (h : RegisteredClient.ofLookup issuer get = .ok c) :
    c.clientSecret.map (·.secret) = get.str "client_secret" := by
  unfold RegisteredClient.ofLookup at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      cases get.str "client_secret" <;> rfl

/-- …over the response as received. -/
theorem readRegistration_ok {issuer body : String} {status : Nat} {c : RegisteredClient}
    (h : readRegistration issuer status body = .ok c) :
    status = 201 ∧ c.issuer = issuer ∧ ∃ v, Jose.Json.parse body = some v ∧
      Metadata.Lookup.str v.lookup "client_id" = some c.clientId ∧
      Metadata.Lookup.str v.lookup "error" = none := by
  have hs := readRegistration_created h
  refine ⟨hs, ?_⟩
  subst hs
  unfold readRegistration at h
  split at h
  · split at h
    · cases h
    · rename_i v hv
      have := RegisteredClient.ofLookup_ok (by simpa [readRegistrationFields] using h)
      exact ⟨this.1, v, hv, this.2⟩
  · cases h

/-- **A `400` is an error response, whatever it carries** (§3.2.2): its
`error` and description when it names one, `errorWithoutCode` when not. -/
theorem readRegistrationFields_badRequest (issuer : String) (get : Lookup) :
    readRegistrationFields issuer 400 get = .error (RegistrationError.ofLookup get) := rfl

/-- **RFC 7591 §3.2.1, "The response MAY contain additional fields as
specified by extensions"**: a registration is read from `names` alone. -/
theorem RegisteredClient.ofLookup_readsOnly (issuer : String) :
    ReadsOnly RegisteredClient.names (RegisteredClient.ofLookup issuer) := by
  intro get get' h
  have e : ∀ n, n ∈ RegisteredClient.names → get n = get' n := h
  have e1 := e "error" (by decide)
  have e2 := e "error_description" (by decide)
  have e3 := e "client_id" (by decide)
  have e4 := e "client_secret" (by decide)
  have e5 := e "token_endpoint_auth_method" (by decide)
  simp only [RegisteredClient.ofLookup, Metadata.Lookup.str, e1, e2, e3, e4, e5]
  rfl

/-- **RFC 7591 §3.2.2, "if they are not understood, they MUST be ignored"**:
an error response is read from `error` and `error_description` alone. -/
theorem RegistrationError.ofLookup_readsOnly : ReadsOnly RegistrationError.names RegistrationError.ofLookup := by
  intro get get' h
  have e1 := h "error" (by decide)
  have e2 := h "error_description" (by decide)
  simp only [RegistrationError.ofLookup, Metadata.Lookup.str, e1, e2]

/-- …so a member neither reader defines, inserted anywhere, changes nothing. -/
theorem readRegistrationFields_ignoresUnknown (issuer : String) (status : Nat) :
    IgnoresUnknown RegisteredClient.names
      (fun f => readRegistrationFields issuer status (Metadata.Lookup.ofFields f)) := by
  apply ReadsOnly.ignores
  intro get get' h
  unfold readRegistrationFields
  rw [RegisteredClient.ofLookup_readsOnly issuer get get' h,
    RegistrationError.ofLookup_readsOnly get get' (fun n hn => h n (by
      simp only [RegistrationError.names, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> decide))]

/-- **The status has teeth** (F2). The property: a reader accepts a
registration only from a `201`. The counter is the reader before 2026-11-11 —
the body's members, the status unread — and a `400` carrying a `client_id`
and no `error` is a registration to it. -/
def registrationStatusSpec : Formality.Spec (String → Nat → Lookup → Except RegistrationError RegisteredClient) where
  prop rd := ∀ issuer status get c, rd issuer status get = .ok c → status = 201
  impl := readRegistrationFields
  satisfies := fun _ _ _ _ h => readRegistrationFields_created h
  counter := fun issuer _ get => RegisteredClient.ofLookup issuer get
  rejects := by
    intro h
    let get := Metadata.Lookup.ofFields [("client_id", .str "c1")]
    have hk : (RegisteredClient.ofLookup "https://as.example" get).toOption.isSome = true := by
      decide +kernel
    cases hc : RegisteredClient.ofLookup "https://as.example" get with
    | error _ => rw [hc] at hk; cases hk
    | ok c => exact absurd (h "https://as.example" 400 get c hc) (by decide)

/-- How this registration authenticates — at its own issuer only. -/
def RegisteredClient.authFor (c : RegisteredClient) (issuer : String) :
    Except RegistrationError ClientAuth :=
  if c.issuer ≠ issuer then .error (.otherIssuer c.issuer issuer)
  else match c.tokenEndpointAuthMethod, c.clientSecret with
    | "none", _ => .ok (.publicClient c.clientId)
    | "client_secret_basic", some s => .ok (.basic c.clientId s)
    | "client_secret_post", some s => .ok (.post c.clientId s)
    | m, _ => .error (.unsupportedAuthMethod m)

/-- **Credentials never cross issuers.** -/
theorem authFor_issuer {c : RegisteredClient} {iss : String} {a : ClientAuth}
    (h : c.authFor iss = .ok a) : c.issuer = iss := by
  unfold RegisteredClient.authFor at h
  split at h
  · cases h
  · rename_i hne; exact Classical.not_not.mp hne

/-- **…and a refusal for that reason says so** (F4): at another issuer the
answer is `otherIssuer`, naming both, never a method complaint. -/
theorem authFor_otherIssuer (c : RegisteredClient) {iss : String} (h : c.issuer ≠ iss) :
    c.authFor iss = .error (.otherIssuer c.issuer iss) := by
  simp [RegisteredClient.authFor, h]

end Oauth
