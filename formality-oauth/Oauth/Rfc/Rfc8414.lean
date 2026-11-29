-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.SelfIdentifier
public import Oauth.Identifier
public import Oauth.GrantType
public import Oauth.MetadataMembers
public import Oauth.MetadataReader
public import KernelDecide
public meta import KernelDecide
public import Oauth.Rfc.Rfc9207Metadata
public import Jose.Rfc.Rfc7518
-- Private: `AsMetadata.names_sorted` has the kernel compare names
-- (`String.compare`'s body is not exposed to modules).
import all Init.Data.Ord.String
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# RFC 8414 — OAuth 2.0 Authorization Server Metadata (and RFC 9728's sibling)

The authorization-server counterpart of OIDC Discovery: a JSON document at
`<origin>/.well-known/oauth-authorization-server<path>` naming the server's
endpoints and capabilities. MCP (2026-07-28) requires a client to use it.

Both directions live here, as one codec: `AsMetadata.toJson` is what an
authorization server publishes, and
`parseAsMetadata` is what a client reads, so a suite can check that the
document an authorization server built on this package serves passes this
client's checks.

## The one security rule

§3.3: the document's `issuer` MUST be identical to the issuer identifier the
client inserted the well-known string into. `parseAsMetadata` takes that
identifier as an argument and checks it through `Oauth.bindToExpected` — the
same function OIDC Discovery, RFC 9728 and RFC 9207 go through
(`Oauth.SelfIdentifier`). `parseAsMetadata_issuer` is the theorem.

## What is published, stated

`AsMetadata.toJson` is the document's table of members
(`AsMetadata.members`) through `Oauth.Metadata.document`, so §3.2's "claims
with zero elements MUST be omitted" holds by construction, and
`asMetadataSpec` states what a client reading the served object finds — its
counter the renderer that published `"authorization_details_types_supported":[]`
until 2026-11-07.

## Every URL the reader returns is an identifier, not a string (M1, M2)

The document names the endpoints a client then sends its secrets to: the
authorization code, the PKCE verifier and the client's credentials to
`token_endpoint`, a refresh token to it again, the client's registration to
`registration_endpoint`, tokens to `revocation_endpoint` and
`introspection_endpoint`; and it names where the keys that verify the
server's tokens are fetched (`jwks_uri`). Were every one of them
a `String`, a document fetched over TLS *from the real issuer* could name
`"token_endpoint":"http://evil.example/x"` (or `"javascript:alert(1)"`, or
`"https://"`) and be accepted, and the issuer would be compared as a string
against a `String` the caller passed (found by a differential comparison
against authlib).

Each is an `Oauth.HttpsIdentifier` — an RFC 3986 absolute URI with no
fragment and no userinfo, `https` to a host or `http` to a loopback host —
and the issuer an `Oauth.Issuer` (no query besides); the expected issuer
`parseAsMetadata` binds to is an `Issuer` too. A member that is not one is
refused (`MetadataError.notIdentifier`, naming the member and why), so an
`http://` endpoint to another host **has no inhabitant** in what the reader
returns (`HttpsIdentifier.place_cases`), and `parseAsMetadata_endpoints_https`
states it of the document: every endpoint member an accepted document
carries is a string that parses as an identifier, and is the field read.
`endpointsSpec`'s counter is the `String` reader this replaced.

Which rule is whose, sorted by kind (correctness, best practice, declared
strengthening):

| member | the rule | kind |
|---|---|---|
| `issuer` | RFC 8414 §2: "a URL that uses the "https" scheme and has no query or fragment components" | correctness |
| `jwks_uri` | RFC 8414 §2: "This URL MUST use the "https" scheme." | correctness |
| `authorization_endpoint` | RFC 6749 §3.1: "the authorization server MUST require the use of TLS … when sending requests to the authorization endpoint"; §3.1: "MUST NOT include a fragment component" | correctness (a conforming server cannot publish another scheme) |
| `token_endpoint` | RFC 6749 §3.2: "The authorization server MUST require the use of TLS … when sending requests to the token endpoint"; §10.4: "Refresh tokens MUST only be transmitted using TLS" | correctness |
| `registration_endpoint` | RFC 7591 §5: "the authorization server MUST require the use of a transport-layer security mechanism when sending requests to the registration endpoint" | correctness |
| `revocation_endpoint` | RFC 7009 §2: "URLs for token revocation endpoints MUST be HTTPS URLs" | correctness |
| `introspection_endpoint` | RFC 7662 §4: "the server MUST support Transport Layer Security (TLS)"; RFC 6749 §10.3: access tokens "MUST only be transmitted using TLS" | correctness (the client sends a token there) |
| all of the above, loopback `http` | a declared decision (`Oauth.Identifier`'s header): plaintext to this machine, every resolved address checked at the dial | declared deviation, one constructor of `RedirectTarget` |
| all of the above, no userinfo | RFC 9110 §4.2.4: "A sender MUST NOT generate the userinfo subcomponent" | correctness (for what we produce); a refusal of a non-conforming peer |

RFC 8414 §2 itself says only "URL of …" for the five endpoints; their `https`
comes from the RFCs that define each endpoint, which bind the server, and a
client that refuses an `http` one refuses only a server that does not
conform. MCP's authorization specification and OAuth 2.1 §1.5 say the same
for every endpoint, as best practice.

## Stricter than the RFC, and why

`code_challenge_methods_supported` is OPTIONAL in RFC 8414 §2, but MCP and
OAuth 2.1 require clients to refuse a server that does not advertise `S256`:
a server silent about PKCE may not enforce it, and the downgrade is invisible
to the client. So the reader refuses a document without `S256`
(`missingS256`), rather than leaving every client to remember.

## Refusing a server that offers no grant this client uses

RFC 8414 §2's `grant_types_supported` says which grants a server offers — its
stated default is `["authorization_code", "implicit"]` — and this client uses
the authorization code grant (with the PKCE verifier) and the refresh token. A
document that offers none of them is refused (`noSupportedGrant`), and the
refusal names both sides: the grants the server offered and the grants this
client uses.

The rule is a **declared strengthening**: RFC 8414 permits a server to offer
only `implicit` or only `client_credentials`, and a client may refuse it. The
two cases are kept apart in the code, because they
are not the same claim:

* `implicit` is not used, because RFC 9700 §2.1.2 and OAuth 2.1 say a client
  should not use it.
* `client_credentials` is **not supported yet**, not forbidden: support is a
  later addition to `Oauth.clientGrantTypes`. No type, theorem
  name or message here calls the grant insecure or refused.

`Oauth.GrantType`'s docstring is where the set and both reasons live. The set is
data, not a list of prohibitions, so supporting a grant is adding a member.
`parseAsMetadata_supportedGrant` is what every accepted document satisfies, and
`grantOfferSpec`'s counter is the reader that accepts any metadata at all.

## What the reader ignores

Every member it does not read: §2 "Additional authorization server metadata
parameters MAY also be used", §3.2 "Other claims MAY also be returned", and
§2.1's `signed_metadata`, which a consumer that does not support it MAY
ignore. The reader sees the document through `Oauth.Metadata.Lookup` and
reads exactly the members the renderer writes (`AsMetadata.ofLookup_readsOnly`),
so `parseAsMetadata_ignores`; `asReaderToleranceSpec` rejects the strict
reader ("deny unknown fields"), which would refuse a conforming server the day
it published a member registered after this code was written.

## A document that names a member twice is refused

RFC 8259 §4 says an object's names "SHOULD be unique"; neither RFC 8414 nor
RFC 9728 says anything about a repeat. But `Lookup` is first-wins
(`Jose.lookup_obj_cons`), and an ECMAScript peer reads the *last* occurrence,
so a document repeating `issuer` or `token_endpoint` is read differently by
two components of one stack — the parser differential JOSE refuses in its own
objects (`Rfc8259.JsonValue.duplicateName?`). The decision is to refuse it, by
the same one detector.
`AsMetadata.parseObject` applies `Oauth.Metadata.distinctMembers` where the
member list is still visible; `parseAsMetadata_repeated` and
`parseAsMetadata_noRepeatedMember` are the two directions, and
`asReaderDuplicateSpec`'s counter is the first-wins reader this replaced.
`parseObject_iff` is the refinement: the rule only ever *refuses* a document,
so what an accepted document reads is unchanged — the declared strengthening
(its cost to the tolerance theorem: inserting a second copy of a name the
document already carries makes the document refused, so `parseAsMetadata_ignores`
takes the premise that the document names each member once).
-/

namespace Oauth

open Jose (JsonValue)

/-- The base document's member names, in wire order — **the names an
extension's members must not be** (`Oauth.Metadata.Extra.fresh`). Defined
before the record because the record's extension slot is indexed by it.
Anything else RFC 8414 §2 or a later registration defines —
`ui_locales_supported`, `signed_metadata`, RFC 9728 §4's `protected_resources`,
… — is never published (`AsMetadata.toJson_unnamed`). -/
def AsMetadata.names : List String :=
  [ "authorization_details_types_supported", "authorization_endpoint"
  , "authorization_response_iss_parameter_supported", "client_id_metadata_document_supported"
  , "code_challenge_methods_supported", "dpop_signing_alg_values_supported", "grant_types_supported"
  , "introspection_endpoint"
  , "introspection_endpoint_auth_methods_supported", "introspection_signing_alg_values_supported"
  , "issuer", "jwks_uri", "registration_endpoint", "response_types_supported"
  , "revocation_endpoint", "revocation_endpoint_auth_methods_supported"
  , "revocation_endpoint_auth_signing_alg_values_supported", "scopes_supported"
  , "token_endpoint", "token_endpoint_auth_methods_supported"
  , "token_endpoint_auth_signing_alg_values_supported" ]

/-- The subset of RFC 8414 §2 metadata this tree reads and writes. -/
structure AsMetadata where
  /-- §2: "a URL that uses the "https" scheme and has no query or fragment
  components" — an `Issuer` (a `String` until 2026-11-21, farm M2). -/
  issuer : Issuer
  /-- §2 / RFC 6749 §3.1: an `HttpsIdentifier` (a `String` until 2026-11-21,
  farm M1; the module docstring's table says whose rule). -/
  authorizationEndpoint : HttpsIdentifier
  /-- §2 / RFC 6749 §3.2: where the code, the verifier and the client's
  credentials are sent — an `HttpsIdentifier` (farm M1). -/
  tokenEndpoint : HttpsIdentifier
  /-- §2: OPTIONAL, and "This URL MUST use the "https" scheme". Until
  2026-10-15 the reader required it, and so refused a conforming server that
  publishes no keys (an AS issuing opaque tokens; the MCP conformance suite's
  mock AS). -/
  jwksUri : Option HttpsIdentifier
  /-- §2 / RFC 7591 §3: where dynamic client registration happens, if offered. -/
  registrationEndpoint : Option HttpsIdentifier
  /-- §2 / RFC 7009 §2 `revocation_endpoint`: OPTIONAL. Read and
  written. -/
  revocationEndpoint : Option HttpsIdentifier := none
  /-- §2 `revocation_endpoint_auth_methods_supported`: "If omitted, the
  default is `client_secret_basic`". -/
  revocationAuthMethods : List String := []
  /-- §2 `revocation_endpoint_auth_signing_alg_values_supported`: "MUST be
  present if either of these authentication methods are specified in the
  `revocation_endpoint_auth_methods_supported` entry" (`private_key_jwt`,
  `client_secret_jwt`); "none" MUST NOT be used. -/
  revocationAuthSigningAlgs : List String := []
  /-- §2 `scopes_supported`. -/
  scopesSupported : List String
  /-- §2 `response_types_supported`. -/
  responseTypes : List String
  /-- §2 `grant_types_supported`. -/
  grantTypes : List String
  /-- RFC 7636 §6.2 `code_challenge_methods_supported`. Required to contain
  `S256` by the reader (see the module docstring). -/
  codeChallengeMethods : List String
  /-- §2 `token_endpoint_auth_methods_supported`. -/
  tokenEndpointAuthMethods : List String
  /-- §2 `token_endpoint_auth_signing_alg_values_supported`: the JWS
  algorithms the token endpoint accepts for `private_key_jwt` /
  `client_secret_jwt` assertions. §2: "This metadata MUST be present if either
  of these authentication methods are specified in the
  "token_endpoint_auth_methods_supported" entry. … The value "none" MUST NOT
  be used." Absent (`[]`) is emitted as no member at all. -/
  tokenEndpointAuthSigningAlgs : List String := []
  /-- RFC 9396 §10 `authorization_details_types_supported`. -/
  authorizationDetailsTypes : List String
  /-- RFC 9207 §3 `authorization_response_iss_parameter_supported`. -/
  issParameterSupported : Bool
  /-- draft-ietf-oauth-client-id-metadata-document §5
  `client_id_metadata_document_supported`. -/
  clientIdMetadataDocumentSupported : Bool
  /-- §2 / RFC 7662 `introspection_endpoint`, if offered. -/
  introspectionEndpoint : Option HttpsIdentifier
  /-- §2 `introspection_endpoint_auth_methods_supported`. -/
  introspectionAuthMethods : List String
  /-- RFC 9701 §6 `introspection_signing_alg_values_supported`. -/
  introspectionSigningAlgs : List String
  /-- **RFC 9449 §5.1 `dpop_signing_alg_values_supported`**: "the JWS alg
  values … supported by the authorization server for DPoP proof JWTs" — its
  presence signals DPoP support at all. A `List Jose.Alg`, so it cannot name
  `none` or a MAC (§4.3 step 5: "a registered asymmetric digital signature
  algorithm … is not none"): `Jose.Alg` has neither. Empty is "no DPoP", and
  is not published. Read from another server's document as the
  values this tree knows (`Jose.Alg.ofWire?`): an algorithm it does not know
  is one it could not sign a proof with, and dropping it refuses no
  conforming server. -/
  dpopSigningAlgs : List Jose.Alg := []
  /-- **The members an extension adds to the document** (RFC 6749 §8.2; the
  slot this record offers). `Extra.none`, the
  default, publishes exactly the base's table — byte-identical to the document
  this type published before the field existed. `fresh` makes a member that
  redefines a base member (`issuer`, `token_endpoint`) unrepresentable. -/
  extra : Metadata.Extra AsMetadata.names := Metadata.Extra.none AsMetadata.names
  deriving Repr, DecidableEq

/-- Why a metadata document was refused. -/
inductive MetadataError where
  | badJson
  | missingField (name : String)
  /-- The self-declared identifier is not the one the document was fetched
  under (RFC 8414 §3.3 / RFC 9728 §3.3). -/
  | identifierMismatch (m : IdentifierMismatch)
  /-- The server does not advertise PKCE S256. -/
  | missingS256
  /-- A URL member (the issuer, an endpoint, `jwks_uri`) is a string, but not
  an identifier this layer admits — not `https` (nor `http` to loopback), no
  host, a fragment, a userinfo, or an issuer with a query (module docstring,
  M1/M2). -/
  | notIdentifier (name : String) (why : IdentifierRefusal)
  /-- **The server offers no grant this client uses**: RFC 8414 §2's
  `grant_types_supported` (after §2's default), read into
  `Oauth.clientGrantTypes`, names none of them; the payload is the grants the
  server offered. One reason covers every such server, and it says what is
  missing from *this client*, never that an offered grant is forbidden: a
  document offering only `implicit` and one offering only `client_credentials`
  are refused alike (module docstring, and `Oauth.GrantType`). -/
  | noSupportedGrant (offered : List String)
  /-- **The document names a member twice.** RFC 8259 §4 says an object's names
  "SHOULD be unique", and a document that repeats `issuer` (or `token_endpoint`)
  is read first-wins by this reader and last-wins by an ECMAScript peer — two
  components of one stack disagreeing about which server the document names. So
  it is refused rather than resolved, the rule JOSE applies to its own objects
  (`Rfc8259.JsonValue.duplicateName?`). A declared Formality strengthening of
  RFC 8414 / RFC 9728, which say nothing about repeated names. The payload is
  the name repeated. -/
  | duplicateMember (name : String)
  deriving Repr, DecidableEq

/-- A list of strings joined with `", "`, by structural recursion on the list.
`String.intercalate` says the same thing, but its nested `where` recursion is
not one the kernel reduces, so a message it built could not be pinned by a
theorem; this printer's output is a value the kernel sees, which is what
`clientGrantTypesText_eq` below needs. -/
def joinNames : List String → String
  | [] => ""
  | [a] => a
  | a :: b :: rest => a ++ ", " ++ joinNames (b :: rest)

/-- **The grants this client uses, as the refusal's `supported:` list** — its
own wire names (`Oauth.clientGrantTypeNames`), joined. -/
def clientGrantTypesText : String := joinNames clientGrantTypeNames

/-- **The sentence names the client's own grants**: adding a grant to
`Oauth.clientGrantTypes` changes this text, and the theorem stops compiling. -/
theorem clientGrantTypesText_eq :
    clientGrantTypesText = "authorization_code, refresh_token" := rfl

/-- **The refusal, as a sentence** — the text a caller shows. The supported
list is this client's own (`clientGrantTypesText`); the offered one is the
document's, as written, so a caller sees which side lacks the grant and nothing
says an offered grant is wrong. -/
def MetadataError.describe : MetadataError → String
  | .badJson => "the document is not a JSON object (RFC 8414 §3)"
  | .missingField n => s!"{n} is absent or not of the type RFC 8414 §2 gives it"
  | .identifierMismatch m =>
    s!"the document declares '{m.declared}', not the identifier it was fetched for, '{m.expected}' \
      (RFC 8414 §3.3)"
  | .missingS256 => "the server does not advertise PKCE S256 (RFC 7636 §6.2)"
  | .notIdentifier n why => s!"{n} is not an identifier: {why.describe}"
  | .noSupportedGrant offered =>
    s!"the authorization server offers no grant this client supports \
      (supported: {clientGrantTypesText}; offered: {joinNames offered})"
  | .duplicateMember n =>
    s!"the document names the member '{n}' more than once, so which one it \
      means is the reader's choice (RFC 8259 §4); refused, not resolved"

instance : ToString MetadataError := ⟨MetadataError.describe⟩

namespace Metadata

/-- A required string member; absent or not a string is `missingField`. -/
def reqStr (get : Lookup) (name : String) : Except MetadataError String :=
  match get name >>= JsonValue.asString? with
  | some s => .ok s
  | none => .error (.missingField name)

/-- What a required string member read: the member, a JSON string. -/
theorem reqStr_ok {get : Lookup} {name s : String} (h : reqStr get name = .ok s) :
    get name = some (.str s) := by
  unfold reqStr at h
  cases hg : get name with
  | none => simp [hg] at h
  | some x =>
    simp only [hg, Option.bind_eq_bind, Option.bind_some] at h
    cases x <;> simp_all [JsonValue.asString?]

/-- An optional string member: absent is `none`, present-but-not-a-string is
an error rather than `none`. -/
def optStr (get : Lookup) (name : String) : Except MetadataError (Option String) :=
  match get name with
  | none => .ok none
  | some x => match x.asString? with
    | some s => .ok (some s)
    | none => .error (.missingField name)

/-- An optional array member: absent is `[]`, present-but-malformed is an
error rather than `[]`. -/
def optArr (get : Lookup) (name : String) : Except MetadataError (List String) :=
  match get name with
  | none => .ok []
  | some x => match x.asStringArray? with
    | some l => .ok l
    | none => .error (.missingField name)

/-- **A REQUIRED array member** (RFC 8414 §2's `response_types_supported`:
"response_types_supported REQUIRED"): absent is `missingField name` — the
refusal that names the member — and present-but-malformed is the same error,
as for `optArr`. The one difference from `optArr` is the one the RFC states: an
`optArr` reads an absent member as `[]`, and a reader that did so for a REQUIRED
member would accept a document that is not RFC 8414 (`asReaderRequiredSpec`'s
counter). A present empty array is the member present; §3.2's rule that a
server omits claims with zero elements is about what it publishes. -/
def reqArr (get : Lookup) (name : String) : Except MetadataError (List String) :=
  match get name with
  | none => .error (.missingField name)
  | some x => match x.asStringArray? with
    | some l => .ok l
    | none => .error (.missingField name)

/-- What a REQUIRED array member read: the member, an array of those strings. -/
theorem reqArr_ok {get : Lookup} {name : String} {l : List String} (h : reqArr get name = .ok l) :
    get name = some (.arr (l.map JsonValue.str)) := by
  unfold reqArr at h
  split at h
  · cases h
  · rename_i x hx
    split at h
    · rename_i l' hx2
      simp only [Except.ok.injEq] at h
      subst h
      simp [hx, JsonValue.asStringArray?_eq_some_iff.mp hx2]
    · cases h

/-- A required identifier member: a string (`reqStr`) that is an
`HttpsIdentifier`; otherwise `notIdentifier` with the reason. -/
def reqId (get : Lookup) (name : String) : Except MetadataError HttpsIdentifier := do
  let s ← reqStr get name
  (HttpsIdentifier.parse s).mapError (.notIdentifier name)

/-- An optional identifier member: absent is `none`; present, it must be a
string (`optStr`) that is an `HttpsIdentifier`. -/
def optId (get : Lookup) (name : String) : Except MetadataError (Option HttpsIdentifier) := do
  match ← optStr get name with
  | none => pure none
  | some s => some <$> (HttpsIdentifier.parse s).mapError (.notIdentifier name)

/-- The issuer member: a string that is an `Issuer`. -/
def reqIssuer (get : Lookup) (name : String) : Except MetadataError Issuer := do
  let s ← reqStr get name
  (Issuer.parse s).mapError (.notIdentifier name)

/-- Each string as an issuer identifier, or `notIdentifier`, in order. -/
def issuersOf (name : String) : List String → Except MetadataError (List Issuer)
  | [] => .ok []
  | s :: rest =>
    match Issuer.parse s with
    | .error e => .error (MetadataError.notIdentifier name e)
    | .ok i =>
      match issuersOf name rest with
      | .error e => .error e
      | .ok is => .ok (i :: is)

/-- **An array member of issuer identifiers** — RFC 9728 §2's
`authorization_servers`, whose entries RFC 8414 §2 defines. Absent is `[]`
(`optArr`), so a caller that requires the member checks emptiness; an entry
that is not a string is `missingField`, and one that is a string but not an
issuer identifier is `notIdentifier name why`. An accepted list therefore has
no member that is not an issuer (`reqIssuers_ok`). -/
def reqIssuers (get : Lookup) (name : String) : Except MetadataError (List Issuer) :=
  match optArr get name with
  | .error e => .error e
  | .ok l => issuersOf name l

/-- **A present, non-empty `optArr` member is the array it read**: `optArr`
answers `[]` for an absent member, so a non-empty answer means the member was
there (`asStringArray?_eq_some_iff`). -/
theorem optArr_ok_ne_nil {get : Lookup} {name : String} {l : List String}
    (h : optArr get name = .ok l) (hl : l ≠ []) :
    get name = some (.arr (l.map JsonValue.str)) := by
  unfold optArr at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    exact absurd rfl hl
  · rename_i x hx
    split at h
    · rename_i l' hx2
      simp only [Except.ok.injEq] at h
      subst h
      simp [hx, JsonValue.asStringArray?_eq_some_iff.mp hx2]
    · cases h

/-- Every entry `issuersOf` accepted is written as itself: the strings it read
are the issuers' `toString`s, in order. -/
theorem issuersOf_ok {name : String} (l : List String) :
    ∀ {is : List Issuer}, issuersOf name l = .ok is → l = is.map Issuer.toString := by
  induction l with
  | nil => intro is h; cases h; rfl
  | cons s rest ih =>
    intro is h
    unfold issuersOf at h
    split at h
    · cases h
    · rename_i i hi
      split at h
      · cases h
      · rename_i js hj
        cases h
        rw [ih hj, List.map_cons, Issuer.toString_parse hi]

/-- **What `reqIssuers` read is the member, exactly**: an array of the
issuers' strings, in order. A reader that dropped an entry it could not read
would break this (`tool/mutations.sh`, O43). -/
theorem reqIssuers_ok {get : Lookup} {name : String} {is : List Issuer}
    (h : reqIssuers get name = .ok is) (hne : is ≠ []) :
    get name = some (.arr (is.map fun i => .str i.toString)) := by
  unfold reqIssuers at h
  split at h
  · cases h
  · rename_i l hl
    have hlen : l = is.map Issuer.toString := issuersOf_ok l h
    have hl' : l ≠ [] := by rw [hlen]; simpa using hne
    rw [optArr_ok_ne_nil hl hl', hlen]
    simp [List.map_map]

/-- What a required identifier member read: the member, the identifier's string. -/
theorem reqId_ok {get : Lookup} {name : String} {i : HttpsIdentifier} (h : reqId get name = .ok i) :
    get name = some (.str i.toString) := by
  unfold reqId at h
  cases hs : reqStr get name with
  | error e => simp [hs, bind, Except.bind] at h
  | ok s =>
    simp only [hs, bind, Except.bind] at h
    cases hp : HttpsIdentifier.parse s with
    | error e => simp [hp, Except.mapError] at h
    | ok j =>
      simp only [hp, Except.mapError] at h
      cases h
      rw [HttpsIdentifier.toString_parse hp]; exact reqStr_ok hs

/-- What an optional identifier member read: absent, or the identifier's string. -/
theorem optId_ok {get : Lookup} {name : String} {o : Option HttpsIdentifier} (h : optId get name = .ok o) :
    get name = o.map (fun i => .str i.toString) := by
  unfold optId optStr at h
  cases hg : get name with
  | none => simp [hg, bind, Except.bind, pure, Except.pure] at h; subst h; rfl
  | some x =>
    simp only [hg, bind, Except.bind] at h
    cases hx : x.asString? with
    | none => simp [hx] at h
    | some s =>
      simp only [hx] at h
      cases hp : HttpsIdentifier.parse s with
      | error e => simp [hp, Except.mapError, Functor.map, Except.map] at h
      | ok j =>
        simp [hp, Except.mapError, Functor.map, Except.map] at h
        subst h
        simp only [Option.map_some, HttpsIdentifier.toString_parse hp]
        cases x <;> simp_all [JsonValue.asString?]

/-- What the issuer member read: the member, the issuer's string. -/
theorem reqIssuer_ok {get : Lookup} {name : String} {i : Issuer} (h : reqIssuer get name = .ok i) :
    get name = some (.str i.toString) := by
  unfold reqIssuer at h
  cases hs : reqStr get name with
  | error e => simp [hs, bind, Except.bind] at h
  | ok s =>
    simp only [hs, bind, Except.bind] at h
    cases hp : Issuer.parse s with
    | error e => simp [hp, Except.mapError] at h
    | ok j =>
      simp only [hp, Except.mapError] at h
      cases h
      rw [Issuer.toString_parse hp]; exact reqStr_ok hs

/-- A boolean member: anything but `true` or `false` is `false` — the
direction in which a malformed document cannot claim a capability. -/
def flag (get : Lookup) (name : String) : Bool :=
  match get name with
  | some (.bool b) => b
  | _ => false

end Metadata

/-- RFC 8414 §2's default for `grant_types_supported`, as written there. -/
def AsMetadata.defaultGrantTypes : List String := ["authorization_code", "implicit"]

/-- **The grants a document offers**, as it spells them: §2's member, or §2's
default when there is none. (The record cannot tell an absent member from an
empty one — `optArr` reads both as `[]`, and §3.2 forbids publishing the empty
array — so the default applies to both.) -/
def AsMetadata.offeredGrantsOf (grantTypes : List String) : List String :=
  if grantTypes = [] then AsMetadata.defaultGrantTypes else grantTypes

/-- **Does a list of offered grants include one this client uses?** (Values
`GrantType.ofWire?` does not know — an extension grant type, §4.5, or a string
that is no grant type — are dropped: this client cannot use them, so dropping
one can only refuse a document, never accept one.) -/
def AsMetadata.offersSupportedGrantOf (offered : List String) : Bool :=
  (offered.filterMap GrantType.ofWire?).any fun g => clientGrantTypes.contains g

/-- **RFC 8414 §2, `authorization_endpoint`**: "URL of the authorization
server's authorization endpoint [RFC6749]. This is REQUIRED unless no grant
types are supported that use the authorization endpoint." The grant types that
use it are the authorization code grant and the implicit grant (RFC 6749 §4.1,
§4.2); every other grant type RFC 6749 defines goes to the token endpoint only. -/
def AsMetadata.authorizationEndpointRequired (offered : List String) : Bool :=
  offered.any fun g => g == "authorization_code" || g == "implicit"

/-- **RFC 8414 §2, `token_endpoint`**: "URL of the authorization server's token
endpoint [RFC6749]. This is REQUIRED unless only the implicit grant type is
supported." Every grant type but `implicit` (RFC 6749 §4.2: the token comes
from the authorization endpoint) uses the token endpoint. -/
def AsMetadata.tokenEndpointRequired (offered : List String) : Bool :=
  offered.any fun g => g != "implicit"

/-- **`grant_types_supported`, read — and refused if it offers this client
nothing.** The member (`optArr`), then the verdict on the grants it offers
(§2's default applied): `noSupportedGrant` if none is one this client uses. -/
def AsMetadata.readGrants (get : Metadata.Lookup) : Except MetadataError (List String) :=
  match Metadata.optArr get "grant_types_supported" with
  | .error e => .error e
  | .ok gs =>
    if AsMetadata.offersSupportedGrantOf (AsMetadata.offeredGrantsOf gs) then .ok gs
    else .error (.noSupportedGrant (AsMetadata.offeredGrantsOf gs))

open Metadata in
/-- **Read the fields from the members, without the identity check.** Every
member is consulted through `get`, by name; nothing enumerates the object, and
`ofLookup_readsOnly` states what that buys.

**What is REQUIRED, from RFC 8414 §2** (a standard MUST is implemented):

* `issuer` — "REQUIRED. The authorization server's issuer identifier".
* `authorization_endpoint` — "This is REQUIRED unless no grant types are
  supported that use the authorization endpoint."
* `token_endpoint` — "This is REQUIRED unless only the implicit grant type is
  supported."
* `response_types_supported` — "response_types_supported REQUIRED"; read by
  `reqArr`, so an absent member is `missingField "response_types_supported"`.

`jwks_uri`, `scopes_supported` and the rest are OPTIONAL and stay so.

**The endpoints are read unconditionally, which is stricter than §2's two
"unless" clauses, and is declared** (`Oauth.AsMetadata.authorizationEndpointRequired`
and `tokenEndpointRequired` are §2's conditions). A document that offers no grant
this client uses is refused first, by name (`noSupportedGrant`) — so the
documents §2's clauses excuse (implicit only, no token endpoint;
`client_credentials` only, no authorization endpoint) are refused for what is
true of them, not for a member §2 does not require of them. What is left is a
document offering `refresh_token` and no authorization-code grant, whose
authorization endpoint §2 does not require and this client's login needs
(`ofLookup_rfcRequired` states the refinement: every member §2 requires is a
member the reader required). -/
def AsMetadata.ofLookup (get : Lookup) : Except MetadataError AsMetadata := do
  let issuer ← reqIssuer get "issuer"
  let grantTypes ← AsMetadata.readGrants get
  let authorizationEndpoint ← reqId get "authorization_endpoint"
  let tokenEndpoint ← reqId get "token_endpoint"
  let jwksUri ← optId get "jwks_uri"
  let registrationEndpoint ← optId get "registration_endpoint"
  let revocationEndpoint ← optId get "revocation_endpoint"
  let revocationAuthMethods ← optArr get "revocation_endpoint_auth_methods_supported"
  let revocationAuthSigningAlgs ← optArr get "revocation_endpoint_auth_signing_alg_values_supported"
  let scopesSupported ← optArr get "scopes_supported"
  let responseTypes ← reqArr get "response_types_supported"
  let codeChallengeMethods ← optArr get "code_challenge_methods_supported"
  let tokenEndpointAuthMethods ← optArr get "token_endpoint_auth_methods_supported"
  let tokenEndpointAuthSigningAlgs ← optArr get "token_endpoint_auth_signing_alg_values_supported"
  let authorizationDetailsTypes ← optArr get "authorization_details_types_supported"
  -- RFC 9207 §3's member, read by RFC 9207's one reader (the OIDC discovery
  -- reader uses the same function), so the two documents cannot disagree on
  -- what "advertised" means.
  let issParameterSupported := Oauth.issParameterSupportedIn get
  let clientIdMetadataDocumentSupported := flag get "client_id_metadata_document_supported"
  let introspectionEndpoint ← optId get "introspection_endpoint"
  let introspectionAuthMethods ← optArr get "introspection_endpoint_auth_methods_supported"
  let introspectionSigningAlgs ← optArr get "introspection_signing_alg_values_supported"
  let dpopSigningAlgs := (← optArr get "dpop_signing_alg_values_supported").filterMap Jose.Alg.ofWire?
  return { issuer, authorizationEndpoint, tokenEndpoint, jwksUri, registrationEndpoint
         , revocationEndpoint, revocationAuthMethods, revocationAuthSigningAlgs
         , scopesSupported, responseTypes, grantTypes
         , codeChallengeMethods, tokenEndpointAuthMethods, tokenEndpointAuthSigningAlgs, authorizationDetailsTypes
         , issParameterSupported, clientIdMetadataDocumentSupported
         , introspectionEndpoint, introspectionAuthMethods, introspectionSigningAlgs, dpopSigningAlgs }

/-- **The reader this change replaced**, as of 2026-11-26: every member read
through `get` by name, a document repeating a name resolved **first-wins**
(`Jose.lookup_obj_cons`). The counter of `asReaderDuplicateSpec`. -/
def AsMetadata.acceptsFirstWins (f : List (String × JsonValue)) :
    Except MetadataError AsMetadata :=
  AsMetadata.ofLookup (Metadata.Lookup.ofFields f)

/-- **The members of a document, read — unless they name a member twice.**

The duplicate rule (`Oauth.Metadata.distinctMembers`, formality-parse's
`duplicateName?` — the detector `Jose.parseJwt` and `Jose.parseJwks` refuse
with) applied where the document's member list is still in hand: it is the only
place a repeat can be seen, because `AsMetadata.ofLookup` sees a first-wins
`Lookup` by name (`Oauth.Metadata.Lookup`). The refusal carries the name
repeated. The rule can only refuse documents — what an accepted one reads is
the first-wins reading, unchanged (`parseObject_iff`). -/
def AsMetadata.parseObject (f : List (String × JsonValue)) : Except MetadataError AsMetadata :=
  match Metadata.distinctMembers f with
  | .error n => .error (.duplicateMember n)
  | .ok f => AsMetadata.ofLookup (Metadata.Lookup.ofFields f)

/-- **A document whose members name a member twice is refused, naming it** —
the regression theorem of the duplicate rule. -/
theorem AsMetadata.parseObject_repeated {f : List (String × JsonValue)} {n : String}
    (h : Metadata.repeatedMember? f = some n) :
    AsMetadata.parseObject f = .error (.duplicateMember n) := by
  unfold AsMetadata.parseObject Metadata.distinctMembers
  rw [h]

/-- **Every accepted document names each member once** — RFC 8259 §4's "SHOULD
be unique", as the reader's check. -/
theorem AsMetadata.parseObject_ok_nodup {f : List (String × JsonValue)} {md : AsMetadata}
    (h : AsMetadata.parseObject f = .ok md) : (f.map (·.1)).Nodup := by
  unfold AsMetadata.parseObject at h
  cases hd : Metadata.distinctMembers f with
  | error n => rw [hd] at h; cases h
  | ok g =>
    obtain ⟨-, hnone⟩ := Metadata.distinctMembers_ok hd
    exact (Metadata.repeatedMember?_none_iff f).mp hnone

/-- **The rule, exactly — and so the strengthening refines the reader it
replaced**: a member list is accepted iff it names each member once *and* the
first-wins reader accepts it, with the same record. The rule can only refuse a
document; it never changes what an accepted one reads. -/
theorem AsMetadata.parseObject_iff {f : List (String × JsonValue)} {md : AsMetadata} :
    AsMetadata.parseObject f = .ok md ↔
      Metadata.repeatedMember? f = none ∧ AsMetadata.acceptsFirstWins f = .ok md := by
  unfold AsMetadata.parseObject AsMetadata.acceptsFirstWins
  cases hd : Metadata.distinctMembers f with
  | error n =>
    have hr := Metadata.distinctMembers_error hd
    simp [hr]
  | ok g =>
    obtain ⟨hg, hnone⟩ := Metadata.distinctMembers_ok hd
    cases hg
    simp [hnone]

/-- Read the fields, without the identity check; a document that names a
member twice is refused (`parseObject`). -/
@[no_expose] def AsMetadata.parseFields (body : String) : Except MetadataError AsMetadata :=
  match Jose.Json.parse body with
  | some (.obj f) => AsMetadata.parseObject f
  | _ => .error .badJson

/-- **A body whose document repeats a member is refused**, naming it. -/
theorem AsMetadata.parseFields_repeated {body : String} {f : List (String × JsonValue)} {n : String}
    (hb : Jose.Json.parse body = some (.obj f)) (h : Metadata.repeatedMember? f = some n) :
    AsMetadata.parseFields body = .error (.duplicateMember n) := by
  unfold AsMetadata.parseFields
  rw [hb]
  exact AsMetadata.parseObject_repeated h

/-- **No accepted body repeats a member name** — the theorem a caller reads an
accepted document by. -/
theorem AsMetadata.parseFields_ok_nodup {body : String} {md : AsMetadata}
    (h : AsMetadata.parseFields body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧ (f.map (·.1)).Nodup := by
  unfold AsMetadata.parseFields at h
  split at h
  · rename_i f hb
    exact ⟨f, hb, AsMetadata.parseObject_ok_nodup h⟩
  · cases h

/-- **The URL members read are the document's members**: the issuer and each
endpoint is the member of that name, a JSON string — the identifier's string,
as written (`HttpsIdentifier.toString_parse`) — and an absent optional one is
an absent member. -/
theorem AsMetadata.ofLookup_urls {get : Metadata.Lookup} {md : AsMetadata}
    (h : AsMetadata.ofLookup get = .ok md) :
    get "issuer" = some (.str md.issuer.toString)
      ∧ get "authorization_endpoint" = some (.str md.authorizationEndpoint.toString)
      ∧ get "token_endpoint" = some (.str md.tokenEndpoint.toString)
      ∧ get "jwks_uri" = md.jwksUri.map (fun i => .str i.toString)
      ∧ get "registration_endpoint" = md.registrationEndpoint.map (fun i => .str i.toString)
      ∧ get "revocation_endpoint" = md.revocationEndpoint.map (fun i => .str i.toString)
      ∧ get "introspection_endpoint" = md.introspectionEndpoint.map (fun i => .str i.toString) := by
  unfold AsMetadata.ofLookup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals
    cases h
    try exact ⟨Metadata.reqIssuer_ok (by assumption), Metadata.reqId_ok (by assumption),
      Metadata.reqId_ok (by assumption), Metadata.optId_ok (by assumption),
      Metadata.optId_ok (by assumption), Metadata.optId_ok (by assumption),
      Metadata.optId_ok (by assumption)⟩

/-- **The issuer read is the document's `issuer` member**, a JSON string. -/
theorem AsMetadata.ofLookup_issuer {get : Metadata.Lookup} {md : AsMetadata}
    (h : AsMetadata.ofLookup get = .ok md) : get "issuer" = some (.str md.issuer.toString) :=
  (AsMetadata.ofLookup_urls h).1

/-! ## The grants a server offers

RFC 8414 §2 `grant_types_supported`: "A JSON array containing a list of the
OAuth 2.0 grant type values that this authorization server supports. The default
value is `["authorization_code", "implicit"]`." The record reads the member as
its strings (an absent array is `[]`, `optArr`), so §2's default is applied
here, where the verdict is taken — not in the record, which says what the
document said.

`Oauth.GrantType` is where the grant values and the client's own set live, with
the two reasons a grant is absent from it. The verdict is: **at least one grant
the server offers is one this client uses**. -/

/-- **The grants the document offers**, as it spells them
(`AsMetadata.offeredGrantsOf`, which `ofLookup` also decides by). -/
def AsMetadata.offeredGrantNames (md : AsMetadata) : List String :=
  AsMetadata.offeredGrantsOf md.grantTypes

/-- **The grants the document offers, as values this layer names.** A value
`ofWire?` does not know — an extension grant type (§4.5), or a string that is
no grant type — is dropped: this client cannot use it, so dropping it can only
refuse a document, never accept one. -/
def AsMetadata.offeredGrantTypes (md : AsMetadata) : List GrantType :=
  md.offeredGrantNames.filterMap GrantType.ofWire?

/-- **Does the server offer a grant this client uses?** -/
def AsMetadata.offersSupportedGrant (md : AsMetadata) : Bool :=
  AsMetadata.offersSupportedGrantOf md.offeredGrantNames

/-- The specification `offersSupportedGrant` decides: at least one offered
grant is in the client's set. -/
def HasSupportedGrant (md : AsMetadata) : Prop :=
  ∃ g ∈ md.offeredGrantTypes, g ∈ clientGrantTypes

/-- **The verdict is the specification**: `offersSupportedGrant` is `true`
exactly when an offered grant is one the client uses. -/
theorem offersSupportedGrant_iff (md : AsMetadata) :
    md.offersSupportedGrant = true ↔ HasSupportedGrant md := by
  simp [AsMetadata.offersSupportedGrant, AsMetadata.offersSupportedGrantOf, AsMetadata.offeredGrantTypes,
    HasSupportedGrant, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    cases hg : GrantType.ofWire? x with
    | none => simp [hg] at h
    | some g =>
      simp only [hg, decide_eq_true_eq] at h
      exact ⟨g, ⟨x, hx, hg⟩, h⟩
  · rintro ⟨g, ⟨a, ha, hg⟩, hm⟩
    exact ⟨a, ha, by simp [hg, hm]⟩

/-- **The reader's grant verdict**: the document, if it offers a grant this
client uses, and `noSupportedGrant` (carrying the grants it offered) if not. -/
def AsMetadata.checkGrants (md : AsMetadata) : Except MetadataError AsMetadata :=
  if md.offersSupportedGrant then .ok md
  else .error (.noSupportedGrant md.offeredGrantNames)

/-- **What passing the check means**: the document unchanged, offering a grant
this client uses. -/
theorem AsMetadata.checkGrants_ok {md md' : AsMetadata} (h : md.checkGrants = .ok md') :
    md' = md ∧ HasSupportedGrant md := by
  unfold AsMetadata.checkGrants at h
  split at h
  · rename_i hg
    cases h
    exact ⟨rfl, (offersSupportedGrant_iff md).mp hg⟩
  · cases h

/-- **Read an AS metadata document fetched for the issuer `expected`.**
Refuses a document whose issuer or endpoints are not identifiers
(`notIdentifier`, M1), one naming another issuer (§3.3), one that does not
advertise S256, one that offers no grant this client uses
(`noSupportedGrant`; the module docstring's "Refusing a server that offers no
grant this client uses" says why `implicit` and — for now — `client_credentials`
are not in `Oauth.clientGrantTypes`), and one that names a member twice
(`duplicateMember`; the declared strengthening, `Oauth.MetadataReader`). The
expected issuer is an `Issuer` (a `String` until 2026-11-21, farm M2): a caller
cannot ask for a document bound to `http://as.example` or to an issuer with a
query, because there is no such `Issuer`. -/
def parseAsMetadata (expected : Issuer) (body : String) : Except MetadataError AsMetadata := do
  let md ← AsMetadata.parseFields body
  let md ← (bindToExpected (·.issuer.toString) expected.toString md).mapError .identifierMismatch
  if "S256" ∉ md.codeChallengeMethods then throw .missingS256
  md.checkGrants

/-- What an accepted document is: the fields read, bound, with S256. -/
theorem parseAsMetadata_ok {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) :
    AsMetadata.parseFields body = .ok md ∧ md.issuer = expected ∧ "S256" ∈ md.codeChallengeMethods := by
  unfold parseAsMetadata at h
  cases hf : AsMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    cases hb : bindToExpected (·.issuer.toString) expected.toString md₀ with
    | error e => simp [hb, Except.mapError] at h
    | ok md₁ =>
      simp only [hb, Except.mapError] at h
      obtain ⟨rfl, hi⟩ := bindToExpected_ok hb
      split at h
      · cases h
      · rename_i hs
        cases hg : md₁.checkGrants with
        | error e => rw [hg] at h; cases h
        | ok md₂ =>
          simp only [hg, Except.ok.injEq] at h
          cases h
          obtain ⟨rfl, -⟩ := AsMetadata.checkGrants_ok hg
          exact ⟨rfl, Issuer.toString_injective hi, Classical.not_not.mp hs⟩

/-- **RFC 8414 §3.3, as a theorem**: every accepted document declares the issuer
it was fetched for — whatever the body says. -/
theorem parseAsMetadata_issuer {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) : md.issuer = expected :=
  (parseAsMetadata_ok h).2.1

/-- **…and PKCE S256 is advertised** by every accepted document. -/
theorem parseAsMetadata_s256 {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) : "S256" ∈ md.codeChallengeMethods :=
  (parseAsMetadata_ok h).2.2

/-- **A document that names a member twice is refused before anything is read
from it** — the identity check, S256 and the grants included. -/
theorem parseAsMetadata_repeated {expected : Issuer} {body : String}
    {f : List (String × JsonValue)} {n : String}
    (hb : Jose.Json.parse body = some (.obj f)) (h : Metadata.repeatedMember? f = some n) :
    parseAsMetadata expected body = .error (.duplicateMember n) := by
  unfold parseAsMetadata
  rw [AsMetadata.parseFields_repeated hb h]
  rfl

/-- **No accepted document names a member twice** — RFC 8259 §4 as a property
of every document `parseAsMetadata` accepts. -/
theorem parseAsMetadata_noRepeatedMember {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧ (f.map (·.1)).Nodup := by
  obtain ⟨hf, -, -⟩ := parseAsMetadata_ok h
  exact AsMetadata.parseFields_ok_nodup hf

/-- **Every accepted document offers at least one grant this client uses.**
What "a grant this client uses" means is `Oauth.clientGrantTypes`; today that
is `authorization_code` and `refresh_token`, so a server offering only
`implicit` or only `client_credentials` is refused. -/
theorem parseAsMetadata_supportedGrant {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) : HasSupportedGrant md := by
  unfold parseAsMetadata at h
  cases hf : AsMetadata.parseFields body with
  | error e => simp [hf, bind, Except.bind] at h
  | ok md₀ =>
    simp only [hf, bind, Except.bind] at h
    cases hb : bindToExpected (·.issuer.toString) expected.toString md₀ with
    | error e => simp [hb, Except.mapError] at h
    | ok md₁ =>
      simp only [hb, Except.mapError] at h
      split at h
      · cases h
      · rename_i _
        obtain ⟨rfl, hg⟩ := AsMetadata.checkGrants_ok h
        exact hg

/-- What an accepted body is: a JSON object that names each member once, read
by `ofLookup` — the first-wins reading, unchanged (`parseObject_iff`). -/
theorem AsMetadata.parseFields_ok {body : String} {md : AsMetadata} (h : AsMetadata.parseFields body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧ AsMetadata.ofLookup (Metadata.Lookup.ofFields f) = .ok md := by
  unfold AsMetadata.parseFields at h
  split at h
  · rename_i f hp
    exact ⟨f, hp, (AsMetadata.parseObject_iff.mp h).2⟩
  · cases h

/-- **What an accepted document's issuer comparison was made on**: the
`issuer` member of the object `Jose.Json.parse` read from the body — a JSON
string whose value is the expected issuer. What that value is in terms of the
body's characters (its escapes removed, RFC 8414 §4) is
`Oauth.Metadata.parseAsMetadata_issuer_denotes`, in `Oauth.All`: it needs
formality-parse's denotation theorem, which a module cannot import yet. -/
theorem parseAsMetadata_issuerMember {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧ Metadata.Lookup.ofFields f "issuer" = some (.str expected.toString) := by
  obtain ⟨hf, he, -⟩ := parseAsMetadata_ok h
  obtain ⟨f, hp, hl⟩ := AsMetadata.parseFields_ok hf
  exact ⟨f, hp, he ▸ AsMetadata.ofLookup_issuer hl⟩

/-- **The reader sees the body only through `Jose.Json.parse`**: two bodies
that parse to one value are read alike — whatever their spelling. -/
theorem parseAsMetadata_congr {expected : Issuer} {body body' : String}
    (h : Jose.Json.parse body = Jose.Json.parse body') :
    parseAsMetadata expected body = parseAsMetadata expected body' := by
  simp only [parseAsMetadata, AsMetadata.parseFields, h]

/-! ## Every endpoint an accepted document names is an identifier (M1)

The rule, stated of the document rather than of the record (whose type
already says it): every endpoint member an accepted document carries is a
JSON string that `HttpsIdentifier.parse` admits — `https` to a host, or `http`
to a loopback host (`HttpsIdentifier.place_cases`), no fragment, no
userinfo. -/

/-- The endpoint members (RFC 8414 §2 and the RFCs it registers them for):
every URL in the document a client sends something to, or fetches from,
besides the issuer. -/
def AsMetadata.endpointNames : List String :=
  [ "authorization_endpoint", "token_endpoint", "jwks_uri", "registration_endpoint"
  , "revocation_endpoint", "introspection_endpoint" ]

/-- A member value that is an identifier's string. -/
def IsIdentifierMember (x : JsonValue) : Prop :=
  ∃ s i, x = .str s ∧ HttpsIdentifier.parse s = .ok i

/-- **M1, as a property of a reader's verdict**: whatever it accepts carries,
under every endpoint name, nothing but an identifier. -/
def EndpointsAreIdentifiers (accepts : Metadata.Lookup → Bool) : Prop :=
  ∀ get, accepts get = true → ∀ n ∈ AsMetadata.endpointNames, ∀ x, get n = some x → IsIdentifierMember x

private theorem isIdentifierMember_of (i : HttpsIdentifier) : IsIdentifierMember (.str i.toString) :=
  ⟨_, i, rfl, HttpsIdentifier.parse_toString i⟩

private theorem isIdentifierMember_opt {o : Option HttpsIdentifier} {x : JsonValue}
    (h : o.map (fun i => JsonValue.str i.toString) = some x) : IsIdentifierMember x := by
  cases o with
  | none => cases h
  | some i => cases h; exact isIdentifierMember_of i

theorem AsMetadata.ofLookup_endpoints : EndpointsAreIdentifiers (fun get => (AsMetadata.ofLookup get).toBool) := by
  intro get hacc n hn x hx
  have hacc : (AsMetadata.ofLookup get).toBool = true := hacc
  cases hr : AsMetadata.ofLookup get with
  | error e => rw [hr] at hacc; cases hacc
  | ok md =>
    obtain ⟨-, ha, ht, hj, hreg, hrev, hint⟩ := AsMetadata.ofLookup_urls hr
    simp only [AsMetadata.endpointNames, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ha] at hx; cases hx; exact isIdentifierMember_of _
    · rw [ht] at hx; cases hx; exact isIdentifierMember_of _
    · rw [hj] at hx; exact isIdentifierMember_opt hx
    · rw [hreg] at hx; exact isIdentifierMember_opt hx
    · rw [hrev] at hx; exact isIdentifierMember_opt hx
    · rw [hint] at hx; exact isIdentifierMember_opt hx

/-- **M1 over response bodies**: every endpoint member of a document
`parseAsMetadata` accepts is an identifier. -/
theorem parseAsMetadata_endpoints_https {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) :
    ∃ f, Jose.Json.parse body = some (.obj f) ∧
      ∀ n ∈ AsMetadata.endpointNames, ∀ x, Metadata.Lookup.ofFields f n = some x → IsIdentifierMember x := by
  obtain ⟨hf, -, -⟩ := parseAsMetadata_ok h
  obtain ⟨f, hp, hl⟩ := AsMetadata.parseFields_ok hf
  refine ⟨f, hp, AsMetadata.ofLookup_endpoints _ ?_⟩
  simp [hl, Except.toBool]

/-- **…and so, by the type, `https` or loopback `http`**: the token endpoint
of an accepted document — where the code, the verifier and the client's
credentials go — has a scheme and a host with no userinfo, and is `https`
with a non-empty host or `http` to a loopback host. (Every other endpoint
field likewise: `HttpsIdentifier.place_cases`.) -/
theorem parseAsMetadata_tokenEndpoint_place {expected : Issuer} {body : String} {md : AsMetadata}
    (_ : parseAsMetadata expected body = .ok md) :
    ∃ sch a, md.tokenEndpoint.components.scheme = some sch ∧ md.tokenEndpoint.components.authority = some a ∧
      a.userinfo = none ∧
      ((Rfc3986.Normalize.lowerString sch = "https" ∧ a.host ≠ "") ∨
        (Rfc3986.Normalize.lowerString sch = "http" ∧ Url.LoopbackHost.isLoopback a.hostValue = true)) :=
  md.tokenEndpoint.place_cases

/-- **The reader this replaced, as a verdict** (to 2026-11-21): every member
read as before — the issuer and the endpoints as strings, `reqStr` and
`optStr`, whatever the string. The counter of `endpointsSpec`. -/
def AsMetadata.acceptsStrings (get : Metadata.Lookup) : Bool :=
  (do
    let _ ← Metadata.reqStr get "issuer"
    let _ ← Metadata.reqStr get "authorization_endpoint"
    let _ ← Metadata.reqStr get "token_endpoint"
    let _ ← Metadata.optStr get "jwks_uri"
    let _ ← Metadata.optStr get "registration_endpoint"
    let _ ← Metadata.optStr get "revocation_endpoint"
    let _ ← Metadata.optArr get "revocation_endpoint_auth_methods_supported"
    let _ ← Metadata.optArr get "revocation_endpoint_auth_signing_alg_values_supported"
    let _ ← Metadata.optArr get "scopes_supported"
    let _ ← Metadata.optArr get "response_types_supported"
    let _ ← Metadata.optArr get "grant_types_supported"
    let _ ← Metadata.optArr get "code_challenge_methods_supported"
    let _ ← Metadata.optArr get "token_endpoint_auth_methods_supported"
    let _ ← Metadata.optArr get "token_endpoint_auth_signing_alg_values_supported"
    let _ ← Metadata.optArr get "authorization_details_types_supported"
    let _ ← Metadata.optStr get "introspection_endpoint"
    let _ ← Metadata.optArr get "introspection_endpoint_auth_methods_supported"
    let _ ← Metadata.optArr get "introspection_signing_alg_values_supported"
    let _ ← Metadata.optArr get "dpop_signing_alg_values_supported"
    pure () : Except MetadataError Unit).toBool

/-- The farm's M1 case: the members of a well-formed document whose
`token_endpoint` is plaintext to another host. -/
def plaintextTokenEndpointFields : List (String × JsonValue) :=
  [ ("issuer", .str "https://as.example")
  , ("authorization_endpoint", .str "https://as.example/authorize")
  , ("token_endpoint", .str "http://evil.example/x")
  , ("response_types_supported", .arr [.str "code"])
  , ("code_challenge_methods_supported", .arr [.str "S256"]) ]

/-- **M1, with teeth.** The `String` reader accepts a document whose token
endpoint is `http://evil.example/x` — where the client would send the code,
the PKCE verifier and its credentials in clear. -/
def endpointsSpec : Formality.Spec (Metadata.Lookup → Bool) where
  prop := EndpointsAreIdentifiers
  impl := fun get => (AsMetadata.ofLookup get).toBool
  satisfies := AsMetadata.ofLookup_endpoints
  counter := AsMetadata.acceptsStrings
  rejects := by
    intro h
    have hacc : AsMetadata.acceptsStrings (Metadata.Lookup.ofFields plaintextTokenEndpointFields) = true := by
      kernel_decide
    have hx : Metadata.Lookup.ofFields plaintextTokenEndpointFields "token_endpoint"
        = some (.str "http://evil.example/x") := rfl
    obtain ⟨s, i, hs, hp⟩ := h _ hacc "token_endpoint" (by decide) _ hx
    cases hs
    have hr : (HttpsIdentifier.parse "http://evil.example/x").toBool = false := by kernel_decide
    rw [hp] at hr
    cases hr

/-! ## Publishing

The document is written as its table of members (`Oauth.Metadata`), not as
JSON: one row per RFC 8414 §2 member this tree publishes, its kind saying when
it appears. §3.2's "claims with zero elements MUST be omitted" is then the
kind `strs`, not a test each row has to remember. -/

open Metadata

/-- **The document's members**: RFC 8414 §2 (and RFC 7636 §6.2, RFC 9396 §10,
RFC 9207 §3, RFC 7662 / RFC 9701, the client-ID-metadata draft §5), one row
each. -/
def AsMetadata.members (md : AsMetadata) : List Member :=
  [ .strs "authorization_details_types_supported" md.authorizationDetailsTypes
  , .str "authorization_endpoint" md.authorizationEndpoint.toString
  , .flag "authorization_response_iss_parameter_supported" md.issParameterSupported
  , .flag "client_id_metadata_document_supported" md.clientIdMetadataDocumentSupported
  , .strs "code_challenge_methods_supported" md.codeChallengeMethods
  , .strs "dpop_signing_alg_values_supported" (md.dpopSigningAlgs.map Jose.Alg.wire)
  , .strs "grant_types_supported" md.grantTypes
  , .opt "introspection_endpoint" (md.introspectionEndpoint.map (·.toString))
  , .strs "introspection_endpoint_auth_methods_supported" md.introspectionAuthMethods
  , .strs "introspection_signing_alg_values_supported" md.introspectionSigningAlgs
  , .str "issuer" md.issuer.toString
  , .opt "jwks_uri" (md.jwksUri.map (·.toString))
  , .opt "registration_endpoint" (md.registrationEndpoint.map (·.toString))
  , .strs "response_types_supported" md.responseTypes
  , .opt "revocation_endpoint" (md.revocationEndpoint.map (·.toString))
  , .strs "revocation_endpoint_auth_methods_supported" md.revocationAuthMethods
  , .strs "revocation_endpoint_auth_signing_alg_values_supported" md.revocationAuthSigningAlgs
  , .strs "scopes_supported" md.scopesSupported
  , .str "token_endpoint" md.tokenEndpoint.toString
  , .strs "token_endpoint_auth_methods_supported" md.tokenEndpointAuthMethods
  , .strs "token_endpoint_auth_signing_alg_values_supported" md.tokenEndpointAuthSigningAlgs ]

theorem AsMetadata.members_names (md : AsMetadata) : md.members.map Member.name = AsMetadata.names :=
  rfl

theorem AsMetadata.names_nodup : AsMetadata.names.Nodup := by decide

/-- Every endpoint member is one the reader reads and the publisher writes. -/
theorem AsMetadata.endpointNames_sub : ∀ n ∈ AsMetadata.endpointNames, n ∈ AsMetadata.names := by decide

/-- **The table is in wire order** — sorted by name, the order the document
was served in while it was a `Lean.Json.mkObj` (until 2026-11-11). A row added
out of place would change the bytes on a live endpoint; this refuses it. -/
theorem AsMetadata.names_sorted : Sorted AsMetadata.names := by kernel_decide

/-- **The document's member list**: the base's table, then the extension's. -/
def AsMetadata.merged (md : AsMetadata) : List Member := md.extra.append md.members

/-- **The document an authorization server publishes.** -/
def AsMetadata.toJson (md : AsMetadata) : JsonValue := document md.merged

/-- **What a client reading the document finds, for every record and key**:
exactly the merged list's published members. -/
theorem AsMetadata.toJson_faithful : Faithful AsMetadata.merged AsMetadata.toJson := fun md k =>
  document_faithful md.merged k

/-- **RFC 8414 §3.2**: no member of the published document is an empty array. -/
theorem AsMetadata.toJson_omitsEmpty (md : AsMetadata) : OmitsEmpty md.toJson :=
  AsMetadata.toJson_faithful.omitsEmpty md

private theorem members_names_sub (md : AsMetadata) :
    ∀ m ∈ md.members, m.name ∈ AsMetadata.names := by
  intro m hm
  rw [← AsMetadata.members_names md]
  exact List.mem_map_of_mem hm

/-- **A row of the base's table is found with its emission — whatever the
extension adds.** This is "an extension cannot redefine a base member" on the
document: `issuer`, `token_endpoint` and every other base member read as the
record says. -/
theorem AsMetadata.toJson_member (md : AsMetadata) {m : Member} (hm : m ∈ md.members) :
    md.toJson.lookup m.name = m.emit.map Prod.snd := by
  rw [AsMetadata.toJson_faithful md]
  exact md.extra.published_base (by rw [AsMetadata.members_names]; exact AsMetadata.names_nodup)
    (members_names_sub md) hm

/-- An extension's own member is published as its emission. -/
theorem AsMetadata.toJson_extra (md : AsMetadata) {m : Member} (hm : m ∈ md.extra.members) :
    md.toJson.lookup m.name = m.emit.map Prod.snd := by
  rw [AsMetadata.toJson_faithful md]
  exact md.extra.published_extra (by rw [AsMetadata.members_names]; exact AsMetadata.names_nodup)
    (members_names_sub md) hm

/-- **Every name the document can carry**: the base's, then the extension's. -/
def AsMetadata.allNames (md : AsMetadata) : List String :=
  AsMetadata.names ++ md.extra.members.map Member.name

/-- **Nothing outside the base's table and the extension's is published.** -/
theorem AsMetadata.toJson_unnamed (md : AsMetadata) {k : String} (h : k ∉ md.allNames) :
    md.toJson.lookup k = none := by
  rw [AsMetadata.toJson_faithful md]
  refine md.extra.published_none (ms := md.members) ?_ ?_
  · rw [AsMetadata.members_names]
    exact fun hk => h (List.mem_append_left _ hk)
  · intro he
    exact h (List.mem_append_right _ he)

/-- **§2's REQUIRED identifiers are always published** — the issuer and, since
the authorization-code grant is the only one this tree speaks, both endpoints. -/
theorem AsMetadata.toJson_required (md : AsMetadata) :
    md.toJson.lookup "issuer" = some (.str md.issuer.toString)
      ∧ md.toJson.lookup "authorization_endpoint" = some (.str md.authorizationEndpoint.toString)
      ∧ md.toJson.lookup "token_endpoint" = some (.str md.tokenEndpoint.toString) :=
  ⟨md.toJson_member (m := .str "issuer" md.issuer.toString) (by simp [AsMetadata.members]),
   md.toJson_member (m := .str "authorization_endpoint" md.authorizationEndpoint.toString)
     (by simp [AsMetadata.members]),
   md.toJson_member (m := .str "token_endpoint" md.tokenEndpoint.toString) (by simp [AsMetadata.members])⟩

/-- An array member is published exactly when the record's list is non-empty,
with that list. -/
theorem AsMetadata.toJson_strs (md : AsMetadata) {n : String} {l : List String}
    (hm : Member.strs n l ∈ md.members) :
    md.toJson.lookup n = if l = [] then none else some (strArray l) := by
  have := md.toJson_member hm
  rw [Member.emit_strs] at this
  simp only [Member.name] at this
  rw [this]; split <;> rfl

/-- An optional string member is published exactly when the record has one. -/
theorem AsMetadata.toJson_opt (md : AsMetadata) {n : String} {o : Option String}
    (hm : Member.opt n o ∈ md.members) :
    md.toJson.lookup n = o.map JsonValue.str := by
  have := md.toJson_member hm
  rw [Member.emit_opt] at this
  simp only [Member.name] at this
  rw [this]; cases o <;> rfl

/-- Its serialisation, through `formality-parse`'s total printer — members in
the table's (sorted) order, the bytes `Lean.Json`'s printer wrote
(`Oauth.LeanJsonBytes.AsMetadata.render_eq_legacy`). -/
def AsMetadata.render (md : AsMetadata) : String := md.toJson.printD

/-! ### The regression this replaced

The earlier renderer, kept as the `Spec`'s counter: five
of its eight array members written whatever their length. Every deployment
whose resources enforce no RAR type published
`"authorization_details_types_supported":[]` (RFC 8414 §2 allows
such members to be omitted). -/

/-- The renderer that writes array members whether or not they are empty. -/
def AsMetadata.toJsonWritingEmpty (md : AsMetadata) : JsonValue :=
  .obj <| (
    [ ("issuer", .str md.issuer.toString)
    , ("authorization_endpoint", .str md.authorizationEndpoint.toString)
    , ("token_endpoint", .str md.tokenEndpoint.toString)
    , ("response_types_supported", strArray md.responseTypes)
    , ("grant_types_supported", strArray md.grantTypes)
    , ("code_challenge_methods_supported", strArray md.codeChallengeMethods)
    , ("token_endpoint_auth_methods_supported", strArray md.tokenEndpointAuthMethods)
    , ("authorization_details_types_supported", strArray md.authorizationDetailsTypes)
    , ("authorization_response_iss_parameter_supported", .bool md.issParameterSupported)
    , ("client_id_metadata_document_supported", .bool md.clientIdMetadataDocumentSupported) ]
      : List (String × JsonValue))
    ++ (match md.jwksUri with | some u => [("jwks_uri", .str u.toString)] | none => [])
    ++ (match md.registrationEndpoint with | some u => [("registration_endpoint", .str u.toString)] | none => [])
    ++ (if md.scopesSupported.isEmpty then [] else [("scopes_supported", strArray md.scopesSupported)])
    ++ (match md.introspectionEndpoint with | some u => [("introspection_endpoint", .str u.toString)] | none => [])
    ++ (if md.introspectionAuthMethods.isEmpty then []
        else [("introspection_endpoint_auth_methods_supported", strArray md.introspectionAuthMethods)])
    ++ (if md.introspectionSigningAlgs.isEmpty then []
        else [("introspection_signing_alg_values_supported", strArray md.introspectionSigningAlgs)])

/-- An AS whose resources enforce no RAR type — the live one's shape. -/
def sampleAsWithoutRar : AsMetadata :=
  { issuer := .ofLiteral "https://as.example", authorizationEndpoint := .ofLiteral "https://as.example/authorize"
  , tokenEndpoint := .ofLiteral "https://as.example/token", jwksUri := none, registrationEndpoint := none
  , scopesSupported := [], responseTypes := ["code"], grantTypes := ["authorization_code"]
  , codeChallengeMethods := ["S256"], tokenEndpointAuthMethods := ["none"]
  , authorizationDetailsTypes := [], issParameterSupported := true
  , clientIdMetadataDocumentSupported := false, introspectionEndpoint := none
  , introspectionAuthMethods := [], introspectionSigningAlgs := [] }

/-! ### The grants a server offers, exercised

Three records: one that omits `grant_types_supported` (§2's default, which
offers the code grant), one that offers only `implicit`, and one that offers
only `client_credentials`. The last two are refused; the reasons are not the
same, and only the first of them is about security. -/

/-- The sample with the member absent — the record's spelling of "not
published", which `offeredGrantNames` reads as §2's default. -/
def asMetadataNoGrantMember : AsMetadata := { sampleAsWithoutRar with grantTypes := [] }

/-- A server offering only the implicit grant. -/
def onlyImplicit : AsMetadata := { sampleAsWithoutRar with grantTypes := ["implicit"] }

/-- A server offering only the client credentials grant. -/
def onlyClientCredentials : AsMetadata :=
  { sampleAsWithoutRar with grantTypes := ["client_credentials"] }

/-- **§2's default, applied**: a document without `grant_types_supported`
offers the code grant and the implicit one, in §2's order — and the client
uses the first. -/
theorem asMetadataNoGrantMember_types :
    asMetadataNoGrantMember.offeredGrantTypes = [.authorizationCode, .implicit] := rfl

/-- **…and it is accepted**, because §2's default offers the code grant. A
reader that treated an absent member as "no grants" would refuse every server
that relies on the default. -/
theorem asMetadataNoGrantMember_accepted :
    asMetadataNoGrantMember.offersSupportedGrant = true := by decide

/-- **A server offering only the implicit grant is refused**, carrying the
grant it offered. RFC 9700 §2.1.2 and OAuth 2.1 say a client should not use
the grant, and this one does not (`Oauth.implicit_notSupported`). -/
theorem onlyImplicit_refused :
    onlyImplicit.checkGrants = .error (.noSupportedGrant ["implicit"]) := by
  have h : onlyImplicit.offersSupportedGrant = false := by decide
  simp only [AsMetadata.checkGrants, h, Bool.false_eq_true, ite_false]
  rfl

/-- **…and so is a server offering only client credentials — because this
client does not support that grant yet**, not because anything
forbids it. When the grant joins `Oauth.clientGrantTypes`, this theorem is what
changes: it records today's behaviour, not a prohibition. -/
theorem onlyClientCredentials_notYetSupported :
    onlyClientCredentials.checkGrants = .error (.noSupportedGrant ["client_credentials"]) := by
  have h : onlyClientCredentials.offersSupportedGrant = false := by decide
  simp only [AsMetadata.checkGrants, h, Bool.false_eq_true, ite_false]
  rfl

/-- **Client credentials beside the code grant is accepted** — the rule is
"offers no grant this client uses", not "offers a grant we do not use". Nothing
here makes the grant unwelcome; a server that offers it *and* the code grant is
exactly the server this client signs in to. -/
theorem codeAndClientCredentials_accepted :
    ({ sampleAsWithoutRar with
       grantTypes := ["authorization_code", "client_credentials"] }).offersSupportedGrant = true := by
  decide

/-- **Every server this reader accepts offers a grant the client uses — with
teeth.** The counter is "accept any metadata": the reader before this check,
which accepts the implicit-only server that `onlyImplicit_refused` refuses. -/
def grantOfferSpec : Formality.Spec (AsMetadata → Bool) where
  prop := fun accepts => ∀ md, accepts md = true → HasSupportedGrant md
  impl := AsMetadata.offersSupportedGrant
  satisfies := fun md h => (offersSupportedGrant_iff md).mp h
  counter := fun _ => true
  rejects := by
    intro h
    have hg : HasSupportedGrant onlyImplicit := h onlyImplicit rfl
    rw [← offersSupportedGrant_iff] at hg
    have hr : onlyImplicit.offersSupportedGrant = false := by decide
    rw [hr] at hg
    cases hg

/-! ### The extension slot, exercised

RFC 6749 §8.2 lets an extension add metadata parameters, and the slot is
`AsMetadata.extra`. One member added to a record that publishes none is
published beside the base's table, and the base's members read as the record
says — the two halves of "the slot works, and it cannot shadow". -/

/-- An extension member this tree does not define itself. -/
def exampleExtra : Metadata.Extra AsMetadata.names :=
  Metadata.Extra.singleton (.str "example_parameter" "v") (by decide)

/-- The sample record, with one extension member. -/
def sampleWithExtra : AsMetadata := { sampleAsWithoutRar with extra := exampleExtra }

/-- **The slot publishes** the extension's member, as its emission. -/
theorem sampleWithExtra_publishes :
    sampleWithExtra.toJson.lookup "example_parameter" = some (.str "v") := by
  have h := sampleWithExtra.toJson_extra (m := .str "example_parameter" "v")
    (by simp [sampleWithExtra, exampleExtra, Metadata.Extra.singleton])
  simpa [Member.name, Member.emit] using h

/-- **…and the base's members are untouched**: the extension cannot redefine
`issuer`, whatever it adds. -/
theorem sampleWithExtra_issuer :
    sampleWithExtra.toJson.lookup "issuer" = some (.str "https://as.example") := by
  have h := sampleWithExtra.toJson_member (m := .str "issuer" "https://as.example")
    (by simp [sampleWithExtra, sampleAsWithoutRar, AsMetadata.members])
  simpa [Member.name, Member.emit] using h

/-- **The published document says exactly what the record says, under §3.2 —
with teeth.** The counter is the renderer this replaced: on an AS with no RAR
type it publishes the empty array. -/
def asMetadataSpec : Formality.Spec (AsMetadata → JsonValue) where
  prop := Faithful AsMetadata.merged
  impl := AsMetadata.toJson
  satisfies := AsMetadata.toJson_faithful
  counter := AsMetadata.toJsonWritingEmpty
  rejects := by
    intro h
    have hc := h sampleAsWithoutRar "authorization_details_types_supported"
    have hx : sampleAsWithoutRar.extra = Metadata.Extra.none AsMetadata.names := rfl
    have hp : published sampleAsWithoutRar.merged "authorization_details_types_supported" = none := by
      rw [AsMetadata.merged, hx, Metadata.Extra.append_none]
      rfl
    rw [hp] at hc
    -- The counter writes the member, as `[]`.
    have hw : (AsMetadata.toJsonWritingEmpty sampleAsWithoutRar).lookup
        "authorization_details_types_supported" = some (.arr []) := by kernel_decide
    rw [hw] at hc
    cases hc


/-! ## What the reader ignores (RFC 8414 §2, §2.1, §3.2)

§2: "Additional authorization server metadata parameters MAY also be used."
§3.2: "Other claims MAY also be returned." §2.1: "Consumers of the metadata
MAY ignore the signed metadata if they do not support this feature." A client
that refused a member it does not know would refuse a conforming server the
day a later RFC registers one (RFC 9728 §4's `protected_resources` is such a
member). `Oauth.Metadata.ReadsOnly` is the rule (`Oauth.MetadataReader`). -/

/-- **The reader consults exactly the members the publisher writes**
(`AsMetadata.names`, the renderer's table) and nothing else: two documents
that agree on those members are read alike. -/
theorem AsMetadata.ofLookup_readsOnly : ReadsOnly AsMetadata.names AsMetadata.ofLookup := by
  intro get get' h
  have e : ∀ n, n ∈ AsMetadata.names → get n = get' n := h
  simp (disch := decide) only [AsMetadata.ofLookup, Metadata.reqIssuer, Metadata.reqId, Metadata.optId,
    Metadata.reqStr, Metadata.optStr, Metadata.optArr, Metadata.reqArr, Metadata.flag,
    AsMetadata.readGrants, AsMetadata.offersSupportedGrantOf, AsMetadata.offeredGrantsOf, Oauth.issParameterSupportedIn, e]

/-- **A member the reader does not understand is ignored**: added to a
document that names each member once, it does not change what
`parseAsMetadata` returns — the issuer binding and the S256 requirement
included.

The `hd `premise is what the duplicate rule (2026-11-26) costs this theorem: a
member may be ignored *as a parameter*, but the document it is added to must
still be one the reader accepts. A second copy of a name the document already
carries — read or not — is not "an additional parameter": it makes two readers
of the document disagree about which member is meant, and is refused
(`parseAsMetadata_repeated`). -/
theorem parseAsMetadata_ignores {expected : Issuer} {body body' : String} {f₁ f₂ : List (String × JsonValue)}
    {k : String} {x : JsonValue} (hk : k ∉ AsMetadata.names)
    (hd : ((f₁ ++ (k, x) :: f₂).map (·.1)).Nodup)
    (hb : Jose.Json.parse body = some (.obj (f₁ ++ (k, x) :: f₂)))
    (hb' : Jose.Json.parse body' = some (.obj (f₁ ++ f₂))) :
    parseAsMetadata expected body = parseAsMetadata expected body' := by
  have hd' : ((f₁ ++ f₂).map (·.1)).Nodup := by
    refine List.Sublist.nodup ?_ hd
    simp only [List.map_append, List.map_cons]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self k (f₂.map (·.1)))
  have hnone : Metadata.repeatedMember? (f₁ ++ (k, x) :: f₂) = none :=
    (Metadata.repeatedMember?_none_iff _).mpr hd
  have hnone' : Metadata.repeatedMember? (f₁ ++ f₂) = none :=
    (Metadata.repeatedMember?_none_iff _).mpr hd'
  have hf : AsMetadata.parseFields body = AsMetadata.parseFields body' := by
    simp only [AsMetadata.parseFields, hb, hb', AsMetadata.parseObject, Metadata.distinctMembers, hnone,
      hnone']
    exact AsMetadata.ofLookup_readsOnly.ignores f₁ k x f₂ hk
  simp only [parseAsMetadata, hf]

/-- **§2.1: `signed_metadata` is not read** — so it is ignored
(`parseAsMetadata_ignores`), the option RFC 8414 gives a consumer that does
not support it. -/
theorem AsMetadata.signedMetadata_unread : "signed_metadata" ∉ AsMetadata.names := by decide

/-- The members of a well-formed document (the shape of `sampleAsWithoutRar`). -/
def sampleAsFields : List (String × JsonValue) :=
  [ ("issuer", .str "https://as.example")
  , ("authorization_endpoint", .str "https://as.example/authorize")
  , ("token_endpoint", .str "https://as.example/token")
  , ("response_types_supported", .arr [.str "code"])
  , ("code_challenge_methods_supported", .arr [.str "S256"]) ]

/-- **Unknown members ignored, with teeth.** The counter is the strict reader
("deny unknown fields"): it refuses the document above the moment it also
carries `service_documentation`, a §2 member this tree does not read. -/
def asReaderToleranceSpec : Formality.Spec (List (String × JsonValue) → Except MetadataError AsMetadata) where
  prop := IgnoresUnknown AsMetadata.names
  impl := fun f => AsMetadata.ofLookup (Lookup.ofFields f)
  satisfies := AsMetadata.ofLookup_readsOnly.ignores
  counter := refusesUnknown AsMetadata.names .badJson (fun f => AsMetadata.ofLookup (Lookup.ofFields f))
  rejects := by
    intro h
    have hc := h sampleAsFields "service_documentation" (.str "https://as.example/docs") [] (by decide)
    have hall : (sampleAsFields ++ [("service_documentation", JsonValue.str "https://as.example/docs")]).all
        (fun kv => decide (kv.1 ∈ AsMetadata.names)) = false := by kernel_decide
    have hall' : (sampleAsFields ++ []).all (fun kv => decide (kv.1 ∈ AsMetadata.names)) = true := by
      kernel_decide
    have hok : (AsMetadata.ofLookup (Lookup.ofFields (sampleAsFields ++ []))).toBool = true := by
      kernel_decide
    simp only [refusesUnknown, hall, hall', Bool.false_eq_true, ite_false, ite_true] at hc
    rw [← hc] at hok
    cases hok

/-- The farm's duplicate-member case: a well-formed document that names
`token_endpoint` twice — the first occurrence the server's own endpoint, the
second another host. An ECMAScript peer reads the second. -/
def duplicateTokenEndpointFields : List (String × JsonValue) :=
  [ ("token_endpoint", .str "https://as.example/token")
  , ("token_endpoint", .str "https://evil.example/token")
  , ("issuer", .str "https://as.example")
  , ("authorization_endpoint", .str "https://as.example/authorize")
  , ("response_types_supported", .arr [.str "code"])
  , ("code_challenge_methods_supported", .arr [.str "S256"]) ]

/-- The witness, by the detector's equations (`repeatedMember?_cons_cons`). -/
theorem duplicateTokenEndpointFields_repeated :
    Metadata.repeatedMember? duplicateTokenEndpointFields = some "token_endpoint" := by
  unfold duplicateTokenEndpointFields
  exact Metadata.repeatedMember?_cons_cons

/-- **A document that names a member twice is refused, with teeth.** The
counter is the reader this replaced (to 2026-11-26): it resolved the repeat
first-wins and accepted the document above, so the client would send its code,
PKCE verifier and credentials to whichever of the two endpoints the *other*
reader of the same document picked. `parseObject_iff` says the rule refuses
only — what an accepted document reads is the same as before. -/
def asReaderDuplicateSpec : Formality.Spec (List (String × JsonValue) → Except MetadataError AsMetadata) where
  prop := fun read => ∀ f n, Metadata.repeatedMember? f = some n → ∃ e, read f = .error e
  impl := AsMetadata.parseObject
  satisfies := fun f n h => ⟨.duplicateMember n, AsMetadata.parseObject_repeated h⟩
  counter := AsMetadata.acceptsFirstWins
  rejects := by
    intro h
    obtain ⟨e, he⟩ := h duplicateTokenEndpointFields "token_endpoint" duplicateTokenEndpointFields_repeated
    have hacc : (AsMetadata.acceptsFirstWins duplicateTokenEndpointFields).toBool = true := by
      kernel_decide
    rw [he] at hacc
    cases hacc

/-! ## RFC 8414 §2's REQUIRED members, when reading

A reader that publishes §2's REQUIRED identifiers
(`AsMetadata.toJson_required`) but reads `response_types_supported` as an
optional array accepts a document without it, `responseTypes = []`. RFC
8414 §2 says "response_types_supported REQUIRED", and a standard MUST is
implemented. `Metadata.reqArr` is the
reader; `ofLookup_required` says what every accepted document carries;
`asReaderRequiredSpec`'s counter is the lenient reader.

TheoDD-comment-required: regression theorem added — `ofLookup_refuses_absent`
(and `parseAsMetadata_refuses_absent` through the whole reader), a
`Formality.Spec` whose counter is the lenient reader, and it fails under
mutation (`tool/mutations.sh` O68, O69, O70). -/

/-- **The members this reader requires of every document it accepts**: §2's
`issuer`, `authorization_endpoint`, `token_endpoint` and
`response_types_supported`. The two endpoints are required unconditionally,
which refines §2's "unless" clauses (`AsMetadata.ofLookup`'s docstring). -/
def AsMetadata.requiredMembers : List String :=
  ["issuer", "authorization_endpoint", "token_endpoint", "response_types_supported"]

/-- **What every accepted document carries**: each REQUIRED member is the
member the record holds, a JSON string or array. -/
theorem AsMetadata.ofLookup_required {get : Metadata.Lookup} {md : AsMetadata}
    (h : AsMetadata.ofLookup get = .ok md) :
    get "issuer" = some (.str md.issuer.toString)
      ∧ get "authorization_endpoint" = some (.str md.authorizationEndpoint.toString)
      ∧ get "token_endpoint" = some (.str md.tokenEndpoint.toString)
      ∧ get "response_types_supported" = some (.arr (md.responseTypes.map JsonValue.str)) := by
  obtain ⟨h1, h2, h3, -⟩ := AsMetadata.ofLookup_urls h
  refine ⟨h1, h2, h3, ?_⟩
  unfold AsMetadata.ofLookup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals
    cases h
    try exact Metadata.reqArr_ok (by assumption)

/-- **What passing the grants gate means**: the grants it returned (§2's
default applied) include one this client uses. -/
theorem AsMetadata.readGrants_ok {get : Metadata.Lookup} {gs : List String}
    (h : AsMetadata.readGrants get = .ok gs) :
    AsMetadata.offersSupportedGrantOf (AsMetadata.offeredGrantsOf gs) = true := by
  unfold AsMetadata.readGrants at h
  split at h
  · cases h
  · split at h
    · rename_i hs
      cases h
      exact hs
    · cases h

/-- **A document that offers this client no grant is refused before any
endpoint is read**, so what §2's "unless" clauses excuse is refused for what is
true of it (`noSupportedGrant`), not for an endpoint §2 does not require. -/
theorem AsMetadata.ofLookup_offersSupportedGrant {get : Metadata.Lookup} {md : AsMetadata}
    (h : AsMetadata.ofLookup get = .ok md) :
    AsMetadata.offersSupportedGrantOf md.offeredGrantNames = true := by
  unfold AsMetadata.ofLookup at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals
    cases h
    try exact AsMetadata.readGrants_ok (by assumption)

/-- **A document missing a REQUIRED member is refused**: whatever else is in
it, and whichever of the four is missing. The regression theorem of the REQUIRED rule. -/
theorem AsMetadata.ofLookup_refuses_absent {get : Metadata.Lookup} {n : String}
    (hn : n ∈ AsMetadata.requiredMembers) (h : get n = none) :
    ∃ e, AsMetadata.ofLookup get = .error e := by
  cases hr : AsMetadata.ofLookup get with
  | error e => exact ⟨e, rfl⟩
  | ok md =>
    obtain ⟨h1, h2, h3, h4⟩ := AsMetadata.ofLookup_required hr
    simp only [AsMetadata.requiredMembers, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp_all

/-- **The refusal names the member**, for the one a document most often
leaves out: with no `response_types_supported` the reader of that member
answers `missingField "response_types_supported"`. (`ofLookup` may refuse an
earlier member first, so what is stated of `ofLookup` is only that it refuses:
`ofLookup_refuses_absent`.) -/
theorem Metadata.reqArr_absent {get : Metadata.Lookup} {name : String} (h : get name = none) :
    Metadata.reqArr get name = .error (.missingField name) := by
  simp [Metadata.reqArr, h]

/-- **…and an absent `issuer` is named first**: the issuer is the first member
read. -/
theorem AsMetadata.ofLookup_issuer_absent {get : Metadata.Lookup} (h : get "issuer" = none) :
    AsMetadata.ofLookup get = .error (.missingField "issuer") := by
  simp [AsMetadata.ofLookup, Metadata.reqIssuer, Metadata.reqStr, h, bind, Except.bind]

/-- **§2's conditions are refined, not contradicted**: every member §2
requires of the document the reader accepted — the issuer, the response types,
the authorization endpoint when a grant that uses it is offered, the token
endpoint unless only `implicit` is — is a member the reader required. The
reader requires *more* (both endpoints, always: a document §2 excuses from one
is refused by `noSupportedGrant` first, or is a `refresh_token`-only server), and
never less. -/
theorem AsMetadata.ofLookup_rfcRequired {get : Metadata.Lookup} {md : AsMetadata}
    (h : AsMetadata.ofLookup get = .ok md) :
    get "issuer" ≠ none ∧ get "response_types_supported" ≠ none
      ∧ (AsMetadata.authorizationEndpointRequired md.offeredGrantNames = true →
          get "authorization_endpoint" ≠ none)
      ∧ (AsMetadata.tokenEndpointRequired md.offeredGrantNames = true → get "token_endpoint" ≠ none) := by
  obtain ⟨h1, h2, h3, h4⟩ := AsMetadata.ofLookup_required h
  exact ⟨by simp [h1], by simp [h4], fun _ => by simp [h2], fun _ => by simp [h3]⟩

/-- **Through the whole reader**: a body that parses to an object lacking a
REQUIRED member is refused — `parseAsMetadata`, not just `ofLookup`. -/
theorem parseAsMetadata_refuses_absent {expected : Issuer} {body : String}
    {f : List (String × JsonValue)} {n : String}
    (hb : Jose.Json.parse body = some (.obj f)) (hn : n ∈ AsMetadata.requiredMembers)
    (h : Metadata.Lookup.ofFields f n = none) :
    ∃ e, parseAsMetadata expected body = .error e := by
  cases hr : parseAsMetadata expected body with
  | error e => exact ⟨e, rfl⟩
  | ok md =>
    obtain ⟨hf, -, -⟩ := parseAsMetadata_ok hr
    obtain ⟨f', hp, hl⟩ := AsMetadata.parseFields_ok hf
    rw [hb] at hp
    cases hp
    obtain ⟨e, he⟩ := AsMetadata.ofLookup_refuses_absent hn h
    rw [he] at hl
    cases hl

/-- A document with every REQUIRED member but `response_types_supported`. -/
def missingResponseTypesFields : List (String × JsonValue) :=
  [ ("issuer", .str "https://as.example")
  , ("authorization_endpoint", .str "https://as.example/authorize")
  , ("token_endpoint", .str "https://as.example/token")
  , ("code_challenge_methods_supported", .arr [.str "S256"]) ]

/-- **The reader this replaced** (to 2026-11-26), as a function of the lookup:
`response_types_supported` read as `optArr` reads it, an absent member as `[]`.
It is `ofLookup` over a lookup that supplies the empty array. -/
def AsMetadata.ofLookupLenient (get : Metadata.Lookup) : Except MetadataError AsMetadata :=
  AsMetadata.ofLookup fun n =>
    if n = "response_types_supported" then some ((get n).getD (.arr [])) else get n

/-- **A REQUIRED member is required, with teeth.** The counter is the lenient
reader — "an absent `response_types_supported` is `[]`" is the shortcut a reader
takes because the array is easy to default; it accepts the document above. -/
def asReaderRequiredSpec : Formality.Spec (Metadata.Lookup → Except MetadataError AsMetadata) where
  prop := fun read => ∀ get n, n ∈ AsMetadata.requiredMembers → get n = none → ∃ e, read get = .error e
  impl := AsMetadata.ofLookup
  satisfies := fun _ _ hn h => AsMetadata.ofLookup_refuses_absent hn h
  counter := AsMetadata.ofLookupLenient
  rejects := by
    intro h
    obtain ⟨e, he⟩ := h (Metadata.Lookup.ofFields missingResponseTypesFields) "response_types_supported"
      (by decide) rfl
    have hacc : (AsMetadata.ofLookupLenient (Metadata.Lookup.ofFields missingResponseTypesFields)).toBool = true := by
      kernel_decide
    rw [he] at hacc
    cases hacc

/-- The reader's own answer for that document: `ofLookup` names the member. -/
theorem missingResponseTypes_named :
    (match AsMetadata.ofLookup (Metadata.Lookup.ofFields missingResponseTypesFields) with
      | .error (.missingField n) => n
      | _ => "") = "response_types_supported" := by
  kernel_decide

end Oauth
