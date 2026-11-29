-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Jose.Json -- shake: keep
public meta import Oauth.Identifier -- shake: keep
public meta import Oauth.SelfIdentifier -- shake: keep
public import Jose.Json
-- The printer/parser round trip (`Rfc8259.JsonValue.parse_print`), for the
-- publisher's theorem at the end of this file. Lean-free (core `Init` only),
-- and not re-exported: nothing an importer states needs it.
import Rfc8259.ValueRoundTrip
public import Oauth.Identifier
public import Oauth.SelfIdentifier
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
-- Until 2026-11-11 this module imported the `Parse.Rfc.Rfc8259` umbrella for
-- `printD`, which re-exports the `Lean.Json` view: every resource server
-- (through `Oauth.ClientId`, `Oauth.Rfc.Rfc9068`) linked libLean for it.
#lean_free_at_runtime

public section
@[expose] section

/-!
# Client ID Metadata Documents (draft-ietf-oauth-client-id-metadata-document-02)

A client's `client_id` is an `https` URL; the document at that URL is the
client's registration. MCP 2026-07-28 ("Client Registration" →
"Client ID Metadata Documents") makes it the SHOULD for clients and servers
with no prior relationship — which is every agent meeting every server.

This module is the **protocol layer, both sides**: the identifier's syntax
(`ClientIdUrl`), the document's reader (`validate`) and its publisher
(`ClientMetadata.render`). The fetch is not here (formality-tls's `Fetch`), nor
the authorization server's use of a validated document.

## The identifier (§3)

`ClientIdUrl` is an `Oauth.HttpsIdentifier` — formality-rfc3986's parse —
with one proof field per §3 rule, so a string that is not a client identifier
URL has no `ClientIdUrl`, and each rule is a theorem (the table is in "The
identifier" below). Until 2026-11-11 it was a string test (CIMD-MATRIX F1).

## The document (§4, §4.1)

* §4: "MUST contain a `client_id` property whose value MUST match the Client
  Identifier URL … which MUST also match the URL that the authorization server
  used to fetch the document" — `Oauth.bindToExpected`, the tree's one
  self-identifier rule, with the URL the reader fetched as `expected`.
* §4.1 prohibited members: `client_secret`, `client_secret_expires_at`, a
  shared-secret `token_endpoint_auth_method`, private key material in `jwks`.
  **Made unrepresentable** where a type can carry it: `ClientMetadata` has no
  secret field and its `authMethod` is `CimdAuthMethod`, which has no
  shared-secret constructor. The *wire* members are checked by `prohibited`
  before parsing, so a document that carries one is refused rather than
  having it silently dropped — private key material **whatever the
  `token_endpoint_auth_method`** (`validate_privateKey_refused`; until
  2026-11-11 only when the method was absent, CIMD-MATRIX F2). The draft's
  MUST NOT binds the *document*; refusing such a document, rather than
  reading it with the key ignored, is our declared strengthening.
* MCP's profile: "MUST include at least … `client_id`, `client_name`,
  `redirect_uris`" — all three required; `redirect_uris` non-empty (draft §4.2:
  the AS "MUST require registration of redirect URLs").
* Duplicate member names are refused outright: RFC 8259 leaves them undefined,
  and a document read one way here and another way by the client's own tools
  is a parser differential on the registration itself.

## The certificate

`ValidatedDocument` is the only thing an authorization server may build a
client from. Its fields are proofs — the document's `client_id` IS the URL it
was fetched from, and it lists at least one redirect URI — so an unvalidated
document has no inhabitant, and "trust the document's own `client_id`" cannot
be written as a function into this type at all. The negative direction, that a
mismatched document is refused, is `validate_mismatch`.
-/

namespace Oauth.Cimd

open Jose (JsonValue)

/-! ## The identifier (§3), on RFC 3986

Until 2026-11-11 `ClientIdUrl` was a string test (`startsWith`, `contains`,
`splitOn`) whose rules were `#guard`s, because `String.contains` does not
reduce in the kernel — and it admitted strings that are not URIs at all:
`https://good.example\.evil/c` had the host `good.example\.evil`, where a
browser's URL parser reads host `good.example` (CIMD-MATRIX F1). A reader that
disagrees with the browser about which host a URL names is the shape of a
phishing primitive, and the AS prints the identifier on its consent screen.

It is now a refinement of `Oauth.HttpsIdentifier` — formality-rfc3986's
`AbsoluteUri`, placed `https` with a host, no userinfo — by one proof field
per §3 rule, so each rule is a projection (`ClientIdUrl.no_userinfo`,
`ClientIdUrl.no_fragment`, …), and `host`, `port` and `path` are the parse's
components rather than a re-split of the string. A string that is not an RFC
3986 absolute URI has no `ClientIdUrl` (`parse_identifier`).

| §3 | the field, or the theorem |
|---|---|
| "MUST use the https URL scheme" | `scheme_https`: the scheme is `https` **as written** — `HTTPS://` is refused, since comparison is simple string comparison (`url_startsWith`) |
| "MUST NOT contain a userinfo component" | `HttpsIdentifier`'s placement (`no_userinfo`) |
| "MAY contain a port" | `port_valid`: absent, or 1–65535 |
| "MUST contain a path component" | `path_nonempty`; with an authority, RFC 3986's `path-abempty` makes it `/`-initial |
| "MUST NOT contain single-dot or double-dot path components" | `path_dotFree`: no segment `.`/`..`, nor their percent-encoded spellings (`%2e`, RFC 3986 §2.3 makes them the same octets) |
| "SHOULD NOT contain a query component" | `query_none` — **refused**, a declared Formality strengthening |
| "MUST NOT contain a fragment component" | RFC 3986 §4.3's `absolute-URI` has none (`no_fragment`) |
| "MUST be compared using simple string comparison" | `ClientIdUrl.url` is the string parsed, never normalised (`url_parse`); equality is `String` equality (`url_injective`), and a document is bound to its URL by that comparison (`clientIdExactSpec`) |

Two refusals beyond §3, both unchanged from the string test: an IP literal
in brackets (`host_notIpLiteral`: TLS name verification against an address
literal is not what a client identifier is for), and `:` with no port or
port 0 (`port_valid`: no TCP meaning).

**A path of `/`** is admitted. §3 calls it NOT RECOMMENDED; whether to
refuse it for what we publish is an open decision, so it is admitted for now.
-/

open Rfc3986 (Authority AbsoluteUri)

/-- The authority of an identifier: every `HttpsIdentifier` has one
(`HttpsIdentifier.authority_isSome`). -/
def authorityOf (i : HttpsIdentifier) : Authority := i.components.authority.get i.authority_isSome

/-- A path's `/`-separated segments (RFC 3986 §3.3), over characters, so the
kernel reduces it. `""` is one empty segment; `/a` is `""` and `a`. -/
def segments : List Char → List (List Char)
  | [] => [[]]
  | '/' :: rest => [] :: segments rest
  | c :: rest => match segments rest with
    | s :: ss => (c :: s) :: ss
    | [] => [[c]]

/-- A segment with `%2e`/`%2E` decoded to `.` (RFC 3986 §2.3: they are the
same octet, and §6.2.2.2 decodes them). -/
def decodeDots : List Char → List Char
  | [] => []
  | '%' :: '2' :: 'e' :: rest => '.' :: decodeDots rest
  | '%' :: '2' :: 'E' :: rest => '.' :: decodeDots rest
  | c :: rest => c :: decodeDots rest

/-- Does a segment spell `.` or `..`, literally or percent-encoded? -/
def isDotSegment (seg : List Char) : Bool :=
  decodeDots seg == ['.'] || decodeDots seg == ['.', '.']

/-- No segment of the path is a dot segment. -/
def dotFree (path : String) : Bool := !(segments path.toList).any isDotSegment

/-- The value of a decimal digit string (RFC 3986's `port = *DIGIT`). -/
def decimalValue (ds : List Char) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- §3 "MAY contain a port": absent, or 1–65535 written in digits. -/
def portValid : Option String → Bool
  | none => true
  | some p => 0 < decimalValue p.toList && decimalValue p.toList ≤ 65535

/-- **A client identifier URL** (§3): an `HttpsIdentifier` with one proof
field per rule, so every other string is unrepresentable. -/
structure ClientIdUrl where
  /-- The identifier, as formality-rfc3986 parsed it. -/
  id : HttpsIdentifier
  /-- "MUST use the https URL scheme" — as written, lower case. -/
  scheme_https : id.components.scheme = some "https"
  /-- No IP literal (`[::1]`): a client identifier names a host. -/
  host_notIpLiteral : (authorityOf id).hostKind ≠ .ipLiteral
  /-- "MAY contain a port" — one that a connection can use. -/
  port_valid : portValid (authorityOf id).port = true
  /-- "MUST contain a path component". -/
  path_nonempty : id.path ≠ ""
  /-- "MUST NOT contain single-dot or double-dot path components". -/
  path_dotFree : dotFree id.path = true
  /-- "SHOULD NOT contain a query component" — refused: the strengthening. -/
  query_none : id.query = none

namespace ClientIdUrl

/-- The identifier as written: the string parsed (`url_parse`). -/
def url (c : ClientIdUrl) : String := c.id.toString

instance : Repr ClientIdUrl := ⟨fun u _ => repr u.url⟩

/-- Two client identifier URLs with the same identifier are the same: the
rest is proofs. -/
theorem ext {a b : ClientIdUrl} (h : a.id = b.id) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

instance : DecidableEq ClientIdUrl := fun a b =>
  if h : a.id = b.id then isTrue (ext h) else isFalse (fun e => h (e ▸ rfl))

/-- The authority. -/
def authority (c : ClientIdUrl) : Authority := authorityOf c.id

/-- **The host to connect to and verify the certificate against**: the
authority's host, as the RFC 3986 parse delimits it. -/
def host (c : ClientIdUrl) : String := c.authority.host

/-- The port: the one written, else 443. -/
def port (c : ClientIdUrl) : Nat :=
  match c.authority.port with
  | some p => decimalValue p.toList
  | none => 443

/-- The path to request (no query: there is none). -/
def path (c : ClientIdUrl) : String := c.id.path

end ClientIdUrl

/-- Why a string is not a client identifier URL. -/
inductive ClientIdRefusal where
  /-- Not an `HttpsIdentifier`: not an RFC 3986 absolute URI (a fragment
  included), a userinfo, an empty host, `http` to another machine. -/
  | identifier (r : IdentifierRefusal)
  /-- A scheme other than `https` as written (`http://localhost/…`, `HTTPS://…`). -/
  | notHttps
  | ipLiteral
  | port
  | noPath
  | dotSegment
  /-- The declared strengthening. -/
  | query
  deriving DecidableEq, Repr

namespace ClientIdUrl

/-- **The §3 rules over a parsed identifier, as one decision.** -/
def ofIdentifier (i : HttpsIdentifier) : Except ClientIdRefusal ClientIdUrl :=
  if h₁ : i.components.scheme = some "https" then
    if h₂ : (authorityOf i).hostKind ≠ .ipLiteral then
      if h₃ : portValid (authorityOf i).port = true then
        if h₄ : i.path ≠ "" then
          if h₅ : dotFree i.path = true then
            if h₆ : i.query = none then .ok ⟨i, h₁, h₂, h₃, h₄, h₅, h₆⟩
            else .error .query
          else .error .dotSegment
        else .error .noPath
      else .error .port
    else .error .ipLiteral
  else .error .notHttps

/-- **The one constructor from a string**: RFC 3986 first, then §3. -/
def parse (s : String) : Except ClientIdRefusal ClientIdUrl :=
  match HttpsIdentifier.parse s with
  | .error r => .error (.identifier r)
  | .ok i => ofIdentifier i

def parse? (s : String) : Option ClientIdUrl := (parse s).toOption

theorem ofIdentifier_id {i : HttpsIdentifier} {c : ClientIdUrl} (h : ofIdentifier i = .ok c) : c.id = i := by
  unfold ofIdentifier at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- An identifier that satisfies the rules is accepted as itself. -/
theorem ofIdentifier_self (c : ClientIdUrl) : ofIdentifier c.id = .ok c := by
  unfold ofIdentifier
  simp [c.scheme_https, c.host_notIpLiteral, c.port_valid, c.path_nonempty, c.path_dotFree, c.query_none]

/-- **A client identifier URL is an RFC 3986 identifier first**: what `parse`
accepts, `HttpsIdentifier.parse` accepted — so a string that is not an
absolute URI (`https://good.example\.evil/c`: `\` is in no RFC 3986 rule) has
no `ClientIdUrl`. -/
theorem parse_identifier {s : String} {c : ClientIdUrl} (h : parse s = .ok c) :
    HttpsIdentifier.parse s = .ok c.id := by
  unfold parse at h
  split at h
  · cases h
  · rename_i i hi; rw [ofIdentifier_id h]; exact hi

/-- **What `parse` admits is the string it was given** — never normalised
(§3: simple string comparison). -/
theorem url_parse {s : String} {c : ClientIdUrl} (h : parse s = .ok c) : c.url = s :=
  HttpsIdentifier.toString_parse (parse_identifier h)

theorem parse?_url {u : String} {c : ClientIdUrl} (h : parse? u = some c) : c.url = u := by
  unfold parse? at h
  cases hp : parse u with
  | error => simp [hp, Except.toOption] at h
  | ok c' => simp [hp, Except.toOption] at h; subst h; exact url_parse hp

/-- **Every client identifier URL reads back as itself**. -/
theorem parse_url (c : ClientIdUrl) : parse c.url = .ok c := by
  have hu : AbsoluteUri.parse? c.url = some c.id.uri := AbsoluteUri.parse?_toString c.id.uri
  have hi : HttpsIdentifier.ofAbsolute c.id.uri = .ok c.id := by
    unfold HttpsIdentifier.ofAbsolute
    split
    · rename_i t ht
      rw [c.id.placed] at ht; cases ht; rfl
    · rename_i e he
      rw [c.id.placed] at he; cases he
  simp only [parse, HttpsIdentifier.parse, hu, hi, ofIdentifier_self]

/-- **Equal strings, equal identifiers** — simple string comparison decides
equality. -/
theorem url_injective {a b : ClientIdUrl} (h : a.url = b.url) : a = b := by
  have := parse_url a; rw [h, parse_url b] at this; cases this; rfl

/-! ### §3, rule by rule, as theorems -/

/-- **The host is the RFC 3986 parse's**, the authority's `host` component —
not a re-split of the string (the F1 reader split at the first `/`). -/
theorem host_eq (c : ClientIdUrl) {a : Authority} (h : c.id.components.authority = some a) : c.host = a.host := by
  simp [host, authority, authorityOf, h]

/-- §3 "MUST NOT contain a userinfo component". -/
theorem no_userinfo (c : ClientIdUrl) : c.authority.userinfo = none := by
  obtain ⟨_, a, _, ha, hu, _⟩ := c.id.place_cases
  simp [authority, authorityOf, ha, hu]

/-- §3 "MUST NOT contain a fragment component". -/
theorem no_fragment (c : ClientIdUrl) : c.id.components.fragment = none := c.id.fragment_none

/-- §3 "SHOULD NOT contain a query component" — refused here. -/
theorem no_query (c : ClientIdUrl) : c.id.query = none := c.query_none

/-- §3 "MUST contain a path component" — non-empty, so `/`-initial. -/
theorem has_path (c : ClientIdUrl) : c.path ≠ "" := c.path_nonempty

/-- §3 "MUST NOT contain single-dot or double-dot path components". -/
theorem no_dot_segments (c : ClientIdUrl) : ∀ seg ∈ segments c.path.toList, isDotSegment seg = false := by
  intro seg hs
  have := c.path_dotFree
  simp only [dotFree, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false] at this
  simpa using this seg hs

/-- §3 "MAY contain a port" — a usable one. -/
theorem port_range (c : ClientIdUrl) : 0 < c.port ∧ c.port ≤ 65535 := by
  have := c.port_valid
  unfold port authority
  cases hp : (authorityOf c.id).port with
  | none => simp
  | some p => simp only [hp, portValid, Bool.and_eq_true, decide_eq_true_eq] at this; exact this

/-- §3 "MUST use the https URL scheme", as written: the identifier begins
`https://`, so a string that does not has no `ClientIdUrl`
(`Oauth.ClientId.not_url_of_not_https`). -/
theorem url_startsWith (c : ClientIdUrl) : c.url.startsWith "https://" = true := by
  obtain ⟨sch, a, hs, ha, _, _⟩ := c.id.place_cases
  rw [c.scheme_https] at hs; cases hs
  have : c.url = "https://" ++ (String.ofList a.toChars ++ c.id.path ++ HttpsIdentifier.queryPart c.id.query) := by
    rw [url, HttpsIdentifier.toString_split, ← String.toList_inj]
    simp [HttpsIdentifier.origin, c.scheme_https, ha, Rfc3986.schemePart, Rfc3986.authorityPart]
  rw [this]; simp

/-- A client identifier URL written in code, checked by the kernel at
elaboration (`kernel_decide`, as `Oauth.HttpsIdentifier.ofLiteral`): a refused
literal fails the build, not a request. -/
def ofLiteral (s : String) (h : (ClientIdUrl.parse s).toBool = true := by kernel_decide) :
    ClientIdUrl :=
  match hp : ClientIdUrl.parse s with
  | .ok c => c
  | .error _ => by
    rw [hp] at h
    simp [Except.toBool] at h

/-- **An `ofLiteral` identifier is the string written**, never a normalised
form (`url_parse`). -/
theorem ofLiteral_url (s : String) (h : (ClientIdUrl.parse s).toBool = true) :
    (ofLiteral s h).url = s := by
  unfold ofLiteral
  split
  · rename_i c hp; exact ClientIdUrl.url_parse hp
  · rename_i e hp; rw [hp] at h; simp [Except.toBool] at h

end ClientIdUrl

/-- **Is `s` a client identifier URL?** -/
def isClientIdUrl (s : String) : Bool := (ClientIdUrl.parse s).toBool

theorem isClientIdUrl_iff {s : String} : isClientIdUrl s = true ↔ ∃ c, ClientIdUrl.parse s = .ok c := by
  unfold isClientIdUrl
  cases ClientIdUrl.parse s <;> simp [Except.toBool]

/-! ### The examples, by the kernel

Each is decided by kernel reduction of the RFC 3986 parser (`kernel_decide`,
never `decide +kernel`: `Oauth.HttpsIdentifier.ofLiteral` says why). -/

set_option maxRecDepth 100000 in
/-- **CIMD-MATRIX F1, the regression**: a backslash is in no RFC 3986 rule,
so the string a browser reads as host `good.example` is not an identifier
here at all — where the string test read its host as `good.example\.evil`. -/
theorem clientIdUrl_backslash_refused : (ClientIdUrl.parse "https://good.example\\.evil/c").toBool = false := by
  kernel_decide

set_option maxRecDepth 100000 in
/-- A percent-encoded dot segment is a dot segment (RFC 3986 §2.3). -/
theorem clientIdUrl_encodedDot_refused :
    (ClientIdUrl.parse "https://app.example.com/a/%2E%2e/c").toBool = false := by
  kernel_decide

set_option maxRecDepth 100000 in
/-- The scheme is compared as written (§3: simple string comparison). -/
theorem clientIdUrl_upperScheme_refused : (ClientIdUrl.parse "HTTPS://app.example.com/c").toBool = false := by
  kernel_decide

set_option maxRecDepth 100000 in
/-- The query is refused: the declared strengthening. -/
theorem clientIdUrl_query_refused : (ClientIdUrl.parse "https://app.example.com/c?v=1").toBool = false := by
  kernel_decide

set_option maxRecDepth 100000 in
theorem clientIdUrl_example_accepted : (ClientIdUrl.parse "https://app.example.com/oauth/client-metadata.json").toBool = true := by
  kernel_decide

#guard (ClientIdUrl.parse? "https://localhost:28443/client.json").map (fun c => (c.host, c.port, c.path))
  == some ("localhost", 28443, "/client.json")
#guard (ClientIdUrl.parse? "https://app.example.com/c.json").map (·.port) == some 443
#guard (ClientIdUrl.parse? "http://app.example.com/c.json").isNone         -- §3 https
#guard (ClientIdUrl.parse? "http://localhost/c.json").isNone               -- §3 https, even to loopback
#guard (ClientIdUrl.parse? "https://app.example.com").isNone                -- §3 path
#guard (ClientIdUrl.parse? "https://user@app.example.com/c").isNone         -- §3 userinfo
#guard (ClientIdUrl.parse? "https://app.example.com/a/../c").isNone         -- §3 dot segment
#guard (ClientIdUrl.parse? "https://app.example.com/a/%2E%2e/c").isNone     -- encoded dot segment
#guard (ClientIdUrl.parse? "https://app.example.com/c#x").isNone            -- §3 fragment
#guard (ClientIdUrl.parse? "https://app.example.com/c?v=1").isNone          -- strengthening: query
#guard (ClientIdUrl.parse? "HTTPS://app.example.com/c").isNone              -- simple comparison: no case folding
#guard (ClientIdUrl.parse? "https://app.example.com:0/c").isNone
#guard (ClientIdUrl.parse? "https://app.example.com:/c").isNone
#guard (ClientIdUrl.parse? "https://[::1]/c").isNone                        -- IP literal
#guard (ClientIdUrl.parse? "https://app.example.com/").isSome               -- a path of `/`, admitted for now
#guard (ClientIdUrl.parse? "https://app.example.com/a b").isNone            -- not a URI

/-! ## The document -/

/-- How a CIMD client authenticates at the token endpoint. **No shared-secret
method has a constructor** (§4.1: `client_secret_post`, `client_secret_basic`,
`client_secret_jwt` "MUST NOT" be used). `private_key_jwt` (§4.1 permits it,
with public keys in `jwks`/`jwks_uri`) is not implemented by this tree's AS
and is refused as unsupported, not as prohibited. -/
inductive CimdAuthMethod where
  /-- A public client: PKCE proves possession. -/
  | none
  deriving Repr, DecidableEq

def CimdAuthMethod.wire : CimdAuthMethod → String
  | .none => "none"

/-- A client's metadata, as this tree reads and publishes it. -/
structure ClientMetadata where
  clientId : String
  clientName : String
  redirectUris : List String
  clientUri : Option String := none
  logoUri : Option String := none
  grantTypes : List String := ["authorization_code"]
  responseTypes : List String := ["code"]
  authMethod : CimdAuthMethod := .none
  /-- **RFC 9449 §5.2 `dpop_bound_access_tokens`**: "A boolean value
  specifying whether the client always uses DPoP for token requests. If
  omitted, the default value is false." An authorization server that offers
  DPoP refuses this client's token requests without a proof (§5.2's MUST,
  an authorization server's binding check). Read, not ignored as an unread
  member would be. -/
  dpopBoundAccessTokens : Bool := false
  deriving Repr, DecidableEq

/-- Why a document was refused. -/
inductive CimdError where
  | badJson
  | duplicateMember (name : String)
  | missingField (name : String)
  /-- §4.1: a member or value the draft prohibits. -/
  | prohibited (what : String)
  /-- Permitted by the draft, not implemented here (`private_key_jwt`). -/
  | unsupported (what : String)
  /-- §4: the document names itself something other than the URL it was
  fetched from. -/
  | identifier (e : IdentifierMismatch)
  | noRedirectUris
  /-- `grant_types`/`response_types` present but without the code flow. -/
  | noCodeFlow
  deriving Repr, DecidableEq

/-- JWK members that are private key material (RFC 7518 §6.2.2, §6.3.2, §6.4.1). -/
def privateJwkMembers : List String := ["d", "p", "q", "dp", "dq", "qi", "oth", "k"]

/-- Does the document's `jwks` carry private key material — a JWK with any
private member (RFC 7518 §6.2.2, §6.3.2, §6.4.1)? -/
def hasPrivateKey (v : JsonValue) : Bool :=
  match v.lookup "jwks" >>= (·.lookup "keys") with
  | some (.arr keys) => keys.any (fun k => privateJwkMembers.any (fun m => (k.lookup m).isSome))
  | _ => false

/-- The shared-secret methods §4.1 names. -/
def sharedSecretMethods : List String := ["client_secret_post", "client_secret_basic", "client_secret_jwt"]

/-- §4.1's prohibited members and values, read from the wire document before
it is parsed — so a secret is refused, not dropped. Four independent checks:
no one of them is reached only on another's branch (the 2026-11-11 defect:
the `jwks` check sat in the branch where `token_endpoint_auth_method` was
absent, so `"none"` plus a private key validated, the key dropped). -/
def prohibited (v : JsonValue) : Option String :=
  if (v.lookup "client_secret").isSome then some "client_secret (§4.1)"
  else if (v.lookup "client_secret_expires_at").isSome then some "client_secret_expires_at (§4.1)"
  else if hasPrivateKey v then some "private key material in jwks (§4.1)"
  else match v.lookup "token_endpoint_auth_method" >>= JsonValue.asString? with
  | some m =>
    if m ∈ sharedSecretMethods then
      some s!"token_endpoint_auth_method {m} (§4.1: a shared symmetric secret)"
    else none
  | none => none

/-- **Private key material is refused whatever else the document says.** -/
theorem prohibited_privateKey {v : JsonValue} (h : hasPrivateKey v = true) : (prohibited v).isSome = true := by
  unfold prohibited
  repeat' split
  all_goals simp_all

private def fieldNames : JsonValue → List String
  | .obj fs => fs.map (·.1)
  | _ => []

private def firstDuplicate : List String → Option String
  | [] => none
  | k :: ks => if ks.contains k then some k else firstDuplicate ks

private def reqString (v : JsonValue) (name : String) : Except CimdError String :=
  match v.lookup name >>= JsonValue.asString? with
  | some s => .ok s
  | none => .error (.missingField name)

private def optString (v : JsonValue) (name : String) : Except CimdError (Option String) :=
  match v.lookup name with
  | none => .ok none
  | some x => match x.asString? with
    | some s => .ok (some s)
    | none => .error (.missingField name)

/-- An optional boolean member: absent is `false`; present and not a JSON
boolean is refused — never read as `false`, which would let a malformed
`dpop_bound_access_tokens` quietly turn the client's own requirement off. -/
private def optBool (v : JsonValue) (name : String) : Except CimdError Bool :=
  match v.lookup name with
  | none => .ok false
  | some (.bool b) => .ok b
  | some _ => .error (.missingField name)

private def optArray (v : JsonValue) (name : String) (dflt : List String) :
    Except CimdError (List String) :=
  match v.lookup name with
  | none => .ok dflt
  | some x => match x.asStringArray? with
    | some l => .ok l
    | none => .error (.missingField name)

/-- Read the fields, without the identity check. -/
@[no_expose] def parseFields (body : String) : Except CimdError ClientMetadata := do
  let v ← match Jose.Json.parse body with
    | some (.obj f) => pure (JsonValue.obj f)
    | _ => throw .badJson
  if let some k := firstDuplicate (fieldNames v) then throw (.duplicateMember k)
  if let some what := prohibited v then throw (.prohibited what)
  let clientId ← reqString v "client_id"
  let clientName ← reqString v "client_name"
  let redirectUris ← match v.lookup "redirect_uris" with
    | none => throw (.missingField "redirect_uris")
    | some x => match x.asStringArray? with
      | some l => pure l
      | none => throw (.missingField "redirect_uris")
  let clientUri ← optString v "client_uri"
  let logoUri ← optString v "logo_uri"
  let grantTypes ← optArray v "grant_types" ["authorization_code"]
  let responseTypes ← optArray v "response_types" ["code"]
  if !grantTypes.contains "authorization_code" || !responseTypes.contains "code" then
    throw .noCodeFlow
  -- Absent `token_endpoint_auth_method`: RFC 7591 §2's default is
  -- `client_secret_basic`, which §4.1 prohibits — so a CIMD document that
  -- omits it can only coherently mean a public client, and is read as `none`.
  let authMethod ← match ← optString v "token_endpoint_auth_method" with
    | none | some "none" => pure CimdAuthMethod.none
    | some m => throw (.unsupported s!"token_endpoint_auth_method {m}")
  let dpopBoundAccessTokens ← optBool v "dpop_bound_access_tokens"
  return { clientId, clientName, redirectUris, clientUri, logoUri, grantTypes, responseTypes, authMethod
         , dpopBoundAccessTokens }

/-- **A validated client ID metadata document — the certificate.** -/
structure ValidatedDocument where
  url : ClientIdUrl
  metadata : ClientMetadata
  /-- §4: the document's `client_id` is the URL it was fetched from. -/
  selfIdentified : metadata.clientId = url.url
  /-- §4.2 / MCP: at least one redirect URI is registered. -/
  hasRedirects : metadata.redirectUris ≠ []

/-- Attach the certificate's proofs to a bound document. -/
def certify (url : ClientIdUrl) (m : ClientMetadata) (h : m.clientId = url.url) :
    Except CimdError ValidatedDocument :=
  if hr : m.redirectUris = [] then .error .noRedirectUris
  else .ok ⟨url, m, h, hr⟩

/-- **Read the document fetched from `url`.** The expected identifier is the
URL the reader fetched — an argument, never a value read from `body`. -/
def validate (url : ClientIdUrl) (body : String) : Except CimdError ValidatedDocument := do
  let m ← parseFields body
  match h : bindToExpected ClientMetadata.clientId url.url m with
  | .error e => throw (.identifier e)
  | .ok m' =>
    have hb := bindToExpected_ok h
    certify url m' hb.2

/-! ## What is proved -/

/-- **The self-identifier property**: an accepted document was fetched from
the URL it names, and is the URL the reader started from. -/
theorem validate_selfIdentified {url : ClientIdUrl} {body : String} {d : ValidatedDocument}
    (h : validate url body = .ok d) : d.url = url ∧ d.metadata.clientId = url.url := by
  unfold validate at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i m _
    split at h
    · cases h
    · rename_i m' hb
      unfold certify at h
      split at h
      · cases h
      · cases h; exact ⟨rfl, (bindToExpected_ok hb).2⟩

/-- **A document whose `client_id` differs from its URL is refused**, and the
refusal names both. -/
theorem validate_mismatch {url : ClientIdUrl} {body : String} {m : ClientMetadata}
    (hp : parseFields body = .ok m) (hne : m.clientId ≠ url.url) :
    validate url body = .error (.identifier ⟨url.url, m.clientId⟩) := by
  unfold validate
  simp only [hp, bind, Except.bind]
  split
  · rename_i e h
    rw [bindToExpected_mismatch hne] at h
    cases h; rfl
  · rename_i m' h
    exact absurd (bindToExpected_ok h).2 (by rw [(bindToExpected_ok h).1]; exact hne)

/-! ### The comparison itself, and the one it is not

`validate_selfIdentified` and `validate_mismatch` say what the reader does with
the two directions of one comparison. Neither says the comparison is the
*exact* one: a `validate` that normalised both identifiers before comparing them
would still give `bindToExpected`'s shape, and a proof about the shape would
not notice. So the property is stated over acceptors, with the normalising one
as its counter. -/

/-- **The document's `client_id` is compared as a string, with teeth.**
`validate`'s identity step is `bindToExpected ClientMetadata.clientId`
(`expected` is the URL fetched, an argument, never a value of the body), and
`Oauth.BindsToExpected` is its property: everything it accepts declares the
URL the reader started from. The counter is `Oauth.normalising` — trailing `/`s
trimmed on both sides, which is the comparison a reader built on a URL
normaliser makes (RFC 3986 §6.2.2/§6.2.3; this tree normalises a DPoP `htu`
that way because DPoP §4.3 asks for it, `Oauth.Rfc9449.htuKey`) — and it
accepts a document whose `client_id` is the URL fetched plus one `/`. That is
another client: §3 and §4 compare Client Identifier URLs by **simple string
comparison**. -/
def clientIdExactSpec : Formality.Spec (Binder ClientMetadata) where
  prop := BindsToExpected ClientMetadata.clientId
  impl := bindToExpected ClientMetadata.clientId
  satisfies := fun _ _ _ h => (bindToExpected_ok h).2
  counter := normalising ClientMetadata.clientId
  rejects := by
    intro h
    have := h "https://app.example.com/oauth/client-metadata.json"
      { clientId := "https://app.example.com/oauth/client-metadata.json/"
        clientName := "Formality MCP client"
        redirectUris := ["http://127.0.0.1:28480/callback"] }
      _ (by rfl)
    simp at this

/-- **The redirect URIs of an accepted document are exactly the document's**:
validation neither adds nor drops one. -/
theorem validate_redirects {url : ClientIdUrl} {body : String} {d : ValidatedDocument}
    (h : validate url body = .ok d) : parseFields body = .ok d.metadata := by
  unfold validate at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i m hp
    split at h
    · cases h
    · rename_i m' hb
      unfold certify at h
      split at h
      · cases h
      · cases h; have e := (bindToExpected_ok hb).1; subst e; exact hp

/-- No document whose `jwks` carries private key material is read. -/
theorem parseFields_privateKey {body : String} {f : List (String × JsonValue)}
    (hp : Jose.Json.parse body = some (.obj f)) (hk : hasPrivateKey (.obj f) = true) (m : ClientMetadata) :
    parseFields body ≠ .ok m := by
  intro h
  have hs := prohibited_privateKey hk
  obtain ⟨what, hw⟩ := Option.isSome_iff_exists.mp hs
  unfold parseFields at h
  simp only [hp, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · simp only [hw] at h; cases h

/-- **CIMD-MATRIX F2, the regression**: a document whose `jwks` carries
private key material is never accepted — whatever its
`token_endpoint_auth_method`, `"none"` included. Over `validate`, the function
the AS runs, not over the helper. -/
theorem validate_privateKey_refused {url : ClientIdUrl} {body : String} {f : List (String × JsonValue)}
    (hp : Jose.Json.parse body = some (.obj f)) (hk : hasPrivateKey (.obj f) = true) (d : ValidatedDocument) :
    validate url body ≠ .ok d :=
  fun h => parseFields_privateKey hp hk d.metadata (validate_redirects h)

/-! ## The publisher (the client side) -/

private def strs (l : List String) : JsonValue := .arr (l.map .str)

/-- An optional member: present iff the value is. -/
private def optStr (name : String) : Option String → List (String × JsonValue)
  | none => []
  | some v => [(name, .str v)]

/-- **The document a client publishes**, its members sorted by name — the
order `Lean.Json.mkObj` wrote them in until 2026-11-11, so the bytes a client
serves did not change (`Oauth.LeanJsonBytes`).

`dpop_bound_access_tokens` is read (`parseFields`), not written: no client of
the stack makes DPoP proofs yet (RFC9449-MATRIX W5), so none may declare that
it always does. The publisher's round trip below is stated for a client that
does not. -/
@[no_expose] def ClientMetadata.toJson (m : ClientMetadata) : JsonValue :=
  .obj <|
    [ ("client_id", .str m.clientId)
    , ("client_name", .str m.clientName) ]
    ++ optStr "client_uri" m.clientUri
    ++ [ ("grant_types", strs m.grantTypes) ]
    ++ optStr "logo_uri" m.logoUri
    ++ [ ("redirect_uris", strs m.redirectUris)
       , ("response_types", strs m.responseTypes)
       , ("token_endpoint_auth_method", .str m.authMethod.wire) ]

/-- Its serialisation, through `formality-parse`'s total printer. -/
def ClientMetadata.render (m : ClientMetadata) : String := m.toJson.printD

/-! ### The members MCP's profile requires, as a property of the publisher

MCP "Client Registration" → "Implementation Requirements": "The metadata
document MUST include at least the following properties: `client_id`,
`client_name`, `redirect_uris`". The first half is a fact about the type: the
three are non-optional fields of `ClientMetadata`, so this package has no
document without them, and the reader refuses one that lacks any
(`RefusedWith.missingField`). The second half is about what a client
*renders*, and a renderer can leave a field out by not writing it — which is
what a client that shares one JSON builder between RFC 7591 registration and
this document does, because RFC 7591 §2 makes `client_name` OPTIONAL.
`toJson_required` says what the publisher writes; `requiredMembersSpec` states
the property with that mistake as its counter. -/

/-- **What the publisher writes for the three required members** (MCP
"Client Registration" → "Implementation Requirements"). -/
theorem ClientMetadata.toJson_required (m : ClientMetadata) :
    m.toJson.lookup "client_id" = some (.str m.clientId) ∧
    m.toJson.lookup "client_name" = some (.str m.clientName) ∧
    m.toJson.lookup "redirect_uris" = some (.arr (m.redirectUris.map .str)) := by
  cases m with
  | mk clientId clientName redirectUris clientUri logoUri grantTypes responseTypes authMethod dpop =>
    cases clientUri <;> cases logoUri <;>
      simp only [ClientMetadata.toJson, optStr, strs] <;>
      exact ⟨rfl, rfl, rfl⟩

/-- A publisher: a metadata document in, the JSON a client serves out. -/
abbrev DocumentRenderer := ClientMetadata → JsonValue

/-- **The property**: every document rendered names the three members MCP
requires, with the values the document holds. -/
def NamesRequired (render : DocumentRenderer) : Prop :=
  ∀ m, (render m).lookup "client_id" = some (.str m.clientId) ∧
       (render m).lookup "client_name" = some (.str m.clientName) ∧
       (render m).lookup "redirect_uris" = some (.arr (m.redirectUris.map .str))

/-- **The plausible wrong renderer**: one JSON builder serving both the RFC 7591
registration request and the metadata document. RFC 7591 §2 makes
`client_name` OPTIONAL — "Human-readable name of the client to be presented to
the end-user" — so the shape that works for registration is the one that can
leave it out, and a client sharing it publishes a document MCP's profile
requires a name in. -/
def registrationShaped (m : ClientMetadata) : JsonValue :=
  .obj [ ("client_id", .str m.clientId)
       , ("redirect_uris", .arr (m.redirectUris.map .str))
       , ("token_endpoint_auth_method", .str m.authMethod.wire) ]

/-- **Every member MCP requires, with teeth**: the impl is the publisher; the
counter leaves `client_name` out (the registration shape), and a document
without it does not name the property. -/
def requiredMembersSpec : Formality.Spec DocumentRenderer where
  prop := NamesRequired
  impl := ClientMetadata.toJson
  satisfies := ClientMetadata.toJson_required
  counter := registrationShaped
  rejects := by
    intro h
    have hn := (h { clientId := "https://app.example.com/oauth/client-metadata.json"
                    clientName := "Formality MCP client"
                    redirectUris := ["http://127.0.0.1:28480/callback"] }).2.1
    simp [registrationShaped] at hn

/-! ## Checked examples

The document examples go through `Jose.Json.parse` and are `#guard`s —
evaluated by the elaborator, adding no axiom. -/

/-- Validate `body` as fetched from the URL `u`, which must itself parse. -/
def validateAt (u body : String) : Option (Except CimdError ValidatedDocument) :=
  (ClientIdUrl.parse? u).map (validate · body)

def sampleUrl : String := "https://app.example.com/oauth/client-metadata.json"

/-- The MCP specification's own example document ("Client Registration" →
"Example Metadata Document"), with its `client_id` as given. -/
def mcpExample : String :=
  "{\"client_id\": \"https://app.example.com/oauth/client-metadata.json\", \"client_name\": \"Example MCP Client\", \"client_uri\": \"https://app.example.com\", \"logo_uri\": \"https://app.example.com/logo.png\", \"redirect_uris\": [\"http://127.0.0.1:3000/callback\", \"http://localhost:3000/callback\"], \"grant_types\": [\"authorization_code\"], \"response_types\": [\"code\"], \"token_endpoint_auth_method\": \"none\"}"

def refusedWith (p : CimdError → Bool) : Option (Except CimdError ValidatedDocument) → Bool
  | some (.error e) => p e
  | _ => false

#guard ((validateAt sampleUrl mcpExample).bind (·.toOption)).map (·.metadata.redirectUris)
  == some ["http://127.0.0.1:3000/callback", "http://localhost:3000/callback"]
-- Fetched from another URL: the same document is refused (§4).
#guard refusedWith (fun | .identifier _ => true | _ => false) (validateAt "https://evil.example/c.json" mcpExample)
-- One trailing `/` is another Client Identifier URL (simple string comparison,
-- §3/§4), so the reader refuses the document a normalising comparison would
-- have accepted — `clientIdExactSpec`'s counter, through the real `validate`.
#guard refusedWith (fun | .identifier _ => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json/\",\"client_name\":\"x\",\"redirect_uris\":[\"https://a/cb\"]}")
-- A secret anywhere is refused, not dropped (§4.1).
#guard refusedWith (fun | .prohibited _ => true | _ => false)
  (validateAt sampleUrl ("{\"client_secret\":\"s\"," ++ (mcpExample.drop 1).toString))
#guard refusedWith (fun | .prohibited _ => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"client_name\":\"x\",\"redirect_uris\":[\"https://a/cb\"],\"token_endpoint_auth_method\":\"client_secret_basic\"}")
#guard refusedWith (fun | .prohibited _ => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"client_name\":\"x\",\"redirect_uris\":[\"https://a/cb\"],\"jwks\":{\"keys\":[{\"kty\":\"EC\",\"d\":\"secret\"}]}}")
-- …and with a method named: the 2026-11-11 defect (CIMD-MATRIX F2) validated this one.
#guard refusedWith (fun | .prohibited _ => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"client_name\":\"x\",\"redirect_uris\":[\"https://a/cb\"],\"token_endpoint_auth_method\":\"none\",\"jwks\":{\"keys\":[{\"kty\":\"EC\",\"d\":\"secret\"}]}}")
-- A duplicated `client_id` is refused, whichever copy would have matched.
#guard refusedWith (fun | .duplicateMember "client_id" => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://evil.example/c\",\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"client_name\":\"x\",\"redirect_uris\":[\"https://a/cb\"]}")
#guard refusedWith (fun | .noRedirectUris => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"client_name\":\"x\",\"redirect_uris\":[]}")
#guard refusedWith (fun | .missingField "client_name" => true | _ => false) (validateAt sampleUrl
    "{\"client_id\":\"https://app.example.com/oauth/client-metadata.json\",\"redirect_uris\":[\"https://a/cb\"]}")
-- Publisher and reader agree: what a client renders, the AS reads back.
#guard let m : ClientMetadata := { clientId := sampleUrl, clientName := "Formality MCP client"
                                 , redirectUris := ["http://127.0.0.1:28480/callback"] }
  ((validateAt sampleUrl m.render).bind (·.toOption)).map (·.metadata) == some m
-- RFC 9449 §5.2 `dpop_bound_access_tokens`: read when `true`,
-- `false` when omitted (§5.2's default), refused — never read as `false` — when
-- not a JSON boolean.
#guard ((validateAt sampleUrl ("{\"dpop_bound_access_tokens\":true," ++ (mcpExample.drop 1).toString)).bind
  (·.toOption)).map (·.metadata.dpopBoundAccessTokens) == some true
#guard ((validateAt sampleUrl mcpExample).bind (·.toOption)).map (·.metadata.dpopBoundAccessTokens) == some false
#guard refusedWith (fun | .missingField "dpop_bound_access_tokens" => true | _ => false)
  (validateAt sampleUrl ("{\"dpop_bound_access_tokens\":\"true\"," ++ (mcpExample.drop 1).toString))

/-! ## The publisher's round trip, as a theorem

The `#guard`s above pin one document, one member at a time. This states the law
for every document a client of this stack publishes: what
`ClientMetadata.render` writes, the authorization server's reader (`validate`)
reads back as the *same* `ClientMetadata`, bound to the URL it was fetched
from. The publisher and the reader are different parties' halves of one
document — a member renamed on one side, a default written but not read, or an
optional member written where the reader does not look, passes every `#guard`
that does not name the changed field; here it does not typecheck.

The shape is the one this stack's clients publish (`McpHttpClient.Auth.Config.metadataDocument`):
no `client_uri`, no `logo_uri`, `token_endpoint_auth_method` `none`, and no
`dpop_bound_access_tokens` — the publisher writes none of them.

The one hypothesis no reader can check is the body's own: that the URL fetched
is the URL served (CIMD §5). That is the operator's, and `ClientIdUrl` is what
the stack hands it.
-/

/-- Arrays of strings are shallow: a `strs` member is at most two deep. -/
private theorem depthItems_map_str (l : List String) :
    Rfc8259.JsonValue.depthItems (l.map JsonValue.str) ≤ 1 := by
  induction l with
  | nil => simp [Rfc8259.JsonValue.depthItems]
  | cons s rest ih =>
    simp only [List.map_cons, Rfc8259.JsonValue.depthItems, Rfc8259.JsonValue.depth]
    exact Nat.max_le.mpr ⟨Nat.le_refl 1, ih⟩

/-- An array of strings reads back as itself. -/
private theorem mapM_asString_str (l : List String) :
    l.mapM (JsonValue.asString? ∘ JsonValue.str) = some l := by
  induction l with
  | nil => rfl
  | cons s rest ih => simp [List.mapM_cons, ih]

/-- **A published document is shallow** (three deep at most), so `print` — hence
`printD`, which is what `render` writes — speaks about it. -/
theorem ClientMetadata.depth_toJson (m : ClientMetadata) :
    Rfc8259.JsonValue.depth m.toJson ≤ 3 := by
  cases hv : m.clientUri <;> cases hl : m.logoUri <;>
    simp only [ClientMetadata.toJson, optStr, strs, hv, hl, List.nil_append, List.cons_append,
      Rfc8259.JsonValue.depth]
  all_goals
    have h1 := depthItems_map_str m.grantTypes
    have h2 := depthItems_map_str m.redirectUris
    have h3 := depthItems_map_str m.responseTypes
    simp only [Rfc8259.JsonValue.depthMembers, Rfc8259.JsonValue.depth] at *
    omega

/-- **The reader reads what the publisher wrote**: `render` is `printD`, and
`printD` is what `print` emits for a shallow value, which the parser reads back
as that value (`Rfc8259.JsonValue.parse_print`). -/
theorem ClientMetadata.json_parse_render (m : ClientMetadata) :
    Jose.Json.parse m.render = some m.toJson := by
  have h := Rfc8259.JsonValue.parse_print
    (Rfc8259.JsonValue.print_eq_some_printD (Nat.le_trans (ClientMetadata.depth_toJson m) (by decide)))
  rw [Jose.Json.parse_eq, show m.render = Rfc8259.JsonValue.printD m.toJson from rfl, h]
  rfl

/-- **A published document's members**, when it carries no optional member:
the list `toJson` writes, flat. -/
theorem ClientMetadata.toJson_published {m : ClientMetadata}
    (hc : m.clientUri = none) (hl : m.logoUri = none) :
    m.toJson = .obj
      [ ("client_id", .str m.clientId)
      , ("client_name", .str m.clientName)
      , ("grant_types", .arr (m.grantTypes.map .str))
      , ("redirect_uris", .arr (m.redirectUris.map .str))
      , ("response_types", .arr (m.responseTypes.map .str))
      , ("token_endpoint_auth_method", .str m.authMethod.wire) ] := by
  simp only [ClientMetadata.toJson, optStr, strs, hc, hl, List.nil_append, List.cons_append,
    List.append_nil]

/-- **The document this stack publishes reads back as itself.** `parseFields` is
the reader behind `validate`; this is the round trip the `#guard` above pins for
one document, for every published one. -/
theorem ClientMetadata.parseFields_render {m : ClientMetadata}
    (hc : m.clientUri = none) (hl : m.logoUri = none)
    (hg : "authorization_code" ∈ m.grantTypes) (hs : "code" ∈ m.responseTypes)
    (ha : m.authMethod = .none) (hd : m.dpopBoundAccessTokens = false) :
    parseFields m.render = .ok m := by
  obtain ⟨cid, name, redirects, curi, logo, grants, responses, auth, dpop⟩ := m
  subst hc; subst hl; subst ha; subst hd
  unfold parseFields
  rw [ClientMetadata.json_parse_render, ClientMetadata.toJson_published (m := _) rfl rfl]
  simp only [bind, Except.bind, pure, Except.pure, fieldNames, firstDuplicate, List.map_cons,
    List.map_nil, List.contains_cons, List.contains_nil, Bool.false_eq_true, ite_false,
    Bool.or_eq_true, Bool.or_false, prohibited, hasPrivateKey, sharedSecretMethods,
    privateJwkMembers, reqString, optString, optArray, optBool,
    Jose.JsonValue.lookup_obj_cons, Jose.JsonValue.lookup_obj_nil,
    List.any_cons, List.any_nil, CimdAuthMethod.wire]
  simp
  simp only [mapM_asString_str]
  simp
  exact ⟨hg, hs⟩

/-- **The document this stack publishes, read by the authorization server's
own reader, is that document** — bound to the URL it was fetched from. This is
CIMD §4's self-identification and MCP `reg/client-id-url` / `reg/client-document`
as one statement about the stack: the `ClientIdUrl` a client is configured with
is the only identity the document carries, and what `validate` accepts is the
document the client rendered, member for member. -/
theorem validate_render {u : ClientIdUrl} {m : ClientMetadata}
    (hid : m.clientId = u.url) (hr : m.redirectUris ≠ [])
    (hc : m.clientUri = none) (hl : m.logoUri = none)
    (hg : "authorization_code" ∈ m.grantTypes) (hs : "code" ∈ m.responseTypes)
    (ha : m.authMethod = .none) (hd : m.dpopBoundAccessTokens = false) :
    ∃ d, validate u m.render = .ok d ∧ d.url = u ∧ d.metadata = m := by
  unfold validate
  rw [ClientMetadata.parseFields_render hc hl hg hs ha hd]
  simp only [bind, Except.bind]
  split
  · rename_i e he
    rw [bindToExpected_match hid] at he
    cases he
  · rename_i m' hbe
    obtain ⟨hmm, _⟩ := bindToExpected_ok hbe
    subst hmm
    unfold certify
    split
    · rename_i hnil
      exact absurd hnil hr
    · exact ⟨_, rfl, rfl, rfl⟩

end Oauth.Cimd
