-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
public import Oauth.Scope
public import Oauth.ClientId
public import Oauth.Identifier
public import Oauth.Principal
public import Oauth.Audience
public import Oauth.Rfc.Rfc9470
public import Oauth.JwtTime
public import Oauth.TypHeader
public import Oauth.Rfc.Rfc8693
public import Oauth.Rfc.Rfc7800
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below:
-- a resource server that verifies access tokens links no libLean for it.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc9068` — JWT access tokens (RFC 9068): the claims and the resource server's check

**This module is everything but the native signature check: the claims, the policy, `accessOf` (the check of a
JWT whose signature is already verified) and the certificate
`VerifiedAccess`, stated over a `Jose.VerifiedJwt`. `Oauth.Rfc.Rfc9068.Openssl`
holds the token-string check (`decodeToken`, `verifyAccessToken`) and the
native mint `VerifiedAccess.verify`, all through `Jose.verify`;
`Oauth.Rfc.Rfc9068` gathers both, every name unchanged. Import this module
where only the certificate's type is needed (an authorization layer, a Worker).

Verifying an access token is the RESOURCE SERVER's job, so it belongs to the
protocol layer every RS can depend on — and an authorization layer's runner
takes the certificate this module produces (`VerifiedAccess`), which it could
not do if the type lived above it in the authorization server. Minting stays
with the authorization server: a relying party or resource server never holds
the signing key.

## The token is a reference to a grant (fork F6(b))

A token carries who (`sub`, `client_id`), for which resource (`aud`), when
(`iat`, `exp`), a unique id (`jti`) and **`grant_id`** — and *not* the
`authorization_details` themselves. The resource server reads the grant row on
every call (`OauthAs.Pep`), so there is one source of truth for what was
granted, and revocation (including replay-revocation, `OauthAs.Token`) takes
effect at the next request. RFC 9396 §9.1 permits details in the token; leaving
them out is the F6(b) policy, stated here.

## The checks, and where each comes from

`validate` is the resource server's policy over decoded claims:

* **`typ` is `at+jwt`** (RFC 9068 §4: resource servers "MUST verify that the
  `typ` header value is `at+jwt` or `application/at+jwt` and reject tokens
  carrying any other value"). This is what stops an ID token — same issuer,
  same key, `typ: JWT` — being replayed as an access token. Compared as the
  media type it names (`Oauth.TypHeader`, RFC 7515 §4.1.9: case-insensitive,
  `application/` implied), so RFC 9068's own example `at+JWT` is accepted —
  it was refused until 2026-11-10 (T13; `typCaseSpec`).
* **`iss` is the configured issuer**, exactly.
* **`aud` contains this resource server's identifier** (RFC 9068 §4, RFC 8707,
  MCP's audience MUST).
* **The time window is formality-jose's**: `Jose.TimeClaims.check` under `Expected.timePolicy` — `exp`
  required and not past (RFC 7519 §4.1.4), `nbf` honoured (§4.1.5), an `iat`
  in the future refused, each with the deployment's leeway
  (`Expected.leeway`, at most 60 s by type); NumericDates read exactly by
  `Jose.readTimeClaims`, fractions rounded conservatively. An earlier check
  had its own `exp ≤ now` and never read `nbf`; `refines_legacy` states what
  changed.
* No security claim appears twice (the rule `Oidc.hasDuplicateSecurityClaim`
  states for ID tokens: a duplicate is a parser differential).

## The certificate (fork F11, the `Principal` pattern)

`VerifiedAccess jwks x` is the instant it was checked, its claims, and a
**proof field** `certified : ∃ vj : Jose.VerifiedJwt jwks, accessOf x vj
verifiedAt = .ok claims`. It has the shape of a sign-in layer's `Principal`:
same field names, the verification key set and expectations as type indices,
no reliance on a private constructor. `accessOf` is the pure
policy over the verified JWT's claims; the `VerifiedJwt` bottoms out in
`Crypto.Rs256.verifySpec` (an uninterpreted constant), so for a real token the
kernel cannot discharge `certified` and the only proof is a host's.
`VerifiedAccess.ofJwt` is the mint every host shares, and
`VerifiedAccess.verify` is the native one (`Jose.verify`, in
the OpenSSL host package). Every theorem about a `VerifiedAccess` — the
audience, the issuer, the expiry — therefore holds of every value of the type,
however it was built.

## Why the pipeline takes its decode stage as a parameter

`verifyWith decode x tok now` is `decode` (parse + signature + JSON syntax)
followed by `validate` (the policy above). The Specs quantify over every
decode stage: whatever produced the claims, `verifyWith` accepts only tokens
whose claims pass the policy. That makes the counterexamples kernel-checkable
(no RSA, no base64 in the kernel) and states the stronger thing — the policy
holds of the pipeline's OUTPUT, not of a helper.
-/

namespace Oauth.AccessToken

open Oauth Jose

/-- The claims of an access token, as minted and as accepted, **generic in
the binding** `B` — the value of the token's `cnf` claim under one
confirmation method (`Oauth.Cnf.Method B`; RFC 7800 §3.1, the IANA "JWT
Confirmation Methods" registry). Generic, not a closed sum, so a sender constraint's
decisions (`Oauth.SenderConstraint`) are stated over every binding type, not
over DPoP's. `AccessClaims` is the instance this stack reads and mints
today: `B` = RFC 9449's `jkt`. -/
structure AccessClaimsOf (B : Type) where
  /-- RFC 9068 §2.2 `iss`: the authorization server's issuer identifier
  (RFC 8414 §2), typed — read by
  `Issuer.parse`, so an `iss` that is no issuer identifier is malformed
  (`issClaim`), and it cannot be compared with a subject. -/
  iss : Issuer
  /-- The resource owner (the tenant), as a decimal account id. A `Subject`,
  not a `String`: `(iss, sub)` is the account key
  (`Oauth.Principal`). -/
  sub : Subject
  /-- The audiences. Minted with exactly one: the resource (RFC 8707),
  `Audience.ofResource`. An `Audience`, not a `String`: a
  client id or an issuer is not an audience unless converted by name. -/
  aud : List Audience
  /-- RFC 9068 §2.2 `client_id`, typed (CIMD fork 2, adopted 2026-10-18):
  decoded with `ClientId.ofWire`, a bijection with the wire string
  (`ClientId.wire_ofWire`), so comparing it with a grant's client is the
  string comparison RFC 6749 requires, and it cannot be compared with a
  tenant, a subject or a resource by mistake. -/
  clientId : ClientId
  iat : Nat
  exp : Nat
  jti : String
  /-- The grant ROW this token exercises — its row id, which a
  re-consent replaces; the ledger key is that row's grant's id. -/
  grantId : Nat
  /-- RFC 9068 §2.2.3 `scope`: the scopes of the grant, as minted. Absent on
  the wire when empty. A resource server in this stack does NOT decide on it:
  the PEP reads the grant row, and `Authz.loadGrant` refuses a token whose
  claim differs from its row (`Authz.scopeAgreementSpec`). It is carried for
  RFC 9068 and for resource servers that cannot read the row. -/
  scope : ScopeSet
  /-- RFC 9068 §2.2.1 `acr` (OIDC Core §2): the authentication context class
  the authorization server established for the grant. Absent on the wire
  when `none`; a resource server requiring a level refuses a token without
  one (`Rfc9470.Requirement.met`). -/
  acr : Option Rfc9470.Acr := none
  /-- RFC 9068 §2.2.1 `auth_time`: when the resource owner last actively
  authenticated. -/
  authTime : Option Nat := none
  /-- **RFC 7800 `cnf` with RFC 9449 §6.1's `jkt`**: the thumbprint of the
  key this token is bound to, or `none` for a bearer token. A resource server
  admits a bound token only with a DPoP proof under that key, and never as
  `Bearer` (RFC 9449 §7.1, §7.2; `Oauth.DPoP.Resource`). Absent on the wire
  when `none` (`Oauth.Cnf`), so every token minted before this field existed
  is the same bytes (`Oauth.LeanJsonBytes.AccessToken.printD_claims`).
  Generic: `B` is the binding of whatever confirmation method the token is
  read under (`Oauth.Cnf.Method B`). -/
  cnf : Option B := none
  deriving DecidableEq, Repr

/-- **The claims this stack reads and mints**: bound, if at all, under RFC
9449 §6.1's `jkt` (`Oauth.Cnf.jkt`). Every consumer before the
generalisation names this, and sees the structure it always saw. -/
abbrev AccessClaims := AccessClaimsOf Jose.JwkThumbprint

/-- The claim names, each spelled once. -/
def claimNames : List String :=
  ["iss", "sub", "aud", "client_id", "iat", "exp", "nbf", "jti", "grant_id", "scope", "acr", "auth_time", "cnf"]

/-- RFC 9068 §2.1's `typ`. -/
def atJwtTyp : String := "at+jwt"

/-! ## Minting -/

/-- An optional member: present iff the value is. -/
def optMember {α : Type} (name : String) (f : α → JsonValue) : Option α → List (String × JsonValue)
  | none => []
  | some a => [(name, f a)]

/-- **The claims set an access token carries, acting through `act`** — the
RFC 9068 §2.2 claims and, for a token a token exchange minted, RFC 8693
§4.1's `act`: the actor chain, current actor first, as nested objects
(`Oauth.Rfc8693.actClaim`), absent when the chain is empty. Members sorted by
name, as `toJson` writes them.

**The chain is minted, never read.** It is an argument here and not a field
of `AccessClaims`, so the claims a resource server's reader returns
(`claimsOfJson`) have no actor chain by TYPE, and no access decision — every
one is a function of `AccessClaims` and the grant row — can consider a prior
actor. RFC 8693 §4.1: a consumer "MUST only consider the token's top-level
claims and the party identified as the current actor"; in this stack the
current actor IS a top-level claim, `client_id`, which the PEP compares with
the named row's client (`Authz.loadGrant_current_actor`). The
rule is kept in its strongest form. -/
def AccessClaims.toJsonWith (act : List ClientId) (c : AccessClaims) : JsonValue :=
  .obj <|
    optMember "acr" (fun a => .str a.wire) c.acr
    ++ optMember "act" id (Rfc8693.actClaim act)
    ++ [("aud", .arr ((c.aud.map Audience.wire).map .str))]
    ++ optMember "auth_time" (fun t => .num (.ofNat t)) c.authTime
    ++ [("client_id", .str c.clientId.wire)]
    ++ optMember "cnf" Cnf.write c.cnf
    ++ [ ("exp", .num (.ofNat c.exp))
       , ("grant_id", .num (.ofNat c.grantId)), ("iat", .num (.ofNat c.iat))
       , ("iss", .str c.iss.toString), ("jti", .str c.jti) ]
    ++ (if c.scope.toList.isEmpty then [] else [("scope", .str c.scope.render)])
    ++ [("sub", .str c.sub.wire)]

/-- **The claims set an access token carries** (RFC 9068 §2.2), its members
sorted by name — the order `Lean.Json.mkObj` wrote them in until 2026-11-11,
so the payload of every token minted since is the string the old minter
signed (`Oauth.LeanJsonBytes.AccessToken.printD_claims`). `scope` is absent
when empty, `acr` and `auth_time` when `none`. A token no exchange minted:
no actor chain (`toJsonWith`). -/
def AccessClaims.toJson (c : AccessClaims) : JsonValue := c.toJsonWith []

/-! `AccessClaims` is an abbreviation, and a value built by a structure update
(`{ c with aud := … }`) gets the unfolded type `AccessClaimsOf JwkThumbprint`,
whose namespace has no `toJson` — found by an authorization server's
tests. These name the same functions there, so dot notation
works on either spelling. -/
@[inherit_doc AccessClaims.toJsonWith]
abbrev AccessClaimsOf.toJsonWith (act : List ClientId) (c : AccessClaims) : JsonValue := AccessClaims.toJsonWith act c
@[inherit_doc AccessClaims.toJson]
abbrev AccessClaimsOf.toJson (c : AccessClaims) : JsonValue := AccessClaims.toJson c

/-- **The JOSE header an access token is minted with** (RFC 9068 §2.1, RFC
7515 §4.1): `alg` RS256 (`Jose.Alg.rs256`, the one algorithm this stack's
authorization server signs with), `kid` naming the published key, `typ`
`at+jwt` — in that order, the members' sorted order, as `Jose.JwsHeader`
writes them. Stated here, beside the claims, so the token surface
(`Oauth.TokenFormats`) reads the header from the definition that writes it:
an authorization server's minted header is this value by theorem.

A value rather than a `Jose.JwsHeader`: that type lives beside the signers
(`Jose.Rfc.Rfc7515.Sign`, with `Crypto.RsaSign`), and a resource server, which
only verifies, should not link them. -/
def mintHeader (kid : String) : JsonValue :=
  .obj [("alg", .str Jose.Alg.rs256.wire), ("kid", .str kid), ("typ", .str atJwtTyp)]

/-! ## Verifying -/

/-- What the resource server expects of every token — and how much clock
skew it forgives. -/
structure Expected where
  /-- The authorization server it trusts (RFC 8414 §2) — an identifier, not a
  string. -/
  issuer : Issuer
  /-- This resource server's canonical identifier (RFC 8707 / RFC 9728) — the
  type MCP's audience rule and RFC 8707's `resource` share:
  `Audience.ofResource resource ∈ claims.aud` is the rule, and a client id
  or an issuer in its place does not typecheck. -/
  resource : ResourceIndicator
  /-- **The leeway for clock skew** (RFC 7519 §4.1.4/§4.1.5), at most 60 s by
  type (`Jose.Leeway`). No default: a deployment states it.

  A resource server whose tokens come from an authorization server on
  another clock grants `Jose.Leeway.maximum` (`Expected.ofRemote`): RFC 9068
  makes `iat` REQUIRED and the shared rule refuses a future `iat`, so with no leeway a
  token from an AS whose clock is milliseconds ahead is refused for its first
  second. **The authorization server checking its own tokens on its own
  clock grants none** — skew is not the issue there, and a leeway would only
  keep an expired token alive (`OauthAs.introspectionExpected`,
  `OauthAs.introspectExpirySpec`). Until 2026-11-10 the leeway was a
  constant, `timePolicy`, which the AS's introspection inherited: it answered
  `active: true` up to a minute after `exp`. -/
  leeway : Jose.Leeway

/-- **A resource server of a remote authorization server**: the leeway is
`Jose.Leeway.maximum`, the value `timePolicy` held before it became a field —
the RS's default, named so that choosing it is visible. -/
def Expected.ofRemote (issuer : Issuer) (resource : ResourceIndicator) : Expected :=
  { issuer, resource, leeway := .maximum }

inductive AccessTokenError where
  | malformed (why : String)
  | signature (e : JwsError)
  | wrongType (typ : Option String)
  | duplicateClaim (name : String)
  | badClaims (why : String)
  | wrongIssuer
  | wrongAudience
  /-- Outside its time window, or a time claim malformed: formality-jose's
  verdict (`Jose.TimeError`), carried whole. -/
  | time (e : Jose.TimeError)
  /-- **RFC 9449 §7.2**: a DPoP-bound token (`cnf.jkt`) presented as a bearer
  token. "Such a protected resource MUST reject a DPoP-bound access token
  received as a bearer token" — or a stolen bound token is a bearer token
  again (`Oauth.DPoP.Resource.bearerWith`). -/
  | boundToKey
  deriving Repr, DecidableEq

/-- How `Jose.verify`'s two failure stages read as an access-token error: a
token that did not parse is `malformed`, a signature that did not check is
`signature`. One definition, used by the native check (`decodeToken`) and by
any other host's. -/
def AccessTokenError.ofJwt : Jose.JwtError → AccessTokenError
  | .parse e => .malformed (toString e)
  | .signature e => .signature e

def AccessTokenError.describe : AccessTokenError → String
  | .malformed w => s!"malformed token: {w}"
  | .signature e => toString e
  | .wrongType t => s!"typ is {repr t}, not at+jwt (RFC 9068 §4)"
  | .duplicateClaim n => s!"claim {n} appears more than once"
  | .badClaims w => s!"bad claims: {w}"
  | .wrongIssuer => "iss is not this resource server's authorization server"
  | .wrongAudience => "aud does not name this resource server"
  | .time e => s!"token outside its time window: {e}"
  | .boundToKey => "the token is DPoP-bound (cnf.jkt) and was presented as a bearer token (RFC 9449 §7.2)"

/-- **The resource server's time policy** (JOSE rung T5, adopted 2026-11-10):
`exp` required (RFC 9068 §2.2: "exp REQUIRED"), and the deployment's leeway
(`Expected.leeway`; 60 s, `Jose.Leeway.maximum`, for a resource server of a
remote AS — the bound the leeway type sets, and the leeway an OpenID Connect
relying party grants).

**Why a leeway, where an earlier check had none.** The shared check
refuses an `iat` later than `now + leeway` (formality-jose's time rule),
and RFC 9068 §2.2 makes `iat` REQUIRED, so with no leeway every token minted by
an authorization server whose clock is a few milliseconds ahead of this
resource server's — across a second boundary — would be refused for its first
second. The rule's stated cost is "an issuer whose clock runs more
than 60 s fast"; zero leeway would make it "any issuer whose clock runs
fast at all". The price is the other side of the same window: a token is
accepted up to 60 s after its `exp` (RFC 7519 §4.1.4: "some small leeway,
usually no more than a few minutes"; Spring Security's `JwtTimestampValidator`
defaults to the same 60 s). `refines_legacy` states exactly that widening.

A field of `Expected` since 2026-11-10 (agent-time-policy-param); a constant
before, which the authorization server's introspection inherited (see
`Expected.leeway`). -/
def Expected.timePolicy (x : Expected) : Jose.TimePolicy := { leeway := x.leeway, exp := .required }

/-- The decode stage's output: the header's `typ`, the claims, typed, and the
`nbf` the token carried (RFC 7519 §4.1.5), exact. `nbf` is not an
`AccessClaims` field — the AS never writes one, and the claims are what a
certificate hands on — but it is decided (`DecodedOf.time`).

**Generic in the binding** `B`, as the claims
are: the decode stage reads `cnf` under one confirmation method
(`claimsOfJsonWith m`), and nothing after it looks at the binding — the
policy (`validate`) is the same function at every `B`. `Decoded` is the
instance this stack reads today, at RFC 9449's `jkt`. -/
structure DecodedOf (B : Type) where
  typ : Option String
  claims : AccessClaimsOf B
  nbf : Option Jose.NumericDate

/-- **The decode stage's output at `jkt`** — the type every consumer
that does not choose a confirmation method names. -/
abbrev Decoded := DecodedOf Jose.JwkThumbprint

/-- **The time claims the policy decides**: `exp` as the whole seconds the
claims hold (`⌊exp⌋`, so the decision is the one on the exact value —
`claimsOf_checkTime`), `nbf` exact, `iat` as the claims hold it (`⌈iat⌉`). -/
def DecodedOf.time {B : Type} (d : DecodedOf B) : Jose.TimeClaims :=
  JwtTime.ofWhole d.claims.exp d.nbf (some (.ofNat d.claims.iat))

/-! ### Reading the claims set: syntax only, each claim once -/

/-- A string claim, required. -/
def strClaim (c : JsonValue) (n : String) : Except AccessTokenError String :=
  match c.lookup n >>= JsonValue.asString? with
  | some s => .ok s | none => .error (.badClaims s!"{n} missing or not a string")

/-- A non-negative integer claim, required (`grant_id`: an id, not a date). -/
def natClaim (c : JsonValue) (n : String) : Except AccessTokenError Nat :=
  match c.lookup n >>= JsonValue.asNat? with
  | some s => .ok s | none => .error (.badClaims s!"{n} missing or not a non-negative integer")

/-- **An `aud` read from the wire**: every member is a StringOrURI — RFC 7519
§2, applied to §4.1.3's claim. -/
def audiencesOf (a : List String) : Except AccessTokenError (List Audience) :=
  match a.mapM Audience.ofWire? with
  | some l => .ok l
  | none => .error (.badClaims "an aud member is not a StringOrURI (RFC 7519 §2)")

/-- `aud`: a string or an array of strings (RFC 7519 §4.1.3), required. Each
member through `audiencesOf` (`Audience.ofWire?`, §2 exactly): an audience
containing `:` that is not a URI makes the token malformed, where it used to
be accepted as an `Audience`. -/
def audClaim (c : JsonValue) : Except AccessTokenError (List Audience) :=
  match c.lookup "aud" >>= JsonValue.asAudience? with
  | some a => audiencesOf a
  | none => .error (.badClaims "aud missing or malformed")

/-- `audiencesOf` refuses exactly when a member does. -/
theorem audiencesOf_refuses {a : List String} (h : a.mapM Audience.ofWire? = none) :
    audiencesOf a = .error (.badClaims "an aud member is not a StringOrURI (RFC 7519 §2)") := by
  unfold audiencesOf; rw [h]

/-- **The §2 refusal, on a token**: an `aud` member with a `:` that is not a
URI is malformed (`Oauth.colonNotUri_not_uri`). -/
theorem audClaim_refuses_nonStringOrUri :
    audClaim (.obj [("aud", .arr [.str Oauth.colonNotUri])])
      = .error (.badClaims "an aud member is not a StringOrURI (RFC 7519 §2)") := by
  have hlook : (JsonValue.obj [("aud", JsonValue.arr [JsonValue.str Oauth.colonNotUri])]).lookup "aud"
      >>= JsonValue.asAudience? = some [Oauth.colonNotUri] := by decide
  have hmap : [Oauth.colonNotUri].mapM Audience.ofWire? = none := by
    simp [Audience.ofWire?_refuses_colon_not_uri]
  unfold audClaim
  rw [hlook]
  simp [audiencesOf, hmap]

/-- …and a colon-free audience is read, as an `Audience` — the refusal is the
syntax, not the claims set's shape. -/
theorem audClaim_reads_colon_free :
    audClaim (.obj [("aud", .arr [.str "demo-agent"])])
      = .ok [Audience.ofWire "demo-agent"] := by
  have hlook : (JsonValue.obj [("aud", JsonValue.arr [JsonValue.str "demo-agent"])]).lookup "aud"
      >>= JsonValue.asAudience? = some ["demo-agent"] := by decide
  have hmap : ["demo-agent"].mapM Audience.ofWire? = some [Audience.ofWire "demo-agent"] := by
    simp [Audience.ofWire?_ofWire "demo-agent" (by decide : ':' ∉ "demo-agent".toList)]
  simp only [audClaim, hlook, audiencesOf, hmap]

/-- `iss`: required, and an issuer identifier (RFC 8414 §2). RFC 9068 §4:
"The issuer identifier for the authorization server (which is typically
obtained during discovery) MUST exactly match the value of the iss claim." A checked read: an `iss` that is no issuer identifier can match
no `Expected.issuer`, so refusing it here as malformed refuses nothing the
issuer comparison would accept — only the error differs (`badClaims`, where it
was `wrongIssuer` until 2026-11-15). -/
def issClaim (c : JsonValue) : Except AccessTokenError Issuer := do
  let s ← strClaim c "iss"
  (Issuer.parse s).mapError fun e => .badClaims s!"iss: {e.describe}"

/-- `sub`: required, and a StringOrURI (RFC 7519 §4.1.2 with §2). Read by `Subject.ofWire?`: a subject containing `:`
that is not a URI makes the token malformed. -/
def subClaim (c : JsonValue) : Except AccessTokenError Subject := do
  let s ← strClaim c "sub"
  match Subject.ofWire? s with
  | some v => .ok v
  | none => .error (.badClaims "sub is not a StringOrURI (RFC 7519 §2)")

/-- **The §2 refusal, on a token**: `sub` with a `:` that is not a URI is
malformed (`Oauth.colonNotUri_not_uri`). -/
theorem subClaim_refuses_nonStringOrUri :
    subClaim (.obj [("sub", .str Oauth.colonNotUri)])
      = .error (.badClaims "sub is not a StringOrURI (RFC 7519 §2)") := by
  have hlook : (JsonValue.obj [("sub", JsonValue.str Oauth.colonNotUri)]).lookup "sub"
      >>= JsonValue.asString? = some Oauth.colonNotUri := by decide
  unfold subClaim strClaim
  rw [hlook]
  simp [bind, Except.bind, Subject.ofWire?_refuses_colon_not_uri]

/-- …and a colon-free subject is read — the same token shape with a subject
that is no URI only because it has no colon. -/
theorem subClaim_reads_colon_free :
    subClaim (.obj [("sub", .str "demo-agent")])
      = .ok (Subject.ofNoColon "demo-agent" (by decide)) := by
  have hlook : (JsonValue.obj [("sub", JsonValue.str "demo-agent")]).lookup "sub"
      >>= JsonValue.asString? = some "demo-agent" := by decide
  unfold subClaim strClaim
  rw [hlook]
  simp [bind, Except.bind, Subject.ofWire?_ofNoColon]

/-- RFC 9068 §2.2.3: absent means no scopes; present must be a well-formed,
non-empty scope set (`ScopeSet.parse`), else the token is malformed. -/
def scopeClaim (c : JsonValue) : Except AccessTokenError ScopeSet :=
  match c.lookup "scope" with
  | none => .ok ∅
  | some v => match JsonValue.asString? v with
    | none => .error (.badClaims "scope is not a string")
    | some s => (ScopeSet.parse s).mapError fun e => .badClaims s!"scope: {e.describe}"

/-- RFC 9068 §2.2.1 `acr`: optional; present, it must be a string, else the
token is malformed (never read as absent). -/
def acrClaim (c : JsonValue) : Except AccessTokenError (Option Rfc9470.Acr) :=
  match c.lookup "acr" with
  | none => .ok none
  | some v => match JsonValue.asString? v with
    | some s => .ok (some ⟨s⟩)
    | none => .error (.badClaims "acr is not a string")

/-- RFC 9068 §2.2.1 `auth_time`: optional; present, a non-negative integer. -/
def authTimeClaim (c : JsonValue) : Except AccessTokenError (Option Nat) :=
  match c.lookup "auth_time" with
  | none => .ok none
  | some v => match JsonValue.asNat? v with
    | some t => .ok (some t)
    | none => .error (.badClaims "auth_time is not a non-negative integer")

/-- RFC 7800 `cnf` (RFC 9449 §6.1): optional; present, it must be exactly
`{"<method>": <value>}` under the method the reader is instantiated at
(`Oauth.Cnf.Method.read`) — a binding this resource server cannot check is
refused, never read as absent. -/
def cnfClaimWith {B : Type} (m : Cnf.Method B) (c : JsonValue) : Except AccessTokenError (Option B) :=
  match c.lookup "cnf" with
  | none => .ok none
  | some v => match m.read v with
    | .ok t => .ok (some t)
    | .error e => .error (.badClaims e.describe)

/-- `cnfClaimWith` at RFC 9449's `jkt`: the reader this stack's access tokens
are read with. -/
def cnfClaim (c : JsonValue) : Except AccessTokenError (Option Jose.JwkThumbprint) :=
  cnfClaimWith Cnf.jkt c

/-- **The writer's `cnf` member is the binding**: present exactly when the
claims carry one, as `Oauth.Cnf.write` — whatever else the token carries. -/
theorem toJsonWith_cnf (act : List ClientId) (c : AccessClaims) :
    (c.toJsonWith act).lookup "cnf" = c.cnf.map Cnf.write := by
  obtain ⟨iss, sub, aud, cid, iat, exp, jti, gid, scope, acr, atm, cnf⟩ := c
  unfold AccessClaims.toJsonWith
  cases acr <;> cases atm <;> cases cnf <;> cases Rfc8693.actClaim act <;>
    by_cases hs : scope.toList.isEmpty <;> simp [optMember, JsonValue.lookup, JsonValue.lookup.go, hs]

/-- **The writer and the reader round-trip on `cnf`**: every claims set whose
binding is a well-formed thumbprint (one `ofWire?` reads — every thumbprint a
key computes is 32 octets of SHA-256, `Jose.VerificationKey.thumbprint`)
reads back with the same binding, bound or not. -/
theorem cnfClaim_toJsonWith (act : List ClientId) (c : AccessClaims)
    (h : ∀ t, c.cnf = some t → Jose.JwkThumbprint.ofWire? t.wire = some t) :
    cnfClaim (c.toJsonWith act) = .ok c.cnf := by
  unfold cnfClaim cnfClaimWith
  rw [toJsonWith_cnf]
  cases hc : c.cnf with
  | none => rfl
  | some t =>
    have hr : Cnf.jkt.read (Cnf.write t) = .ok t := Cnf.Method.read_write (m := Cnf.jkt) (h t hc)
    simp [hr]

/-- No claim the policy reads appears twice (a duplicate is a parser
differential; unreachable on a verified token since JOSE T1, kept as defence in
depth). -/
def noDuplicates (c : JsonValue) : Except AccessTokenError Unit :=
  match JwtTime.firstDuplicate claimNames c with
  | some n => .error (.duplicateClaim n)
  | none => .ok ()

/-- `exp` as whole seconds, rounded down (a token never lives
longer than it says); REQUIRED (RFC 9068 §2.2). Before 1970 is malformed, as
`asNat?` had it. -/
def wholeExp (t : Jose.TimeClaims) : Except AccessTokenError Nat :=
  match t.exp with
  | none => .error (.time .missingExpiry)
  | some e => match JwtTime.wholeSeconds? e.floor with
    | some n => .ok n
    | none => .error (.badClaims "exp is before 1970")

/-- `iat` as whole seconds, rounded up (a token never starts earlier than it
says); REQUIRED (RFC 9068 §2.2). -/
def wholeIat (t : Jose.TimeClaims) : Except AccessTokenError Nat :=
  match t.iat with
  | none => .error (.badClaims "iat missing")
  | some i => match JwtTime.wholeSeconds? i.ceil with
    | some n => .ok n
    | none => .error (.badClaims "iat is before 1970")

/-- **`exp` and `iat` as whole seconds** from the time claims as read. -/
def wholeTimes (t : Jose.TimeClaims) : Except AccessTokenError (Nat × Nat) := do
  let exp ← wholeExp t
  let iat ← wholeIat t
  return (exp, iat)

/-- **The time claims, read once, by formality-jose** (`Jose.readTimeClaims`:
`exp`, `nbf`, `iat` as exact NumericDates, a present non-number malformed),
then `exp`/`iat` as whole seconds and `nbf` as read. -/
def timeOf (c : JsonValue) : Except AccessTokenError (Nat × Nat × Option Jose.NumericDate) := do
  let t ← (Jose.readTimeClaims c).mapError .time
  let (exp, iat) ← wholeTimes t
  return (exp, iat, t.nbf)

/-- Every claim of an access token but the two time claims it holds. -/
structure Body where
  iss : Issuer
  sub : Subject
  aud : List Audience
  clientId : ClientId
  jti : String
  grantId : Nat
  scope : ScopeSet
  acr : Option Rfc9470.Acr
  authTime : Option Nat

/-- The claims, with `exp` and `iat` (whole seconds) and the binding put in.
`cnf` is read apart from the body (`cnfClaim`) so that the reader before it
existed (`Legacy.claimsOfJson`) is still the body it was. -/
def Body.claims {B : Type} (b : Body) (exp iat : Nat) (cnf : Option B) : AccessClaimsOf B :=
  ⟨b.iss, b.sub, b.aud, b.clientId, iat, exp, b.jti, b.grantId, b.scope, b.acr, b.authTime, cnf⟩

/-- Every claim but the time claims. -/
def bodyOf (c : JsonValue) : Except AccessTokenError Body := do
  let iss ← issClaim c
  let sub ← subClaim c
  let aud ← audClaim c
  let clientId ← strClaim c "client_id"
  let jti ← strClaim c "jti"
  let grantId ← natClaim c "grant_id"
  let scope ← scopeClaim c
  let acr ← acrClaim c
  let authTime ← authTimeClaim c
  return ⟨iss, sub, aud, ClientId.ofWire clientId, jti, grantId, scope, acr, authTime⟩

/-- Read the claims out of a claims set, `cnf` under the confirmation method
`m` (`cnfClaimWith`). Syntax only. The one place the method enters the
resource server's reading of a token. -/
def claimsOfJsonWith {B : Type} (m : Cnf.Method B) (typ : Option String) (c : JsonValue) :
    Except AccessTokenError (DecodedOf B) := do
  noDuplicates c
  let (exp, iat, nbf) ← timeOf c
  let body ← bodyOf c
  let cnf ← cnfClaimWith m c
  return ⟨typ, body.claims exp iat cnf, nbf⟩

/-- Read the claims out of a claims set, at `jkt`. Syntax only. Literally the
reader that fixes `jkt` as the method (`Oauth.DPoP.Legacy.claimsOfJson_eq`). -/
def claimsOfJson (typ : Option String) (c : JsonValue) : Except AccessTokenError Decoded :=
  claimsOfJsonWith Cnf.jkt typ c

/-- Read the claims out of a signature-verified JWT under `m`. Syntax only. -/
def claimsOfWith {B : Type} (m : Cnf.Method B) {jwks : JwkSet} (vj : VerifiedJwt jwks) :
    Except AccessTokenError (DecodedOf B) :=
  claimsOfJsonWith m vj.header.typ vj.claims

/-- Read the claims out of a signature-verified JWT. Syntax only. -/
def claimsOf {jwks : JwkSet} (vj : VerifiedJwt jwks) : Except AccessTokenError Decoded :=
  claimsOfWith Cnf.jkt vj

/-- The audience check, as a parameter only so its wrong version can be shown. -/
abbrev AudienceCheck := Expected → List Audience → Bool

def audienceContains : AudienceCheck := fun x aud => aud.contains (.ofResource x.resource)

/-- **The resource server's policy** over decoded claims. The time window is
formality-jose's (`Jose.TimeClaims.check` under `x.timePolicy`): `exp`, `nbf`,
and a future `iat`, decided once, in one place. `typ` is compared as
a media type (`TypHeader.is`, RFC 7515 §4.1.9). -/
def validateWith {B : Type} (audOk : AudienceCheck) (x : Expected) (d : DecodedOf B) (now : Nat) :
    Except AccessTokenError (AccessClaimsOf B) :=
  if TypHeader.is atJwtTyp d.typ = false then .error (.wrongType d.typ)
  else if d.claims.iss ≠ x.issuer then .error .wrongIssuer
  else if audOk x d.claims.aud = false then .error .wrongAudience
  else match d.time.check x.timePolicy now with
    | .error e => .error (.time e)
    | .ok () => .ok d.claims

/-- **The policy, at every binding type**: it never reads `cnf` — the binding
is the sender constraint's to decide (`Oauth.SenderConstraint`), not the
token check's. -/
def validate {B : Type} : Expected → DecodedOf B → Nat → Except AccessTokenError (AccessClaimsOf B) :=
  validateWith audienceContains

/-- The pipeline: any decode stage, then the policy. -/
def verifyWith {B : Type} (audOk : AudienceCheck) (decode : String → Except AccessTokenError (DecodedOf B))
    (x : Expected) (tok : String) (now : Nat) : Except AccessTokenError (AccessClaimsOf B) :=
  match decode tok with
  | .error e => .error e
  | .ok d => validateWith audOk x d now

/-- What an accepted token establishes: for this resource, from this issuer,
and not past its `exp` plus the leeway. -/
def Accepted {B : Type} (x : Expected) (now : Nat) (c : AccessClaimsOf B) : Prop :=
  Audience.ofResource x.resource ∈ c.aud ∧ c.iss = x.issuer ∧ now < c.exp + x.leeway.seconds

/-- **What the time window establishes of an accepted `Decoded`** — RFC 7519
§4.1.4 and §4.1.5 with the leeway, and the future-`iat` rule: not past `exp`, not before
`nbf` (rounded up), not issued in the future. -/
def InWindow {B : Type} (l : Jose.Leeway) (now : Nat) (d : DecodedOf B) : Prop :=
  now < d.claims.exp + l.seconds ∧
  (∀ b, d.nbf = some b → b.ceil ≤ (now : Int) + l.seconds) ∧
  d.claims.iat ≤ now + l.seconds

theorem inWindow_of_check {B : Type} {l : Jose.Leeway} {now : Nat} {d : DecodedOf B}
    (h : d.time.check { leeway := l, exp := .required } now = .ok ()) : InWindow l now d := by
  obtain ⟨-, he, hb, hi⟩ := (Jose.Theory.Time.check_ok_iff _ _ _).mp h
  refine ⟨?_, hb, ?_⟩
  · have := he _ rfl
    simp only [Jose.Theory.Time.NumericDate.floor_ofNat] at this
    omega
  · have := hi _ rfl
    simp only [Jose.Theory.Time.NumericDate.ceil_ofNat] at this
    omega

theorem validate_ok {B : Type} {x : Expected} {d : DecodedOf B} {now : Nat} {c : AccessClaimsOf B}
    (h : validate x d now = .ok c) :
    Accepted x now c ∧ TypHeader.is atJwtTyp d.typ = true ∧ d.claims = c ∧
      d.time.check x.timePolicy now = .ok () := by
  simp only [validate, validateWith] at h
  split at h; · cases h
  rename_i ht
  split at h; · cases h
  rename_i hi
  split at h; · cases h
  rename_i ha
  split at h
  · cases h
  rename_i hc
  cases h
  have hw := inWindow_of_check hc
  refine ⟨⟨?_, by simpa using hi, hw.1⟩, by simpa using ht, rfl, hc⟩
  simpa [audienceContains] using ha

/-- **Every accepted token, from any decode stage, is for this resource,
from this issuer, inside its time window, and typed `at+jwt`.** -/
theorem verifyWith_ok {B : Type} {decode : String → Except AccessTokenError (DecodedOf B)} {x : Expected}
    {tok : String} {now : Nat} {c : AccessClaimsOf B}
    (h : verifyWith audienceContains decode x tok now = .ok c) :
    Accepted x now c ∧ ∃ d, decode tok = .ok d ∧ d.claims = c ∧
      TypHeader.is atJwtTyp d.typ = true ∧ InWindow x.leeway now d := by
  unfold verifyWith at h
  split at h
  · cases h
  · rename_i d hd
    have := validate_ok (x := x) (d := d) (now := now) h
    exact ⟨this.1, d, hd, this.2.2.1, this.2.1, inWindow_of_check this.2.2.2⟩

/-! ### The reader decides time as `Jose.checkTime` does -/

theorem wholeTimes_ok {t : Jose.TimeClaims} {exp iat : Nat} (h : wholeTimes t = .ok (exp, iat)) :
    ∃ e, t.exp = some e ∧ JwtTime.wholeSeconds? e.floor = some exp ∧
      t.iat.map Jose.NumericDate.ceil = some (iat : Int) := by
  unfold wholeTimes at h
  obtain ⟨n, hn, h⟩ := JwtTime.bind_ok h
  obtain ⟨m, hm, h⟩ := JwtTime.bind_ok h
  cases h
  unfold wholeExp at hn
  unfold wholeIat at hm
  split at hn
  · cases hn
  · rename_i e he
    split at hn
    · rename_i k hk
      cases hn
      split at hm
      · cases hm
      · rename_i i hi
        split at hm
        · rename_i k' hk'
          cases hm
          exact ⟨e, he, hk, by simp [hi, JwtTime.wholeSeconds?_eq hk']⟩
        · cases hm
    · cases hn

theorem timeOf_ok {c : JsonValue} {exp iat : Nat} {nbf : Option Jose.NumericDate}
    (h : timeOf c = .ok (exp, iat, nbf)) :
    ∃ t, Jose.readTimeClaims c = .ok t ∧ ∃ e, t.exp = some e ∧
      JwtTime.wholeSeconds? e.floor = some exp ∧
      t.iat.map Jose.NumericDate.ceil = some (iat : Int) ∧ t.nbf = nbf := by
  unfold timeOf at h
  obtain ⟨t, ht, h⟩ := JwtTime.bind_ok h
  obtain ⟨⟨e', i'⟩, hw, h⟩ := JwtTime.bind_ok h
  cases h
  obtain ⟨e, he, hfe, hi⟩ := wholeTimes_ok hw
  exact ⟨t, JwtTime.mapError_ok ht, e, he, hfe, hi, rfl⟩

theorem claimsOfJsonWith_timeOf {B : Type} {m : Cnf.Method B} {typ : Option String} {c : JsonValue}
    {d : DecodedOf B} (h : claimsOfJsonWith m typ c = .ok d) :
    timeOf c = .ok (d.claims.exp, d.claims.iat, d.nbf) := by
  unfold claimsOfJsonWith at h
  obtain ⟨_, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨⟨e, i, n⟩, ht, h⟩ := JwtTime.bind_ok h
  obtain ⟨b, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨k, -, h⟩ := JwtTime.bind_ok h
  cases h
  exact ht

theorem claimsOfJson_timeOf {typ : Option String} {c : JsonValue} {d : Decoded}
    (h : claimsOfJson typ c = .ok d) : timeOf c = .ok (d.claims.exp, d.claims.iat, d.nbf) :=
  claimsOfJsonWith_timeOf h

/-- **The resource server decides time exactly as `Jose.checkTime` does** on
the token's own claims set — under any policy, verdict and error alike. The
claims hold `⌊exp⌋` and `⌈iat⌉` in whole seconds; `Jose.Theory.Time.check_eq_of_rounded`
says the shared decision never sees more than that. -/
theorem claimsOfJsonWith_checkTime {B : Type} {m : Cnf.Method B} {typ : Option String} {c : JsonValue}
    {d : DecodedOf B} (h : claimsOfJsonWith m typ c = .ok d) (p : Jose.TimePolicy) (now : Nat) :
    ∃ t, Jose.readTimeClaims c = .ok t ∧ d.time.check p now = t.check p now := by
  obtain ⟨t, hr, e, he, hfe, hi, hn⟩ := timeOf_ok (claimsOfJsonWith_timeOf h)
  refine ⟨t, hr, Jose.Theory.Time.check_eq_of_rounded ?_ ?_ ?_⟩
  · simp [DecodedOf.time, JwtTime.ofWhole, he, JwtTime.wholeSeconds?_eq hfe]
  · simp [DecodedOf.time, JwtTime.ofWhole, hn]
  · simp [DecodedOf.time, JwtTime.ofWhole, hi]

theorem claimsOfJson_checkTime {typ : Option String} {c : JsonValue} {d : Decoded}
    (h : claimsOfJson typ c = .ok d) (p : Jose.TimePolicy) (now : Nat) :
    ∃ t, Jose.readTimeClaims c = .ok t ∧ d.time.check p now = t.check p now :=
  claimsOfJsonWith_checkTime h p now

/-! ### The check of a verified JWT: the policy, no primitive -/

/-- **The resource server's check of a JWT whose signature is verified**: read
the claims (`claimsOf`), apply the policy (`validate`). It evaluates no
signature primitive, so it is the check *whichever host verified the
signature* — OpenSSL natively (`Jose.verify`), the crypto effect on a Worker.
The native token check is `Jose.verify` followed by this
(`verifyAccessToken_eq_accessOf`, in `Oauth.Rfc.Rfc9068.Openssl`), and
`VerifiedAccess` is stated over it, so the certificate's type needs no
OpenSSL. -/
def accessOfWith {B : Type} (m : Cnf.Method B) {jwks : JwkSet} (x : Expected) (vj : VerifiedJwt jwks)
    (now : Nat) : Except AccessTokenError (AccessClaimsOf B) :=
  verifyWith audienceContains (fun _ => claimsOfWith m vj) x vj.token now

/-- `accessOfWith` at `jkt`: the check this stack runs on access tokens. -/
def accessOf {jwks : JwkSet} (x : Expected) (vj : VerifiedJwt jwks) (now : Nat) :
    Except AccessTokenError AccessClaims :=
  accessOfWith Cnf.jkt x vj now

/-- **Every token the check accepts passed `Jose.checkTime`** under the
resource server's policy, on the verified JWT's own claims set — under every
confirmation method. -/
theorem accessOfWith_checkTime {B : Type} {m : Cnf.Method B} {jwks : JwkSet} {x : Expected}
    {vj : VerifiedJwt jwks} {now : Nat} {c : AccessClaimsOf B} (h : accessOfWith m x vj now = .ok c) :
    ∃ t, Jose.checkTime x.timePolicy now vj.claims = .ok t := by
  unfold accessOfWith verifyWith at h
  split at h
  · cases h
  · rename_i d hd
    obtain ⟨t, hr, heq⟩ := claimsOfJsonWith_checkTime hd x.timePolicy now
    have hok := (validate_ok h).2.2.2
    rw [heq] at hok
    exact ⟨t, (Jose.Theory.Time.checkTime_ok_iff _ _ _ _).mpr ⟨hr, hok⟩⟩

theorem accessOf_checkTime {jwks : JwkSet} {x : Expected} {vj : VerifiedJwt jwks} {now : Nat}
    {c : AccessClaims} (h : accessOf x vj now = .ok c) :
    ∃ t, Jose.checkTime x.timePolicy now vj.claims = .ok t :=
  accessOfWith_checkTime h

/-! ### Claims not understood are ignored (RFC 7519 §4) -/

theorem strClaim_congr {v w : JsonValue} {n : String} (h : v.lookup n = w.lookup n) :
    strClaim v n = strClaim w n := by simp only [strClaim, h]

theorem natClaim_congr {v w : JsonValue} {n : String} (h : v.lookup n = w.lookup n) :
    natClaim v n = natClaim w n := by simp only [natClaim, h]

/-- **The reader is a function of the names it declares** (`claimNames`): two
claims sets that agree on them — values and multiplicities — read alike,
whatever else either carries. A reader that consulted an undeclared claim
would not prove this. -/
theorem claimsOfJsonWith_congr {B : Type} {m : Cnf.Method B} {typ : Option String} {v w : JsonValue}
    (h : JwtTime.AgreeOn claimNames v w) : claimsOfJsonWith m typ v = claimsOfJsonWith m typ w := by
  have l : ∀ n, n ∈ claimNames → v.lookup n = w.lookup n := fun n hn => h.lookup hn
  have hd : noDuplicates v = noDuplicates w := by
    simp only [noDuplicates, JwtTime.firstDuplicate_congr h]
  have ht : timeOf v = timeOf w := by
    simp only [timeOf, JwtTime.readTimeClaims_congr h (by simp [Jose.timeClaimNames, claimNames])]
  have hb : bodyOf v = bodyOf w := by
    simp only [bodyOf, issClaim, subClaim, strClaim_congr (l "iss" (by simp [claimNames])),
      strClaim_congr (l "sub" (by simp [claimNames])), strClaim_congr (l "client_id" (by simp [claimNames])),
      strClaim_congr (l "jti" (by simp [claimNames])), natClaim_congr (l "grant_id" (by simp [claimNames])),
      audClaim, scopeClaim, acrClaim, authTimeClaim,
      l "aud" (by simp [claimNames]), l "scope" (by simp [claimNames]), l "acr" (by simp [claimNames]),
      l "auth_time" (by simp [claimNames])]
  have hc : cnfClaimWith m v = cnfClaimWith m w := by simp only [cnfClaimWith, l "cnf" (by simp [claimNames])]
  simp only [claimsOfJsonWith, hd, ht, hb, hc]

theorem claimsOfJson_congr {typ : Option String} {v w : JsonValue}
    (h : JwtTime.AgreeOn claimNames v w) : claimsOfJson typ v = claimsOfJson typ w :=
  claimsOfJsonWith_congr h

/-- **RFC 7519 §4 for the resource server**: the whole check's verdict on a
claims set is a function of the header's `typ` and the declared claims. -/
theorem validate_claimsOfJson_congr {typ : Option String} {v w : JsonValue} (x : Expected) (now : Nat)
    (h : JwtTime.AgreeOn claimNames v w) :
    (claimsOfJson typ v >>= fun d => validate x d now) = (claimsOfJson typ w >>= fun d => validate x d now) := by
  rw [claimsOfJson_congr h]

/-! ## The certificate -/

/-- **A verified access token** — the `Auth.Principal` pattern for access
tokens. The key set and the expectations are indices: `VerifiedAccess jwks x`
is "an access token the AS holding `jwks` issued, for the resource and issuer
in `x`".

## It certifies the claims, and does not carry the token (2026-10-15)

`certified` says that SOME bearer string verified to these claims at
`verifiedAt` — an existential, in `Prop`, so the string itself cannot be
recovered by any computation. Until 2026-10-15 the token was a field, and
every function handed a certificate (an MCP tool, a PEP body's caller) could
read the raw credential and forward it.

That forwarding is **token passthrough**, which MCP 2026-07-28 forbids in two
places ("The MCP server MUST NOT pass through the token it received from the
MCP client"; "MCP servers MUST NOT accept or transit any other tokens") and
which RFC 9700 §4.10 (access-token privilege restriction) is about: a token
minted for this resource, replayed by this resource at another, makes this
resource a confused deputy. It is a correctness rule (a standard's MUST), so
the type holds no inhabitant of the defect: there is no field to forward.

What still sees the raw token: the code that verifies it (the route that read
the `Authorization` header) — which is where an RFC 8693 token exchange, if
one is ever built, would take its `subject_token` from, explicitly.

TheoDD-comment-required: made unrepresentable — `token` removed from
`VerifiedAccess`; `certified` quantifies it existentially, so code holding a
certificate cannot produce the bearer string.

## It is stated over a verified JWT, not over the native check

Stated as `∃ token, verifyAccessToken jwks x token verifiedAt = .ok claims`,
`certified` would be a statement about OpenSSL's path, and the type could not
be named without linking OpenSSL. It reads "some
`Jose.VerifiedJwt jwks` passes the resource server's check (`accessOf`)":
the signature evidence is the JOSE certificate, which any host may mint
through `Jose.verifyBy`, and the policy is pure. The two statements are
equivalent (`VerifiedAccess.certified_iff`, `Oauth.Rfc.Rfc9068.Openssl`), so
no theorem about the type depends on which is used; the existential still hides the
token (a `VerifiedJwt` inside `∃` is as unrecoverable as a string).

## Generic in the confirmation method

`VerifiedAccessOf m jwks x` reads the token's `cnf` under the method `m`
(`accessOfWith m`); nothing else in it depends on the binding. A resource
server reads under ONE method (SC-6: a second member is refused), so the
method is an index beside the key set and the expectations: it is part of
the deployment, like `x`. `VerifiedAccess jwks x` is the instance at RFC
9449's `jkt`, the type every consumer before the generalisation names; its
theorems keep their names and statements (`VerifiedAccess.audience`, …),
each the generic one at `jkt`.

**The certificate says nothing about the binding.** A `VerifiedAccessOf`
holding `cnf = some b` is a token whose sender constraint has NOT been
checked; what checks it is `Oauth.SenderConstraint` — `refuseBound` on the
unconstrained path, `ConstrainedAccess` on a constraint's path. -/
structure VerifiedAccessOf {B : Type} (m : Cnf.Method B) (jwks : JwkSet) (x : Expected) where
  verifiedAt : Nat
  claims : AccessClaimsOf B
  certified : ∃ vj : VerifiedJwt jwks, accessOfWith m x vj verifiedAt = .ok claims

/-- **A verified access token, read under `jkt`** — the certificate every
consumer that does not choose a confirmation method names. -/
abbrev VerifiedAccess (jwks : JwkSet) (x : Expected) := VerifiedAccessOf Cnf.jkt jwks x

namespace VerifiedAccessOf

variable {B : Type} {m : Cnf.Method B} {jwks : JwkSet} {x : Expected}

/-- **The certificate from a verified JWT** — the one constructor use, and the
mint every host shares: natively after `Jose.verify` (`VerifiedAccess.verify`),
on a Worker after the crypto effect's `Jose.verifyBy`. Only the policy runs
here; the signature evidence is `vj`. -/
def ofJwt (m : Cnf.Method B) (x : Expected) (vj : VerifiedJwt jwks) (now : Nat) :
    Except AccessTokenError (VerifiedAccessOf m jwks x) :=
  match h : accessOfWith m x vj now with
  | .ok c => .ok ⟨now, c, vj, h⟩
  | .error e => .error e

/-- **Same verdict as `accessOfWith`** on every verified JWT. -/
theorem ofJwt_claims (vj : VerifiedJwt jwks) (now : Nat) :
    (ofJwt m x vj now).map VerifiedAccessOf.claims = accessOfWith m x vj now := by
  unfold ofJwt; split <;> simp_all [Except.map]

/-- The certificate is that JWT's verdict, at the instant asked about. -/
theorem ofJwt_ok {vj : VerifiedJwt jwks} {now : Nat} {v : VerifiedAccessOf m jwks x}
    (h : ofJwt m x vj now = .ok v) : accessOfWith m x vj now = .ok v.claims ∧ v.verifiedAt = now := by
  unfold ofJwt at h; split at h
  · rename_i c hc; cases h; exact ⟨hc, rfl⟩
  · cases h

/-- **T1 (audience)**: every verified access token names this resource server
in its audience — for every value of the type, under every method. -/
theorem audience (v : VerifiedAccessOf m jwks x) : Audience.ofResource x.resource ∈ v.claims.aud :=
  v.certified.elim fun _ h => (verifyWith_ok h).1.1

/-- …was issued by the expected issuer… -/
theorem issuer (v : VerifiedAccessOf m jwks x) : v.claims.iss = x.issuer :=
  v.certified.elim fun _ h => (verifyWith_ok h).1.2.1

/-- …and was not past its `exp` (plus the leeway) when it was checked. -/
theorem fresh (v : VerifiedAccessOf m jwks x) : v.verifiedAt < v.claims.exp + x.leeway.seconds :=
  v.certified.elim fun _ h => (verifyWith_ok h).1.2.2

/-- **The token passed `Jose.checkTime`**, on a verified JWT's own claims set,
at the instant it was checked. -/
theorem jwtWindow (v : VerifiedAccessOf m jwks x) :
    ∃ vj : VerifiedJwt jwks, ∃ t, Jose.checkTime x.timePolicy v.verifiedAt vj.claims = .ok t :=
  v.certified.elim fun vj h => ⟨vj, accessOfWith_checkTime h⟩

/-- **RFC 7519 §4.1.5 for every verified access token**: not used before its
`nbf` (rounded up), less the leeway. -/
theorem jwtNotBefore (v : VerifiedAccessOf m jwks x) :
    ∃ vj : VerifiedJwt jwks,
      ∀ b, (vj.claims.lookup "nbf" >>= JsonValue.asNumericDate?) = some b →
        b.ceil - x.leeway.seconds ≤ (v.verifiedAt : Int) := by
  obtain ⟨vj, t, ht⟩ := v.jwtWindow
  exact ⟨vj, (Jose.Theory.Time.checkTime_window ht).2.1⟩

/-- **The future-`iat` rule for every verified access token**: not issued more than the leeway
in the future. -/
theorem notIssuedInFuture (v : VerifiedAccessOf m jwks x) : v.claims.iat ≤ v.verifiedAt + x.leeway.seconds :=
  v.certified.elim fun _ h => by
    obtain ⟨-, d, -, hd, -, hw⟩ := verifyWith_ok h
    exact hd ▸ hw.2.2

end VerifiedAccessOf

/-! ### At `jkt`: the names and statements every consumer had

Each is the generic theorem at `Cnf.jkt`, stated exactly as before
the generalisation, so no caller — and no `#print axioms` audit — sees a change. -/

namespace VerifiedAccess

variable {jwks : JwkSet} {x : Expected}

/-- **The certificate from a verified JWT**, at `jkt`: `VerifiedAccessOf.ofJwt`. -/
def ofJwt (x : Expected) (vj : VerifiedJwt jwks) (now : Nat) :
    Except AccessTokenError (VerifiedAccess jwks x) :=
  VerifiedAccessOf.ofJwt Cnf.jkt x vj now

/-- **Same verdict as `accessOf`** on every verified JWT. -/
theorem ofJwt_claims (vj : VerifiedJwt jwks) (now : Nat) :
    (ofJwt x vj now).map VerifiedAccessOf.claims = accessOf x vj now :=
  VerifiedAccessOf.ofJwt_claims vj now

/-- The certificate is that JWT's verdict, at the instant asked about. -/
theorem ofJwt_ok {vj : VerifiedJwt jwks} {now : Nat} {v : VerifiedAccess jwks x}
    (h : ofJwt x vj now = .ok v) : accessOf x vj now = .ok v.claims ∧ v.verifiedAt = now :=
  VerifiedAccessOf.ofJwt_ok h

/-- **T1 (audience)**, at `jkt`. -/
theorem audience (v : VerifiedAccess jwks x) : Audience.ofResource x.resource ∈ v.claims.aud :=
  VerifiedAccessOf.audience v

theorem issuer (v : VerifiedAccess jwks x) : v.claims.iss = x.issuer :=
  VerifiedAccessOf.issuer v

theorem fresh (v : VerifiedAccess jwks x) : v.verifiedAt < v.claims.exp + x.leeway.seconds :=
  VerifiedAccessOf.fresh v

theorem jwtWindow (v : VerifiedAccess jwks x) :
    ∃ vj : VerifiedJwt jwks, ∃ t, Jose.checkTime x.timePolicy v.verifiedAt vj.claims = .ok t :=
  VerifiedAccessOf.jwtWindow v

theorem jwtNotBefore (v : VerifiedAccess jwks x) :
    ∃ vj : VerifiedJwt jwks,
      ∀ b, (vj.claims.lookup "nbf" >>= JsonValue.asNumericDate?) = some b →
        b.ceil - x.leeway.seconds ≤ (v.verifiedAt : Int) :=
  VerifiedAccessOf.jwtNotBefore v

theorem notIssuedInFuture (v : VerifiedAccess jwks x) : v.claims.iat ≤ v.verifiedAt + x.leeway.seconds :=
  VerifiedAccessOf.notIssuedInFuture v

end VerifiedAccess

/-! ## The Specs -/

/-- Sample decoded claims for the counterexamples. -/
def sampleIssuer : Issuer := .ofLiteral "https://as.example"

def sampleDecoded (typ : String) (aud : String) : Decoded :=
  ⟨some typ, ⟨sampleIssuer, .ofNoColon "1" (by decide), [.ofWire aud], .ofOpaque "c", 0, 1000, "j", 7, ∅, none, none, none⟩, none⟩

def sampleExpected : Expected := .ofRemote sampleIssuer (.ofLiteral "https://rs.example/mcp")

/-- **T1 has teeth.** The counter accepts any token this AS issued, whatever its
audience — the confused deputy MCP's audience MUST exists to prevent: a token
minted for one MCP server replayed at another. -/
def audienceSpec : Formality.Spec AudienceCheck where
  prop a := ∀ (decode : String → Except AccessTokenError Decoded) x tok now c,
    verifyWith a decode x tok now = .ok c → Audience.ofResource x.resource ∈ c.aud
  impl := audienceContains
  satisfies := fun _ _ _ _ _ h => (verifyWith_ok h).1.1
  counter := fun _ _ => true
  rejects := by
    intro h
    have := h (fun _ => .ok (sampleDecoded atJwtTyp "https://other.example/mcp")) sampleExpected "t" 0
      (sampleDecoded atJwtTyp "https://other.example/mcp").claims (by rfl)
    revert this; decide

/-- A policy that skips the `typ` check: what every JWT library's default
"verify" does, and how an ID token (same key, same issuer, `typ: JWT`) becomes
an access token. -/
def validateNoTyp (x : Expected) (d : Decoded) (now : Nat) : Except AccessTokenError AccessClaims :=
  validate x { d with typ := some atJwtTyp } now

/-- **RFC 9068 §4's `typ` check, with teeth.** -/
def typSpec : Formality.Spec (Expected → Decoded → Nat → Except AccessTokenError AccessClaims) where
  prop v := ∀ x d now c, v x d now = .ok c → TypHeader.is atJwtTyp d.typ = true
  impl := validate
  satisfies := fun _ _ _ _ h => (validate_ok h).2.1
  counter := validateNoTyp
  rejects := by
    intro h
    have := h sampleExpected (sampleDecoded "JWT" "https://rs.example/mcp") 0
      (sampleDecoded "JWT" "https://rs.example/mcp").claims (by rfl)
    revert this; decide

/-! ## The time window: what changed, exactly -/

/-! **The resource server's earlier check**, kept to state what
changed. Its decision (`validateWith`): `exp + skew ≤ now` refused, `nbf` and
`iat` never read — at `skew = 0`, the old `validateWith` verbatim but for the
error value (`.expired` then, the shared `TimeError` now). Its reader
(`claimsOfJson`): `exp`/`iat` by `JsonValue.asNat?`, no `nbf`, duplicates
checked over the old eleven names — the old `for` loop written as the
`find?` it computed, the reads in the new order (the order of errors is not
part of any statement below). -/
namespace Legacy

def claimNames : List String :=
  ["iss", "sub", "aud", "client_id", "iat", "exp", "jti", "grant_id", "scope", "acr", "auth_time"]

def claimsOfJson (typ : Option String) (c : JsonValue) : Except AccessTokenError Decoded := do
  match JwtTime.firstDuplicate claimNames c with
  | some n => throw (.duplicateClaim n)
  | none => pure ()
  let iat ← natClaim c "iat"
  let exp ← natClaim c "exp"
  let body ← bodyOf c
  return ⟨typ, body.claims exp iat none, none⟩

def validateWith (skew : Nat) (audOk : AudienceCheck) (x : Expected) (d : Decoded) (now : Nat) :
    Except AccessTokenError AccessClaims :=
  if ¬(d.typ = some atJwtTyp ∨ d.typ = some "application/at+jwt") then .error (.wrongType d.typ)
  else if d.claims.iss ≠ x.issuer then .error .wrongIssuer
  else if audOk x d.claims.aud = false then .error .wrongAudience
  else if d.claims.exp + skew ≤ now then .error (.time (.expired d.claims.exp now))
  else .ok d.claims

end Legacy

theorem claimsOfJsonWith_ok {B : Type} {m : Cnf.Method B} {typ : Option String} {c : JsonValue}
    {d : DecodedOf B} (h : claimsOfJsonWith m typ c = .ok d) :
    noDuplicates c = .ok () ∧ ∃ b, bodyOf c = .ok b ∧ cnfClaimWith m c = .ok d.claims.cnf ∧
      d.claims = b.claims d.claims.exp d.claims.iat d.claims.cnf ∧ d.typ = typ := by
  unfold claimsOfJsonWith at h
  obtain ⟨u, hu, h⟩ := JwtTime.bind_ok h
  obtain ⟨⟨e, i, n⟩, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨b, hb, h⟩ := JwtTime.bind_ok h
  obtain ⟨k, hk, h⟩ := JwtTime.bind_ok h
  cases h
  exact ⟨hu, b, hb, hk, rfl, rfl⟩

theorem claimsOfJson_ok {typ : Option String} {c : JsonValue} {d : Decoded}
    (h : claimsOfJson typ c = .ok d) :
    noDuplicates c = .ok () ∧ ∃ b, bodyOf c = .ok b ∧ cnfClaim c = .ok d.claims.cnf ∧
      d.claims = b.claims d.claims.exp d.claims.iat d.claims.cnf ∧ d.typ = typ :=
  claimsOfJsonWith_ok h

/-- **The new check refines the old one, widened by the leeway.** Every
token the resource server accepts now (decoded by `claimsOfJson`, decided by
`validate`), the check before 2026-11-10 accepted too — with its expiry
widened by the leeway `x` grants, provided the two NumericDate readers
agree on `exp` and `iat` (they do on every integer spelling below 10²⁰,
`Jose.Theory.Time.asNumericDate?_eq_asNat?_ofNat`: every token
an authorization server mints), and provided `typ` is one of the two exact
spellings the old check compared against. Where the two differ, exactly:

* **narrower** — a token before its `nbf` (less the leeway), with an `iat`
  more than the leeway in the future, with a malformed or duplicated
  `nbf`: refused now, accepted before (RFC7519-MATRIX F1);
* **wider, by the leeway** — a token up to `x.leeway` (at most 60 s) past its
  `exp` (the hypothesis-free half of this theorem is the `skew`);
* **wider, by RFC 7515 §4.1.9** — a `typ` naming the same media type in
  another case (`at+JWT`, RFC 9068's own example; T13): accepted now, refused
  before. That case falls outside `htyp`; `typCaseSpec` states it;
* **wider, by design** — a fractional or exponent-form `exp`/`iat`
  (`1300819380.5`) is read, where `asNat?` refused it: RFC 7519 §2 permits
  it. `exp` is rounded down, `iat` up. That case falls outside `hexp`/`hiat`,
  so this theorem says nothing of it; `Oauth.All` shows it on a claims set;
* **the binding** (2026-11-12, RFC 9449) — a token carrying `cnf`: the old
  check accepted it with the binding dropped (`d'.claims` is `d.claims`
  with `cnf := none`), which is RFC 9449 §7.2's downgrade — harmless only
  because no authorization server in the tree binds a token yet; a
  malformed or unsupported `cnf` is refused now, ignored before. -/
theorem refines_legacy {typ : Option String} {c : JsonValue} {d : Decoded} {x : Expected}
    {now : Nat} {cl : AccessClaims}
    (hd : claimsOfJson typ c = .ok d) (hv : validate x d now = .ok cl)
    (hexp : (c.lookup "exp" >>= JsonValue.asNumericDate?)
      = (c.lookup "exp" >>= JsonValue.asNat?).map Jose.NumericDate.ofNat)
    (hiat : (c.lookup "iat" >>= JsonValue.asNumericDate?)
      = (c.lookup "iat" >>= JsonValue.asNat?).map Jose.NumericDate.ofNat)
    (htyp : typ = some atJwtTyp ∨ typ = some "application/at+jwt") :
    ∃ d', Legacy.claimsOfJson typ c = .ok d' ∧ d'.claims = { d.claims with cnf := none } ∧
      Legacy.validateWith x.leeway.seconds audienceContains x d' now = .ok { cl with cnf := none } := by
  obtain ⟨hnd, b, hb, -, hdc, hdt⟩ := claimsOfJson_ok hd
  have hdc' : (b.claims d.claims.exp d.claims.iat none : AccessClaims) = { d.claims with cnf := none } := by
    conv => rhs; rw [hdc]
    rfl
  obtain ⟨t, hr, e, he, hfe, hi, -⟩ := timeOf_ok (claimsOfJson_timeOf hd)
  obtain ⟨hre, -, hri⟩ := Jose.Theory.Time.readTimeClaims_ok hr
  -- `exp`: the old reader's integer is `⌊e⌋`
  have hnatE : natClaim c "exp" = .ok d.claims.exp := by
    rw [he, hexp] at hre
    cases hk : (c.lookup "exp" >>= JsonValue.asNat?) with
    | none => rw [hk] at hre; cases hre
    | some k =>
      rw [hk] at hre; cases hre
      have := JwtTime.wholeSeconds?_eq hfe
      simp only [Jose.Theory.Time.NumericDate.floor_ofNat, Int.ofNat_inj] at this
      simp [natClaim, hk, this]
  have hnatI : natClaim c "iat" = .ok d.claims.iat := by
    cases hti : t.iat with
    | none => rw [hti] at hi; cases hi
    | some i =>
      rw [hti, hiat] at hri
      rw [hti] at hi
      cases hk : (c.lookup "iat" >>= JsonValue.asNat?) with
      | none => rw [hk] at hri; cases hri
      | some k =>
        rw [hk] at hri; cases hri
        simp only [Option.map_some, Jose.Theory.Time.NumericDate.ceil_ofNat, Option.some.injEq,
          Int.ofNat_inj] at hi
        simp [natClaim, hk, hi]
  have hnd' : JwtTime.firstDuplicate Legacy.claimNames c = none := by
    unfold noDuplicates at hnd
    split at hnd
    · cases hnd
    · rename_i hn
      exact JwtTime.firstDuplicate_none_of_subset (by simp [Legacy.claimNames, claimNames]) hn
  refine ⟨⟨typ, b.claims d.claims.exp d.claims.iat none, none⟩, ?_, hdc', ?_⟩
  · simp [Legacy.claimsOfJson, hnd', hnatE, hnatI, hb, bind, Except.bind, pure, Except.pure]
  · obtain ⟨⟨ha, hi', hlt⟩, -, hc, -⟩ := validate_ok hv
    subst hc
    rw [hdc']
    unfold Legacy.validateWith
    have ht : typ = some atJwtTyp ∨ typ = some "application/at+jwt" := htyp
    simp [ht, hi', audienceContains, ha]
    omega

/-- **The resource server honours `nbf`** (RFC 7519 §4.1.5): no accepted
token is before its `nbf`, rounded up, less the leeway. -/
def HonoursNbf (v : Expected → Decoded → Nat → Except AccessTokenError AccessClaims) : Prop :=
  ∀ x d now c, v x d now = .ok c → ∀ b, d.nbf = some b → b.ceil ≤ (now : Int) + x.leeway.seconds

/-- A token whose `nbf` is 500 s ahead of the instant it is shown. -/
def earlyDecoded : Decoded := { sampleDecoded atJwtTyp "https://rs.example/mcp" with nbf := some (.ofNat 500) }

/-- **`nbf` at the resource server, with teeth.** The counter is this
resource server's own check until 2026-11-10 (`Legacy.validateWith 0`), which
never read `nbf`: it accepts `earlyDecoded` at 0, 500 s before it starts. -/
def nbfSpec : Formality.Spec (Expected → Decoded → Nat → Except AccessTokenError AccessClaims) where
  prop := HonoursNbf
  impl := validate
  satisfies := fun _ _ _ _ h => (inWindow_of_check (validate_ok h).2.2.2).2.1
  counter := Legacy.validateWith 0 audienceContains
  rejects := by
    intro h
    have := h sampleExpected earlyDecoded 0 earlyDecoded.claims (by rfl) (.ofNat 500) rfl
    simp [Jose.Theory.Time.NumericDate.ceil_ofNat, sampleExpected, Expected.ofRemote,
      Jose.Leeway.maximum] at this

/-! ## `typ` names a media type (RFC 7515 §4.1.9; T13) -/

/-- **The property**: a policy that accepts a token typed `at+jwt` accepts it
under every spelling of that media type — `AT+JWT`, `at+JWT` (RFC 9068
§2.2's own example), `Application/At+Jwt` — with the same claims. -/
def AcceptsEveryCase (v : Expected → Decoded → Nat → Except AccessTokenError AccessClaims) : Prop :=
  ∀ (x : Expected) (d : Decoded) (now : Nat) (c : AccessClaims) (s : String),
    v x { d with typ := some atJwtTyp } now = .ok c →
    TypHeader.mediaType s = TypHeader.mediaType atJwtTyp → v x { d with typ := some s } now = .ok c

theorem validate_acceptsEveryCase : AcceptsEveryCase validate := by
  intro x d now c s hc hs
  have he : TypHeader.is atJwtTyp (some s) = TypHeader.is atJwtTyp (some atJwtTyp) :=
    TypHeader.is_congr hs
  simp only [validate, validateWith] at hc ⊢
  rw [he]
  exact hc

/-- RFC 9068 §2.2's example header: `{"typ":"at+JWT",…}`. -/
def rfcExampleTyp : String := "at+JWT"

/-- **T13, with teeth.** The counter is this resource server's own check
until 2026-11-10 (`Legacy.validateWith`, the string comparison against
`at+jwt` and `application/at+jwt`), which refuses RFC 9068's own example
token: a refusal of a conforming peer, now gone. -/
def typCaseSpec : Formality.Spec (Expected → Decoded → Nat → Except AccessTokenError AccessClaims) where
  prop := AcceptsEveryCase
  impl := validate
  satisfies := validate_acceptsEveryCase
  counter := Legacy.validateWith 0 audienceContains
  rejects := by
    intro h
    have := h sampleExpected (sampleDecoded atJwtTyp "https://rs.example/mcp") 0
      (sampleDecoded atJwtTyp "https://rs.example/mcp").claims rfcExampleTyp (by rfl) (by decide)
    simp [Legacy.validateWith, rfcExampleTyp, atJwtTyp] at this

/-! ## Step-up (RFC 9470) over a token -/

/-- **Does this token's authentication meet `r`?** The one decision
(`Rfc9470.Requirement.met`) over the token's own `acr` and `auth_time`. -/
def AccessClaims.authnMet (c : AccessClaims) (l : Rfc9470.AcrLadder) (r : Rfc9470.Requirement) (now : Nat) : Bool :=
  r.met l c.acr c.authTime now

@[inherit_doc AccessClaims.authnMet]
abbrev AccessClaimsOf.authnMet (c : AccessClaims) (l : Rfc9470.AcrLadder) (r : Rfc9470.Requirement) (now : Nat) : Bool :=
  AccessClaims.authnMet c l r now

end Oauth.AccessToken
