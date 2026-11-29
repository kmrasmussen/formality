-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import Oauth.TypHeader
public import Oauth.ClientSecretBasic
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc7662` — token introspection (RFC 7662), signed (RFC 9701)

**This module is everything but the native signature check: the response, the envelope, `checkVerified` (the
check of an answer whose signature is verified) and the certificate
`IntrospectedAccess`, stated over a `Jose.VerifiedJwt`.
`Oauth.Rfc.Rfc7662.Openssl` holds the body check through `Jose.verify`
(`decodeEnvelope`, `verifyResponse`) and the native mint `ofResponse`;
`Oauth.Rfc.Rfc7662` gathers both, every name unchanged.

A resource server that does NOT share the authorization server's database
cannot read the grant row a token names. It asks the AS instead: "is this
token active, and what does its grant allow?" (RFC 7662 §2). The grant row
stays with the AS, so revocation stays a status change in one table, seen by
the next introspection.

This module is the protocol layer both sides share: the response as a type,
its wire form, the resource server's check, and the certificate the check
produces. The AS's decision and the RS's use of the certificate live above it.

## The response is a sum, and the inactive branch carries nothing

RFC 7662 §2.2: for a token that is not active "the authorization server
SHOULD NOT include any additional information about an inactive token,
including why the token is inactive". `Response.inactive` has no fields, so an
AS built on this type has nothing to leak, and `Response.toJson_inactive`
states that its wire form is the constant `{"active":false}`.

## Why the response is a signed JWT (RFC 9701)

A plain RFC 7662 answer is JSON over TLS. Its authenticity is a property of
the CHANNEL, so a certificate minted from it could only certify "some JSON
said so": any code in the resource server could build the same value from a
literal, and the certificate would be as forgeable as a `Bool`.

RFC 9701 ("JWT Response for OAuth Token Introspection") has the AS sign the
answer — `typ: token-introspection+jwt`, `iss` the AS, `aud` the resource
server's client id, `iat`, and the RFC 7662 object in `token_introspection`.
`IntrospectedAccess` certifies that a body VERIFIED under the AS's key set
says these claims. That is exactly the shape of `VerifiedAccess`: the proof
field holds a `Jose.VerifiedJwt`, whose own field bottoms out in
`Crypto.rs256Verify` (`@[extern]`), so the kernel cannot discharge it for a
fabricated answer: every producer runs the check — `IntrospectedAccess.ofVerified`
on an answer whose signature a host verified, natively through
`IntrospectedAccess.ofResponse`.

So the stated assumption is the one `VerifiedAccess` already makes, moved one
step: **the holder of the AS's signing key signs a `token_introspection`
claim only as the AS's introspection decision computed it on its grant table
at the time** (the resource server's authorization layer names it on its side; the
authorization server proves its decision half).

## What the resource server checks, and where each rule comes from

`verifyResponseWith` is the pipeline: a decode stage (signature and syntax),
then the envelope policy, then the RFC 7662 policy.

* the envelope: `typ` is `token-introspection+jwt` (RFC 9701 §5; compared as
  a media type, `Oauth.TypHeader`), `iss` is the configured issuer, `aud`
  names THIS resource server's client id (an answer signed for another RS is
  not an answer to us), and its time claims (`Envelope.time`, read by
  `Jose.readTimeClaims`, exact) pass formality-jose's window under the RS's
  own leeway (`envelopePolicy`: `iat` not in the future beyond it;
  `nbf` and an optional `exp` honoured), and `iat` is not older than
  `askedAt − skew` (`RsIdentity.skew`, ≤ 60 s by type: a replayed old answer
  is refused). An earlier reader read `iat` with `asNat?` (refusing a
  legal fractional NumericDate), allowed any `Nat` skew, and did not bound a
  future `iat` at all — the defect class the resource server's check closes
  (`refines_legacy_envelope` states what changed);
* `active` is the boolean `true`, present once (`decodeResponseWith`);
* the token's `iss` is the configured issuer and its `aud` names THIS
  resource (RFC 8707; RFC 7662 §4 "the resource server MUST also check the
  audience"), and it had not expired when the RS asked — decided by
  formality-jose's `TimeClaims.check` under `introspectionPolicy` (leeway
  zero; why: its docstring). `admitWith_eq_legacy`: the same verdict, error
  values included, as the private `c.exp ≤ askedAt` it replaced.

The Specs (below) pin the two plausible mistakes on this side: reading the
members without checking `active` (`activeSpec`), and accepting a token for
another resource (`introspectAudienceSpec`). The third — taking the scopes
from the token instead of the answer — is a property of how the grant is
built from the answer, and is pinned where that happens
(`Authz.Introspected.scopeSourceSpec`).
-/

namespace Oauth.Introspection

open Oauth Jose Oauth.AccessToken

/-! ## The response -/

/-- **An active token's introspection answer** (RFC 7662 §2.2), with this
stack's three extensions: the grant id (a token is a reference to a
grant), the grant's RAR `authorization_details` (RFC 9396 §9.2), and the
identity that consented to it (`grantor`).

`D` is the details' type. The protocol layer does not know an application's
RAR types; the AS encodes them and the RS decodes them through its registry,
so the RS receives typed details, never a JSON blob.

**Generic in the binding** `B` since 2026-11-21, as
`AccessClaimsOf` is: an answer's `cnf` is the token's own (RFC 9449 §6.2,
RFC 8705 §3.2), read under the confirmation method the resource server reads
tokens under (`decodeMembersOf m`). `ActiveClaims D` is the instance at RFC
9449's `jkt`, the type every consumer before the generalisation names. -/
structure ActiveClaimsOf (B D : Type) where
  /-- The token's issuer (RFC 7662 `iss`): an issuer identifier (RFC 8414
  §2), read by `Issuer.parse`. -/
  iss : Issuer
  /-- The resource owner who approved the grant (RFC 7662 `sub`). -/
  sub : Subject
  /-- **The token's audiences** (RFC 7662 §2.2 `aud`): the resources the
  token is for — RFC 8707 resource identifiers in this stack. The rule on
  it: it names THIS resource (§4, `admitWith`).

  **Not the envelope's `aud`**, which names a *client* (RFC 9701 §5: the
  resource server the signed answer is addressed to) and is a
  `List ClientId` (`Envelope.aud`). Both were `List String` until
  2026-11-14, and CIMD client ids and RFC 8707 resources are both https
  URLs, so checking one rule against the other audience compiled. Since 2026-11-15 this one is a
  `List Audience`, so neither `r.client ∈ c.aud` nor `r.client.wire ∈ c.aud`
  compiles: the rule is `Audience.ofResource r.expected.resource ∈ c.aud`. -/
  aud : List Audience
  /-- The client the token was issued to (RFC 7662 `client_id`). -/
  clientId : ClientId
  iat : Nat
  exp : Nat
  /-- The scopes of the GRANT, as the AS's row holds them now (RFC 7662 `scope`). -/
  scope : ScopeSet
  /-- The GRANT the token exercises — the ledger key. It is
  the grant's id, stable across re-consent, not the row the token
  names (`Authz.GrantRow.id`): a resource server keys budgets by it. -/
  grantId : Nat
  /-- The grant's `authorization_details`, as the AS's row holds them now. -/
  authorizationDetails : D
  /-- **Who consented to the grant**: the `(issuer, subject)` of the signed-in
  person who answered the consent screen, as the AS's row records it
  (members `grantor_iss`, `grantor_sub`; this stack's extension, RFC 7662
  §2.2 allows them). Distinct from `sub`, which is the AS's account number: a
  resource server's policy is asked about this identity, never about `sub`. -/
  grantor : String × String
  /-- RFC 9470 §6.2 `acr`: the authentication context class the token was
  issued under (the token's own claim). -/
  acr : Option Rfc9470.Acr := none
  /-- RFC 9470 §6.2 `auth_time`: when the resource owner last actively
  authenticated. -/
  authTime : Option Nat := none
  /-- **RFC 9449 §6.2**: the key the token is bound to (`cnf.jkt`), "as a
  top-level member of the introspection response JSON" — the token's own
  binding (`AccessClaims.cnf`), which the resource server checks itself:
  "the authorization server does not validate an access token's DPoP
  binding at the introspection endpoint". `none` for a bearer token.
  Generic: under the method the answer is read with. -/
  cnf : Option B := none

/-- **An active answer, its binding under `jkt`** — the type every consumer
that does not choose a confirmation method names. -/
abbrev ActiveClaims (D : Type) := ActiveClaimsOf Jose.JwkThumbprint D

/-- **The `token_type` an answer carries** (RFC 7662 §2.2): `DPoP` for a
bound token — RFC 9449 §6.2: "If the token_type member is included in the
introspection response, it MUST contain the value DPoP" — and `Bearer`
otherwise (RFC 6750). Written from the binding, never a literal, so the two
cannot disagree (`Response.toJson_tokenType`). -/
def tokenTypeOf (cnf : Option Jose.JwkThumbprint) : String :=
  match cnf with
  | some _ => "DPoP"
  | none => "Bearer"

/-- **The introspection answer.** Inactive carries nothing (§2.2). Generic in
the binding, as `ActiveClaimsOf`. -/
inductive ResponseOf (B D : Type) where
  | inactive
  | active (c : ActiveClaimsOf B D)

/-- **The introspection answer at `jkt`** — what the authorization server in
this tree writes (`Response.toJson`) and the type its consumers name. -/
abbrev Response (D : Type) := ResponseOf Jose.JwkThumbprint D

/-- The member names, each spelled once. -/
def memberNames : List String :=
  ["active", "iss", "sub", "aud", "client_id", "iat", "exp", "scope", "grant_id",
   "authorization_details", "token_type", "grantor_iss", "grantor_sub", "acr", "auth_time", "cnf"]

/-! ## The wire form (the AS's side) -/

/-- RFC 7662 §2.2's JSON. An inactive answer is `{"active":false}` and nothing
else; an active one carries every member this stack defines. `token_type` is
`tokenTypeOf c.cnf`: `DPoP` for a bound token (RFC 9449 §6.2), `Bearer`
otherwise (RFC 6750); `cnf` is written when bound (`Oauth.Cnf`). Members sorted by name — the order
`Lean.Json.mkObj` wrote them in until 2026-11-11 (`Oauth.LeanJsonBytes`);
`enc` writes `authorization_details` (the application's RAR registry). -/
def Response.toJson {D : Type} (enc : D → JsonValue) : Response D → JsonValue
  | .inactive => .obj [("active", .bool false)]
  | .active c => .obj <|
      AccessToken.optMember "acr" (fun a => .str a.wire) c.acr
      ++ [ ("active", .bool true), ("aud", .arr ((c.aud.map Audience.wire).map .str)) ]
      ++ AccessToken.optMember "auth_time" (fun t => .num (.ofNat t)) c.authTime
      ++ [ ("authorization_details", enc c.authorizationDetails)
         , ("client_id", .str c.clientId.wire) ]
      ++ AccessToken.optMember "cnf" Cnf.write c.cnf
      ++ [ ("exp", .num (.ofNat c.exp))
         , ("grant_id", .num (.ofNat c.grantId)), ("grantor_iss", .str c.grantor.1)
         , ("grantor_sub", .str c.grantor.2), ("iat", .num (.ofNat c.iat)), ("iss", .str c.iss.toString) ]
      ++ (if c.scope.toList.isEmpty then [] else [("scope", .str c.scope.render)])
      ++ [ ("sub", .str c.sub.wire), ("token_type", .str (tokenTypeOf c.cnf)) ]

/-- **§2.2, as an equation: an inactive answer is a constant.** Whatever the
token, whatever the reason, the AS's wire answer is `{"active":false}` — so
it cannot say why. -/
theorem Response.toJson_inactive {D : Type} (enc : D → JsonValue) :
    Response.toJson enc (.inactive : Response D) = .obj [("active", .bool false)] := rfl

/-- **RFC 9449 §6.2 on the wire**: an active answer's `token_type` is `DPoP`
exactly when it carries a binding, and its `cnf` member is that binding. -/
theorem Response.toJson_bound {D : Type} (enc : D → JsonValue) (c : ActiveClaims D) :
    (Response.toJson enc (.active c)).lookup "token_type" = some (.str (tokenTypeOf c.cnf)) ∧
    (Response.toJson enc (.active c)).lookup "cnf" = c.cnf.map Cnf.write := by
  obtain ⟨iss, sub, aud, cid, iat, exp, scope, gid, det, grantor, acr, atm, cnf⟩ := c
  unfold Response.toJson
  cases acr <;> cases atm <;> cases cnf <;> by_cases hs : scope.toList.isEmpty <;>
    simp [AccessToken.optMember, JsonValue.lookup, JsonValue.lookup.go, hs]

/-! `Response` is an abbreviation; a value whose type Lean prints unfolded
(`ResponseOf JwkThumbprint D`, e.g. `.active c`) looks for `toJson` in
`ResponseOf`'s namespace — the trap `AccessClaimsOf.toJson` names. This is the
same function there. -/
@[inherit_doc Response.toJson]
abbrev ResponseOf.toJson {D : Type} (enc : D → JsonValue) (r : Response D) : JsonValue := Response.toJson enc r

theorem tokenTypeOf_bound (t : Jose.JwkThumbprint) : tokenTypeOf (some t) = "DPoP" := rfl
theorem tokenTypeOf_unbound : tokenTypeOf none = "Bearer" := rfl

/-- RFC 9701 §5: the JWT's `typ`. -/
def jwtTyp : String := "token-introspection+jwt"

/-- RFC 9701 §5: the media type a resource server asks for in `Accept`. -/
def jwtMediaType : String := "application/token-introspection+jwt"

/-- RFC 9701 §5: the claims of the signed answer. `aud` is the requesting
resource server's client id; `token_introspection` is the RFC 7662 object.
Members sorted by name, as `Lean.Json.mkObj` wrote them until 2026-11-11
(`Oauth.LeanJsonBytes.Introspection.printsAs_jwtClaims`). -/
def jwtClaims (issuer : Issuer) (rs : ClientId) (iat : Nat) (response : JsonValue) : JsonValue :=
  .obj [ ("aud", .str rs.wire), ("iat", .num (.ofNat iat)), ("iss", .str issuer.toString)
       , ("token_introspection", response) ]

/-- **The JOSE header the signed answer is minted with** (RFC 9701 §5): RS256,
`kid` naming the published key, `typ` `token-introspection+jwt`, in
`Jose.JwsHeader`'s (sorted) order. The token surface (`Oauth.TokenFormats`)
reads the header from here; an authorization server's signed answer is this value
by theorem. A value, not a
`Jose.JwsHeader`, for the reason `AccessToken.mintHeader` gives. -/
def jwtHeader (kid : String) : JsonValue :=
  .obj [("alg", .str Jose.Alg.rs256.wire), ("kid", .str kid), ("typ", .str jwtTyp)]

/-! ## The resource server's check -/

/-- Why an introspection answer cannot be acted on. -/
inductive IntrospectionError where
  | malformed (why : String)
  | signature (e : JwsError)
  | wrongType (typ : Option String)
  | duplicateMember (name : String)
  /-- The JWT was not signed by our AS (its `iss`), or the token's `iss` is not it. -/
  | wrongIssuer
  /-- The signed answer was addressed to another resource server. -/
  | wrongRecipient
  /-- The signed answer is older than the request it answers. -/
  | stale
  /-- The AS says the token is not active. Carries nothing, as the answer did. -/
  | inactive
  | wrongAudience
  /-- The token was expired when the RS asked: formality-jose's verdict on
  the answer's `exp` (`introspectionPolicy`). -/
  | time (e : Jose.TimeError)
  /-- The signed answer itself is outside its time window (a future `iat`,
  an `nbf`, an `exp` it carries): formality-jose's verdict on the envelope
  (`envelopePolicy`). -/
  | envelopeTime (e : Jose.TimeError)
  | badDetails (why : String)
  deriving Repr

/-- How `Jose.verify`'s two failure stages read as an introspection error. One
definition, for the native check (`decodeEnvelope`) and any other host's. -/
def IntrospectionError.ofJwt : Jose.JwtError → IntrospectionError
  | .parse e => .malformed (toString e)
  | .signature e => .signature e

def IntrospectionError.describe : IntrospectionError → String
  | .malformed w => s!"malformed introspection answer: {w}"
  | .signature e => s!"introspection answer signature: {repr e}"
  | .wrongType t => s!"typ is {repr t}, not {jwtTyp} (RFC 9701 §5)"
  | .duplicateMember n => s!"member {n} appears more than once"
  | .wrongIssuer => "not issued by this resource server's authorization server"
  | .wrongRecipient => "the signed answer is addressed to another resource server"
  | .stale => "the signed answer predates the request"
  | .inactive => "token is not active"
  | .wrongAudience => "the token's aud does not name this resource server"
  | .time e => s!"token outside its time window: {e}"
  | .envelopeTime e => s!"the signed answer is outside its time window: {e}"
  | .badDetails w => s!"authorization_details: {w}"

/-- Who the resource server is, to its authorization server. -/
structure RsIdentity where
  /-- The issuer it trusts and its own canonical identifier (RFC 8707). -/
  expected : Expected
  /-- Its client id at the AS (the introspection caller; RFC 9701 `aud`). -/
  client : ClientId
  /-- How far the AS's `iat` may lag the RS's `askedAt` (clock skew): a
  replayed answer older than this is refused. At most 60 s **by type**
  (`Jose.Leeway`) — a `maxSkew : Nat` would let a configuration disable the
  replay bound by writing a large number, the defect class the JWT validators
  close. -/
  skew : Jose.Leeway

/-- The signed envelope, decoded. The time claims are RFC 7519 NumericDates
(RFC 9701 §5: "the JWT MUST include … iat"), held exactly. -/
structure Envelope where
  typ : Option String
  /-- RFC 9701 §5 `iss`: the authorization server's issuer identifier (RFC
  8414 §2), read by `Issuer.parse`. -/
  iss : Issuer
  /-- **RFC 9701 §5 `aud`: the resource servers this answer is addressed to,
  by their client ids at the AS** — "aud … MUST identify the resource server
  receiving the token introspection response". Read through
  `ClientId.ofWire`, which is total and a bijection with the wire string
  (`ClientId.ofWire_wire`, `ClientId.wire_ofWire`), so nothing is refused
  that was read before and membership is the protocol's string comparison
  (`ClientId.wire_injective`).

  **A `List ClientId`, not a `List String`**. RFC 7662 has two `aud`s: this one names a client, the
  token's (`ActiveClaims.aud`) names a resource, and both are https URLs in
  this stack (CIMD client ids, RFC 8707 resources). As two `List String`s the
  swap — `r.expected.resource ∈ e.aud`, or `r.client.wire ∈ c.aud` — compiled
  and accepted an answer addressed to whichever resource server shared a URL
  with ours. Now the first does not typecheck, and the second needs the
  explicit `.wire` (typing resources would close the residue).
  `recipientSpec` exhibits the swap failing the rule. -/
  aud : List ClientId
  /-- RFC 9701 §5 `iat`: when the AS created the answer. Required. -/
  iat : Jose.NumericDate
  /-- `exp`, `nbf` if the AS wrote them (RFC 9701 §5: "SHOULD NOT include
  … exp"; RFC 7519 permits both). -/
  exp : Option Jose.NumericDate
  nbf : Option Jose.NumericDate
  /-- The `token_introspection` claim. -/
  response : JsonValue

/-- The envelope's time claims, as formality-jose decides them. -/
def Envelope.time (e : Envelope) : Jose.TimeClaims := ⟨e.exp, e.nbf, some e.iat⟩

/-- A decoder for the application's details, from the member's JSON
(`.arr []` when the member is absent). -/
abbrev DetailsDecoder (D : Type) := JsonValue → Except String D

/-- **The decoder of a scope-only resource server**: its grants carry no
`authorization_details` (RFC 9396), so the detail type is empty and only `[]`
(the member absent, or an empty array) is admitted. Lifted here
because three applications each carried a copy of it. -/
def scopeOnly : DetailsDecoder (List Empty) := fun
  | .arr [] => .ok []
  | _ => .error "this resource server's grants carry no authorization_details"

/-- Read an active answer's members, `cnf` under the confirmation method `m`.
Syntax only; the policy is `admitWith`. -/
def decodeMembersOf {B D : Type} (m : Cnf.Method B) (dec : DetailsDecoder D) (j : JsonValue) :
    Except IntrospectionError (ActiveClaimsOf B D) := do
  for n in memberNames do
    if j.countKey n > 1 then throw (.duplicateMember n)
  let str (n : String) : Except IntrospectionError String :=
    match j.lookup n >>= JsonValue.asString? with
    | some s => .ok s | none => .error (.malformed s!"{n} missing or not a string")
  let nat (n : String) : Except IntrospectionError Nat :=
    match j.lookup n >>= JsonValue.asNat? with
    | some s => .ok s | none => .error (.malformed s!"{n} missing or not a non-negative integer")
  -- RFC 7519 §2: every `aud` member is a
  -- StringOrURI, else the answer is malformed (`AccessToken.audiencesOf`).
  let aud ← match j.lookup "aud" >>= JsonValue.asAudience? with
    | some a =>
      match a.mapM Audience.ofWire? with
      | some l => pure l
      | none => throw (.malformed "an aud member is not a StringOrURI (RFC 7519 §2)")
    | none => throw (.malformed "aud missing or malformed")
  -- RFC 7662 `iss`: an issuer identifier, or the answer is malformed (it
  -- could match no `Expected.issuer`; `AccessToken.issClaim` is the same rule).
  let iss ← match Issuer.parse (← str "iss") with
    | .ok i => pure i | .error e => throw (.malformed s!"iss: {e.describe}")
  let scope ← match j.lookup "scope" with
    | none => pure ∅
    | some v => match JsonValue.asString? v with
      | none => throw (.malformed "scope is not a string")
      | some s => (ScopeSet.parse s).mapError fun e => .malformed s!"scope: {e.describe}"
  let details ← (dec ((j.lookup "authorization_details").getD (.arr []))).mapError .badDetails
  -- RFC 9470 §6.2: optional; present, each must be well-typed.
  let acr ← match j.lookup "acr" with
    | none => pure none
    | some v => match JsonValue.asString? v with
      | some s => pure (some (⟨s⟩ : Rfc9470.Acr))
      | none => throw (.malformed "acr is not a string")
  let authTime ← match j.lookup "auth_time" with
    | none => pure none
    | some v => match JsonValue.asNat? v with
      | some t => pure (some t)
      | none => throw (.malformed "auth_time is not a non-negative integer")
  -- RFC 9449 §6.2: the binding, read as the token's own (`Oauth.Cnf.Method.read`);
  -- a binding this resource server cannot check is refused, never dropped.
  let cnf ← match j.lookup "cnf" with
    | none => pure none
    | some v => match m.read v with
      | .ok t => pure (some t)
      | .error e => throw (.malformed e.describe)
  -- RFC 7519 §2 with §4.1.2: the subject is a StringOrURI, else malformed.
  let sub ← match Subject.ofWire? (← str "sub") with
    | some v => pure v
    | none => throw (.malformed "sub is not a StringOrURI (RFC 7519 §2)")
  return ⟨iss, sub, aud, ClientId.ofWire (← str "client_id"), ← nat "iat",
    ← nat "exp", scope, ← nat "grant_id", details, (← str "grantor_iss", ← str "grantor_sub"), acr, authTime, cnf⟩

/-- Read an active answer's members, at `jkt`. Literally the reader that
fixes `jkt` as the method (`Oauth.DPoP.Legacy.decodeMembers_eq`). -/
def decodeMembers {D : Type} (dec : DetailsDecoder D) (j : JsonValue) :
    Except IntrospectionError (ActiveClaims D) :=
  decodeMembersOf Cnf.jkt dec j

/-- **The `active` rule.** The member must be present once and be the JSON
boolean: `true` reads the members, `false` is inactive and reads NOTHING, and
anything else (absent, `"true"`, `1`) is malformed. The member decoder is a
parameter so the Spec can quantify over it. -/
def decodeResponseWith {B D : Type} (members : JsonValue → Except IntrospectionError (ActiveClaimsOf B D))
    (j : JsonValue) : Except IntrospectionError (ResponseOf B D) :=
  if j.countKey "active" > 1 then .error (.duplicateMember "active")
  else match j.lookup "active" with
    | some (.bool true) => (members j).map .active
    | some (.bool false) => .ok .inactive
    | _ => .error (.malformed "active missing or not a boolean")

/-- Read an answer, its binding under `m`. -/
def decodeResponseOf {B D : Type} (m : Cnf.Method B) (dec : DetailsDecoder D) :
    JsonValue → Except IntrospectionError (ResponseOf B D) :=
  decodeResponseWith (decodeMembersOf m dec)

def decodeResponse {D : Type} (dec : DetailsDecoder D) : JsonValue → Except IntrospectionError (Response D) :=
  decodeResponseWith (decodeMembers dec)

/-- **The time policy for an answer's `exp`**: required, and **no leeway**.

Which leeway applies is a decision, taken here. RFC 7662 §2.2's `exp` is an
*integer* timestamp (not a NumericDate: "Integer timestamp, measured in the
number of seconds since January 1 1970 UTC"), so `asNat?` is the right
reader; the decision is formality-jose's. Leeway zero, because:

* the answer is the AS's verdict on its own token on its own clock, and that
  verdict grants no leeway (`OauthAs.introspectionExpected`): an `active`
  answer already says the token was unexpired *for the AS*. A leeway here
  could only re-admit a token the RS's clock places past `exp` — the
  direction a revocation-minded RS should not err in;
* the reuse rule (`reuseOk`) compares `now < exp` with no leeway too, so the
  token's expiry is one rule at admission and at reuse;
* it is exactly the rule before 2026-11-10 (`admitWith_eq_legacy`): moving
  it onto formality-jose changed no verdict.

Fail-closed cost: an RS whose clock runs ahead of the AS's refuses a token
for the last seconds of its life — it is asked to re-authenticate early. -/
def introspectionPolicy : Jose.TimePolicy := { leeway := .zero, exp := .required }

/-- An answer's time claims, as formality-jose decides them: `exp` alone.
`iat` (the token's, RFC 7662 §2.2) is not a not-before here — the AS decided
the token's window, the future-`iat` rule included, on its own clock; the RS comparing it to
its own would only measure the two clocks' skew, which the envelope's own
`iat` (`checkEnvelope`) already bounds. `nbf` is not a member this stack
reads. -/
def ActiveClaimsOf.time {B D : Type} (c : ActiveClaimsOf B D) : Jose.TimeClaims :=
  ⟨some (.ofNat c.exp), none, none⟩

/-- **The RFC 7662 policy** over a decoded answer: active, our issuer, our
audience, unexpired when we asked (formality-jose's check under
`introspectionPolicy`). The audience check is a parameter only so its wrong
version can be exhibited. -/
def admitWith {B D : Type} (audOk : AudienceCheck) (x : Expected) (askedAt : Nat) :
    ResponseOf B D → Except IntrospectionError (ActiveClaimsOf B D)
  | .inactive => .error .inactive
  | .active c =>
    if c.iss ≠ x.issuer then .error .wrongIssuer
    else if audOk x c.aud = false then .error .wrongAudience
    else match c.time.check introspectionPolicy askedAt with
      | .error e => .error (.time e)
      | .ok () => .ok c

/-- **The time policy for the signed answer itself** (RFC 9701 §5): the
resource server's own JWT leeway (`Expected.leeway`, ≤ 60 s by type), `exp`
optional (RFC 9701 §5: the answer "SHOULD NOT include … exp"). So an answer
whose `iat` is more than the leeway in the future is refused (an
answer dated ahead would otherwise pass the freshness bound below for as
long as it is dated ahead — a replay window the AS's clock, not the RS,
would choose), and an `nbf`/`exp` the AS writes is honoured. -/
def envelopePolicy (r : RsIdentity) : Jose.TimePolicy := { leeway := r.expected.leeway, exp := .optional }

/-- **The RFC 9701 envelope policy.** `typ` as a media type
(`TypHeader.is`); the window by formality-jose (`envelopePolicy`); and the
freshness bound, `askedAt − skew ≤ iat` — exact on the NumericDate, since
`askedAt` is whole seconds (`k ≤ ⌊iat⌋ ↔ k ≤ iat`). The freshness bound is
an *age* bound, which `Jose.TimePolicy` has no rule for (formality-jose has
no `max_age`), so it stays here — the one time rule
of this module that is not formality-jose's. -/
def checkEnvelope (r : RsIdentity) (askedAt : Nat) (e : Envelope) : Except IntrospectionError Unit :=
  if TypHeader.is jwtTyp e.typ = false then .error (.wrongType e.typ)
  else if e.iss ≠ r.expected.issuer then .error .wrongIssuer
  else if r.client ∉ e.aud then .error .wrongRecipient
  else if e.iat.floor + r.skew.seconds < askedAt then .error .stale
  else match e.time.check (envelopePolicy r) askedAt with
    | .error t => .error (.envelopeTime t)
    | .ok () => .ok ()

/-- The envelope's claim names, each spelled once: the four RFC 9701 §5
requires, and the two time claims formality-jose reads besides `iat`. -/
def envelopeNames : List String := ["iss", "aud", "iat", "exp", "nbf", "token_introspection"]

/-- Read the envelope out of a signature-verified JWT's header `typ` and
claims set. Syntax only; the time claims by `Jose.readTimeClaims`. -/
def envelopeOfClaims (typ : Option String) (c : JsonValue) : Except IntrospectionError Envelope :=
  match JwtTime.firstDuplicate envelopeNames c with
  | some n => .error (.duplicateMember n)
  | none =>
    match (c.lookup "iss" >>= JsonValue.asString?).bind (Issuer.parse · |>.toOption) with
    | none => .error (.malformed "iss")
    | some iss =>
      match c.lookup "aud" >>= JsonValue.asAudience? with
      | none => .error (.malformed "aud")
      | some aud =>
        match Jose.readTimeClaims c with
        | .error t => .error (.envelopeTime t)
        | .ok t =>
          match t.iat with
          | none => .error (.malformed "iat")
          | some iat =>
            match c.lookup "token_introspection" with
            | none => .error (.malformed "token_introspection")
            | some resp => .ok ⟨typ, iss, aud.map ClientId.ofWire, iat, t.exp, t.nbf, resp⟩

/-- The pipeline: any decode stage, the envelope policy, the `active` rule
(the answer's binding read under `m`), the RFC 7662 policy. -/
def verifyResponseOf {B D : Type} (m : Cnf.Method B) (audOk : AudienceCheck)
    (decodeEnv : String → Except IntrospectionError Envelope) (dec : DetailsDecoder D)
    (r : RsIdentity) (body : String) (askedAt : Nat) : Except IntrospectionError (ActiveClaimsOf B D) := do
  let e ← decodeEnv body
  checkEnvelope r askedAt e
  let resp ← decodeResponseOf m dec e.response
  admitWith audOk r.expected askedAt resp

/-- The pipeline at `jkt`. -/
def verifyResponseWith {D : Type} (audOk : AudienceCheck)
    (decodeEnv : String → Except IntrospectionError Envelope) (dec : DetailsDecoder D)
    (r : RsIdentity) (body : String) (askedAt : Nat) : Except IntrospectionError (ActiveClaims D) :=
  verifyResponseOf Cnf.jkt audOk decodeEnv dec r body askedAt

/-- **The envelope of a verified answer**: its `typ` and claims, read. No
signature primitive. -/
def envelopeOf {jwks : JwkSet} (vj : VerifiedJwt jwks) : Except IntrospectionError Envelope :=
  envelopeOfClaims vj.header.typ vj.claims

/-- **The resource server's check of a signed answer whose signature is
verified**: the envelope policy, the `active` rule, the RFC 7662 policy —
`verifyResponseWith` with the decode stage the JWT already passed. It
evaluates no signature primitive, so it is the check whichever host verified
the answer's signature; the native body check `verifyResponse` is
`Jose.verify` followed by this (`verifyResponse_eq_checkVerified`,
`Oauth.Rfc.Rfc7662.Openssl`). -/
def checkVerifiedOf {B D : Type} (m : Cnf.Method B) {jwks : JwkSet} (dec : DetailsDecoder D) (r : RsIdentity)
    (vj : VerifiedJwt jwks) (askedAt : Nat) : Except IntrospectionError (ActiveClaimsOf B D) :=
  verifyResponseOf m audienceContains (fun _ => envelopeOf vj) dec r vj.token askedAt

/-- `checkVerifiedOf` at `jkt`. -/
def checkVerified {D : Type} {jwks : JwkSet} (dec : DetailsDecoder D) (r : RsIdentity)
    (vj : VerifiedJwt jwks) (askedAt : Nat) : Except IntrospectionError (ActiveClaims D) :=
  checkVerifiedOf Cnf.jkt dec r vj askedAt

/-! ## What the check establishes -/

/-- What an admitted answer establishes. -/
def Admitted {B D : Type} (x : Expected) (askedAt : Nat) (c : ActiveClaimsOf B D) : Prop :=
  Audience.ofResource x.resource ∈ c.aud ∧ c.iss = x.issuer ∧ askedAt < c.exp

/-- Under `introspectionPolicy`, an answer's `exp` passes iff it is after
`askedAt` — the whole decision, exactly. -/
theorem time_check_ok_iff {B D : Type} (c : ActiveClaimsOf B D) (askedAt : Nat) :
    c.time.check introspectionPolicy askedAt = .ok () ↔ askedAt < c.exp := by
  rw [Jose.Theory.Time.check_ok_iff]
  simp [ActiveClaimsOf.time, introspectionPolicy, Jose.Leeway.zero]

theorem admitWith_ok {B D : Type} {x : Expected} {askedAt : Nat} {resp : ResponseOf B D} {c : ActiveClaimsOf B D}
    (h : admitWith audienceContains x askedAt resp = .ok c) :
    resp = .active c ∧ Admitted x askedAt c := by
  cases resp with
  | inactive => cases h
  | active c' =>
    simp only [admitWith] at h
    split at h; · cases h
    rename_i hi
    split at h; · cases h
    rename_i ha
    split at h
    · cases h
    rename_i he
    cases h
    refine ⟨rfl, ?_, by simpa using hi, (time_check_ok_iff _ _).mp he⟩
    simpa [audienceContains] using ha

theorem decodeResponseWith_active {B D : Type} {members : JsonValue → Except IntrospectionError (ActiveClaimsOf B D)}
    {j : JsonValue} {c : ActiveClaimsOf B D} (h : decodeResponseWith members j = .ok (.active c)) :
    j.lookup "active" = some (.bool true) ∧ j.countKey "active" ≤ 1 := by
  unfold decodeResponseWith at h
  split at h; · cases h
  rename_i hc
  split at h
  · rename_i heq; exact ⟨heq, by omega⟩
  · cases h
  · cases h

/-- What an admitted envelope establishes: typed as an introspection
response, from our issuer, addressed to us, not older than the skew, and
inside formality-jose's window under the RS's leeway. -/
theorem checkEnvelope_ok {r : RsIdentity} {askedAt : Nat} {e : Envelope}
    (h : checkEnvelope r askedAt e = .ok ()) :
    TypHeader.is jwtTyp e.typ = true ∧ e.iss = r.expected.issuer ∧ r.client ∈ e.aud ∧
      (askedAt : Int) ≤ e.iat.floor + r.skew.seconds ∧ e.time.check (envelopePolicy r) askedAt = .ok () := by
  unfold checkEnvelope at h
  split at h; · cases h
  rename_i ht
  split at h; · cases h
  rename_i hi
  split at h; · cases h
  rename_i ha
  split at h; · cases h
  rename_i hs
  split at h
  · cases h
  rename_i hc
  exact ⟨by simpa using ht, by simpa using hi, by simpa using ha, by omega, hc⟩

/-- **The answer's age, exactly**: an admitted envelope was created no more
than `skew` before the RS asked — on the exact NumericDate, no rounding in
the statement. -/
theorem checkEnvelope_fresh {r : RsIdentity} {askedAt : Nat} {e : Envelope}
    (h : checkEnvelope r askedAt e = .ok ()) :
    ((askedAt : Int) - r.skew.seconds) * e.iat.scale ≤ e.iat.mantissa := by
  have := (checkEnvelope_ok h).2.2.2.1
  exact (Jose.Theory.Time.NumericDate.le_floor_iff e.iat _).mp (by omega)

/-- **…and no later than the RS's leeway after it** (the future-`iat` rule on the envelope):
an answer dated in the future cannot stretch the freshness bound. -/
theorem checkEnvelope_notFuture {r : RsIdentity} {askedAt : Nat} {e : Envelope}
    (h : checkEnvelope r askedAt e = .ok ()) :
    e.iat.mantissa ≤ ((askedAt : Int) + r.expected.leeway.seconds) * e.iat.scale :=
  (Jose.Theory.Time.check_window_exact (checkEnvelope_ok h).2.2.2.2).2.2 e.iat rfl

/-- **Every admitted answer, from any decode stage, said `active: true`, was
signed for THIS resource server, is for THIS resource, from our issuer, and
was unexpired when we asked.** -/
theorem verifyResponseOf_ok {B D : Type} {m : Cnf.Method B} {decodeEnv : String → Except IntrospectionError Envelope}
    {dec : DetailsDecoder D} {r : RsIdentity} {body : String} {askedAt : Nat} {c : ActiveClaimsOf B D}
    (h : verifyResponseOf m audienceContains decodeEnv dec r body askedAt = .ok c) :
    Admitted r.expected askedAt c ∧ ∃ e, decodeEnv body = .ok e ∧ checkEnvelope r askedAt e = .ok () ∧
      e.iss = r.expected.issuer ∧ r.client ∈ e.aud ∧
      e.response.lookup "active" = some (.bool true) ∧
      decodeResponseOf m dec e.response = .ok (.active c) := by
  unfold verifyResponseOf at h
  cases he : decodeEnv body with
  | error err => simp only [he, bind, Except.bind] at h; cases h
  | ok e =>
    simp only [he, bind, Except.bind] at h
    cases hc : checkEnvelope r askedAt e with
    | error err => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc] at h
      cases hr : decodeResponseOf m dec e.response with
      | error err => simp [hr] at h
      | ok resp =>
        simp only [hr] at h
        obtain ⟨rfl, hadm⟩ := admitWith_ok h
        obtain ⟨-, hi, ha, -⟩ := checkEnvelope_ok hc
        exact ⟨hadm, e, rfl, hc, hi, ha, (decodeResponseWith_active hr).1, hr⟩

theorem verifyResponseWith_ok {D : Type} {decodeEnv : String → Except IntrospectionError Envelope}
    {dec : DetailsDecoder D} {r : RsIdentity} {body : String} {askedAt : Nat} {c : ActiveClaims D}
    (h : verifyResponseWith audienceContains decodeEnv dec r body askedAt = .ok c) :
    Admitted r.expected askedAt c ∧ ∃ e, decodeEnv body = .ok e ∧ checkEnvelope r askedAt e = .ok () ∧
      e.iss = r.expected.issuer ∧ r.client ∈ e.aud ∧
      e.response.lookup "active" = some (.bool true) ∧
      decodeResponse dec e.response = .ok (.active c) :=
  verifyResponseOf_ok h

/-! ## The certificate -/

/-- **An introspected access token** — the `VerifiedAccess` pattern for a
resource server that asks rather than reads.

`IntrospectedAccess jwks r dec` is "an answer the AS holding `jwks` signed for
resource server `r`, saying the token is active for `r`'s resource". The
token itself is not here: `certified` quantifies the signed body
existentially, and the bearer string never enters the value, so code holding
a certificate cannot forward the token (MCP's no-passthrough rule, as for
`VerifiedAccess`).

`askedAt` is the RS's clock when it SENT the request. The answer was computed
after that instant (causality, under the channel assumption), so a revocation
the AS committed before `askedAt` is reflected in it.

**Stated over a verified JWT.** `certified` reads
"some `Jose.VerifiedJwt jwks` passes the resource server's check
(`checkVerified`)"; until then it read `∃ body, verifyResponse jwks dec r body
askedAt = .ok claims`, a statement about the native path that made the type
unnameable without OpenSSL. The two are equivalent
(`IntrospectedAccess.certified_iff`, `Oauth.Rfc.Rfc7662.Openssl`). The body
stays hidden: a `VerifiedJwt` under `∃` is as unrecoverable as a string. -/
structure IntrospectedAccessOf {B D : Type} (m : Cnf.Method B) (jwks : JwkSet) (r : RsIdentity)
    (dec : DetailsDecoder D) where
  askedAt : Nat
  claims : ActiveClaimsOf B D
  certified : ∃ vj : VerifiedJwt jwks, checkVerifiedOf m dec r vj askedAt = .ok claims

/-- **An introspected access token, its binding read under `jkt`** — the
certificate every consumer that does not choose a confirmation method names. -/
abbrev IntrospectedAccess {D : Type} (jwks : JwkSet) (r : RsIdentity) (dec : DetailsDecoder D) :=
  IntrospectedAccessOf Cnf.jkt jwks r dec

namespace IntrospectedAccessOf

variable {B D : Type} {m : Cnf.Method B} {jwks : JwkSet} {r : RsIdentity} {dec : DetailsDecoder D}

/-- **The certificate from a verified answer** — the one constructor use,
shared by every host: natively after `Jose.verify` (`ofResponse`), on a Worker
after the crypto effect's `Jose.verifyBy`. -/
def ofVerified (m : Cnf.Method B) (r : RsIdentity) (dec : DetailsDecoder D) (vj : VerifiedJwt jwks)
    (askedAt : Nat) : Except IntrospectionError (IntrospectedAccessOf m jwks r dec) :=
  match h : checkVerifiedOf m dec r vj askedAt with
  | .ok c => .ok ⟨askedAt, c, vj, h⟩
  | .error e => .error e

/-- The certificate is the check's verdict on the answer asked about. -/
theorem ofVerified_ok {vj : VerifiedJwt jwks} {askedAt : Nat} {i : IntrospectedAccessOf m jwks r dec}
    (h : ofVerified m r dec vj askedAt = .ok i) :
    checkVerifiedOf m dec r vj askedAt = .ok i.claims ∧ i.askedAt = askedAt := by
  unfold ofVerified at h; split at h
  · rename_i c hc; cases h; exact ⟨hc, rfl⟩
  · cases h

/-- **Same verdict as `checkVerifiedOf`** on every verified answer. -/
theorem ofVerified_claims (vj : VerifiedJwt jwks) (askedAt : Nat) :
    (ofVerified m r dec vj askedAt).map IntrospectedAccessOf.claims = checkVerifiedOf m dec r vj askedAt := by
  unfold ofVerified; split <;> simp_all [Except.map]

/-- The answer names THIS resource server in the token's audience — for every
value of the type, under every method. -/
theorem audience (i : IntrospectedAccessOf m jwks r dec) :
    Audience.ofResource r.expected.resource ∈ i.claims.aud :=
  i.certified.elim fun _ h => (verifyResponseOf_ok h).1.1

/-- …about a token from our issuer… -/
theorem issuer (i : IntrospectedAccessOf m jwks r dec) : i.claims.iss = r.expected.issuer :=
  i.certified.elim fun _ h => (verifyResponseOf_ok h).1.2.1

/-- …unexpired when the RS asked… -/
theorem fresh (i : IntrospectedAccessOf m jwks r dec) : i.askedAt < i.claims.exp :=
  i.certified.elim fun _ h => (verifyResponseOf_ok h).1.2.2

/-- …and the AS said `active: true`, in an answer it signed for THIS RS. -/
theorem active (i : IntrospectedAccessOf m jwks r dec) :
    ∃ e : Envelope, e.response.lookup "active" = some (.bool true) ∧ r.client ∈ e.aud ∧
      decodeResponseOf m dec e.response = .ok (.active i.claims) :=
  i.certified.elim fun _ h =>
    let ⟨_, e, _, _, _, ha, hact, hd⟩ := verifyResponseOf_ok h
    ⟨e, hact, ha, hd⟩

/-- **The certificate from a signature check's result** — the one mint
(`ofVerified`) after any host's check: natively `Jose.verify`
(`ofResponse_eq_ofJwtResult`, `Oauth.Rfc.Rfc7662.Openssl`), on a Worker the
crypto effect's `Jose.verifyByPrim`. A failed check is the same
`IntrospectionError` on either (`IntrospectionError.ofJwt`). -/
def ofJwtResult (m : Cnf.Method B) (r : RsIdentity) (dec : DetailsDecoder D)
    (v : Except Jose.JwtError (VerifiedJwt jwks)) (askedAt : Nat) :
    Except IntrospectionError (IntrospectedAccessOf m jwks r dec) :=
  match v with
  | .error e => .error (IntrospectionError.ofJwt e)
  | .ok vj => ofVerified m r dec vj askedAt

/-- What `ofJwtResult` admits is `ofVerified` of a verified answer. -/
theorem ofJwtResult_ok {v : Except Jose.JwtError (VerifiedJwt jwks)} {askedAt : Nat}
    {i : IntrospectedAccessOf m jwks r dec} (h : ofJwtResult m r dec v askedAt = .ok i) :
    ∃ vj, v = .ok vj ∧ ofVerified m r dec vj askedAt = .ok i := by
  unfold ofJwtResult at h
  split at h
  · cases h
  · exact ⟨_, rfl, h⟩

end IntrospectedAccessOf

/-! ### At `jkt`: the names and statements every consumer had

Each is the generic one at `Cnf.jkt`, stated exactly as before the generalisation. -/

namespace IntrospectedAccess

variable {D : Type} {jwks : JwkSet} {r : RsIdentity} {dec : DetailsDecoder D}

/-- **The certificate from a verified answer**, at `jkt`. -/
def ofVerified (r : RsIdentity) (dec : DetailsDecoder D) (vj : VerifiedJwt jwks) (askedAt : Nat) :
    Except IntrospectionError (IntrospectedAccess jwks r dec) :=
  IntrospectedAccessOf.ofVerified Cnf.jkt r dec vj askedAt

theorem ofVerified_ok {vj : VerifiedJwt jwks} {askedAt : Nat} {i : IntrospectedAccess jwks r dec}
    (h : ofVerified r dec vj askedAt = .ok i) :
    checkVerified dec r vj askedAt = .ok i.claims ∧ i.askedAt = askedAt :=
  IntrospectedAccessOf.ofVerified_ok h

theorem ofVerified_claims (vj : VerifiedJwt jwks) (askedAt : Nat) :
    (ofVerified r dec vj askedAt).map IntrospectedAccessOf.claims = checkVerified dec r vj askedAt :=
  IntrospectedAccessOf.ofVerified_claims vj askedAt

theorem audience (i : IntrospectedAccess jwks r dec) :
    Audience.ofResource r.expected.resource ∈ i.claims.aud :=
  IntrospectedAccessOf.audience i

theorem issuer (i : IntrospectedAccess jwks r dec) : i.claims.iss = r.expected.issuer :=
  IntrospectedAccessOf.issuer i

theorem fresh (i : IntrospectedAccess jwks r dec) : i.askedAt < i.claims.exp :=
  IntrospectedAccessOf.fresh i

theorem active (i : IntrospectedAccess jwks r dec) :
    ∃ e : Envelope, e.response.lookup "active" = some (.bool true) ∧ r.client ∈ e.aud ∧
      decodeResponse dec e.response = .ok (.active i.claims) :=
  IntrospectedAccessOf.active i

/-- **The certificate from a signature check's result**, at `jkt`. -/
def ofJwtResult (r : RsIdentity) (dec : DetailsDecoder D) (v : Except Jose.JwtError (VerifiedJwt jwks))
    (askedAt : Nat) : Except IntrospectionError (IntrospectedAccess jwks r dec) :=
  IntrospectedAccessOf.ofJwtResult Cnf.jkt r dec v askedAt

theorem ofJwtResult_ok {v : Except Jose.JwtError (VerifiedJwt jwks)} {askedAt : Nat}
    {i : IntrospectedAccess jwks r dec} (h : ofJwtResult r dec v askedAt = .ok i) :
    ∃ vj, v = .ok vj ∧ ofVerified r dec vj askedAt = .ok i :=
  IntrospectedAccessOf.ofJwtResult_ok h

end IntrospectedAccess


/-! ## The request (RFC 7662 §2.1), as the resource server sends it

One definition of what a resource server sends, for every host: the native
client (`Oauth.ResourceServer.IntrospectionClient.ask`, over formality-tls) and the
program a Worker runs (over the declared `http.fetch`). -/

/-- The request body (RFC 7662 §2.1): the token, and the hint that it is an
access token. `application/x-www-form-urlencoded`. -/
def requestBody (token : String) : String :=
  "token=" ++ percentEncode token ++ "&token_type_hint=access_token"

/-- The body's media type. -/
def requestContentType : String := "application/x-www-form-urlencoded"

/-- **The resource server's client authentication** (RFC 7662 §2.1: "the
protected resource MUST also be authenticated"; RFC 9701 §5): its client id at
the AS and its secret, `client_secret_basic` (RFC 6749 §2.3.1). -/
def requestCredentials (r : RsIdentity) (secret : String) : AuthHeaders.Authorization.BasicCredentials :=
  clientSecretBasic r.client.wire secret

/-! ## How long an answer may be acted on -/

section Window
variable {B D : Type} {m : Cnf.Method B} {jwks : JwkSet} {r : RsIdentity} {dec : DetailsDecoder D}

/-- How long an introspection answer may be acted on, in seconds. A proof
field caps it at 60: a cache that keeps an `active` for minutes is a
revocation that takes minutes, and that is a decision, not a tuning knob. -/
structure AnswerWindow where
  seconds : Nat
  bounded : seconds ≤ 60
  deriving Repr

/-- Whether an answer asked at `askedAt` may be acted on at `now`: within the
window, and before the token expires. The ONE place the rule is written; a
cache, if one is ever added, decides reuse with this function. -/
def reuseOk (window askedAt exp now : Nat) : Bool := decide (now ≤ askedAt + window) && decide (now < exp)

/-- **The certificate is fresh enough to act on.** -/
def Fresh (w : AnswerWindow) (i : IntrospectedAccessOf m jwks r dec) (now : Nat) : Prop :=
  reuseOk w.seconds i.askedAt i.claims.exp now = true

instance (w : AnswerWindow) (i : IntrospectedAccessOf m jwks r dec) (now : Nat) : Decidable (Fresh w i now) :=
  inferInstanceAs (Decidable (_ = true))

theorem Fresh.within {w : AnswerWindow} {i : IntrospectedAccessOf m jwks r dec} {now : Nat}
    (h : Fresh w i now) : now ≤ i.askedAt + w.seconds ∧ now < i.claims.exp := by
  simpa [Fresh, reuseOk] using h

/-- A cache policy, as an implementation: may an answer asked at `askedAt`,
for a token expiring at `exp`, be reused at `now` under window `w`? -/
abbrev Reuse := Nat → Nat → Nat → Nat → Bool

/-- **The property**: reuse only within the window. -/
def WithinWindow (reuse : Reuse) : Prop :=
  ∀ w askedAt exp now, reuse w askedAt exp now = true → now ≤ askedAt + w

theorem reuseOk_withinWindow : WithinWindow reuseOk := by
  intro w a e n h
  simp only [reuseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- **Caching an `active` until the token expires, with teeth.** The natural
cache key's natural lifetime, and a revocation that waits for `exp`. -/
def cacheSpec : Formality.Spec Reuse where
  prop := WithinWindow
  impl := reuseOk
  satisfies := reuseOk_withinWindow
  counter := fun _ _ exp now => decide (now < exp)
  rejects := by
    intro h
    have := h 5 0 1000 100 (by decide)
    revert this; decide

end Window

/-! ## The Specs -/

/-- A response decoder, as an implementation: given the member decoder, read
a JSON answer. -/
abbrev ResponseDecoder := (JsonValue → Except IntrospectionError (ActiveClaims Unit)) →
  JsonValue → Except IntrospectionError (Response Unit)

/-- **The property**: an answer is read as active only if it says `active:
true` — for every member decoder. -/
def RespectsActive (d : ResponseDecoder) : Prop :=
  ∀ members j c, d members j = .ok (.active c) → j.lookup "active" = some (.bool true)

theorem decodeResponseWith_respectsActive : RespectsActive decodeResponseWith :=
  fun _ _ _ h => (decodeResponseWith_active h).1

/-- The decoder that reads the members whenever they are there — the "check
`exp`, not `active`" habit, which acts on an answer the AS marked inactive (an
AS is allowed to include members in an inactive answer; §2.2 only says it
SHOULD NOT). -/
def decodeIgnoringActive : ResponseDecoder := fun members j => (members j).map .active

private def sampleActive : ActiveClaims Unit :=
  ⟨sampleIssuer, .ofNoColon "1" (by decide), [.ofWire "https://rs.example/mcp"], ClientId.ofWire "c",
   0, 1000, ∅, 7, (), ("https://op.example", "alice"), none, none, none⟩

/-- **Trusting an inactive answer, with teeth.** The counter reads
`{"active":false, …}` as active. -/
def activeSpec : Formality.Spec ResponseDecoder where
  prop := RespectsActive
  impl := decodeResponseWith
  satisfies := decodeResponseWith_respectsActive
  counter := decodeIgnoringActive
  rejects := by
    intro h
    have := h (fun _ => .ok sampleActive) (.obj [("active", .bool false)]) sampleActive rfl
    revert this
    show JsonValue.lookup (.obj [("active", .bool false)]) "active" = some (.bool true) → False
    intro h'
    have : (some (JsonValue.bool false) : Option JsonValue) = some (.bool true) := h'
    cases this

/-- **The property**: whatever the answer, the policy admits it only for a
token whose audience names this resource. -/
def AdmitsOnlyAudience (a : AudienceCheck) : Prop :=
  ∀ (x : Expected) askedAt (resp : Response Unit) c, admitWith a x askedAt resp = .ok c →
    Audience.ofResource x.resource ∈ c.aud

theorem admit_audience : AdmitsOnlyAudience audienceContains :=
  fun _ _ _ _ h => (admitWith_ok h).2.1

/-- **Ignoring `aud`, with teeth.** The counter acts on any token the AS calls
active — a token minted for another resource server, which the AS would
truthfully call active (it IS active, for someone else): the confused deputy
RFC 7662 §4 tells the RS to check for. -/
def introspectAudienceSpec : Formality.Spec AudienceCheck where
  prop := AdmitsOnlyAudience
  impl := audienceContains
  satisfies := admit_audience
  counter := fun _ _ => true
  rejects := by
    intro h
    have := h (.ofRemote sampleIssuer (.ofLiteral "https://other.example/mcp")) 0 (.active sampleActive)
      sampleActive (by rfl)
    revert this; decide

/-! ## What changed on 2026-11-10, exactly

**The resource server's introspection check before 2026-11-10**, kept to
state what changed (the `Oauth.AccessToken.Legacy` pattern). The RFC 7662
`exp` rule was `c.exp ≤ askedAt` refused — verbatim below but for the error
value (`.expired` then, formality-jose's `TimeError` now). The envelope: `typ`
compared as a string against two spellings, `iat` read by `asNat?`, a skew of
any `Nat`, no bound on a future `iat`. -/
namespace Legacy

def admitWith {D : Type} (audOk : AudienceCheck) (x : Expected) (askedAt : Nat) :
    Response D → Except IntrospectionError (ActiveClaims D)
  | .inactive => .error .inactive
  | .active c =>
    if c.iss ≠ x.issuer then .error .wrongIssuer
    else if audOk x c.aud = false then .error .wrongAudience
    else if c.exp ≤ askedAt then .error (.time (.expired c.exp askedAt))
    else .ok c

/-- The envelope as it was read: `iat` an integer. -/
structure Envelope where
  typ : Option String
  iss : String
  aud : List String
  iat : Nat
  response : JsonValue

def envelopeNames : List String := ["iss", "aud", "iat", "token_introspection"]

/-- The old reader — its duplicate `for` loop written as the `find?` it
computed. -/
def envelopeOfClaims (typ : Option String) (c : JsonValue) : Except IntrospectionError Envelope :=
  match JwtTime.firstDuplicate envelopeNames c with
  | some n => .error (.duplicateMember n)
  | none =>
    match c.lookup "iss" >>= JsonValue.asString? with
    | none => .error (.malformed "iss")
    | some iss =>
      match c.lookup "aud" >>= JsonValue.asAudience? with
      | none => .error (.malformed "aud")
      | some aud =>
        match c.lookup "iat" >>= JsonValue.asNat? with
        | none => .error (.malformed "iat")
        | some iat =>
          match c.lookup "token_introspection" with
          | none => .error (.malformed "token_introspection")
          | some resp => .ok ⟨typ, iss, aud, iat, resp⟩

def checkEnvelope (maxSkew : Nat) (r : RsIdentity) (askedAt : Nat) (e : Envelope) :
    Except IntrospectionError Unit :=
  if ¬(e.typ = some jwtTyp ∨ e.typ = some jwtMediaType) then .error (.wrongType e.typ)
  else if e.iss ≠ r.expected.issuer.toString then .error .wrongIssuer
  else if r.client.wire ∉ e.aud then .error .wrongRecipient
  else if e.iat + maxSkew < askedAt then .error .stale
  else .ok ()

end Legacy

/-- **The RFC 7662 `exp` rule moved onto formality-jose with no change in
behaviour** — every answer, every instant, verdict and error value alike. -/
theorem admitWith_eq_legacy {D : Type} (audOk : AudienceCheck) (x : Expected) (askedAt : Nat)
    (resp : Response D) : admitWith audOk x askedAt resp = Legacy.admitWith audOk x askedAt resp := by
  cases resp with
  | inactive => rfl
  | active c =>
    simp only [admitWith, Legacy.admitWith]
    split; · rfl
    split; · rfl
    by_cases h : c.exp ≤ askedAt
    · have he : Jose.checkExp introspectionPolicy askedAt (some (.ofNat c.exp))
          = .error (.expired c.exp askedAt) := by
        simp only [Jose.checkExp, Jose.Theory.Time.NumericDate.floor_ofNat, introspectionPolicy,
          Jose.Leeway.zero]
        split
        · rename_i hlt; exact absurd hlt (by omega)
        · rfl
      simp [h, ActiveClaimsOf.time, Jose.TimeClaims.check, he, bind, Except.bind]
    · have hc : c.time.check introspectionPolicy askedAt = .ok () :=
        (time_check_ok_iff c askedAt).mpr (by omega)
      simp [h, hc]

/-- **The new envelope check refines the old one.** Every envelope the reader
and policy accept now, the old reader read (same issuer, audience and
answer) and the old policy accepted with `maxSkew` the skew's seconds —
provided the two readers agree on `iat` (every integer spelling below
10²⁰, `Jose.Theory.Time.asNumericDate?_eq_asNat?_ofNat`: every answer
an authorization server signs) and `typ` is one of the two exact spellings the old
check compared. Where they differ, exactly: **narrower** — an `iat` more than
the RS's leeway in the future (`envelopeFutureSpec`), an `nbf` or `exp`
the answer carries and fails, a duplicated or malformed `exp`/`nbf`, a skew
above 60 s (unconfigurable now: `Jose.Leeway`); **wider** — a fractional
`iat` and a `typ` in another case (T13), both outside the
hypotheses. -/
theorem refines_legacy_envelope {typ : Option String} {c : JsonValue} {e : Envelope} {r : RsIdentity}
    {askedAt : Nat}
    (hd : envelopeOfClaims typ c = .ok e) (hc : checkEnvelope r askedAt e = .ok ())
    (hiat : (c.lookup "iat" >>= JsonValue.asNumericDate?)
      = (c.lookup "iat" >>= JsonValue.asNat?).map Jose.NumericDate.ofNat)
    (htyp : typ = some jwtTyp ∨ typ = some jwtMediaType) :
    ∃ e', Legacy.envelopeOfClaims typ c = .ok e' ∧ e'.iss = e.iss.toString ∧ e'.aud.map ClientId.ofWire = e.aud ∧
      e'.response = e.response ∧ Legacy.checkEnvelope r.skew.seconds r askedAt e' = .ok () := by
  unfold envelopeOfClaims at hd
  split at hd; · cases hd
  rename_i hnd
  split at hd; · cases hd
  rename_i iss hiss
  -- The issuer was read through `Issuer.parse`; the old reader kept its string.
  obtain ⟨raw, hraw, hparse⟩ : ∃ raw, (c.lookup "iss" >>= JsonValue.asString?) = some raw ∧
      Issuer.parse raw = .ok iss := by
    cases hr : (c.lookup "iss" >>= JsonValue.asString?) with
    | none => rw [hr] at hiss; cases hiss
    | some raw =>
      rw [hr] at hiss
      simp only [Option.bind_some] at hiss
      cases hp : Issuer.parse raw with
      | error => rw [hp] at hiss; cases hiss
      | ok i => rw [hp] at hiss; cases hiss; exact ⟨raw, rfl, hp⟩
  split at hd; · cases hd
  rename_i aud haud
  split at hd; · cases hd
  rename_i t ht
  split at hd; · cases hd
  rename_i iat hti
  split at hd; · cases hd
  rename_i resp hresp
  cases hd
  obtain ⟨-, -, hri⟩ := Jose.Theory.Time.readTimeClaims_ok ht
  rw [hti, hiat] at hri
  cases hk : (c.lookup "iat" >>= JsonValue.asNat?) with
  | none => rw [hk] at hri; cases hri
  | some k =>
    rw [hk] at hri
    cases hri
    have hnd' : JwtTime.firstDuplicate Legacy.envelopeNames c = none :=
      JwtTime.firstDuplicate_none_of_subset (by simp [Legacy.envelopeNames, envelopeNames]) hnd
    have hrawEq : raw = iss.toString := (Issuer.toString_parse hparse).symm
    refine ⟨⟨typ, raw, aud, k, resp⟩, ?_, hrawEq, rfl, rfl, ?_⟩
    · simp [Legacy.envelopeOfClaims, hnd', hraw, haud, hk, hresp]
    · obtain ⟨-, hi, ha, hs, -⟩ := checkEnvelope_ok hc
      simp only [Jose.Theory.Time.NumericDate.floor_ofNat] at hs
      have ht' : typ = some jwtTyp ∨ typ = some jwtMediaType := htyp
      have hs' : ¬ (k + r.skew.seconds < askedAt) := by omega
      simp only at hi ha
      -- The audience was read through `ClientId.ofWire`; its wire form is
      -- the string the old reader kept (`ClientId.wire_ofWire`).
      have ha' : r.client.wire ∈ aud := by
        obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
        rw [← he, ClientId.wire_ofWire]; exact ha
      simp [Legacy.checkEnvelope, ht', hi, ha', hs', hrawEq]

/-! ### The envelope's `iat` cannot be in the future -/

/-- An envelope check, as an implementation. -/
abbrev EnvelopeCheck := RsIdentity → Nat → Envelope → Except IntrospectionError Unit

/-- **The property**: an admitted answer is not dated more than the RS's
leeway after it asked — so the freshness bound `askedAt − skew ≤ iat` is a
bound on the answer's age, and not something an answer dated ahead
satisfies for as long as it is dated ahead. -/
def NotDatedAhead (chk : EnvelopeCheck) : Prop :=
  ∀ r askedAt e, chk r askedAt e = .ok () → e.iat.ceil ≤ (askedAt : Int) + r.expected.leeway.seconds

theorem checkEnvelope_notDatedAhead : NotDatedAhead checkEnvelope := fun _ _ e h =>
  ((Jose.Theory.Time.check_ok_iff _ _ _).mp (checkEnvelope_ok h).2.2.2.2).2.2.2 e.iat rfl

/-- The check before 2026-11-10 on the new envelope: the old rule over
`⌊iat⌋`, no future bound. -/
def legacyEnvelopeCheck : EnvelopeCheck := fun r askedAt e =>
  Legacy.checkEnvelope r.skew.seconds r askedAt ⟨e.typ, e.iss.toString, e.aud.map ClientId.wire, e.iat.floor.toNat, e.response⟩

private def sampleRs : RsIdentity :=
  { expected := sampleExpected, client := ClientId.ofWire "rs", skew := ⟨5, by decide⟩ }

/-- An answer signed for `sampleRs`, dated 1000 s after it was asked for. -/
private def aheadEnvelope : Envelope :=
  ⟨some jwtTyp, sampleIssuer, [ClientId.ofWire "rs"], .ofNat 1000, none, none,
    .obj [("active", .bool false)]⟩

/-- **The future-dated answer, with teeth.** The counter is the check before
2026-11-10, which admits `aheadEnvelope` at 0: an answer dated 1000 s ahead
passes its freshness bound for the next 1005 s, a replay window the AS's
clock chose. -/
def envelopeFutureSpec : Formality.Spec EnvelopeCheck where
  prop := NotDatedAhead
  impl := checkEnvelope
  satisfies := checkEnvelope_notDatedAhead
  counter := legacyEnvelopeCheck
  rejects := by
    intro h
    have := h sampleRs 0 aheadEnvelope (by
      simp [legacyEnvelopeCheck, Legacy.checkEnvelope, aheadEnvelope, sampleRs, sampleExpected,
        Expected.ofRemote, jwtTyp, Jose.Theory.Time.NumericDate.floor_ofNat, ClientId.wire_ofWire])
    simp [aheadEnvelope, sampleRs, sampleExpected, Expected.ofRemote, Jose.Leeway.maximum] at this


/-! ### Only a signed answer is acted on (RFC 9701)

RFC 9701 §1: a plain RFC 7662 answer's authenticity is a property of the
channel, so a resource server that acts on it trusts every hop between it and
the AS — on a Cloudflare Worker, the platform's `fetch`, which an axiom
(`platformFetch`) describes and nothing verifies. At the certificate this is
unrepresentable: `IntrospectedAccess` has no witness but a `VerifiedJwt`, so a
`Certified.introspected` built from unsigned JSON does not typecheck. The
mistake is expressible one step down, where an implementation chooses what it
reads the claims FROM — the signature check's result on the signed answer, or
the RFC 7662 object as the round trip delivered it (the plain endpoint's
JSON, or an unverified JWT's payload). That step is pinned here
(for a Worker's introspecting admission). -/

/-- **What a resource server reads an answer's claims from**: the signature
check's result on the RFC 9701 answer, and the RFC 7662 response as the
transport delivered it, decoded. -/
abbrev AnswerSource (D : Type) (jwks : JwkSet) :=
  Except Jose.JwtError (VerifiedJwt jwks) → Option (Response D) → Nat → Except IntrospectionError (ActiveClaims D)

/-- **The property**: every claim set acted on is one a verified answer
certifies — `checkVerified` of a `VerifiedJwt` under the AS's keys. -/
def SignedOnly {D : Type} {jwks : JwkSet} (dec : DetailsDecoder D) (r : RsIdentity) (src : AnswerSource D jwks) :
    Prop :=
  ∀ v plain askedAt c, src v plain askedAt = .ok c → ∃ vj, v = .ok vj ∧ checkVerified dec r vj askedAt = .ok c

/-- The source the introspecting admissions use: `ofJwtResult`, the one mint
— natively after `Jose.verify`, on a Worker after `Jose.verifyByPrim`. The
delivered JSON is not read. -/
def fromSigned {D : Type} {jwks : JwkSet} (dec : DetailsDecoder D) (r : RsIdentity) : AnswerSource D jwks :=
  fun v _ askedAt => (IntrospectedAccess.ofJwtResult r dec v askedAt).map (·.claims)

theorem fromSigned_signedOnly {D : Type} {jwks : JwkSet} (dec : DetailsDecoder D) (r : RsIdentity) :
    SignedOnly dec r (fromSigned (jwks := jwks) dec r) := by
  intro v plain askedAt c h
  unfold fromSigned at h
  cases hm : IntrospectedAccess.ofJwtResult r dec v askedAt with
  | error e => rw [hm] at h; cases h
  | ok i =>
    rw [hm] at h; cases h
    obtain ⟨vj, hv, hi⟩ := IntrospectedAccess.ofJwtResult_ok hm
    exact ⟨vj, hv, (IntrospectedAccess.ofVerified_ok hi).1⟩

/-- **The plausible wrong source: the answer trusted over the transport** —
the RFC 7662 policy (`admitWith`: active, issuer, audience, expiry) applied
to the JSON the round trip delivered, whatever the signature check said. What
a Worker author writes who asks `/introspect` over the platform's TLS, or
decodes the JWT's payload "to read the claims" before (or instead of)
verifying it. -/
def trustTransport {D : Type} {jwks : JwkSet} (r : RsIdentity) : AnswerSource D jwks :=
  fun _ plain askedAt => match plain with
    | some resp => admitWith audienceContains r.expected askedAt resp
    | none => .error (.malformed "no answer")

/-- The resource server `signedAnswerSpec` is stated at. -/
def signedRs : RsIdentity :=
  { expected := sampleExpected, client := ClientId.ofWire "rs"
    skew := ⟨5, by decide⟩ }

/-- **Only a signed answer is acted on, with teeth.** The counter admits an
active answer whose signature check failed (any failure; here the empty key
set's): it reads the delivered JSON instead. -/
def signedAnswerSpec : Formality.Spec (AnswerSource Unit default) where
  prop := SignedOnly (fun _ => .ok ()) signedRs
  impl := fromSigned (fun _ => .ok ()) signedRs
  satisfies := fromSigned_signedOnly _ _
  counter := trustTransport signedRs
  rejects := by
    intro h
    have hadm : trustTransport (D := Unit) (jwks := default) signedRs (.error default) (some (.active sampleActive)) 0
        = .ok sampleActive := by
      show admitWith audienceContains signedRs.expected 0 (.active sampleActive) = .ok sampleActive
      have h1 : ¬ (sampleActive.iss ≠ signedRs.expected.issuer) := by
        simp [sampleActive, signedRs, sampleExpected, Expected.ofRemote]
      have h2 : ¬ (audienceContains signedRs.expected sampleActive.aud = false) := by
        simp [sampleActive, signedRs, sampleExpected, Expected.ofRemote, audienceContains,
          Audience.ofResource, Audience.ofWire]
      have h3 : sampleActive.time.check introspectionPolicy 0 = .ok () :=
        (time_check_ok_iff sampleActive 0).mpr (by simp [sampleActive])
      simp only [admitWith, ite_eq_right h1, ite_eq_right h2, h3]
    obtain ⟨_, hv, _⟩ := h _ _ _ _ hadm
    cases hv

/-! ### Two audiences, two rules, two types

RFC 7662 with RFC 9701 has two `aud`s with two rules:

* the **envelope's** (RFC 9701 §5) names the resource server the signed
  answer is addressed to, by its client id — it MUST contain ours
  (`checkEnvelope`, refusal `wrongRecipient`);
* the **token's** (RFC 7662 §2.2) names the resources the token is for — it
  MUST contain ours (RFC 7662 §4, `admitWith`, refusal `wrongAudience`).

Until 2026-11-14 both were `List String`, and in this stack both are https
URLs (CIMD client ids, RFC 8707 resources), so either rule could be run on
the other audience and compile. The envelope's is now `List ClientId`, so
`r.expected.resource ∈ e.aud` does not typecheck, and since 2026-11-15 neither does `r.client ∈ c.aud` nor `r.client.wire ∈ c.aud`
(`c.aud` is a `List Audience`; all four are pinned in `Oauth.All`). The token rule's Spec is
`introspectAudienceSpec` (above): its check sees only `Expected`, which holds
no client id, so the swap is not expressible there at all. The envelope
rule's Spec is below: its counter is the swap, written the only way it still
can be — the resource identifier pushed through `ClientId.ofWire`. -/

/-- **The property**: an admitted answer was signed for THIS resource server —
the envelope's `aud` contains our client id (RFC 9701 §5). -/
def AddressedToUs (chk : EnvelopeCheck) : Prop :=
  ∀ r askedAt e, chk r askedAt e = .ok () → r.client ∈ e.aud

theorem checkEnvelope_addressedToUs : AddressedToUs checkEnvelope :=
  fun _ _ _ h => (checkEnvelope_ok h).2.2.1

/-- **The swap**: the envelope rule run with the resource server's resource
identifier where its client id belongs — `r.expected.resource ∈ e.aud`, which
compiled while both audiences were `List String`. -/
def resourceAsRecipient : EnvelopeCheck := fun r askedAt e =>
  checkEnvelope { r with client := ClientId.ofWire r.expected.resource.toString } askedAt e

/-- An answer `signedRs`'s AS signed at instant 0 for the client whose id is
`https://rs.example/mcp` — `signedRs`'s *resource* identifier, and so, by
CIMD, a plausible client id of some other party. -/
def resourceAddressedEnvelope : Envelope :=
  ⟨some jwtTyp, sampleIssuer, [ClientId.ofWire "https://rs.example/mcp"], .ofNat 0, none, none,
    .obj [("active", .bool false)]⟩

/-- **The envelope's audience is a client's, with teeth.** `checkEnvelope`
admits only answers addressed to our client id; the swap admits
`resourceAddressedEnvelope`, addressed to a client that is not us. -/
def recipientSpec : Formality.Spec EnvelopeCheck where
  prop := AddressedToUs
  impl := checkEnvelope
  satisfies := checkEnvelope_addressedToUs
  counter := resourceAsRecipient
  rejects := by
    intro h
    have hc : resourceAddressedEnvelope.time.check (envelopePolicy signedRs) 0 = .ok () := by
      rw [Jose.Theory.Time.check_ok_iff]
      simp [Envelope.time, resourceAddressedEnvelope, envelopePolicy]
    have hacc : resourceAsRecipient signedRs 0 resourceAddressedEnvelope = .ok () := by
      simp only [resourceAsRecipient, checkEnvelope]
      simp [resourceAddressedEnvelope, signedRs, sampleExpected, Expected.ofRemote, envelopePolicy] at hc ⊢
      simp [TypHeader.is_self, hc]
    have hmem := h signedRs 0 resourceAddressedEnvelope hacc
    simp only [resourceAddressedEnvelope, signedRs, List.mem_singleton] at hmem
    have := congrArg ClientId.wire hmem
    simp [ClientId.wire_ofWire] at this

end Oauth.Introspection
