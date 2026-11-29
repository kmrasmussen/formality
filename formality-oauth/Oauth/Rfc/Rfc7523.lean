-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
public import Spec
public import Oauth.JwtTime
public import Oauth.TypHeader

public section
@[expose] section

/-!
# `Oauth.Rfc7523` — JWT client authentication: the authorization server's check of a client assertion

[RFC 7523](https://www.rfc-editor.org/rfc/rfc7523) §2.2 and §3, as updated by
[RFC 10070](https://www.rfc-editor.org/rfc/rfc10070) (November 2026, formerly
`draft-ietf-oauth-rfc7523bis`), within the framework of
[RFC 7521](https://www.rfc-editor.org/rfc/rfc7521) §4.2, and profiled as
`private_key_jwt` by OpenID Connect Core 1.0 §9.

A client authenticates at a token endpoint by sending

```
client_assertion_type=urn:ietf:params:oauth:client-assertion-type:jwt-bearer
client_assertion=<a JWS it signed with a key it registered>
```

This module is the check of that JWS — the part every authorization server
needs, and so the protocol layer's (an authorization server adds the client
registry, the replay store and the certificate that a client authenticated).
It is pure apart from the RS256 primitive `Jose.verify` bottoms out in.

## The checks, and where each comes from

`validate` is the authorization server's policy over decoded claims:

* **`iss` and `sub` are both the client's identifier** (RFC 7523 §3 items 1–2;
  OIDC Core §9 "iss REQUIRED … This MUST contain the client_id of the OAuth
  Client", "sub REQUIRED … This MUST contain the client_id").
* **`aud` is the authorization server's issuer identifier, as its SOLE value**
  (RFC 10070 §4, replacing RFC 7523 §3 item 3 for client authentication: "the
  `aud` (audience) claim value MUST use the issuer identifier [RFC8414] of the
  authorization server as its sole value"; "The authorization server MUST
  reject any JWT that does not contain its issuer identifier as its sole
  audience value"; "the token endpoint URL of the authorization server MUST
  NOT be used as an audience value"). This is a **correctness** rule, not an
  opinion: RFC 7523 originally allowed any value "that identifies the
  authorization server as an intended audience", including the token endpoint
  URL, and an `aud` *containing* it. That permissiveness is the
  *audience injection* attack RFC 10070 exists for — a malicious AS that a
  client also talks to names, as its own token or PAR endpoint, the honest
  AS's URL (or any value the honest AS would accept among several), receives a
  correctly signed assertion from the client, and replays it at the honest AS
  as that client. Only an `aud` that is exactly one value, the honest AS's
  own issuer, cannot be harvested that way. `audienceSpec` pins it against
  the "contains" check RFC 7523 §3 item 3 used to permit.
  A one-element JSON array is the same single value as a string (RFC 7519
  §4.1.3 lets `aud` be either); two elements are refused even if one is ours.
* **The time window is formality-jose's** `Jose.TimeClaims.check` under `timePolicy` — `exp` required and not past
  (RFC 7523 §3 item 4), `nbf` honoured (item 5), an `iat` in the future refused, each with a 60 s leeway; NumericDates read exactly by
  `Jose.readTimeClaims`. An earlier check had its own `exp ≤ now` and
  `nbf.any (now < ·)`, a private copy of the rule.
* **`exp` is not too far in the future**:
  `exp ≤ now + maxLifetime`. RFC 7523 §3 item 4: "The authorization server
  MAY reject JWTs with an "exp" claim value that is unreasonably far in the
  future." Adopted, and the bound is a parameter of `Expected` because the
  replay store keeps each `jti` until its `exp`: the lifetime bound is what
  bounds the store (an authorization server's replay store). The store
  keeps a `jti` until `AssertionClaims.replayHorizon` — `exp` plus the leeway
  — and `accepted_before_replayHorizon` is why that is long enough.
* **`jti` is present** (OIDC Core §9 "jti REQUIRED … These tokens MUST only be
  used once"). RFC 7523 §3 item 7 makes it OPTIONAL for the bare RFC; we
  implement the OIDC profile, and single use is the
  server's job (a store, not a pure check), so this module only requires the
  claim to exist and hands it on.
* **`typ`, if present, names a client-authentication JWT**: `client-authentication+jwt`
  (RFC 10070 §4, "SHOULD be explicitly typed") or the generic `JWT`, each
  compared as the media type it names (RFC 7515 §4.1.9: case-insensitive,
  `application/` implied; `Oauth.TypHeader`, since 2026-11-10 — T13). RFC 10070: "it is NOT RECOMMENDED for servers to reject
  JWTs that do not have explicit types" — so an absent `typ` and `JWT` are
  accepted. What is refused is a JWT explicitly typed as something ELSE —
  an access token (`at+jwt`), a logout token, an ID-JAG — which is exactly
  what explicit typing exists to keep apart (RFC 8725 §3.11).
* No claim the policy reads appears twice (a duplicate is a parser
  differential; `Oauth.AccessToken.claimsOf` and `Oidc` refuse them too).

## What is NOT checked here, and why

* **No clock skew beyond `timePolicy`'s 60 s.** A leeway is a window in
  which an expired credential still authenticates, so none beyond that is
  allowed. The shared check refuses a future `iat`, and OIDC
  Core §9 clients write `iat` as their own clock's `now`; with no leeway, any
  client whose clock ran a few milliseconds fast across a second boundary
  would have been refused. So the leeway is the 60 s maximum, as at the
  relying party and the resource server, and the replay store's horizon is
  extended by the same 60 s (`replayHorizon`): the window in which an expired
  assertion authenticates is still one in which its `jti` is remembered, so
  it authenticates at most once.

  **Why a constant here, where the resource server's leeway became a field
  of its `Expected` (2026-11-10).** The replay store's horizon is
  `exp + leeway`, and one store serves every client. Were the leeway per
  `Expected`, two checks with different leeways could share a store, and
  the shorter horizon would forget a `jti` the longer check still accepts —
  a replay. One authorization-server-wide constant makes the horizon and
  every check agree by construction; `replayHorizonSpec` pins the
  relation.
* **`iat` in the past.** Not bounded: RFC 7523 §3 item 6 says an AS "MAY
  reject JWTs with an "iat" claim value that is unreasonably far in the
  past", and the `exp` bound already does that job — an assertion valid now
  expires within `maxLifetime` (plus the leeway).
* **The algorithm.** Whatever `Jose.verify` verifies — RS256 and ES256
  (`Jose.Alg`), each bound to the kind of key the client registered, never
  chosen by the token's header (RFC 8725 §3.1). A client that registered an
  RSA key authenticates with RS256 only; one that registered a P-256 key,
  with ES256 only.
-/

namespace Oauth.ClientAssertion

open Jose

/-- RFC 7523 §2.2: the `client_assertion_type` value for a JWT. -/
def assertionType : String := "urn:ietf:params:oauth:client-assertion-type:jwt-bearer"

/-- RFC 10070 §4: the explicit type of a client-authentication JWT. -/
def explicitTyp : String := "client-authentication+jwt"

/-- The media types a present `typ` may name: absent (`none`) is always
accepted (RFC 10070: rejecting untyped assertions is NOT RECOMMENDED). Each
is compared as RFC 7515 §4.1.9 says (`Oauth.TypHeader`: case-insensitive,
`application/` implied), so `client-authentication+jwt`,
`application/client-authentication+jwt`, `JWT` and `jwt` are all accepted;
until 2026-11-10 the comparison was exact and the list spelled the
`application/` form out (`Legacy.acceptedTyps`). -/
def acceptedTyps : List String := [explicitTyp, "JWT"]

/-- **Does a present `typ` name one of `acceptedTyps`?** -/
def typAccepted (t : String) : Bool := acceptedTyps.any fun e => TypHeader.is e (some t)

/-- The claims of a client assertion, as accepted. -/
structure AssertionClaims where
  iss : String
  sub : String
  /-- The audiences, normalised: a string `aud` is a one-element list. -/
  aud : List String
  /-- `exp` in whole seconds, rounded down (`Jose.NumericDate.floor`): the
  instant the lifetime bound and the replay store key on. -/
  exp : Nat
  jti : String
  /-- `nbf`, exact, as `Jose.readTimeClaims` read it. -/
  nbf : Option Jose.NumericDate
  /-- `iat`, exact. -/
  iat : Option Jose.NumericDate
  deriving DecidableEq, Repr

/-- **The authorization server's time policy for client assertions**: `exp`
required (RFC 7523 §3 item 4: "The JWT MUST contain an "exp" (expiration
time) claim"), the leeway `Jose.Leeway.maximum` (60 s; why a
leeway at all: the module docstring, "No clock skew beyond …"). -/
def timePolicy : Jose.TimePolicy := { leeway := .maximum, exp := .required }

/-- The time claims the policy decides: `exp` as the whole seconds the claims
hold, `nbf` and `iat` exact. -/
def AssertionClaims.time (c : AssertionClaims) : Jose.TimeClaims :=
  JwtTime.ofWhole c.exp c.nbf c.iat

/-- **How long a replay store must remember this assertion's `jti`**: `exp`
plus the leeway. Until this instant the assertion can still be accepted
(`accepted_before_replayHorizon`); from it on, never — so a store that forgets
a `jti` here forgets only what can no longer authenticate. -/
def AssertionClaims.replayHorizon (c : AssertionClaims) : Nat :=
  c.exp + timePolicy.leeway.seconds

/-- The claim names the policy reads, each spelled once. -/
def claimNames : List String := ["iss", "sub", "aud", "exp", "jti", "nbf", "iat"]

/-- What the authorization server expects of an assertion from one client. -/
structure Expected where
  /-- The authorization server's issuer identifier (RFC 8414): the sole
  permitted `aud` (RFC 10070). -/
  issuer : String
  /-- The client the assertion must be from (`iss`) and about (`sub`). -/
  clientId : String
  /-- The longest an assertion may still be valid for, in seconds: `exp ≤ now
  + maxLifetime`. -/
  maxLifetime : Nat
  deriving DecidableEq, Repr

/-- Why an assertion was refused. Every case is `invalid_client` on the wire
(RFC 7521 §4.2.1: "The value of the "error" parameter MUST be the
"invalid_client" error code"); the distinction is for the operator's log. -/
inductive AssertionError where
  | malformed (why : String)
  | signature (e : JwsError)
  | wrongType (typ : String)
  | duplicateClaim (name : String)
  | badClaims (why : String)
  | wrongIssuer
  | wrongSubject
  | wrongAudience
  /-- Outside its time window, or a time claim malformed: formality-jose's
  verdict, carried whole. -/
  | time (e : Jose.TimeError)
  | tooLongLived
  deriving Repr, DecidableEq

def AssertionError.describe : AssertionError → String
  | .malformed w => s!"malformed client assertion: {w}"
  | .signature e => s!"client assertion: {e}"
  | .wrongType t => s!"client assertion typ is {t}, not {explicitTyp} (RFC 10070 section 4)"
  | .duplicateClaim n => s!"client assertion claim {n} appears more than once"
  | .badClaims w => s!"client assertion: {w}"
  | .wrongIssuer => "client assertion iss is not the client_id (RFC 7523 section 3)"
  | .wrongSubject => "client assertion sub is not the client_id (RFC 7523 section 3)"
  | .wrongAudience => "client assertion aud is not this server's issuer identifier as its sole value (RFC 10070)"
  | .time e => s!"client assertion outside its time window: {e}"
  | .tooLongLived => "client assertion exp is too far in the future (RFC 7523 section 3)"

/-- The decode stage's output: the header's `typ` and the claims, typed. -/
structure Decoded where
  typ : Option String
  claims : AssertionClaims
  deriving DecidableEq, Repr

/-- A string claim, required. -/
def strClaim (c : JsonValue) (n : String) : Except AssertionError String :=
  match c.lookup n >>= JsonValue.asString? with
  | some s => .ok s | none => .error (.badClaims s!"{n} missing or not a string")

/-- `aud`: a string or an array of strings (RFC 7519 §4.1.3), required. -/
def audClaim (c : JsonValue) : Except AssertionError (List String) :=
  match c.lookup "aud" >>= JsonValue.asAudience? with
  | some a => .ok a | none => .error (.badClaims "aud missing or malformed")

/-- No claim the policy reads appears twice. -/
def noDuplicates (c : JsonValue) : Except AssertionError Unit :=
  match JwtTime.firstDuplicate claimNames c with
  | some n => .error (.duplicateClaim n)
  | none => .ok ()

/-- `exp` as whole seconds, rounded down; REQUIRED (RFC 7523 §3 item 4).
Before 1970 is malformed, as `asNat?` had it. -/
def wholeExp (t : Jose.TimeClaims) : Except AssertionError Nat :=
  match t.exp with
  | none => .error (.time .missingExpiry)
  | some e => match JwtTime.wholeSeconds? e.floor with
    | some n => .ok n
    | none => .error (.badClaims "exp is before 1970")

/-- **The time claims, read once, by formality-jose**: `exp` as whole
seconds, `nbf` and `iat` exact. -/
def timeOf (c : JsonValue) : Except AssertionError (Nat × Jose.TimeClaims) := do
  let t ← (Jose.readTimeClaims c).mapError .time
  let exp ← wholeExp t
  return (exp, t)

/-- Read the claims out of a claims set. Syntax only. -/
def claimsOfJson (typ : Option String) (c : JsonValue) : Except AssertionError Decoded := do
  noDuplicates c
  let (exp, t) ← timeOf c
  let iss ← strClaim c "iss"
  let sub ← strClaim c "sub"
  let aud ← audClaim c
  let jti ← strClaim c "jti"
  return ⟨typ, ⟨iss, sub, aud, exp, jti, t.nbf, t.iat⟩⟩

/-- Read the claims out of a signature-verified JWT. Syntax only. -/
def claimsOf {jwks : JwkSet} (vj : VerifiedJwt jwks) : Except AssertionError Decoded :=
  claimsOfJson vj.header.typ vj.claims

/-- The audience check, as a parameter only so its wrong version can be shown. -/
abbrev AudienceCheck := Expected → List String → Bool

/-- **RFC 10070's audience rule**: the issuer identifier, as the sole value. -/
def audienceSole : AudienceCheck := fun x aud => aud == [x.issuer]

/-- **The authorization server's policy** over a decoded assertion. -/
def validateWith (audOk : AudienceCheck) (x : Expected) (d : Decoded) (now : Nat) :
    Except AssertionError AssertionClaims :=
  if d.typ.any (fun t => !typAccepted t) then .error (.wrongType (d.typ.getD ""))
  else if d.claims.iss ≠ x.clientId then .error .wrongIssuer
  else if d.claims.sub ≠ x.clientId then .error .wrongSubject
  else if audOk x d.claims.aud = false then .error .wrongAudience
  else match d.claims.time.check timePolicy now with
    | .error e => .error (.time e)
    | .ok () =>
      if now + x.maxLifetime < d.claims.exp then .error .tooLongLived
      else .ok d.claims

def validate : Expected → Decoded → Nat → Except AssertionError AssertionClaims :=
  validateWith audienceSole

/-- **The policy over a JWT whose signature is verified**: read the claims
(`claimsOf`), apply the policy (`validate`). It evaluates no signature
primitive, so it is the check whichever host verified the signature. The
native token check is `Jose.verify` followed by this (`OauthOpenssl.Rfc.Rfc7523`). -/
def checkVerified (jwks : JwkSet) (x : Expected) (vj : VerifiedJwt jwks) (now : Nat) :
    Except AssertionError AssertionClaims :=
  match claimsOf vj with
  | .error e => .error e
  | .ok d => validate x d now

/-- The pipeline: any decode stage, then the policy. -/
def verifyWith (audOk : AudienceCheck) (decode : String → Except AssertionError Decoded)
    (x : Expected) (tok : String) (now : Nat) : Except AssertionError AssertionClaims :=
  match decode tok with
  | .error e => .error e
  | .ok d => validateWith audOk x d now

/-- **What an accepted assertion establishes.** -/
structure Accepted (x : Expected) (now : Nat) (c : AssertionClaims) : Prop where
  iss : c.iss = x.clientId
  sub : c.sub = x.clientId
  /-- The issuer identifier, and nothing else. -/
  aud : c.aud = [x.issuer]
  /-- Not past `exp` (rounded down) plus the leeway (RFC 7523 §3 item 4). -/
  fresh : now < c.exp + timePolicy.leeway.seconds
  bounded : c.exp ≤ now + x.maxLifetime
  /-- Not before `nbf` (rounded up), less the leeway (RFC 7523 §3 item 5). -/
  started : ∀ n, c.nbf = some n → n.ceil ≤ (now : Int) + timePolicy.leeway.seconds
  /-- Not issued in the future, beyond the leeway. -/
  issued : ∀ i, c.iat = some i → i.ceil ≤ (now : Int) + timePolicy.leeway.seconds

theorem validate_ok {x : Expected} {d : Decoded} {now : Nat} {c : AssertionClaims}
    (h : validate x d now = .ok c) :
    Accepted x now c ∧ (∀ t, d.typ = some t → typAccepted t = true) ∧ d.claims = c ∧
      d.claims.time.check timePolicy now = .ok () := by
  simp only [validate, validateWith] at h
  split at h; · cases h
  rename_i ht
  split at h; · cases h
  rename_i hi
  split at h; · cases h
  rename_i hs
  split at h; · cases h
  rename_i ha
  split at h
  · cases h
  rename_i hc
  split at h; · cases h
  rename_i hl
  cases h
  obtain ⟨-, he, hb, hia⟩ := (Jose.Theory.Time.check_ok_iff _ _ _).mp hc
  have he' := he _ rfl
  simp only [Jose.Theory.Time.NumericDate.floor_ofNat] at he'
  refine ⟨⟨by simpa using hi, by simpa using hs, by simpa [audienceSole] using ha, by omega, by omega,
    hb, hia⟩, ?_, rfl, hc⟩
  intro t ht'
  rw [ht'] at ht
  cases hta : typAccepted t
  · exact absurd (show (some t).any (fun t => !typAccepted t) = true by
      show (!typAccepted t) = true; rw [hta]; rfl) ht
  · rfl

/-- **Every accepted assertion, from any decode stage, is from and about this
client, for this authorization server alone, and live but not for long.** -/
theorem verifyWith_ok {decode : String → Except AssertionError Decoded} {x : Expected}
    {tok : String} {now : Nat} {c : AssertionClaims}
    (h : verifyWith audienceSole decode x tok now = .ok c) :
    Accepted x now c ∧ ∃ d, decode tok = .ok d ∧ d.claims = c := by
  unfold verifyWith at h
  split at h
  · cases h
  · rename_i d hd
    have := validate_ok (x := x) (d := d) (now := now) h
    exact ⟨this.1, d, hd, this.2.2.1⟩

/-! ## The certificate -/

/-- **A verified client assertion** — the `VerifiedAccess` pattern: the key
set and the expectations are indices, so `VerifiedAssertion jwks x` is "an
assertion signed by a key of `jwks`, from and about `x.clientId`, for
`x.issuer` alone". `certified` names a `Jose.VerifiedJwt` and the pure policy
(`checkVerified`), and a `VerifiedJwt` bottoms out in
`Crypto.Rs256.verifySpec` — an uninterpreted constant — so for a real
assertion the only proof is a host's: the shared mint is
`VerifiedAssertion.ofVerified` on a `Jose.verifyBy` result, and
`VerifiedAssertion.verify` is the native `Jose.verify` path.

It does NOT say the assertion was used once — that is a store's property,
and `OauthAs.AuthenticatedClient` is the certificate that carries it.

The certificate is stated over a `Jose.VerifiedJwt`: the native string check and `VerifiedAssertion.verify` are
the OpenSSL host package's, and the pure mint `ofVerified` takes the
certificate — so the type names no host. -/
structure VerifiedAssertion (jwks : JwkSet) (x : Expected) where
  verifiedAt : Nat
  claims : AssertionClaims
  certified : ∃ vj : VerifiedJwt jwks, checkVerified jwks x vj verifiedAt = .ok claims

namespace VerifiedAssertion

variable {jwks : JwkSet} {x : Expected}

/-- **Verify an assertion into the certificate** from a verified JWT — the mint
every host shares: natively after `Jose.verify`, on a Worker after
`Jose.verifyByPrim`. -/
def ofVerified (vj : VerifiedJwt jwks) (now : Nat) :
    Except AssertionError (VerifiedAssertion jwks x) :=
  match h : checkVerified jwks x vj now with
  | .ok c => .ok ⟨now, c, vj, h⟩
  | .error e => .error e

/-- **The certificate from any host's verification result.** -/
def ofJwtResult (v : Except Jose.JwtError (VerifiedJwt jwks)) (now : Nat) :
    Except AssertionError (VerifiedAssertion jwks x) :=
  match v with
  | .error (.parse e) => .error (.malformed (toString e))
  | .error (.signature e) => .error (.signature e)
  | .ok vj => ofVerified vj now

/-- Every value of the type satisfies the policy. -/
theorem accepted (v : VerifiedAssertion jwks x) : Accepted x v.verifiedAt v.claims := by
  obtain ⟨vj, h⟩ := v.certified
  unfold checkVerified at h
  split at h
  · cases h
  · rename_i d hd
    exact (validate_ok (x := x) (d := d) (now := v.verifiedAt) h).1

/-- **Same verdict as `checkVerified`** on every verified JWT. -/
theorem ofVerified_claims (vj : VerifiedJwt jwks) (now : Nat) :
    (ofVerified (x := x) vj now).map VerifiedAssertion.claims
      = checkVerified jwks x vj now := by
  unfold ofVerified; split <;> simp_all [Except.map]

theorem ofVerified_ok {vj : VerifiedJwt jwks} {now : Nat}
    {v : VerifiedAssertion jwks x} (h : ofVerified (x := x) vj now = .ok v) :
    checkVerified jwks x vj now = .ok v.claims ∧ v.verifiedAt = now := by
  unfold ofVerified at h; split at h
  · rename_i c hc; cases h; exact ⟨hc, rfl⟩
  · cases h

end VerifiedAssertion

/-! ## The time window and the replay store -/

/-- **An assertion is accepted only before its replay horizon** — at every
instant, by every decode stage. So a store that keeps a `jti` until
`replayHorizon` (and `Db.jtiTxn` keeps a row while `now < keep_until`) holds
it at every instant a replay of the same assertion could still pass this
check: the second use is refused by the store or by the clock, never by
neither. -/
theorem accepted_before_replayHorizon {x : Expected} {d : Decoded} {now : Nat} {c : AssertionClaims}
    (h : validate x d now = .ok c) : now < c.replayHorizon :=
  (validate_ok h).1.fresh

/-- …the same, through the whole pipeline. -/
theorem verifyWith_before_replayHorizon {decode : String → Except AssertionError Decoded}
    {x : Expected} {tok : String} {now : Nat} {c : AssertionClaims}
    (h : verifyWith audienceSole decode x tok now = .ok c) : now < c.replayHorizon :=
  (verifyWith_ok h).1.fresh

/-- **A replay decodes to the same claims**: the decode stage is a function of
the token, so the second presentation of an assertion carries the `jti` and the
horizon the first one was stored under, whatever `Expected` and instant it is
checked at. -/
theorem verifyWith_replay {decode : String → Except AssertionError Decoded}
    {x x' : Expected} {tok : String} {now now' : Nat} {c c' : AssertionClaims}
    (h : verifyWith audienceSole decode x tok now = .ok c)
    (h' : verifyWith audienceSole decode x' tok now' = .ok c') : c' = c := by
  obtain ⟨-, d, hd, hc⟩ := verifyWith_ok h
  obtain ⟨-, d', hd', hc'⟩ := verifyWith_ok h'
  rw [hd] at hd'; cases hd'
  rw [← hc, ← hc']

/-! ### The reader decides time as `Jose.checkTime` does -/

theorem timeOf_ok {c : JsonValue} {exp : Nat} {t : Jose.TimeClaims} (h : timeOf c = .ok (exp, t)) :
    Jose.readTimeClaims c = .ok t ∧ ∃ e, t.exp = some e ∧ JwtTime.wholeSeconds? e.floor = some exp := by
  unfold timeOf at h
  obtain ⟨t', ht, h⟩ := JwtTime.bind_ok h
  obtain ⟨n, hn, h⟩ := JwtTime.bind_ok h
  cases h
  refine ⟨JwtTime.mapError_ok ht, ?_⟩
  unfold wholeExp at hn
  split at hn
  · cases hn
  · rename_i e he
    split at hn
    · rename_i k hk; cases hn; exact ⟨e, he, hk⟩
    · cases hn

theorem claimsOfJson_ok {typ : Option String} {c : JsonValue} {d : Decoded}
    (h : claimsOfJson typ c = .ok d) :
    noDuplicates c = .ok () ∧ ∃ t, timeOf c = .ok (d.claims.exp, t) ∧ d.claims.nbf = t.nbf ∧ d.claims.iat = t.iat := by
  unfold claimsOfJson at h
  obtain ⟨u, hu, h⟩ := JwtTime.bind_ok h
  obtain ⟨⟨e, t⟩, ht, h⟩ := JwtTime.bind_ok h
  obtain ⟨_, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨_, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨_, -, h⟩ := JwtTime.bind_ok h
  obtain ⟨_, -, h⟩ := JwtTime.bind_ok h
  cases h
  exact ⟨hu, t, ht, rfl, rfl⟩

/-- **The authorization server decides an assertion's time exactly as
`Jose.checkTime` does** on its claims set, under any policy. -/
theorem claimsOfJson_checkTime {typ : Option String} {c : JsonValue} {d : Decoded}
    (h : claimsOfJson typ c = .ok d) (p : Jose.TimePolicy) (now : Nat) :
    ∃ t, Jose.readTimeClaims c = .ok t ∧ d.claims.time.check p now = t.check p now := by
  obtain ⟨-, t, ht, hn, hi⟩ := claimsOfJson_ok h
  obtain ⟨hr, e, he, hfe⟩ := timeOf_ok ht
  refine ⟨t, hr, ?_⟩
  simp only [AssertionClaims.time, hn, hi]
  exact JwtTime.check_ofWhole he hfe

/-- **Every accepted assertion passed `Jose.checkTime`** under `timePolicy`,
on the verified JWT's own claims set. -/
theorem strClaim_congr {v w : JsonValue} {n : String} (h : v.lookup n = w.lookup n) :
    strClaim v n = strClaim w n := by simp only [strClaim, h]

/-- **The assertion reader is a function of the names it declares**
(`claimNames`), values and multiplicities: whatever else a client puts in its
assertion changes nothing. -/
theorem claimsOfJson_congr {typ : Option String} {v w : JsonValue}
    (h : JwtTime.AgreeOn claimNames v w) : claimsOfJson typ v = claimsOfJson typ w := by
  have l : ∀ n, n ∈ claimNames → v.lookup n = w.lookup n := fun n hn => h.lookup hn
  have hd : noDuplicates v = noDuplicates w := by
    simp only [noDuplicates, JwtTime.firstDuplicate_congr h]
  have ht : timeOf v = timeOf w := by
    simp only [timeOf, JwtTime.readTimeClaims_congr h (by simp [Jose.timeClaimNames, claimNames])]
  simp only [claimsOfJson, hd, ht, strClaim_congr (l "iss" (by simp [claimNames])),
    strClaim_congr (l "sub" (by simp [claimNames])), strClaim_congr (l "jti" (by simp [claimNames])),
    audClaim, l "aud" (by simp [claimNames])]

/-! ### What changed, exactly -/

/-! **The assertion check's earlier decision**, generalised by a
skew: `exp + skew ≤ now` refused, then the lifetime bound, then `nbf` after
`now + skew` refused; `iat` never bounded. At `skew = 0` and an integer `nbf`
(`⌈ofNat n⌉ = n`) it is the old `validateWith` verbatim but for the error
values. -/
namespace Legacy

/-- The `typ` spellings accepted by the earlier check, compared exactly. -/
def acceptedTyps : List String := [explicitTyp, "application/" ++ explicitTyp, "JWT"]

def validateWith (skew : Nat) (audOk : AudienceCheck) (x : Expected) (d : Decoded) (now : Nat) :
    Except AssertionError AssertionClaims :=
  if d.typ.any (· ∉ acceptedTyps) then .error (.wrongType (d.typ.getD ""))
  else if d.claims.iss ≠ x.clientId then .error .wrongIssuer
  else if d.claims.sub ≠ x.clientId then .error .wrongSubject
  else if audOk x d.claims.aud = false then .error .wrongAudience
  else if d.claims.exp + skew ≤ now then .error (.time (.expired d.claims.exp now))
  else if now + x.maxLifetime < d.claims.exp then .error .tooLongLived
  else if d.claims.nbf.any (fun b => (now : Int) + skew < b.ceil) then
    .error (.time (.notYetValid 0 now))
  else .ok d.claims

end Legacy

/-- **The new decision refines the old one, widened by the leeway.** Every
assertion accepted now was accepted by the earlier check with its
`exp` and `nbf` rules widened by `timePolicy`'s leeway. Exactly where they
differ: **narrower** — an `iat` more than the leeway in the future, a
malformed or duplicated time claim; **wider, by the leeway** — up to 60 s past
`exp` and 60 s before `nbf` (the `skew`; why: the module docstring); **wider,
by RFC 7515 §4.1.9** — a `typ` naming an accepted media type in another case
(`Client-Authentication+JWT`, `jwt`; T13), outside `htyp`; **wider, by
design** — a fractional `exp`/`nbf`/`iat` is read where `asNat?`
refused it (a reader difference, outside this decision-level statement; the
resource server's `Oauth.AccessToken.refines_legacy` states the reader half
for the same `Jose.readTimeClaims`). -/
theorem refines_legacy {x : Expected} {d : Decoded} {now : Nat} {c : AssertionClaims}
    (h : validate x d now = .ok c) (htyp : ∀ t, d.typ = some t → t ∈ Legacy.acceptedTyps) :
    Legacy.validateWith timePolicy.leeway.seconds audienceSole x d now = .ok c := by
  obtain ⟨ha, -, hc, -⟩ := validate_ok h
  subst hc
  have hn : d.claims.nbf.any (fun b => (now : Int) + timePolicy.leeway.seconds < b.ceil) = false := by
    cases hb : d.claims.nbf with
    | none => rfl
    | some b =>
      have := ha.started b hb
      simp only [Option.any_some, decide_eq_false_iff_not, Int.not_lt]
      omega
  have htyp : d.typ.any (· ∉ Legacy.acceptedTyps) = false := by
    cases hty : d.typ with
    | none => rfl
    | some t => simpa using htyp t hty
  have hf := ha.fresh
  have hb := ha.bounded
  have c5 : ¬ (d.claims.exp + timePolicy.leeway.seconds ≤ now) := by omega
  have c6 : ¬ (now + x.maxLifetime < d.claims.exp) := by omega
  simp only [Legacy.validateWith, htyp, hn, Bool.false_eq_true, ↓reduceIte, ha.iss, ha.sub, ne_eq,
    not_true_eq_false, audienceSole, ha.aud, beq_self_eq_true, c5, c6, Bool.true_eq_false]

/-! ## The Specs -/

def sampleExpected : Expected := ⟨"https://as.example", "client-1", 300⟩

/-- An assertion as an audience-injecting server would harvest it: our issuer
AND theirs in `aud`. -/
def sampleDecoded (aud : List String) : Decoded :=
  ⟨some explicitTyp, ⟨"client-1", "client-1", aud, 100, "j-1", none, none⟩⟩

/-- **RFC 7523's original audience reading**: `aud` *contains* a value that
identifies this server. Every JWT library's "audience check" is this. -/
def audienceContains : AudienceCheck := fun x aud => aud.contains x.issuer

/-- **RFC 10070's audience rule, with teeth.** The counter is the check RFC
7523 §3 item 3 permitted and RFC 10070 withdrew: it accepts an assertion
whose `aud` names this server among others — the audience-injection replay. -/
def audienceSpec : Formality.Spec AudienceCheck where
  prop a := ∀ decode x tok now c, verifyWith a decode x tok now = .ok c → c.aud = [x.issuer]
  impl := audienceSole
  satisfies := fun _ _ _ _ _ h => (verifyWith_ok h).1.aud
  counter := audienceContains
  rejects := by
    intro h
    have := h (fun _ => .ok (sampleDecoded ["https://evil.example", "https://as.example"])) sampleExpected "t" 0
      (sampleDecoded ["https://evil.example", "https://as.example"]).claims (by rfl)
    revert this; decide

/-- An assertion from someone else, about this client. -/
def foreignIssDecoded : Decoded :=
  ⟨none, ⟨"someone-else", "client-1", ["https://as.example"], 100, "j", none, none⟩⟩

/-- An assertion valid for 100 000 s. -/
def longLivedDecoded : Decoded :=
  ⟨none, ⟨"client-1", "client-1", ["https://as.example"], 100000, "j", none, none⟩⟩

/-- An assertion that expires at 100: checked at 101, inside the leeway. -/
def expiringDecoded : Decoded :=
  ⟨none, ⟨"client-1", "client-1", ["https://as.example"], 100, "j", none, none⟩⟩

/-- A policy that checks `sub` but not `iss` — the half-check OIDC Core §9's
two separate MUSTs exist to rule out. -/
def validateNoIss (x : Expected) (d : Decoded) (now : Nat) : Except AssertionError AssertionClaims :=
  validate x { d with claims := { d.claims with iss := x.clientId } } now

/-- **`iss` is the client, with teeth.** -/
def issuerSpec : Formality.Spec (Expected → Decoded → Nat → Except AssertionError AssertionClaims) where
  prop v := ∀ x d now c, v x d now = .ok c → d.claims.iss = x.clientId
  impl := validate
  satisfies := fun _ d _ _ h => by rw [(validate_ok h).2.2.1]; exact (validate_ok h).1.iss
  counter := validateNoIss
  rejects := by
    intro h
    have := h sampleExpected foreignIssDecoded 0
      { foreignIssDecoded.claims with iss := "client-1" } (by rfl)
    revert this; decide

/-- A policy with no ceiling on `exp`: an assertion valid for a year must be
remembered for a year, or replayable after it is forgotten. -/
def validateUnbounded (x : Expected) (d : Decoded) (now : Nat) : Except AssertionError AssertionClaims :=
  validate { x with maxLifetime := d.claims.exp } d now

/-- **`exp` is bounded, with teeth.** -/
def lifetimeSpec : Formality.Spec (Expected → Decoded → Nat → Except AssertionError AssertionClaims) where
  prop v := ∀ x d now c, v x d now = .ok c → c.exp ≤ now + x.maxLifetime
  impl := validate
  satisfies := fun _ _ _ _ h => (validate_ok h).1.bounded
  counter := validateUnbounded
  rejects := by
    intro h
    have := h sampleExpected longLivedDecoded 0 longLivedDecoded.claims (by rfl)
    revert this; decide


/-- **The replay store's horizon, with teeth.** The property: an accepted
assertion is accepted only before the instant the store may forget its `jti`.
The counter keeps it until `exp` — what an authorization server would store
if the check had no leeway: with the shared
window's 60 s, an assertion is still accepted at `exp + 1`, after a store
keyed on `exp` forgot it, and replays. -/
def replayHorizonSpec : Formality.Spec (AssertionClaims → Nat) where
  prop horizon := ∀ x d now c, validate x d now = .ok c → now < horizon c
  impl := AssertionClaims.replayHorizon
  satisfies := fun _ _ _ _ h => accepted_before_replayHorizon h
  counter := AssertionClaims.exp
  rejects := by
    intro h
    have := h sampleExpected expiringDecoded 101 expiringDecoded.claims (by rfl)
    revert this; decide

end Oauth.ClientAssertion
