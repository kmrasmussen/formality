-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.HeaderJwk
public import Jose.Rfc.Rfc7515.Core
public import Jose.Rfc.Rfc7638
public import Oauth.TypHeader
public import Rfc3986.Normalize
public import Crypto.Sha256
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A server checking DPoP proofs links no libLean at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc9449` — checking a DPoP proof (RFC 9449 §4.3)

RFC 9449, *OAuth 2.0 Demonstrating Proof of Possession (DPoP)*: a client
holds a key pair, sends with each request a **DPoP proof** — a JWT signed by
the private key, carrying the public key in its header and naming the request
it was made for — and the authorization server binds the access token it
issues to that key's JWK thumbprint (`cnf.jkt`, §6.1). A stolen access token is
then useless without the key: OAuth 2.1 §1.4.3's sender-constrained tokens,
RFC 9700 §2.2.1's "SHOULD use mechanisms for sender-constraining access
tokens".

This module is the **check of one proof**, pure and total, and its
certificate. It does not wire DPoP into the authorization server (`cnf.jkt` at
`/token`, `dpop_signing_alg_values_supported`, `DPoP-Nonce`: W1, W3, W4); the
resource server's half — the comparison with `cnf` — is
`Oauth.Rfc9449.Resource`, and `VerifiedDPoP.jkt` is what it
compares.

## §4.3, step by step, and where each is decided

| §4.3 | rule | here |
|---|---|---|
| 1 | not more than one `DPoP` header | the route's (the framework's typed header reads): this module takes one proof string |
| 2 | a single well-formed JWT | `Jose.parseJwt` (three segments, JSON objects, no duplicate member, no `crit`) |
| 3 | the required claims (§4.2) | `readProofClaims`: `jti`, `htm`, `htu` strings, `iat` a NumericDate |
| 4 | `typ` is `dpop+jwt` | `checkTyp`, through RFC 7515 §4.1.9's media-type reading (`Oauth.TypHeader`) |
| 5 | `alg` asymmetric, not `none`, allowed by policy | `Jose.verifyWithHeaderJwk` with `Policy.algs`; `Jose.Alg` has no `none` and no MAC |
| 6 | the signature verifies under `jwk` | `Jose.verifyWithHeaderJwk` (OpenSSL, formality-crypto) |
| 7 | `jwk` holds no private key | `Jose.readHeaderJwk` (`JsonValue.hasPrivateMember`) |
| 8 | `htm` is the request's method | `checkHtm` |
| 9 | `htu` is the request's URI, query and fragment ignored | `checkHtu`, under §4.3's SHOULD: RFC 3986 §6.2.2 and §6.2.3 normalisation of both sides |
| 10 | `nonce` matches a server-provided nonce | `checkNonce`, under `Policy.nonce` |
| 11 | created within an acceptable window | `checkIat`, `now` a parameter |
| 12 | `ath` is the hash of the presented access token | `checkAth` |
| 12 | the proof's key is the token's | **not here**: `Oauth.Rfc9449.Resource` compares `VerifiedDPoP.jkt` with the token's `cnf.jkt` (`DPoPAccess.bound`) |
| §11.1 | a proof is used once | `ReplayLog`, a pure model of the server's `jti` store |

## Decisions (declared)

* **An `htu` with a query or fragment is refused.** §4.2 defines the claim as
  the target URI "without query and fragment parts"; a claim holding one is
  not that. Comparing it after stripping them would accept what no
  conforming client sends. Correctness by §4.2's definition; it costs no
  conforming peer.
* **The proof's age is bounded by type**: `ProofWindow.maxAge ≤ 300` s
  (§11.1: "preferably only for a relatively brief period on the order of
  seconds or minutes"); a future `iat` is tolerated by a `Jose.Leeway` (≤ 60 s
  by type, §11.1's MAY). A Formality strengthening on the *configuration*,
  not on what a client may send.
* **`jti` at most 256 characters** (§11.1: "should reject DPoP proof JWTs with
  unnecessarily large jti values"). 96 bits of base64url is 16; a UUID is 36.
* **`jti` is remembered per target URI** (§11.1: "In the context of the
  target URI"), until the proof could no longer be accepted on age.
-/

namespace Oauth.DPoP

open Jose

/-! ## The request a proof arrives with -/

/-- **`ath` for an access token** (§4.2): "the result of a base64url encoding
… the SHA-256 … hash of the ASCII encoding of the associated access token's
value". An access token is `token68` (§7.1), ASCII, so its UTF-8 octets are
its ASCII octets. SHA-256 is the host's `Crypto.Sha256.Backend`. -/
def athOf [Crypto.Sha256.Backend] (accessToken : String) : String :=
  Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash accessToken.toUTF8)

/-- **`ath` is §4.2's formula** over FIPS 180-4's SHA-256, whatever the backend. -/
theorem athOf_spec [Crypto.Sha256.Backend] (accessToken : String) :
    athOf accessToken
      = Rfc4648.encodeString .base64urlUnpadded (Crypto.Prim.sha256Spec accessToken.toUTF8) := by
  simp [athOf]

/-- **What the server knows of the request a proof was sent with.** The
values the server itself determined — never read from the proof.

**The access token is held as its hash, never as itself** .
`VerifiedDPoP p r` is indexed by the request, so a
certificate handed to a resource server's handler carries `r`; had `r` held
the token, the handler could read the bound token out of the certificate —
the token passthrough `Oauth.AccessToken.VerifiedAccess` was built to make
unrepresentable (MCP: "MUST NOT pass through the token"). The check needs
only the hash (§4.3 step 12 compares `ath` with it), so the hash is what the
request carries; `Request.presenting` is the one place it is computed. -/
structure Request where
  /-- The request method, as received (RFC 9110 §9.1: case-sensitive). -/
  method : String
  /-- The target URI (RFC 9110 §7.1), as the server reconstructs it from its
      own configuration and the request line. Its query, if any, is ignored
      (§4.3 step 9). -/
  target : Rfc3986.AbsoluteUri
  /-- `athOf` of the access token presented with the proof (`Authorization:
      DPoP …`, §7.1), or `none` — at the token endpoint, a proof comes without
      one. -/
  ath : Option String

/-- **A request presenting an access token** (§7): its `ath` is the token's
hash. What a resource server builds. -/
def Request.presenting [Crypto.Sha256.Backend] (method : String) (target : Rfc3986.AbsoluteUri) (accessToken : String) : Request :=
  { method, target, ath := some (athOf accessToken) }

/-- **A request presenting no access token** — the token endpoint's (§5). -/
def Request.withoutToken (method : String) (target : Rfc3986.AbsoluteUri) : Request :=
  { method, target, ath := none }

/-! ## The policy -/

/-- The longest a proof is accepted after its `iat`, in seconds: five minutes. -/
abbrev maxAgeBound : Nat := 300

/-- **How old a proof may be, and how far in the future** (§11.1). -/
structure ProofWindow where
  /-- Seconds after `iat` a proof is still accepted. -/
  maxAge : Nat
  /-- "on the order of seconds or minutes", made a bound. -/
  maxAge_le : maxAge ≤ maxAgeBound := by decide
  /-- Seconds a future `iat` is tolerated (clock skew; §11.1's MAY). -/
  leeway : Jose.Leeway := Jose.Leeway.zero

/-- **Whether the server requires a nonce** (§8, §9, §11.3). -/
inductive NonceRule where
  /-- The server has provided no nonce: a `nonce` claim is ignored. -/
  | notRequired
  /-- The server has provided nonces to this client, and these are the ones
      it still accepts (its "window of recent nonces", §8). A proof without
      a `nonce` claim, or with another, is refused (§11.3: "A server MUST
      NOT accept any DPoP proofs without the nonce claim when a DPoP nonce
      has been provided to the client"). -/
  | required (recent : List String)

/-- **A server's DPoP policy.** -/
structure Policy where
  /-- The JWS algorithms accepted for proofs (§4.3 step 5: "acceptable per
      local policy"); `Jose.Alg` holds only asymmetric ones. -/
  algs : List Jose.Alg
  window : ProofWindow
  nonce : NonceRule := .notRequired

/-- The longest `jti` accepted, in characters (§11.1). -/
abbrev maxJtiLength : Nat := 256

/-! ## Why a proof is refused -/

/-- **Why a DPoP proof was refused.** Carries no token content: a constant
claim name at most. -/
inductive DPoPError where
  /-- §4.3 step 2: not a well-formed JWT. -/
  | malformed (e : Jose.JwtParseError)
  /-- §4.3 steps 5–7: the algorithm, the `jwk`, or the signature. -/
  | signature (e : Jose.HeaderJwsError)
  /-- §4.3 step 4: `typ` is not `dpop+jwt`. -/
  | typ
  /-- §4.3 step 3: a required claim is absent. -/
  | missingClaim (name : String)
  /-- A claim this module reads has the wrong JSON type. -/
  | malformedClaim (name : String)
  /-- §11.1: an unnecessarily large `jti`. -/
  | jtiTooLong
  /-- §4.3 step 8. -/
  | htm
  /-- §4.3 step 9: `htu` is not a URI. -/
  | htuNotUri
  /-- §4.2: `htu` carries a query or a fragment. -/
  | htuQueryOrFragment
  /-- §4.3 step 9: `htu` is not the request's URI. -/
  | htu
  /-- §4.3 step 11: created too long ago. -/
  | iatTooOld
  /-- §4.3 step 11: created in the future, beyond the leeway. -/
  | iatInFuture
  /-- §4.2, §7: an access token was presented and the proof has no `ath`. -/
  | athMissing
  /-- §4.3 step 12: `ath` is not the hash of the presented access token. -/
  | ath
  /-- §4.3 step 10, §11.3: the server requires a nonce and the proof has none,
      or another. -/
  | nonce
  /-- §11.1: this proof was accepted before. -/
  | replayed
  deriving Repr, DecidableEq, Inhabited

/-- The error code a server answers with: `use_dpop_nonce` for a nonce the
client must fetch (§8, §9), `invalid_dpop_proof` for everything else (§5,
§7.1). -/
def DPoPError.code : DPoPError → String
  | .nonce => "use_dpop_nonce"
  | _ => "invalid_dpop_proof"

def DPoPError.toString : DPoPError → String
  | .malformed e => s!"DPoP proof is not a JWT: {e}"
  | .signature e => s!"DPoP proof signature: {e}"
  | .typ => "DPoP proof typ is not dpop+jwt"
  | .missingClaim n => s!"DPoP proof lacks the {n} claim"
  | .malformedClaim n => s!"DPoP proof's {n} claim has the wrong type"
  | .jtiTooLong => "DPoP proof jti is too long"
  | .htm => "DPoP proof htm is not the request method"
  | .htuNotUri => "DPoP proof htu is not a URI"
  | .htuQueryOrFragment => "DPoP proof htu carries a query or a fragment"
  | .htu => "DPoP proof htu is not the request URI"
  | .iatTooOld => "DPoP proof is too old"
  | .iatInFuture => "DPoP proof iat is in the future"
  | .athMissing => "DPoP proof lacks ath for the presented access token"
  | .ath => "DPoP proof ath is not the hash of the presented access token"
  | .nonce => "DPoP proof lacks the required nonce"
  | .replayed => "DPoP proof was used before"

instance : ToString DPoPError := ⟨DPoPError.toString⟩

/-! ## The claims (§4.2) -/

/-- **The claims of a DPoP proof this module reads** (§4.2). -/
structure ProofClaims where
  jti : String
  htm : String
  htu : String
  iat : Jose.NumericDate
  ath : Option String
  nonce : Option String
  deriving Repr, DecidableEq

/-- A required string claim. -/
def requiredString (claims : JsonValue) (name : String) : Except DPoPError String :=
  match claims.lookup name with
  | none => .error (.missingClaim name)
  | some (.str s) => .ok s
  | some _ => .error (.malformedClaim name)

/-- An optional string claim: absent is `none`, any other JSON type refused. -/
def optionalString (claims : JsonValue) (name : String) : Except DPoPError (Option String) :=
  match claims.lookup name with
  | none => .ok none
  | some (.str s) => .ok (some s)
  | some _ => .error (.malformedClaim name)

/-- A required NumericDate claim (RFC 7519 §2: a JSON number, held exactly). -/
def requiredDate (claims : JsonValue) (name : String) : Except DPoPError Jose.NumericDate :=
  match claims.lookup name with
  | none => .error (.missingClaim name)
  | some v => match v.asNumericDate? with
    | some d => .ok d
    | none => .error (.malformedClaim name)

/-- **Read the claims §4.2 defines** (§4.3 step 3). The claims set's names are
distinct (`Jose.parseJwt` refused a repeat), so first-wins `lookup` is the
lexically-last reading too (`Jose.Theory.lookup_eq_lookupLast`). Every other
claim is ignored (RFC 7519 §4; §4.2: "A DPoP proof MAY contain other JOSE
Header Parameters or claims"). -/
def readProofClaims (claims : JsonValue) : Except DPoPError ProofClaims := do
  let jti ← requiredString claims "jti"
  let htm ← requiredString claims "htm"
  let htu ← requiredString claims "htu"
  let iat ← requiredDate claims "iat"
  let ath ← optionalString claims "ath"
  let nonce ← optionalString claims "nonce"
  return { jti, htm, htu, iat, ath, nonce }

/-! ## The checks, one function each -/

/-- §4.3 step 4: `typ` is the media type `application/dpop+jwt` (§4.2; RFC
7515 §4.1.9: case-insensitive, `application/` implied). -/
def checkTyp (h : JoseHeader) : Except DPoPError Unit :=
  if TypHeader.is "dpop+jwt" h.typ then .ok () else .error .typ

/-- §11.1: not an unnecessarily large `jti`. -/
def checkJti (c : ProofClaims) : Except DPoPError Unit :=
  if c.jti.length ≤ maxJtiLength then .ok () else .error .jtiTooLong

/-- §4.3 step 8: "The htm claim matches the HTTP method of the current
request" — exactly: a method is case-sensitive (RFC 9110 §9.1). -/
def checkHtm (r : Request) (c : ProofClaims) : Except DPoPError Unit :=
  if c.htm = r.method then .ok () else .error .htm

/-- The default port of `http` and `https` (RFC 9110 §4.2.1, §4.2.2), for RFC
3986 §6.2.3's scheme-based normalisation. -/
def httpDefaultPort (scheme : String) : Option Nat :=
  if scheme = "http" then some 80 else if scheme = "https" then some 443 else none

/-- **The comparison key of an HTTP URI** for §4.3 step 9: its query and
fragment dropped, then RFC 3986 §6.2.2 (case, percent-encoding, dot-segments)
and §6.2.3 (default port, empty path) normalisation — §4.3's "servers SHOULD
employ syntax-based normalization … and scheme-based normalization … before
comparing the htu claim", taken. -/
def htuKey (c : Rfc3986.Components) : Rfc3986.Components :=
  ({ c with query := none, fragment := none } : Rfc3986.Components).normalize.schemeNormal httpDefaultPort

/-- **Read an `htu` claim** (§4.2: "The HTTP target URI … without query and
fragment parts"): a URI (RFC 3986 §3), with neither. -/
def readHtu (s : String) : Except DPoPError Rfc3986.Components :=
  match Rfc3986.Uri.parse? s with
  | none => .error .htuNotUri
  | some u =>
    if u.toComponents.query.isSome || u.toComponents.fragment.isSome then .error .htuQueryOrFragment
    else .ok u.toComponents

/-- §4.3 step 9: the `htu` claim is the request's URI, query and fragment
ignored, compared after normalisation. -/
def checkHtu (r : Request) (c : ProofClaims) : Except DPoPError Unit := do
  let u ← readHtu c.htu
  if htuKey u = htuKey r.target.toComponents then .ok () else .error .htu

/-- **§4.3 step 11**: `iat` within the window — not more than `maxAge` seconds
ago, not more than `leeway` ahead. `iat` is held exactly (a NumericDate may be
fractional); the age bound reads it rounded down and the future bound rounded
up, as `Jose.checkTime` does, so neither direction is widened by a fraction
(`now` is whole seconds). -/
def checkIat (w : ProofWindow) (now : Nat) (c : ProofClaims) : Except DPoPError Unit :=
  if (now : Int) > c.iat.floor + w.maxAge then .error .iatTooOld
  else if c.iat.ceil > (now : Int) + w.leeway.seconds then .error .iatInFuture
  else .ok ()

/-- **§4.3 step 12, first half**: when an access token is presented, the
proof carries `ath` and it is that token's hash (§4.2: "MUST also contain";
§7: "The DPoP proof MUST include the ath claim with a valid hash of the
associated access token") — `r.ath`, which `Request.presenting` computed.
With no token, `ath` is not read. -/
def checkAth (r : Request) (c : ProofClaims) : Except DPoPError Unit :=
  match r.ath with
  | none => .ok ()
  | some h =>
    match c.ath with
    | none => .error .athMissing
    | some a => if a = h then .ok () else .error .ath

/-- **§4.3 step 10, §11.3**: when the server requires a nonce, the proof
carries one it accepts; otherwise `nonce` is not read. -/
def checkNonce (rule : NonceRule) (c : ProofClaims) : Except DPoPError Unit :=
  match rule with
  | .notRequired => .ok ()
  | .required recent =>
    match c.nonce with
    | some n => if n ∈ recent then .ok () else .error .nonce
    | none => .error .nonce

/-! ## The replay store (§11.1), as a pure model -/

/-- What a seen proof is remembered by: the normalised target and its `jti`
(§11.1: "In the context of the target URI, servers can store the jti value of
each DPoP proof"). -/
structure ReplayKey where
  target : Rfc3986.Components
  jti : String
  deriving DecidableEq, Repr

/-- **The server's record of accepted proofs**: each key with the last second
its proof could be accepted (`iat` rounded down plus `maxAge`). A model with a
pure interface — `seen` and `record` — that a persistent store (a table with a
unique key, an atomic insert) is to implement; that it does is the store's
obligation, not a theorem here. -/
structure ReplayLog where
  entries : List (ReplayKey × Int) := []
  deriving Repr

/-- Has a proof with this key been accepted, and could it still be? -/
def ReplayLog.seen (log : ReplayLog) (k : ReplayKey) (now : Nat) : Bool :=
  log.entries.any fun (k', e) => k' == k && decide ((now : Int) ≤ e)

/-- Remember `k` until `expiry`, and forget every entry that has expired at
`now` (§11.1: "for the time window in which the respective DPoP proof JWT
would be accepted"). -/
def ReplayLog.record (log : ReplayLog) (k : ReplayKey) (expiry : Int) (now : Nat) : ReplayLog :=
  ⟨(k, expiry) :: log.entries.filter fun (_, e) => decide ((now : Int) ≤ e)⟩

/-- **§11.1**: the proof has not been accepted before. -/
def checkUnseen (log : ReplayLog) (k : ReplayKey) (now : Nat) : Except DPoPError Unit :=
  if log.seen k now then .error .replayed else .ok ()

/-- The key a proof is remembered by. -/
def replayKey (r : Request) (c : ProofClaims) : ReplayKey :=
  ⟨htuKey r.target.toComponents, c.jti⟩

/-- The last second a proof could be accepted on age. -/
def acceptableUntil (w : ProofWindow) (c : ProofClaims) : Int := c.iat.floor + w.maxAge

/-! ## The check -/

/-- **Every DPoP rule over a signature-checked proof's header and claims**,
then the replay check, then the record (§4.3 steps 3, 4, 8–12; §11.1). -/
def checkClaims (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (h : JoseHeader)
    (claims : JsonValue) : Except DPoPError (ProofClaims × ReplayLog) := do
  checkTyp h
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtu r c
  checkIat p.window now c
  checkAth r c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)

/-- **Check a DPoP proof** (§4.3): parse it, verify it under the key its
header carries with an allowed algorithm, apply every claim rule, and record
it. Returns the key, the claims and the replay log after recording.

This is the *specification* (noncomputable): the signature step is
`Jose.verifyWithHeaderJwkSpec`, over formality-crypto's uninterpreted
`VerificationKey.verify`. `verifyProofBy` is what a program runs. -/
noncomputable def verifyProofSpec (p : Policy) (r : Request) (now : Nat) (log : ReplayLog)
    (proof : String) : Except DPoPError (VerificationKey × ProofClaims × ReplayLog) := do
  let jwt ← (Jose.parseJwt proof).mapError .malformed
  let key ← (Jose.verifyWithHeaderJwkSpec p.algs jwt).mapError .signature
  let (c, log') ← checkClaims p r now log jwt.header jwt.payloadJson
  return (key, c, log')

/-- **The same check with a crypto host answering the signature** — the mint's
step. `verifyProofBy_eq` says its outcome is `verifyProofSpec`'s. -/
def verifyProofBy (check : Jose.SigCheck Id) (p : Policy) (r : Request) (now : Nat)
    (log : ReplayLog) (proof : String) :
    Except DPoPError (VerificationKey × ProofClaims × ReplayLog) := do
  let jwt ← (Jose.parseJwt proof).mapError .malformed
  let key ← (Jose.verifyWithHeaderJwkBy check p.algs jwt).mapError .signature
  let (c, log') ← checkClaims p r now log jwt.header jwt.payloadJson
  return (key, c, log')

/-- **A host's answer is the specification's outcome**: `verifyWithHeaderJwkBy_eq`. -/
theorem verifyProofBy_eq (check : Jose.SigCheck Id) (p : Policy) (r : Request) (now : Nat)
    (log : ReplayLog) (proof : String) :
    verifyProofBy check p r now log proof = verifyProofSpec p r now log proof := by
  simp only [verifyProofBy, verifyProofSpec, Jose.verifyWithHeaderJwkBy_eq]

/-! ## The certificate -/

/--
**A DPoP proof that passed every check of RFC 9449 §4.3 for the request `r`
under the policy `p`.**

The `Principal` pattern, as `Jose.VerifiedJwt`: the policy and the request are
indices, so the type says *which* request the proof was checked for; the
constructor is private; `#mints Oauth.DPoP.VerifiedDPoP` in `Oauth.All` pins
`Oauth.DPoP.verify` as the only mint; and `certified` is the check's own
verdict, which for a real proof only running it can supply (the signature is
OpenSSL's, behind an `@[extern]`).

`jkt` is the key's RFC 7638 thumbprint — what an access token's `cnf.jkt` is
compared with. `after` is the replay log with this proof recorded: a caller
that keeps checking against `before` has thrown the record away, and
`VerifiedDPoP.replay` says what keeping it buys.

`certified` names `verifyProofSpec`, the *specification*; `verifyBy` takes a
`Jose.SigCheck` and `verifyProofBy_eq` proves its outcome is the
specification's. The native `verify` (`Jose.opensslCheck`) is
the OpenSSL host package's, as is `verifyProof`.

What it does **not** mean: that the presenter is anyone in particular — a
proof shows possession of the key it carries, nothing else (§4: "not an
authentication or access control mechanism") — nor that an access token is
bound to that key (§4.3 step 12's second half is the resource server's).
-/
structure VerifiedDPoP (p : Policy) (r : Request) where
  private mk ::
  /-- The proof, as received. -/
  proof : String
  /-- When it was checked (seconds). -/
  checkedAt : Nat
  /-- The replay log it was checked against. -/
  before : ReplayLog
  /-- The key from its header, which its signature verified under. -/
  key : VerificationKey
  /-- Its claims. -/
  claims : ProofClaims
  /-- The replay log with it recorded. -/
  after : ReplayLog
  /-- …and the check's own verdict. -/
  certified : verifyProofSpec p r checkedAt before proof = .ok (key, claims, after)

/-- **The JWK SHA-256 thumbprint of the proof's key** (RFC 7638; RFC 9449
§6.1's `jkt`). -/
def VerifiedDPoP.jkt [Crypto.Sha256.Backend] {p : Policy} {r : Request} (v : VerifiedDPoP p r) : Jose.JwkThumbprint :=
  v.key.thumbprint

/-- **Check a proof into the certificate.** The only mint of `VerifiedDPoP`;
pinned by `#mints` in `Oauth.All`. -/
@[no_expose] def verifyBy (check : Jose.SigCheck Id) (p : Policy) (r : Request) (now : Nat)
    (log : ReplayLog) (proof : String) : Except DPoPError (VerifiedDPoP p r) :=
  match h : verifyProofBy check p r now log proof with
  | .ok (k, c, l) => .ok ⟨proof, now, log, k, c, l, by rw [← verifyProofBy_eq]; exact h⟩
  | .error e => .error e

/-- **A refusal is `verifyProofBy`'s** — the mint's only error branch. -/
theorem verifyBy_error {check : Jose.SigCheck Id} {p : Policy} {r : Request} {now : Nat}
    {log : ReplayLog} {proof : String} {e : DPoPError}
    (h : verifyBy check p r now log proof = .error e) :
    verifyProofBy check p r now log proof = .error e := by
  unfold verifyBy at h
  split at h
  · cases h
  · rename_i e' he
    cases h
    exact he

/-- **The certificate is the proof asked about, checked when and against what
it was asked.** -/
theorem verifyBy_ok {check : Jose.SigCheck Id} {p : Policy} {r : Request} {now : Nat}
    {log : ReplayLog} {proof : String} {v : VerifiedDPoP p r}
    (h : verifyBy check p r now log proof = .ok v) :
    v.proof = proof ∧ v.checkedAt = now ∧ v.before = log := by
  unfold verifyBy at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

end Oauth.DPoP
