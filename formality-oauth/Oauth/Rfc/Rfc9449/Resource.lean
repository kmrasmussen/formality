-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Theory
public import Oauth.Rfc.Rfc9068.Core
public import Oauth.SenderConstraint
public import Oauth.AsKeys
public import Oauth.Rfc.Rfc6750
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A resource server admitting DPoP links no libLean at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.DPoP.Resource` — a resource server's half of RFC 9449 (§6, §7)

`Oauth.Rfc9449` checks one proof. This module is what a **resource server**
does with it, given the access token presented beside it : the protocol decision, pure, and its certificate. The route
plumbing — the `Authorization` scheme, the `DPoP` header, the challenge as a
response, the replay store — is formality-oauth-rs's (`Oauth.ResourceServer.DPoP`).

| RFC 9449 | rule | here |
|---|---|---|
| §7.2 | a DPoP-bound token received as a bearer token is refused | `bearerWith`, `VerifiedAccess.verifyBearer` (`downgradeSpec`) |
| §7.1 | for a bound token: a proof checked per §4.3 … | `boundWith`, over `Oauth.DPoP.verifyProof` |
| §7, §4.3 step 12 | … with `ath` the presented token's hash | the proof is checked for `Request.presenting m u tok` (`athBindingSpec`) |
| §7.1, §6 | … under the key the token is bound to | `cnf = some jkt` (`keyBindingSpec`) |
| §7.1 | "MUST NOT grant access … unless all checks are successful" | `DPoPAccess`: one certificate holding all of them |
| §7.1 | the `DPoP` challenge, `algs`, `error` | `DPoPChallenge` |

## A token presented under `DPoP` that is bound to nothing

§7.1 says what a server checks "for such an access token" — a DPoP-bound
one — and the last check is "that the public key of the DPoP proof matches
the public key to which the access token is bound". A token with no `cnf` is
bound to no key, so that check cannot succeed, and §7.1's "MUST NOT grant
access … unless all checks are successful" refuses it: `unbound`, answered
`invalid_token` (Figure 16's "Invalid DPoP key binding"). Read as
correctness, not as a strengthening: the other reading — admit an unbound
token under `DPoP` because its proof verifies — would let a client present
any bearer token as if it were sender-constrained, and a resource server
that logs or authorizes by scheme would believe it.

## DPoP as a sender constraint

The decisions are no longer written here: `bearerWith` is
`Oauth.SenderConstraint.unconstrained` and `boundWith` is
`senderConstraint.constrained`, the generic rules (SC-1 – SC-4) at DPoP's
instance — binding `JwkThumbprint` under `Cnf.jkt`, the request line as
what the server knows, the replay log as state, the proof string as evidence,
scheme and `token_type` `DPoP`. What stays DPoP's own is SC-5: `liftCheck`
runs the proof check for `Request.presenting m u tok`, so §4.3 step 12's `ath`
is the presented token's hash (`athBindingSpec`). Every theorem this module
had is kept with its statement; `Oauth.Rfc9449.Legacy` holds the decisions as
they were written before, and proves the new ones the same functions.

## Why the decision takes its checks as parameters

`boundWith` and `bearerWith` take the token check and the proof check as
functions, as `Oauth.AccessToken.verifyWith` takes its decode stage: the
Specs quantify over every check, so their counters are refuted on witnesses
the kernel evaluates (no RSA, no ECDSA, no SHA-256), and the property holds
of the decision's OUTPUT, not of a helper. `DPoPAccess.verify` and
`VerifiedAccess.verifyBearer` are the real instances, and `verify_eq` /
`verifyBearer_eq` say they decide exactly as the Spec'd functions do.
-/

namespace Oauth.DPoP

open Jose Oauth.AccessToken

/-! ## DPoP, the sender constraint -/

/-- **What the server knows of a request before reading its proof** (§4.3
steps 8, 9): the method and the target URI, both its own — never read from
the proof. With the presented token's hash it is the `Request` a proof is
checked for (`liftCheck`). -/
structure RequestLine where
  method : String
  target : Rfc3986.AbsoluteUri

/-- **RFC 9449 as a sender constraint**: bound under `jkt` (§6.1), the
request line as the view, the replay log as state (§11.1), the proof JWT as
evidence, refused with `DPoPError`; presented under the `DPoP` scheme (§7.1)
and issued as `token_type` `DPoP` (§5). -/
abbrev senderConstraint : SenderConstraint where
  Binding := JwkThumbprint
  method := Cnf.jkt
  View := RequestLine
  State := ReplayLog
  Evidence := String
  Error := DPoPError
  scheme := "DPoP"
  tokenType := "DPoP"

/-! ## §7.2: a bound token is never a bearer token -/

/-- A token check: the access token's string and the instant, to its claims
(`verifyAccessToken jwks x` in a server). -/
abbrev TokenCheck := SenderConstraint.TokenCheck JwkThumbprint

/-- **A bearer token, checked** (RFC 6750 §2.1 under RFC 9449 §7.2): the
token check, then **a token carrying `cnf` is refused** — SC-1,
`SenderConstraint.unconstrained`. -/
def bearerWith (check : TokenCheck) (tok : String) (now : Nat) : Except AccessTokenError AccessClaims :=
  SenderConstraint.unconstrained check tok now

/-- **What `bearerWith` admits**: the token check's verdict, unbound. -/
theorem bearerWith_ok {check : TokenCheck} {tok : String} {now : Nat} {c : AccessClaims}
    (h : bearerWith check tok now = .ok c) : check tok now = .ok c ∧ c.cnf = none :=
  SenderConstraint.unconstrained_ok h

/-- **…and it admits every unbound token the check accepts.** -/
theorem bearerWith_unbound {check : TokenCheck} {tok : String} {now : Nat} {c : AccessClaims}
    (h : check tok now = .ok c) (hn : c.cnf = none) : bearerWith check tok now = .ok c :=
  SenderConstraint.unconstrained_unbound h hn

/-- **A bound token is refused as a bearer token**, `boundToKey`. -/
theorem bearerWith_bound {check : TokenCheck} {tok : String} {now : Nat} {c : AccessClaims}
    {k : JwkThumbprint} (h : check tok now = .ok c) (hk : c.cnf = some k) :
    bearerWith check tok now = .error .boundToKey :=
  SenderConstraint.unconstrained_bound h hk

/-! ## §7.1: a bound token, with its proof -/

/-- A proof check: the request the server reconstructed, the instant, the
replay log and the proof, to the proof key's thumbprint and the log with the
proof recorded (`proofCheck p` in a server). -/
abbrev ProofCheck := Request → Nat → ReplayLog → String → Except DPoPError (JwkThumbprint × ReplayLog)

/-- **The proof check, as the constraint's check** (SC-5, §7, §4.3 step 12):
run for the request **presenting the token**, so the proof's `ath` must be
that token's hash. The one place DPoP binds its evidence to the token. -/
def liftCheck [Crypto.Sha256.Backend] (pc : ProofCheck) : senderConstraint.Check :=
  fun v tok now log proof => pc (.presenting v.method v.target tok) now log proof

/-- **The proof check** (§4.3, the specification): its key's RFC 7638
thumbprint and the log after. A host supplies the signature through
`Oauth.DPoP.verifyProofBy`; the outcome is this (`verifyProofBy_eq`). The
host's `proofCheck` is this over `verifyProof`, and is what a server runs. -/
noncomputable def proofCheckSpec [Crypto.Sha256.Backend] (p : Policy) : ProofCheck := fun r now log proof =>
  (verifyProofSpec p r now log proof).map fun (k, _, l) => (k.thumbprint, l)

/-- **DPoP's instance of the generic certificate**: an access
token admitted under `DPoP` — read under `jkt`, its proof checked by the
SPECIFICATION of §4.3 (`proofCheckSpec p`, over the standards' signature
verification) for the request presenting this token, its binding the proof
key's thumbprint. The native mint is `Oauth.DPoP.constrainedVerify`
(the OpenSSL host package), which runs OpenSSL's check and proves it the
specification. `DPoPAccess` below is the richer DPoP-only certificate (it
keeps the whole `VerifiedDPoP`); the two native mints agree
(`constrainedVerify_eq_dpopAccess`). -/
noncomputable abbrev Constrained [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected) (p : Policy) : Type :=
  SenderConstraint.ConstrainedAccess senderConstraint (liftCheck (proofCheckSpec p)) jwks x

/-- **Why a resource server refuses a `DPoP`-scheme request**: the generic
refusal (`SenderConstraint.Refusal`) at DPoP's errors —

* `token e` — the access token did not verify (RFC 9068 §4);
* `unbound` — §7.1: the token is bound to no key, so "the public key to
  which the access token is bound" does not exist and the check cannot
  succeed;
* `proof e` — §4.3: the proof is refused;
* `keyMismatch` — §7.1, §6: the proof's key is not the key the token is
  bound to. -/
abbrev ResourceError := SenderConstraint.Refusal DPoPError

def ResourceError.describe : ResourceError → String
  | .token e => e.describe
  | .unbound => "Invalid DPoP key binding: the access token is not DPoP-bound (RFC 9449 §7.1)"
  | .proof e => e.toString
  | .keyMismatch => "Invalid DPoP key binding: the proof's key is not the key the token is bound to (RFC 9449 §7.1)"

/-- **A `DPoP`-scheme request, decided** (§7.1): the token checked; bound to
a key (`cnf.jkt`); the proof checked (§4.3) for the request **presenting this
token** — so step 12's `ath` is its hash; and the proof's key the token's.
The order is the cost order: a token that does not verify is refused before
any proof is parsed. `senderConstraint.constrained` over `liftCheck`. -/
def boundWith [Crypto.Sha256.Backend] (check : TokenCheck) (pc : ProofCheck) (method : String) (target : Rfc3986.AbsoluteUri)
    (now : Nat) (log : ReplayLog) (tok proof : String) :
    Except ResourceError (AccessClaims × JwkThumbprint × ReplayLog) :=
  senderConstraint.constrained check (liftCheck pc) ⟨method, target⟩ now log tok proof

/-- **The property, over deciders**: whatever is admitted under `DPoP`, the
token check accepted the token, the proof check accepted the proof for the
request presenting that token, and the token is bound to the proof's key. -/
def AdmitsOnlyBound [Crypto.Sha256.Backend]
    (decide : TokenCheck → ProofCheck → String → Rfc3986.AbsoluteUri → Nat → ReplayLog → String → String →
      Except ResourceError (AccessClaims × JwkThumbprint × ReplayLog)) : Prop :=
  ∀ check pc m u now log tok proof c j log',
    decide check pc m u now log tok proof = .ok (c, j, log') →
      check tok now = .ok c ∧ pc (.presenting m u tok) now log proof = .ok (j, log') ∧ c.cnf = some j

/-- **`boundWith` admits only what §7.1 allows.** -/
theorem boundWith_ok [Crypto.Sha256.Backend] {check : TokenCheck} {pc : ProofCheck} {m : String} {u : Rfc3986.AbsoluteUri}
    {now : Nat} {log : ReplayLog} {tok proof : String} {c : AccessClaims} {j : JwkThumbprint}
    {log' : ReplayLog} (h : boundWith check pc m u now log tok proof = .ok (c, j, log')) :
    check tok now = .ok c ∧ pc (.presenting m u tok) now log proof = .ok (j, log') ∧ c.cnf = some j :=
  SenderConstraint.constrained_ok (C := senderConstraint) (pc := liftCheck pc) h

theorem boundWith_admitsOnlyBound [Crypto.Sha256.Backend] : AdmitsOnlyBound boundWith :=
  fun _ _ _ _ _ _ _ _ _ _ _ h => boundWith_ok h

/-- **…and it admits everything §7.1 allows** — the completeness half. -/
theorem boundWith_complete [Crypto.Sha256.Backend] {check : TokenCheck} {pc : ProofCheck} {m : String} {u : Rfc3986.AbsoluteUri}
    {now : Nat} {log : ReplayLog} {tok proof : String} {c : AccessClaims} {j : JwkThumbprint}
    {log' : ReplayLog} (hc : check tok now = .ok c)
    (hp : pc (.presenting m u tok) now log proof = .ok (j, log')) (hk : c.cnf = some j) :
    boundWith check pc m u now log tok proof = .ok (c, j, log') :=
  SenderConstraint.constrained_complete (C := senderConstraint) (pc := liftCheck pc) (v := ⟨m, u⟩) hc hp hk

/-- **DPoP's `token_type`** is the constraint's: `DPoP` when bound (RFC 9449
§5, §6.2), `Bearer` when not. -/
theorem tokenType_bound (t : JwkThumbprint) : senderConstraint.tokenTypeOf (some t) = "DPoP" := rfl

/-! ## The certificate -/

/--
**An access token admitted under `DPoP`** (RFC 9449 §7.1): a verified access
token, a DPoP proof checked for the request that presented it, and the
binding between them.

The fields are §7.1's checks, each a fact of every value of the type:

* `access` — the token verified (RFC 9068 §4), for this resource;
* `proof` — the proof passed §4.3 for `request`;
* `presented` — `request` presents THIS token: its `ath` is the token's hash
  (§4.3 step 12, first half) — stated with the token existentially
  quantified, as `VerifiedAccess.certified` states it, so no code holding
  the certificate can recover the bound token (`Request` carries its hash
  only, `Oauth.Rfc9449`);
* `sameInstant` — both were checked at the one reading of the clock;
* `bound` — the token is bound to the proof's key (§7.1, §6: `cnf.jkt` is
  the proof key's RFC 7638 thumbprint).

The constructor is public, and that takes nothing away: `access` and `proof`
are certificates from their own mints, and `presented`, `sameInstant` and
`bound` are proofs §7.1 requires. A `by constructor` arrives at those three
obligations, which no one can discharge without the checks (`Auth.Principal`'s
table records why `private mk` alone would not be the guarantee: the
`constructor` tactic crosses it anyway). `ofVerified` is the mint every host
shares; its `presented` argument is what a native server derives from the
token it verified and a Worker from its `verifyByPrim` result.
-/
structure DPoPAccess [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected) (p : Policy) where
  access : VerifiedAccess jwks x
  request : Request
  proof : VerifiedDPoP p request
  presented : ∃ vj : VerifiedJwt jwks, accessOf x vj access.verifiedAt = .ok access.claims ∧
    request.ath = some (athOf vj.token)
  sameInstant : proof.checkedAt = access.verifiedAt
  bound : access.claims.cnf = some proof.jkt

variable {jwks : JwkSet} {x : Expected} {p : Policy}

/-- **Admit a `DPoP`-scheme request from its evidence** — the only
constructor use, and the mint every host shares. A native server supplies the
evidences after `Jose.verify`, a Worker after the crypto effect. The fields
are the proofs §7.1 asks for, so this cannot mint a certificate whose claims
were not checked. -/
def DPoPAccess.ofVerified [Crypto.Sha256.Backend] {jwks : JwkSet} {x : Expected}
    {p : Policy} (access : VerifiedAccess jwks x) (request : Request)
    (proof : VerifiedDPoP p request)
    (presented : ∃ vj : VerifiedJwt jwks, accessOf x vj access.verifiedAt = .ok access.claims ∧
      request.ath = some (athOf vj.token))
    (sameInstant : proof.checkedAt = access.verifiedAt)
    (bound : access.claims.cnf = some proof.jkt) : DPoPAccess jwks x p :=
  ⟨access, request, proof, presented, sameInstant, bound⟩

@[simp] theorem DPoPAccess.ofVerified_access [Crypto.Sha256.Backend] {jwks : JwkSet}
    {x : Expected} {p : Policy} (access : VerifiedAccess jwks x) (request : Request)
    (proof : VerifiedDPoP p request) (presented : _) (sameInstant : _) (bound : _) :
    (DPoPAccess.ofVerified access request proof presented sameInstant bound).access = access := rfl

@[simp] theorem DPoPAccess.ofVerified_request [Crypto.Sha256.Backend] {jwks : JwkSet}
    {x : Expected} {p : Policy} (access : VerifiedAccess jwks x) (request : Request)
    (proof : VerifiedDPoP p request) (presented : _) (sameInstant : _) (bound : _) :
    (DPoPAccess.ofVerified access request proof presented sameInstant bound).request = request := rfl

@[simp] theorem DPoPAccess.ofVerified_proof [Crypto.Sha256.Backend] {jwks : JwkSet}
    {x : Expected} {p : Policy} (access : VerifiedAccess jwks x) (request : Request)
    (proof : VerifiedDPoP p request) (presented : _) (sameInstant : _) (bound : _) :
    (DPoPAccess.ofVerified access request proof presented sameInstant bound).proof = proof := rfl

namespace DPoPAccess

variable {jwks : JwkSet} {x : Expected} {p : Policy}

/-- **§7.1, §6: the token is bound to the proof's key.** -/
theorem key_binding [Crypto.Sha256.Backend] (b : DPoPAccess jwks x p) : b.access.claims.cnf = some b.proof.jkt := b.bound

/-- **§4.3 step 12: the proof's `ath` is the presented token's hash** — the
token the access certificate verified. -/
theorem ath [Crypto.Sha256.Backend] (b : DPoPAccess jwks x p) :
    ∃ vj : VerifiedJwt jwks, accessOf x vj b.access.verifiedAt = .ok b.access.claims ∧
      b.proof.claims.ath = some (athOf vj.token) := by
  obtain ⟨vj, hv, ha⟩ := b.presented
  exact ⟨vj, hv, VerifiedDPoP.ath b.proof ha⟩

/-- **RFC 8707 / RFC 9068 §4: the token names this resource.** -/
theorem audience [Crypto.Sha256.Backend] (b : DPoPAccess jwks x p) :
    Audience.ofResource x.resource ∈ b.access.claims.aud :=
  VerifiedAccess.audience b.access

/-- **§11.1: the proof had not been accepted before** by the log it was
checked against… -/
theorem unseen [Crypto.Sha256.Backend] (b : DPoPAccess jwks x p) :
    b.proof.before.seen (replayKey b.request b.proof.claims) b.proof.checkedAt = false :=
  VerifiedDPoP.unseen b.proof

/-- …and is refused against the log the admission hands back, at any time. -/
theorem replay [Crypto.Sha256.Backend] (b : DPoPAccess jwks x p) (now' : Nat) :
    ∀ y, verifyProofSpec p b.request now' b.proof.after b.proof.proof ≠ .ok y :=
  VerifiedDPoP.replay b.proof now'

end DPoPAccess

/-! ## The `DPoP` challenge (§7.1) -/

/-- **The `error` a `DPoP` challenge carries** (§7.1: RFC 6750 §3.1's codes,
"as are any appropriate values defined by extension", and RFC 9449's two). -/
inductive ChallengeError where
  /-- RFC 6750 §3.1: a malformed request — a repeated or missing `DPoP`
  field, a repeated `Authorization` (§7.2 Figure 19). -/
  | invalidRequest
  /-- RFC 6750 §3.1: the token is not valid — including a key binding that
  does not hold (§7.1 Figure 16). -/
  | invalidToken
  /-- §7.1: "the DPoP proof itself was deemed invalid based on the criteria
  of Section 4.3". -/
  | invalidDPoPProof
  /-- §9: a nonce is needed. Not produced until nonces are (W4). -/
  | useDPoPNonce
  deriving DecidableEq, Repr

def ChallengeError.wire : ChallengeError → String
  | .invalidRequest => "invalid_request"
  | .invalidToken => "invalid_token"
  | .invalidDPoPProof => "invalid_dpop_proof"
  | .useDPoPNonce => "use_dpop_nonce"

/-- The `error` a refusal of the DPoP path carries. -/
def ResourceError.challengeError : ResourceError → ChallengeError
  | .token _ | .unbound | .keyMismatch => .invalidToken
  | .proof .nonce => .useDPoPNonce
  | .proof _ => .invalidDPoPProof

/-- **A `DPoP` challenge** (§7.1): the scheme `DPoP`, the algorithms a proof
may use (`algs`, §7.1's SHOULD), and the error when the request presented a
token. -/
structure DPoPChallenge where
  algs : List Jose.Alg
  error : Option ChallengeError
  errorDescription : Option String
  deriving DecidableEq, Repr

/-- **The status a refusal carrying this challenge is sent with**: `400`
for a malformed request (RFC 6750 §3.1), `401` otherwise (§7.1: "made using
the 401 (Unauthorized) response status code"). -/
def DPoPChallenge.status (c : DPoPChallenge) : Nat :=
  match c.error with
  | some .invalidRequest => 400
  | _ => 401

/-- The parameters, in Figure 16's order: `error`, `error_description`,
`algs` (space-delimited). Values are kept to RFC 6750 §3's characters. -/
def DPoPChallenge.params (c : DPoPChallenge) : List AuthHeaders.WwwAuthenticate.Param :=
  (match c.error with
    | some e => [⟨"error".toList, clean e.wire⟩] | none => [])
  ++ (match c.errorDescription with
    | some d => [⟨"error_description".toList, clean d⟩] | none => [])
  ++ (if c.algs.isEmpty then []
      else [⟨"algs".toList, joinWords (c.algs.map fun a => clean a.wire)⟩])

def DPoPChallenge.toChallenge (c : DPoPChallenge) : AuthHeaders.WwwAuthenticate.Challenge :=
  ⟨"DPoP".toList, .params c.params⟩

theorem DPoPChallenge.toChallenge_scheme (c : DPoPChallenge) : c.toChallenge.scheme = "DPoP".toList := rfl

/-- **§7.1: `algs` names the policy's algorithms** whenever there are any. -/
theorem DPoPChallenge.algs_param (c : DPoPChallenge) (h : c.algs ≠ []) :
    ⟨"algs".toList, joinWords (c.algs.map fun a => clean a.wire)⟩ ∈ c.params := by
  simp [DPoPChallenge.params, List.isEmpty_iff, h]

/-- **§7.1's `error` "if the request included an access token but failed
authentication"**, and none otherwise — a challenge carries an `error`
parameter exactly when it has an error. -/
theorem DPoPChallenge.error_param (c : DPoPChallenge) :
    (∃ v, ⟨"error".toList, v⟩ ∈ c.params) ↔ c.error.isSome := by
  cases he : c.error <;> cases hd : c.errorDescription <;>
    simp [DPoPChallenge.params, he, hd, AuthHeaders.WwwAuthenticate.Param.mk.injEq] <;>
    split <;> simp

end Oauth.DPoP
