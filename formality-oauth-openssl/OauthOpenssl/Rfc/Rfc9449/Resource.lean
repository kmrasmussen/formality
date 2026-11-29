-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Resource
public import OauthOpenssl.Rfc.Rfc9068
public import OauthOpenssl.Rfc.Rfc9449
public import OauthOpenssl.AsKeys

public section
@[expose] section

/-!
# DPoP at the resource server, natively

`Oauth.Rfc.Rfc9449.Resource` carries §7.1's decision (`boundWith`,
`bearerWith`), the certificate `DPoPAccess` and the theorem that every value
of it says what §7.1 requires; it holds no C. This module binds the two native
mints, under their old names and statements:
`VerifiedAccess.verifyBearer`/`verifyPublishedBearer` and
`DPoPAccess.verify`. The proofs are the same; what changed is which package
they live in.
-/

namespace Oauth.AccessToken

open Jose

namespace VerifiedAccess

variable {jwks : JwkSet} {x : Expected}

/-- **The witness of a native `verify`, with its token.** A `VerifiedAccess`
hides its token existentially; the mint that produced it knows which string
was checked, and this states that. -/
theorem exists_token {tok : String} {now : Nat} {v : VerifiedAccess jwks x}
    (h : verify jwks x tok now = .ok v) :
    ∃ vj : VerifiedJwt jwks, vj.token = tok ∧ accessOf x vj v.verifiedAt = .ok v.claims := by
  unfold verify at h
  cases hv : Jose.verify jwks tok with
  | error e => simp [hv] at h
  | ok vj =>
    simp only [hv] at h
    obtain ⟨hacc, hnow⟩ := ofJwt_ok h
    exact ⟨vj, Jose.verify_ok hv, by rw [hnow]; exact hacc⟩

/-- **Verify a bearer token** (RFC 9068 §4, RFC 6750 §2.1, RFC 9449 §7.2):
`VerifiedAccess.verify`, then a bound token refused. The certificate is the
ordinary `VerifiedAccess`, so every caller of the bearer guards keeps its
type; `verifyBearer_unbound` says what it adds. -/
def verifyBearer (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    Except AccessTokenError (VerifiedAccess jwks x) :=
  SenderConstraint.refuseBound (fun v => v.claims.cnf) .boundToKey (verify jwks x tok now)

/-- **Same verdict as `bearerWith` over the real token check.** -/
theorem verifyBearer_eq (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    (verifyBearer jwks x tok now).map VerifiedAccessOf.claims =
      Oauth.DPoP.bearerWith (verifyAccessToken jwks x) tok now := by
  unfold VerifiedAccess.verifyBearer Oauth.DPoP.bearerWith SenderConstraint.unconstrained
  rw [SenderConstraint.refuseBound_map (cnfOf' := AccessClaimsOf.cnf) VerifiedAccessOf.claims (fun _ => rfl),
    VerifiedAccess.verify_claims]

/-- **A bearer-verified token carries no binding** — for every certificate
`verifyBearer` returns. -/
theorem verifyBearer_unbound {tok : String} {now : Nat} {v : VerifiedAccess jwks x}
    (h : verifyBearer jwks x tok now = .ok v) :
    v.claims.cnf = none ∧ verify jwks x tok now = .ok v :=
  ⟨(SenderConstraint.refuseBound_ok h).2, (SenderConstraint.refuseBound_ok h).1⟩

/-- **With the authorization server's published keys** (RFC 9068 §4,
`Oauth.AsKeys`): the bearer guards' check. -/
def verifyPublishedBearer (x : Expected) (k : AsKeys x.issuer) (tok : String) (now : Nat) :
    Except AccessTokenError (VerifiedAccess k.keys x) :=
  verifyBearer k.keys x tok now

end VerifiedAccess

end Oauth.AccessToken

namespace Oauth.DPoP

open Jose Oauth.AccessToken

/-- **The real proof check**: `verifyProof` (§4.3, natively), its key's RFC
7638 thumbprint and the log after. This is the value a server passes to
`boundWith` as the proof check; the pure `proofCheckSpec` is the same
function over the specification. -/
def proofCheck [Crypto.Sha256.Backend] (p : Policy) : ProofCheck := fun r now log proof =>
  (verifyProof p r now log proof).map fun (k, _, l) => (k.thumbprint, l)

/-- **Admit a `DPoP`-scheme request**: the only mint of `DPoPAccess`.

The decision is the generic one — `SenderConstraint.matchBinding` (SC-2,
SC-3, SC-4) over the two certificates, `VerifiedAccess.verify` for the token
and `DPoP.verify` for the proof checked for the request presenting it (SC-5)
— and the certificate is assembled from what `matchBinding_ok` says of its
verdict. So the rule that admits a real request is the rule the Specs are
stated about, not a copy of it. -/
@[no_expose] def DPoPAccess.verify [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected)
    (p : Policy) (method : String) (target : Rfc3986.AbsoluteUri) (now : Nat)
    (log : ReplayLog) (tok proof : String) :
    Except ResourceError (DPoPAccess jwks x p) :=
  match hm : SenderConstraint.matchBinding (fun v : VerifiedAccess jwks x => v.claims.cnf)
      (fun d : VerifiedDPoP p (.presenting method target tok) => d.jkt)
      (VerifiedAccess.verify jwks x tok now)
      (fun _ => DPoP.verify p (.presenting method target tok) now log proof) with
  | .error e => .error e
  | .ok (v, d) =>
    .ok (DPoPAccess.ofVerified v (.presenting method target tok) d
      (by
        obtain ⟨vj, htok, hacc⟩ := VerifiedAccess.exists_token (SenderConstraint.matchBinding_ok hm).1
        exact ⟨vj, hacc, by rw [htok]; rfl⟩)
      ((Oauth.DPoP.verify_ok (SenderConstraint.matchBinding_ok hm).2.1).2.1.trans
        (VerifiedAccess.verify_ok (SenderConstraint.matchBinding_ok hm).1).2.symm)
      (SenderConstraint.matchBinding_ok hm).2.2)

/-- **The mint is the generic decision, projected**: what it admits, seen as
claims, key and log, is `matchBinding`'s verdict over the certificates. -/
theorem DPoPAccess.verify_map [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected)
    (p : Policy) (m : String) (u : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog)
    (tok proof : String) :
    (DPoPAccess.verify jwks x p m u now log tok proof).map
        (fun b => (b.access.claims, b.proof.jkt, b.proof.after)) =
      (SenderConstraint.matchBinding (fun v : VerifiedAccess jwks x => v.claims.cnf)
        (fun d : VerifiedDPoP p (.presenting m u tok) => d.jkt)
        (VerifiedAccess.verify jwks x tok now)
        (fun _ => DPoP.verify p (.presenting m u tok) now log proof)).map
        (fun q => (q.1.claims, q.2.jkt, q.2.after)) := by
  unfold DPoPAccess.verify
  split
  · rename_i e hm; show Except.error e = _; rw [hm]; rfl
  · rename_i v d hm; show Except.ok (v.claims, d.jkt, d.after) = _; rw [hm]; rfl

/-- **The mint decides exactly as `boundWith` over the real checks** — the
bridge from the Specs (over every check) to the certificate. -/
theorem DPoPAccess.verify_eq [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected)
    (p : Policy) (m : String) (u : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog)
    (tok proof : String) :
    (DPoPAccess.verify jwks x p m u now log tok proof).map
        (fun b => (b.access.claims, b.proof.jkt, b.proof.after)) =
      boundWith (verifyAccessToken jwks x) (proofCheck p) m u now log tok proof := by
  have hp : proofCheck p (.presenting m u tok) now log proof =
      (DPoP.verify p (.presenting m u tok) now log proof).map
        (fun d : VerifiedDPoP p (.presenting m u tok) => (d.jkt, d.after)) := by
    have hd := Oauth.DPoP.verify_eq p (.presenting m u tok) now log proof
    unfold proofCheck
    rw [Oauth.DPoP.verifyProof_eq, ← hd]
    cases DPoP.verify p (.presenting m u tok) now log proof <;> rfl
  rw [DPoPAccess.verify_map]
  unfold boundWith SenderConstraint.constrained liftCheck
  simp only [hp, ← VerifiedAccess.verify_claims]
  exact SenderConstraint.matchBinding_map (cnfOf' := AccessClaimsOf.cnf) (bindingOf' := Prod.fst)
    VerifiedAccessOf.claims (fun d : VerifiedDPoP p (.presenting m u tok) => (d.jkt, d.after))
    (fun _ => rfl) (fun _ => rfl) _ _

/-- **What a `DPoPAccess` is, from the mint's side**: the token's and the
proof's certificates, as their own mints return them, and the binding. -/
theorem DPoPAccess.verify_ok [Crypto.Sha256.Backend] {jwks : JwkSet} {x : Expected}
    {p : Policy} {m : String} {u : Rfc3986.AbsoluteUri} {now : Nat} {log : ReplayLog}
    {tok proof : String} {b : DPoPAccess jwks x p}
    (h : DPoPAccess.verify jwks x p m u now log tok proof = .ok b) :
    VerifiedAccess.verify jwks x tok now = .ok b.access ∧ b.request = .presenting m u tok ∧
      b.proof.proof = proof ∧ b.proof.checkedAt = now ∧ b.proof.before = log := by
  unfold DPoPAccess.verify at h
  split at h
  · cases h
  · rename_i v d hm
    cases h
    exact ⟨(SenderConstraint.matchBinding_ok hm).1, rfl,
      Oauth.DPoP.verify_ok (SenderConstraint.matchBinding_ok hm).2.1⟩

/-! ## The generic certificate at DPoP -/

/-- **The host's proof check is the specification's**, as the constraint's
check: OpenSSL's `verifyProof` is `verifyProofSpec` (`verifyProof_eq`). This
is the `hcheck` the generic mint asks of a host. -/
theorem liftCheck_proofCheck [Crypto.Sha256.Backend] (p : Policy) :
    liftCheck (proofCheck p) = liftCheck (proofCheckSpec p) := by
  funext v tok now log proof
  simp only [liftCheck, proofCheck, proofCheckSpec, verifyProof_eq]

/-- **Admit a `DPoP`-scheme request into the generic certificate**
(`Oauth.DPoP.Constrained`), natively: `Jose.verify` for the token, then the
one mint `ConstrainedAccess.ofJwt` with OpenSSL's proof check, proved the
specification (`liftCheck_proofCheck`), the certificate recast along that
equation (`ConstrainedAccess.cast_map`: the identity at run time). Not itself
a mint: it builds nothing but through `ofJwt`. -/
def constrainedVerify [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected) (p : Policy) (method : String)
    (target : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog) (tok proof : String) :
    Except ResourceError (Constrained jwks x p) :=
  match Jose.verify jwks tok with
  | .error e => .error (.token (AccessTokenError.ofJwt e))
  | .ok vj => cast (congrArg (fun s => Except ResourceError (SenderConstraint.ConstrainedAccess senderConstraint s jwks x))
      (liftCheck_proofCheck p))
      (SenderConstraint.ConstrainedAccess.ofJwt senderConstraint (liftCheck (proofCheck p)) x vj ⟨method, target⟩ now log proof)

/-- **It decides exactly as `boundWith` over the real checks** — for every
input; with `Legacy.boundWith_eq`, exactly as §7.1's decision was written
before the sender-constraint interface. -/
theorem constrainedVerify_eq [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected) (p : Policy) (m : String)
    (u : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog) (tok proof : String) :
    (constrainedVerify jwks x p m u now log tok proof).map (fun c => (c.access.claims, c.binding, c.after)) =
      boundWith (verifyAccessToken jwks x) (proofCheck p) m u now log tok proof := by
  unfold constrainedVerify boundWith
  cases hv : Jose.verify jwks tok with
  | error e =>
    unfold SenderConstraint.constrained SenderConstraint.matchBinding
    rw [verifyAccessToken_eq_accessOf, hv]
    rfl
  | ok vj =>
    simp only []
    rw [SenderConstraint.ConstrainedAccess.cast_map (liftCheck_proofCheck p), SenderConstraint.ConstrainedAccess.ofJwt_map]
    unfold SenderConstraint.constrained
    rw [verifyAccessToken_eq_accessOf, hv, Jose.verify_ok hv]
    rfl

/-- **The two DPoP certificates' native mints agree**: the generic one and
`DPoPAccess.verify` admit and refuse the same requests, with the same claims,
key and log, and the same refusal. -/
theorem constrainedVerify_eq_dpopAccess [Crypto.Sha256.Backend] (jwks : JwkSet) (x : Expected) (p : Policy)
    (m : String) (u : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog) (tok proof : String) :
    (constrainedVerify jwks x p m u now log tok proof).map (fun c => (c.access.claims, c.binding, c.after)) =
      (DPoPAccess.verify jwks x p m u now log tok proof).map
        (fun b => (b.access.claims, b.proof.jkt, b.proof.after)) := by
  rw [constrainedVerify_eq, DPoPAccess.verify_eq]

end Oauth.DPoP
