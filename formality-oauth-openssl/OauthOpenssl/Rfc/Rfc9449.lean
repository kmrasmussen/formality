-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449
public import JoseOpenssl.Rfc.Rfc7515

public section
@[expose] section

/-!
# DPoP's proof check, natively: the header's `jwk`, verified by OpenSSL

`Oauth.Rfc.Rfc9449` is the decision and the certificate, and it holds no C:
its `certified` field is `verifyProofSpec`, over formality-crypto's
specification, and its mint `verifyBy` takes any `Jose.SigCheck`. This module
binds the mint to `Jose.opensslCheck`, under the name every caller has used
(`Oauth.DPoP.verify`), and states the outcome as the specification's
(`verify_eq`).
-/

namespace Oauth.DPoP

open Jose

/-- **Check a proof into the certificate, natively** — `verifyBy` with OpenSSL
answering the signature. Not itself a mint (`#mints` in the host's `All` lists
`verifyBy` only). -/
def verify (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (proof : String) :
    Except DPoPError (VerifiedDPoP p r) :=
  verifyBy Jose.opensslCheck p r now log proof

/-- **The proof check over a token string, natively**: `verifyProofBy` with
OpenSSL answering the signature. Returns the key, the claims and the log after
recording — what the suite and the resource server's Spec observe. -/
def verifyProof (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (proof : String) :
    Except DPoPError (VerificationKey × ProofClaims × ReplayLog) :=
  verifyProofBy Jose.opensslCheck p r now log proof

/-- **`verifyProof` decides the specification**: `verifyProofBy_eq`. -/
theorem verifyProof_eq (p : Policy) (r : Request) (now : Nat) (log : ReplayLog)
    (proof : String) :
    verifyProof p r now log proof = verifyProofSpec p r now log proof :=
  verifyProofBy_eq Jose.opensslCheck p r now log proof

/-- **The certificate is the proof asked about, checked when and against what
it was asked.** -/
theorem verify_ok {p : Policy} {r : Request} {now : Nat} {log : ReplayLog} {proof : String}
    {v : VerifiedDPoP p r} (h : verify p r now log proof = .ok v) :
    v.proof = proof ∧ v.checkedAt = now ∧ v.before = log := by
  unfold verify at h
  exact verifyBy_ok h

/-- **Same verdict as the specification, on every input.** -/
theorem verify_eq (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (proof : String) :
    (verify p r now log proof).map (fun v => (v.key, v.claims, v.after))
      = verifyProofSpec p r now log proof := by
  cases h : verify p r now log proof with
  | error e =>
    simp only [Except.map]
    unfold verify at h
    have he := verifyBy_error (check := Jose.opensslCheck) h
    rw [verifyProofBy_eq] at he
    exact he.symm
  | ok v =>
    simp only [Except.map]
    obtain ⟨hp, hc, hb⟩ := verify_ok h
    rw [← hc, ← hb, ← hp]
    exact v.certified.symm

end Oauth.DPoP
