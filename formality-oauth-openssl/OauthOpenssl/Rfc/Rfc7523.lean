-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7523
public import JoseOpenssl.Rfc.Rfc7515.Openssl

public section
@[expose] section

/-!
# RFC 7523's client assertion, natively: the token string checked through `Jose.verify`

The policy, the claims and the certificate `VerifiedAssertion` are
`Oauth.Rfc.Rfc7523`, which holds no C: the certificate is stated over a
`Jose.VerifiedJwt`, which any host may mint. This module adds the one step
that is OpenSSL's — `Jose.verify` — the token-string check, the native mint,
and the theorems whose statements name the native function, under their old
names (`VerifiedAssertion.verify`, `verify_claims`, `verify_ok`,
`certified_iff`, `verifyAssertion_checkTime`).
-/

namespace Oauth.ClientAssertion

open Oauth Jose

/-- Parse, check the RS256 signature against the client's key set
(`Jose.verify`, in process), read the claims. -/
def decodeAssertion (jwks : JwkSet) (tok : String) : Except AssertionError Decoded := do
  let vj ← (Jose.verify jwks tok).mapError fun
    | .parse e => .malformed (toString e)
    | .signature e => .signature e
  claimsOf vj

/-- **The authorization server's check of a client assertion**, against the
key set the client registered. -/
def verifyAssertion (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    Except AssertionError AssertionClaims :=
  verifyWith audienceSole (decodeAssertion jwks) x tok now

/-- **The token-string check is `Jose.verify`, then `checkVerified`** — the
native signature step, then the host-independent policy. -/
theorem verifyAssertion_eq_checkVerified (jwks : JwkSet) (x : Expected) (tok : String)
    (now : Nat) :
    verifyAssertion jwks x tok now =
      match Jose.verify jwks tok with
      | .error (.parse e) => .error (.malformed (toString e))
      | .error (.signature e) => .error (.signature e)
      | .ok vj => checkVerified jwks x vj now := by
  unfold verifyAssertion verifyWith decodeAssertion checkVerified
  cases h : Jose.verify jwks tok with
  | error e => cases e <;> rfl
  | ok vj =>
    cases hc : claimsOf vj with
    | error e => rfl
    | ok d => rfl

/-- **Every accepted assertion passed `Jose.checkTime`** under `timePolicy`, on
the verified JWT's own claims set, at the instant it was checked. -/
theorem verifyAssertion_checkTime {jwks : JwkSet} {x : Expected} {tok : String} {now : Nat}
    {c : AssertionClaims} (h : verifyAssertion jwks x tok now = .ok c) :
    ∃ vj, Jose.verify jwks tok = .ok vj ∧ ∃ t, Jose.checkTime timePolicy now vj.claims = .ok t := by
  unfold verifyAssertion verifyWith at h
  split at h
  · cases h
  · rename_i d hd
    obtain ⟨vj, hv, hc⟩ := JwtTime.bind_ok hd
    obtain ⟨t, hr, heq⟩ := claimsOfJson_checkTime hc timePolicy now
    have hok := (validate_ok h).2.2.2
    rw [heq] at hok
    exact ⟨vj, JwtTime.mapError_ok hv, t, (Jose.Theory.Time.checkTime_ok_iff _ _ _ _).mpr ⟨hr, hok⟩⟩

namespace VerifiedAssertion

variable {jwks : JwkSet} {x : Expected}

/-- **The certificate's field is the statement it was before the split**:
"some verified JWT passes the policy" is "some bearer string passes the native
check". -/
theorem certified_iff {now : Nat} {c : AssertionClaims} :
    (∃ vj : VerifiedJwt jwks, checkVerified jwks x vj now = .ok c) ↔
      ∃ tok, verifyAssertion jwks x tok now = .ok c := by
  constructor
  · rintro ⟨vj, h⟩
    refine ⟨vj.token, ?_⟩
    rw [verifyAssertion_eq_checkVerified, VerifiedJwt.verify_token]
    exact h
  · rintro ⟨tok, h⟩
    rw [verifyAssertion_eq_checkVerified] at h
    split at h
    · cases h
    · cases h
    · rename_i vj _
      exact ⟨vj, h⟩

/-- **Verify an assertion into the certificate**, natively: `Jose.verify`,
then `ofVerified`. -/
def verify (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    Except AssertionError (VerifiedAssertion jwks x) :=
  match Jose.verify jwks tok with
  | .error (.parse e) => .error (.malformed (toString e))
  | .error (.signature e) => .error (.signature e)
  | .ok vj => ofVerified (x := x) vj now

/-- **Same verdict as `verifyAssertion`** on every input. -/
theorem verify_claims (tok : String) (now : Nat) :
    (verify jwks x tok now).map VerifiedAssertion.claims
      = verifyAssertion jwks x tok now := by
  rw [verifyAssertion_eq_checkVerified]
  unfold verify
  split
  · rfl
  · rfl
  · exact ofVerified_claims _ _

/-- The certificate is about the assertion asked about, at the instant asked
about. -/
theorem verify_ok {tok : String} {now : Nat} {v : VerifiedAssertion jwks x}
    (h : verify jwks x tok now = .ok v) :
    verifyAssertion jwks x tok now = .ok v.claims ∧ v.verifiedAt = now := by
  rw [verifyAssertion_eq_checkVerified]
  unfold verify at h
  split at h
  · cases h
  · cases h
  · exact ofVerified_ok h

end VerifiedAssertion

end Oauth.ClientAssertion
