-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import JoseOpenssl.Rfc.Rfc7515.Openssl
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc9068`, natively: the token string checked through `Jose.verify`

The resource server's check of a bearer *string* — parse, verify the
signature in process (OpenSSL, `Jose.verify`), read the claims, apply the
policy — and the native mint `VerifiedAccess.verify`. Split from the
certificate when the native mints left the C-free layer;
`Oauth.Rfc.Rfc9068` gathers both, every name unchanged.

What this module adds over `Oauth.Rfc.Rfc9068.Core` is exactly one step,
`Jose.verify`: `verifyAccessToken_eq_accessOf` says the string check is that
step followed by the core's `accessOf`, and `VerifiedAccess.certified_iff`
that the certificate's field (stated over a `VerifiedJwt`) is the statement it
was before the split (stated over this check). Every theorem whose statement
names `Jose.verify` lives here, under its old name.
-/

namespace Oauth.AccessToken

open Oauth Jose

/-- Parse, check the signature against the AS's key set (`Jose.verify`, in
process), read the claims. -/
def decodeToken (jwks : JwkSet) (tok : String) : Except AccessTokenError Decoded := do
  -- `Jose.verify` parses and checks in one step (it certifies over the token
  -- string); its two error stages map exactly as the two separate calls did.
  let vj ← (Jose.verify jwks tok).mapError AccessTokenError.ofJwt
  claimsOf vj

/-- **The resource server's token check.** -/
def verifyAccessToken (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    Except AccessTokenError AccessClaims :=
  verifyWith audienceContains (decodeToken jwks) x tok now

theorem decodeToken_ok {jwks : JwkSet} {tok : String} {d : Decoded}
    (h : decodeToken jwks tok = .ok d) : ∃ vj, Jose.verify jwks tok = .ok vj ∧ claimsOf vj = .ok d := by
  unfold decodeToken at h
  obtain ⟨vj, hv, h⟩ := JwtTime.bind_ok h
  exact ⟨vj, JwtTime.mapError_ok hv, h⟩

/-- **Every accepted access token passed `Jose.checkTime`** under the resource
server's policy, on the verified JWT's own claims set — the shared check, not
a copy of it. -/
theorem verifyAccessToken_checkTime {jwks : JwkSet} {x : Expected} {tok : String} {now : Nat}
    {c : AccessClaims} (h : verifyAccessToken jwks x tok now = .ok c) :
    ∃ vj, Jose.verify jwks tok = .ok vj ∧ ∃ t, Jose.checkTime x.timePolicy now vj.claims = .ok t := by
  unfold verifyAccessToken verifyWith at h
  split at h
  · cases h
  · rename_i d hd
    obtain ⟨vj, hv, hc⟩ := decodeToken_ok hd
    obtain ⟨t, hr, heq⟩ := claimsOfJson_checkTime hc x.timePolicy now
    have hok := (validate_ok h).2.2.2
    rw [heq] at hok
    exact ⟨vj, hv, t, (Jose.Theory.Time.checkTime_ok_iff _ _ _ _).mpr ⟨hr, hok⟩⟩

/-- **The token-string check is `Jose.verify`, then `accessOf`** — the native
signature step, then the host-independent check. -/
theorem verifyAccessToken_eq_accessOf (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    verifyAccessToken jwks x tok now =
      match Jose.verify jwks tok with
      | .error e => .error (AccessTokenError.ofJwt e)
      | .ok vj => accessOf x vj now := by
  unfold verifyAccessToken decodeToken accessOf verifyWith
  simp only []
  cases Jose.verify jwks tok <;> rfl

namespace VerifiedAccess

variable {jwks : JwkSet} {x : Expected}

/-- **The certificate's field is the statement it was before the split**:
"some verified JWT passes the check" is "some bearer string passes the native
token check". So restating `certified` over `VerifiedJwt` changed what the type
depends on, not what it says. -/
theorem certified_iff {t : Nat} {c : AccessClaims} :
    (∃ vj : VerifiedJwt jwks, accessOf x vj t = .ok c) ↔
      ∃ tok, verifyAccessToken jwks x tok t = .ok c := by
  constructor
  · rintro ⟨vj, h⟩
    refine ⟨vj.token, ?_⟩
    rw [verifyAccessToken_eq_accessOf, VerifiedJwt.verify_token]
    exact h
  · rintro ⟨tok, h⟩
    rw [verifyAccessToken_eq_accessOf] at h
    split at h
    · cases h
    · rename_i vj _
      exact ⟨vj, h⟩

/-- **Verify a bearer token into the certificate**, natively: `Jose.verify`,
then `ofJwt`. -/
def verify (jwks : JwkSet) (x : Expected) (tok : String) (now : Nat) :
    Except AccessTokenError (VerifiedAccess jwks x) :=
  match Jose.verify jwks tok with
  | .error e => .error (AccessTokenError.ofJwt e)
  | .ok vj => ofJwt x vj now

/-- **The token passed `Jose.checkTime`** — the shared time window, on the
verified JWT's own claims set, at the instant it was checked. -/
theorem window (v : VerifiedAccess jwks x) :
    ∃ tok vj, Jose.verify jwks tok = .ok vj ∧ ∃ t, Jose.checkTime x.timePolicy v.verifiedAt vj.claims = .ok t :=
  let ⟨vj, t, ht⟩ := v.jwtWindow
  ⟨vj.token, vj, vj.verify_token, t, ht⟩

/-- **RFC 7519 §4.1.5 for every verified access token**: the token was not
used before its `nbf` (rounded up), less the leeway — stated over the JWT's
own `nbf`. -/
theorem notBefore (v : VerifiedAccess jwks x) :
    ∃ tok vj, Jose.verify jwks tok = .ok vj ∧
      ∀ b, (vj.claims.lookup "nbf" >>= JsonValue.asNumericDate?) = some b →
        b.ceil - x.leeway.seconds ≤ (v.verifiedAt : Int) := by
  obtain ⟨tok, vj, hv, t, ht⟩ := v.window
  exact ⟨tok, vj, hv, (Jose.Theory.Time.checkTime_window ht).2.1⟩

/-- **Same verdict as `verifyAccessToken`** on every input. -/
theorem verify_claims (tok : String) (now : Nat) :
    (verify jwks x tok now).map VerifiedAccessOf.claims = verifyAccessToken jwks x tok now := by
  rw [verifyAccessToken_eq_accessOf]
  unfold verify
  split
  · rfl
  · exact ofJwt_claims _ _

/-- The certificate is about the token asked about (its claims are that token's
verdict), at the instant asked about. -/
theorem verify_ok {tok : String} {now : Nat} {v : VerifiedAccess jwks x}
    (h : verify jwks x tok now = .ok v) :
    verifyAccessToken jwks x tok now = .ok v.claims ∧ v.verifiedAt = now := by
  rw [verifyAccessToken_eq_accessOf]
  unfold verify at h
  split at h
  · cases h
  · exact ofJwt_ok h

end VerifiedAccess

end Oauth.AccessToken
