-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7662.Core
public import OauthOpenssl.Rfc.Rfc9068
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc7662`, natively: a signed answer checked through `Jose.verify`

The resource server's check of an introspection answer's *body* — verify its
signature in process (OpenSSL, `Jose.verify`), then `checkVerified` — and the
native mint `IntrospectedAccess.ofResponse`. Split from the certificate when
the native mints left the C-free layer; `Oauth.Rfc.Rfc7662`
gathers both, every name unchanged. `verifyResponse_eq_checkVerified` says the
body check is that one step followed by the core's check;
`IntrospectedAccess.certified_iff` that the certificate's field says what it
said before the split.
-/

namespace Oauth.Introspection

open Oauth Jose Oauth.AccessToken

/-- Verify the signature and read the envelope. -/
def decodeEnvelope (jwks : JwkSet) (body : String) : Except IntrospectionError Envelope := do
  let vj ← (Jose.verify jwks body).mapError IntrospectionError.ofJwt
  envelopeOfClaims vj.header.typ vj.claims

/-- **The resource server's introspection check.** -/
def verifyResponse {D : Type} (jwks : JwkSet) (dec : DetailsDecoder D) (r : RsIdentity)
    (body : String) (askedAt : Nat) : Except IntrospectionError (ActiveClaims D) :=
  verifyResponseWith audienceContains (decodeEnvelope jwks) dec r body askedAt

/-- **The body check is `Jose.verify`, then `checkVerified`.** -/
theorem verifyResponse_eq_checkVerified {D : Type} (jwks : JwkSet) (dec : DetailsDecoder D)
    (r : RsIdentity) (body : String) (askedAt : Nat) :
    verifyResponse jwks dec r body askedAt =
      match Jose.verify jwks body with
      | .error e => .error (IntrospectionError.ofJwt e)
      | .ok vj => checkVerified dec r vj askedAt := by
  unfold verifyResponse decodeEnvelope checkVerified checkVerifiedOf envelopeOf verifyResponseWith verifyResponseOf
  simp only []
  cases Jose.verify jwks body <;> rfl

namespace IntrospectedAccess

variable {D : Type} {jwks : JwkSet} {r : RsIdentity} {dec : DetailsDecoder D}

/-- **The certificate's field is the statement it was before the split**:
"some verified answer passes the check" is "some body passes the native
check". -/
theorem certified_iff {askedAt : Nat} {c : ActiveClaims D} :
    (∃ vj : VerifiedJwt jwks, checkVerified dec r vj askedAt = .ok c) ↔
      ∃ body, verifyResponse jwks dec r body askedAt = .ok c := by
  constructor
  · rintro ⟨vj, h⟩
    refine ⟨vj.token, ?_⟩
    rw [verifyResponse_eq_checkVerified, VerifiedJwt.verify_token]
    exact h
  · rintro ⟨body, h⟩
    rw [verifyResponse_eq_checkVerified] at h
    split at h
    · cases h
    · rename_i vj _
      exact ⟨vj, h⟩

/-- **Check a signed answer into the certificate**, natively: `Jose.verify`,
then `ofVerified`. -/
def ofResponse (jwks : JwkSet) (r : RsIdentity) (dec : DetailsDecoder D) (body : String)
    (askedAt : Nat) : Except IntrospectionError (IntrospectedAccess jwks r dec) :=
  match Jose.verify jwks body with
  | .error e => .error (IntrospectionError.ofJwt e)
  | .ok vj => ofVerified r dec vj askedAt

/-- The certificate is the check's verdict on the body asked about. -/
theorem ofResponse_ok {body : String} {askedAt : Nat} {i : IntrospectedAccess jwks r dec}
    (h : ofResponse jwks r dec body askedAt = .ok i) :
    verifyResponse jwks dec r body askedAt = .ok i.claims ∧ i.askedAt = askedAt := by
  rw [verifyResponse_eq_checkVerified]
  unfold ofResponse at h
  split at h
  · cases h
  · exact ofVerified_ok h

/-- **The native mint is the shared one over `Jose.verify`**: a regression
theorem for "the native and a Worker's introspection checks are one
function" — `ofResponse` is `ofJwtResult` of the native signature check, so a
host that verifies by another route mints by the same rule. -/
theorem ofResponse_eq_ofJwtResult (body : String) (askedAt : Nat) :
    ofResponse jwks r dec body askedAt = ofJwtResult r dec (Jose.verify jwks body) askedAt := by
  unfold ofResponse ofJwtResult IntrospectedAccessOf.ofJwtResult
  cases Jose.verify jwks body <;> rfl

end IntrospectedAccess

end Oauth.Introspection
