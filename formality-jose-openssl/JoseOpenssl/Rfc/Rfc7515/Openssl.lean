-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
public import JoseOpenssl.Rfc.Rfc7518.Openssl

public section
@[expose] section

/-!
# JWS signature verification, natively: OpenSSL answers the primitive

`Jose.verify` — the function every relying party on this stack calls — is
`Jose.verifyBy` with the primitive evaluated in process (`opensslCheck`). It is
a module of its own so that a module needing the certificate's *type* does not
carry the native mint; `Jose.Rfc.Rfc7515` gathers both halves, every name
unchanged.

**Where OpenSSL is, exactly.** `opensslCheck` answers with
`VerificationKey.verifyOpenssl` (`Jose.Rfc.Rfc7518.Openssl`), whose RS256 and
ES256 branches are `Crypto.rs256Verify` and `Crypto.Es256.verifyRaw` —
`@[extern]` into formality-crypto's C — and proves its verdict with
`verifyOpenssl_eq`: the specification `VerificationKey.verify` is
formality-crypto's specification constants, and OpenSSL is related to them by
`rs256Verify_standard` / `es256Verify_standard`. Every theorem here about
`Jose.verify` therefore lists the two axioms, which is what a native verdict
always rested on.
-/

namespace Jose

/-- **The native evaluator of the signature primitive**: OpenSSL, in process
(`VerificationKey.verifyOpenssl`), its verdict's law `verifyOpenssl_eq`. -/
def opensslCheck : SigCheck Id := fun k m s => pure ⟨k.verifyOpenssl m s, k.verifyOpenssl_eq m s⟩

/--
**Verify a compact token into the certificate, natively.** `verifyBy` with
OpenSSL answering the primitive; not itself a mint (`#mints` in `Jose.All`
lists `verifyBy` only, `#uses Jose.verifyBy` lists this).
-/
@[no_expose] def verify (jwks : JwkSet) (token : String) : Except JwtError (VerifiedJwt jwks) :=
  Id.run (verifyBy opensslCheck jwks token)

/-- **Same verdict as `verifyCompact`, on every input.** -/
theorem verify_claims (jwks : JwkSet) (token : String) :
    (verify jwks token).map (fun v => (v.header, v.claims)) = verifyCompact jwks token := by
  unfold verify
  exact verifyBy_claims opensslCheck jwks token

/-- **The certificate is the token asked about.** -/
theorem verify_ok {jwks : JwkSet} {token : String} {v : VerifiedJwt jwks}
    (h : verify jwks token = .ok v) : v.token = token := by
  unfold verify at h
  exact verifyBy_token h

/-- **`Jose.verify`'s result is the outcome** (`CompactVerdict`) — so, by
`verifyBy_eq_bind`, it is what EVERY host's `verifyBy` returns on the same
token: the native check and a Worker's differ in effects only. -/
theorem verify_verdict (jwks : JwkSet) (token : String) : CompactVerdict jwks token (verify jwks token) :=
  ⟨verify_claims jwks token, fun _ h => verify_ok h⟩

/-! ## The specification's two decisions, evaluated natively

`verifyCompact` and `checkSignature` are specifications (`noncomputable`). A
native caller that wants the *decision* without a certificate (a test's
verdict, a diagnostic) evaluates it here, and the theorem beside each says it
is the specification's answer. -/

/-- **`verifyCompact`, with OpenSSL answering the primitive.** -/
def verifyCompactOpenssl (jwks : JwkSet) (token : String) : Except JwtError (JoseHeader × JsonValue) :=
  (Id.run (verifyCompactBy opensslCheck jwks token)).val

theorem verifyCompactOpenssl_eq (jwks : JwkSet) (token : String) :
    verifyCompactOpenssl jwks token = verifyCompact jwks token :=
  (Id.run (verifyCompactBy opensslCheck jwks token)).property

/-- **`checkSignature`, with OpenSSL answering the primitive**: the bound keys
(pure), then the signature under them (`verifyOpenssl`). -/
def checkSignatureOpenssl (jwt : UnverifiedJwt) (jwks : JwkSet) : Except JwsError Unit :=
  (boundKeys jwt jwks).bind fun bound =>
    settleSignature (bound.any fun k => k.key.verifyOpenssl jwt.signingInput jwt.signature)

theorem checkSignatureOpenssl_eq (jwt : UnverifiedJwt) (jwks : JwkSet) :
    checkSignatureOpenssl jwt jwks = checkSignature jwt jwks := by
  rw [checkSignature_eq_boundKeys]
  unfold checkSignatureOpenssl
  simp only [VerificationKey.verifyOpenssl_eq]

/-- **Every certificate, however minted, is what `Jose.verify` returns on its
own token.** A certificate minted on another host (the crypto effect) is
therefore covered by every statement made here about `Jose.verify`'s results —
the bridge a protocol layer uses to state its own certificate's fields over a
`VerifiedJwt` rather than over this function. -/
theorem VerifiedJwt.verify_token {jwks : JwkSet} (v : VerifiedJwt jwks) :
    verify jwks v.token = .ok v := by
  unfold verify
  exact VerifiedJwt.verifyBy_self opensslCheck v

end Jose
