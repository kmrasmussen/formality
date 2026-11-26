-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.HeaderJwk
public import JoseOpenssl.Rfc.Rfc7515

public section
@[expose] section

/-!
# A JWS verified under the key its own header carries — natively

The decision — the algorithm, the allow-list, the header's `jwk`, the binding
and the rules those enforce — is `Jose.Rfc.Rfc7515.HeaderJwk`: it names no host.
This module adds the one thing that is OpenSSL's:
`VerificationKey.verifyOpenssl` in place of the specification.
`verifyWithHeaderJwk` keeps its name and its signature; `verifyWithHeaderJwk_eq`
says it is the decision, so every theorem about the decision
(`verifyWithHeaderJwkSpec_ok_iff`) holds of it by rewrite.

The two are separate modules so that a DPoP proof's *pure* decisions do not
link OpenSSL for asking: a module that imports this one evaluates a signature
natively.
-/

namespace Jose

/-- **Verify `jwt` under the key its own header carries**, for an algorithm in
`allowed`; the signature is evaluated by OpenSSL (`verifyOpenssl`). Returns the
key, which the caller binds by its thumbprint.

Defined as `verifyWithHeaderJwkBy` with the OpenSSL verdict, so the decision
lives in one place (the pure module) and this is that decision's host
instance. -/
def verifyWithHeaderJwk (allowed : List Alg) (jwt : UnverifiedJwt) :
    Except HeaderJwsError VerificationKey :=
  verifyWithHeaderJwkBy
    (fun k m s => ⟨k.verifyOpenssl m s, k.verifyOpenssl_eq m s⟩) allowed jwt

/-- **The native evaluator decides exactly the specification**
(`verifyWithHeaderJwkSpec`): `verifyWithHeaderJwkBy_eq` at that verdict. -/
theorem verifyWithHeaderJwk_eq (allowed : List Alg) (jwt : UnverifiedJwt) :
    verifyWithHeaderJwk allowed jwt = verifyWithHeaderJwkSpec allowed jwt :=
  verifyWithHeaderJwkBy_eq _ allowed jwt

end Jose
