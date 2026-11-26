-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7518
public import CryptoOpenssl.Rsa
public import CryptoOpenssl.Es256
import Rfc4648.Encoding

public section
@[expose] section

/-!
# RFC 7518's two signature algorithms, evaluated by OpenSSL

`VerificationKey.verify` (`Jose.Rfc.Rfc7518`) is the **specification** of what
a valid JWS signature is under a key, stated over formality-crypto's
specification constants, and not executable. This module is its native
evaluator: `verifyOpenssl` runs OpenSSL (`Crypto.rs256Verify`,
`Crypto.Es256.verifyRaw` — `@[extern]`s), and **`verifyOpenssl_eq`** says it
answers what the specification says, relative to exactly the two named axioms
about OpenSSL's verifiers (`Crypto.Prim.Openssl.rs256Verify_standard`,
`es256Verify_standard`, stated beside their externs in formality-crypto).

It is split out so that the modules stating what a signature *is* — the
certificate `VerifiedJwt` — link no OpenSSL. Every native path that needs a
verdict (`Jose.opensslCheck`, the signer's `SigningKey.certify`,
`verifyWithHeaderJwk`) evaluates it here, and every theorem about those paths
that is about the specification rests on the two axioms — which `#print axioms`
names, where a specification and its implementation being one function could
not.
-/

namespace Jose

/-- **OpenSSL's answer to `VerificationKey.verify`** — the same dispatch on the
key, the same `R ‖ S` parse for ES256, the primitive evaluated in process. -/
def VerificationKey.verifyOpenssl : VerificationKey → (signingInput signature : ByteArray) → Bool
  | .rs256 k, m, s => Crypto.rs256Verify k m s
  | .es256 k, m, s =>
    match Crypto.Es256.Sig.Raw.parse s with
    | .ok r => Crypto.Es256.verifyRaw k m r
    | .error _ => false

/-- **OpenSSL answers what the specification says** — on every key, signing
input and signature, relative to `rs256Verify_standard` and
`es256Verify_standard`. -/
theorem VerificationKey.verifyOpenssl_eq (k : VerificationKey) (m s : ByteArray) :
    k.verifyOpenssl m s = k.verify m s := by
  cases k with
  | rs256 k => exact Crypto.Prim.Openssl.rs256Verify_standard k m s
  | es256 k =>
    simp only [verifyOpenssl, verify]
    cases Crypto.Es256.Sig.Raw.parse s with
    | ok r => exact Crypto.Prim.Openssl.es256Verify_standard k m r.signature
    | error _ => rfl

end Jose
