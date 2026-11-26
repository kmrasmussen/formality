-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.RsaKey

public section
/-!
# RS256 signature verification (RSASSA-PKCS1-v1_5 with SHA-256)

A thin, **verify-only** binding over OpenSSL's `EVP_DigestVerify`
(`c/crypto.c`). This is the JWA `RS256` algorithm of RFC 7518 §3.3 — the
algorithm OpenID Connect defaults to and the *only* one Google's discovery
document advertises for ID tokens:

```json
"id_token_signing_alg_values_supported": ["RS256"]
```

## Why signing is a separate module

An OpenID Connect *relying party* only ever verifies. It never holds an RSA
private key, so this module binds verification only, and a relying party that
imports `Crypto` gets nothing else. The issuer's half exists since 2026-10-13
for the one caller that needs it — an authorization server — in
`Crypto.RsaSign`, which `Crypto` does not import.

## Why the key is a modulus and exponent, not a PEM

A JWKS key (RFC 7517 §9.3) carries base64url big-endian `n` and `e`. Building
an `EVP_PKEY` from those directly via `EVP_PKEY_fromdata` avoids hand-writing
DER/SubjectPublicKeyInfo, which would be a parser of exactly the kind that
gets things owned.
-/

namespace Crypto

/-! The key (`Rs256.PublicKey`, its fitness, `ofBytes`) is `Crypto.RsaKey`
(2026-11-12); every name is where it was. -/


/-- Raw FFI. See `rs256Verify`. -/
@[extern "lean_rs256_verify"]
private opaque rs256VerifyRaw
  (n : @& ByteArray) (e : @& ByteArray)
  (message : @& ByteArray) (signature : @& ByteArray) : Bool

/--
`true` iff `signature` is a valid RSASSA-PKCS1-v1_5/SHA-256 (JWA `RS256`)
signature over `message` under `key`.

* `key` — an `Rs256.PublicKey`: an odd modulus of at least 2048 bits
  (RFC 7518 §3.3, RFC 8017 §3.1) with an odd exponent `e ≥ 3` (RFC 8017 §3.1),
  by type. Build it from a JWK's `n`
  and `e` with `Rs256.PublicKey.ofBytes`.
* `message` — for a JWS this is the **signing input**: the ASCII bytes of
  `BASE64URL(header) ++ "." ++ BASE64URL(payload)` (RFC 7515 §5.2 step 8).
  Pass those bytes verbatim — do not decode them first.
* `signature` — the decoded JWS signature octets.

**Every failure returns `false`.** An allocation failure and a genuinely bad
signature are indistinguishable to the caller. That is the safe direction:
there is no path on which an internal error can be mistaken for a valid
signature.

**What this does NOT check.** It verifies a signature under a key you supply.
It says nothing about whether that key is the *right* key — key selection by
`kid`, and trusting the JWKS you fetched, are the caller's problem. It also does
not look at the JWS header: a caller that reads `alg` from the token and then
picks a verifier accordingly is writing the classic algorithm-confusion
vulnerability. Decide the expected algorithm from your *configuration*, then
call this.

Total and pure: RSA verification uses only public values, so unlike
`constantTimeEq` there is no secret whose timing could leak.
-/
def rs256Verify (key : Rs256.PublicKey) (message signature : ByteArray) : Bool :=
  rs256VerifyRaw key.n key.e message signature

namespace Prim.Openssl

/-- **OpenSSL's RS256 verification is RFC 8017 §8.2.2's** (`Rs256.verifySpec`),
under every key `Rs256.PublicKey` admits. The native host's axiom for this
primitive, stated beside the `@[extern]` it is about (it was in
`Crypto.Prim.Openssl` before, under the same name), so that a native
evaluator of the verdict — formality-jose's `opensslCheck` — states its law
without importing the whole primitive interface. Checked by the known answer,
the tamper tests, the length law and the `e = 1` differential
(`test/CryptoTest.lean`). -/
axiom rs256Verify_standard (k : Rs256.PublicKey) (m s : ByteArray) :
    Crypto.rs256Verify k m s = Rs256.verifySpec k m s

end Prim.Openssl

end Crypto
