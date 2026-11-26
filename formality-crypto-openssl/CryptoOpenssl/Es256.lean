-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Es256Key
public import Crypto.Es256Sig
public import CryptoOpenssl.Es256.Openssl

public section

/-!
# ES256 (ECDSA P-256 / SHA-256): both halves

An umbrella, every name where it was before the module was split:

| module | holds | links OpenSSL? |
|---|---|---|
| `Crypto.Es256Sig` | `Signature`, `Sig.Raw` (JOSE `R ‖ S`), `Sig.Der` (WebAuthn), their exact parsers | no |
| `Crypto.Es256Key` | `PublicKey`, `ofPoint?` (deciding `OnCurve` in Lean), the specification `verifySpec` | no |
| `Crypto.Es256.Openssl` | the `@[extern]`s, `OpenSsl.pointCheck_iff`/`verify_negS`, `ofCoords?`, `verify`/`verifyDer`/`verifyRaw`, and `Prim.Openssl.es256Verify_standard` (the native verifier IS `verifySpec`) | yes |

A pin that must keep OpenSSL's ECDSA out of a closure forbids
`Crypto.Es256.Openssl` (or `Crypto.Es256`, which now prefixes only this
umbrella and the native half).
-/
