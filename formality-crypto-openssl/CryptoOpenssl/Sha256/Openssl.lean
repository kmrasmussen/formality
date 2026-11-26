-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Sha256
public import CryptoOpenssl.Hmac
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Hmac

public section

/-!
# `Crypto.Sha256.Openssl` — OpenSSL's SHA-256, as a backend

The native backend: `Crypto.sha256` (`EVP_Digest`, `c/crypto.c`), with the one
named axiom that makes it a `Sha256.Backend` — **OpenSSL's SHA-256 is FIPS
180-4's** (`sha256_standard`). The right-hand side is now a definition
(`Crypto.Fips180_4.sha256`), so the axiom is a claim one can
*test*, and `cryptotest` does: NIST CAVP's byte-oriented SHA-256 files through
both, and a differential of the two over every length from 0 to 1 000 bytes
and over random messages.

The axiom keeps its name (`Crypto.Prim.Openssl.sha256_standard`), which every
`#print axioms` pin in the tree spells; it moved here from
`Crypto.Prim.Openssl` so that a host choosing this backend imports SHA-256's
binding and nothing else of OpenSSL's.
-/

namespace Crypto

namespace Prim.Openssl

/-- **OpenSSL's SHA-256 is FIPS 180-4's.** Checked by NIST CAVP's
`SHA256ShortMsg.rsp`, `SHA256LongMsg.rsp` and `SHA256Monte.rsp`, and by the
differential against `Crypto.Fips180_4.sha256` (`cryptotest`). -/
axiom sha256_standard (m : ByteArray) : Crypto.sha256 m = sha256Spec m

end Prim.Openssl

namespace Sha256

/-- **The native backend: OpenSSL's SHA-256**, by `sha256_standard`. -/
@[instance_reducible] def Backend.openssl : Backend := ⟨Crypto.sha256, Prim.Openssl.sha256_standard⟩

end Sha256
end Crypto
