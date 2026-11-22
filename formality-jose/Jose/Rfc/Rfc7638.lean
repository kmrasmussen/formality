-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7638.Core
public import Crypto.Sha256

public section

/-!
# JWK Thumbprint (RFC 7638)

`Jose.Rfc.Rfc7638.Core` — the canonical form, the hash input and
`JwkThumbprint` — and, here, the digest: `VerificationKey.thumbprint`, SHA-256
of the hash input by **the host's `Crypto.Sha256.Backend`**.

Until 2026-11-14 the digest was `Crypto.sha256` — OpenSSL behind an `@[extern]`
— in a module of its own (`Jose.Rfc.Rfc7638.Openssl`), so that a
reader of the type alone did not link OpenSSL. Every caller of the thumbprint
(the OAuth layer's DPoP check, an authorization server's binding transactions) was
bound to OpenSSL through it, and none could run on a Worker. Now the thumbprint
names *a* SHA-256 — a function with the proof that it is FIPS 180-4's — and
the host picks which: `.openssl` in a native server, `.pure` in a Worker's
module. The choice is invisible to every theorem (`Crypto.Sha256.hash_eq`
rewrites any backend to the definition), and the `…Openssl` module is gone:
there is nothing OpenSSL-specific left to put in it.

**The digest is now provable.** Because the backend is the definition up to
`hash_eq`, the thumbprint of RFC 9449 §6.1's example key is a kernel-checked
theorem (`Jose.Theory.Thumbprint.thumbprint_rfc9449`), not only a suite check.
-/

namespace Jose

/-- **The JWK SHA-256 Thumbprint of a key** (RFC 7638 §3): SHA-256 of the
UTF-8 octets of `thumbprintInput`, base64url-encoded — SHA-256 by the host's
backend. -/
def VerificationKey.thumbprint [Crypto.Sha256.Backend] (k : VerificationKey) : JwkThumbprint :=
  ⟨Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash k.thumbprintInput.toUTF8)⟩

/-- **The thumbprint is the RFC's, whatever the backend**: FIPS 180-4's
SHA-256 (`Crypto.Prim.sha256Spec`) of the hash input, base64url-encoded. -/
theorem VerificationKey.thumbprint_spec [Crypto.Sha256.Backend] (k : VerificationKey) :
    k.thumbprint =
      ⟨Rfc4648.encodeString .base64urlUnpadded (Crypto.Prim.sha256Spec k.thumbprintInput.toUTF8)⟩ := by
  simp [VerificationKey.thumbprint]

end Jose
