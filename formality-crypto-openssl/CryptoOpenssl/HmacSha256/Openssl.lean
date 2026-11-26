-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.HmacSha256
public import Crypto.HmacSha256.Secret
public import CryptoOpenssl.Hmac
-- `SecretBackend`'s one mint (`ofHost`) is private to `Crypto.HmacSha256.Secret`;
-- this module is the host that applies it (`#uses`, `CryptoAll.lean`).
-- A cross-package `import all`: how a host mints the interface's capability
-- across a package boundary — a `#mints`-pinned public mint, or Lake's
-- `allowImportAll`. Every other line the host owed is gone: its proofs cite
-- formality-crypto's laws.
import all Crypto.HmacSha256.Secret
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Hmac

public section

/-!
# `Crypto.HmacSha256.Openssl` — OpenSSL's HMAC-SHA256, as a backend

The native backend: `Crypto.hmacSha256` (OpenSSL's one-shot `HMAC()`,
`c/crypto.c`, which cleanses its context), with the one named axiom that makes
it an `HmacSha256.Backend` — **OpenSSL's HMAC-SHA256 is RFC 2104's over FIPS
180-4's SHA-256** (`hmacSha256_standard`). The right-hand side is a definition
(`Prim.hmacSha256Spec`), so the axiom is a claim one can test, and `cryptotest`
does: RFC 4231 through both, and a differential of the two over keys of every
length from 0 to 200 bytes and random messages.

The axiom keeps its name (`Crypto.Prim.Openssl.hmacSha256_standard`), which
every `#print axioms` pin in the tree spells; it moved here from
`Crypto.Prim.Openssl`, as `sha256_standard` moved to
`Crypto.Sha256.Openssl`, so a host choosing this backend imports HMAC's binding
and nothing else of OpenSSL's interface.

**It is also the native SECRET backend**: `SecretBackend.openssl`,
the one `HmacSha256.SecretBackend` in the tree, minted here because OpenSSL's
`HMAC()` computes in its own context and clears it — a host primitive
(`Crypto.HmacSha256.Secret`, `Placement.host`). A native executable chooses it
once: `instance : Crypto.HmacSha256.SecretBackend :=
Crypto.HmacSha256.SecretBackend.openssl`, which provides the public `Backend`
as well.
-/

namespace Crypto

namespace Prim.Openssl

/-- **OpenSSL's HMAC-SHA256 is RFC 2104's.** Checked by RFC 4231, and by the
differential against `Prim.hmacSha256Spec` (`cryptotest`). -/
axiom hmacSha256_standard (k m : ByteArray) : Crypto.hmacSha256 k m = hmacSha256Spec k m

end Prim.Openssl

namespace HmacSha256

/-- **The native backend: OpenSSL's HMAC-SHA256**, by `hmacSha256_standard`. -/
@[instance_reducible] def Backend.openssl : Backend :=
  ⟨Crypto.hmacSha256, Prim.Openssl.hmacSha256_standard⟩

/-- **The native secret backend: OpenSSL's HMAC-SHA256, declared a host
primitive.** The secret's intermediate values (`K' ⊕ ipad`, the inner digest,
`K' ⊕ opad`) live in OpenSSL's own context, which `HMAC()` clears as it frees
it before returning: our heap receives the tag (`Placement.host`). That is a claim about
C code, stated and not proved — the same status as `CRYPTO_memcmp`'s
constant-timeness in `Crypto.Hmac`.

Unexposed (the default): its body names `ofHost`, private to
`Crypto.HmacSha256.Secret`, which an importer cannot see; nothing needs to
unfold it — every theorem about a secret operation is stated over any
`[SecretBackend]`. -/
@[instance_reducible] def SecretBackend.openssl : SecretBackend :=
  SecretBackend.ofHost Backend.openssl

end HmacSha256
end Crypto
