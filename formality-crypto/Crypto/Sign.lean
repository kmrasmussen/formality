-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.RsaKey
public import Crypto.Es256Key
public import Crypto.Es256Sig
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.RsaKey
import all Crypto.Es256Key
import all Crypto.Es256Sig

public section

/-!
# `Crypto.Sign` — signing as one interface whose meaning is the specification

Kasper, 2026-11-14: apps contain their own
authorization server, issuing signed JWTs (RFC 9068) on Cloudflare Workers as
well as natively. Until this module, signing was OpenSSL called directly
(`Crypto.rs256Sign`, `Crypto.Es256.sign`), and formality-jose's `SigningKey`
held OpenSSL's key types — so every JWS a program could build named OpenSSL in
its type, and a Worker, whose private key is a non-extractable WebCrypto key the
platform holds, had no way to sign at all.

## What a signature means

Not "what OpenSSL returned". **A signature is bytes the specification's
verifier accepts** under the signer's public key:

| | the value | its meaning |
|---|---|---|
| RS256 | `Rs256.Signed pub m` | `bytes` with `Rs256.verifySpec pub m bytes = true` (RFC 8017 §8.2.2) |
| ES256 | `Es256.Signed pub m` | a `Signature` with `Es256.verifySpec pub.x pub.y m signature = true` (FIPS 186-5 §6.4.2) |

The proof is a field, so a value that does not verify has no inhabitant. In
particular the old contract of `Crypto.rs256Sign` — "empty on any failure; empty
is never a valid signature, so the failure is closed" — is now a theorem rather
than a hope: a released RS256 signature has exactly `k` octets
(`Crypto.Prim.Rs256.Signed.size`, from RFC 8017 §8.2.2 step 1).

## The interface: a signer

`Rs256.Signer M` / `Es256.Signer M` is **one key a host holds**, as a program
sees it: its public half, and the host's answer, in the monad `M`, to "sign
this" — a `Signed` value, or `none` (refused: the host holds no such key, or
its signature did not verify; closed either way). The program never holds the
private key: the capability is a function the host built, so the secret lives
only in the host module that built it. That is the **secret side** of the
secret/public split: there is no pure signer, because we do not
hand-roll RSA or ECDSA (CLAUDE.md), and no module that a Worker links can build
one from key bytes.

| backend | runs on | the key | the proof comes from |
|---|---|---|---|
| `Rs256.Signer.openssl` / `Es256.Signer.openssl` (`Crypto.RsaSign`, `Crypto.Es256Sign`) | natively | in the process (PEM / scalar), OpenSSL signing | OpenSSL's **verifier** run on the signature before it is released: `Prim.Openssl.rs256Verify_standard` / `es256Verify_standard` |
| `Rs256.Signer.prim` / `Es256.Signer.prim` (`Crypto.Prim.Core`) | wherever the crypto effect is answered | named by its `Purpose`; the host resolves it | whatever the host's answer to `Op.rs256Sign`/`Op.es256Sign` carries: natively the line above (`Prim.Openssl.interpSigning`); on a Worker WebCrypto's `sign` checked by WebCrypto's `verify` under its ticket (`webcrypto_rs256`/`webcrypto_es256`, the Worker host) |

**No backend's signer is trusted.** Each proof is earned by running the
specification's verifier (as the host implements it) on the signature before
release — the fault-attack countermeasure (Boneh, DeMillo, Lipton 1997) made a
type. So adding signing added **no axiom** on either host: the only claims
about a platform remain the verifiers' (one each), which already existed.

## The published key is canonical

`Rs256.Signer.canonical`: the RSA public half a signer publishes is in RFC 7518
§2's minimal octets (`Rs256.PublicKey.canonical`), because a signer's public key
is what its JWK publishes and a publisher MUST write the minimal octets. It is
what lets formality-jose state that the key a relying party reads back from the
published JWK is the key every signature verifies under, with no conversion
between them.

**A signer has a private constructor** (the secret side's mint discipline,
the pattern of `HmacSha256.SecretBackend`): it is built only where a
host's key is — `Signer.openssl` (`Crypto.RsaSign`, `Crypto.Es256Sign`: the key
in the process, OpenSSL) and `Signer.prim` (`Crypto.Prim.Core`: no key at all,
a purpose naming the host's) — each reaching the one private mint `ofHost` by
`import all`, the mint set
pinned in `CryptoAll` (`#mints`). So no module can wrap key bytes in a closure
that computes a signature in our own memory and call it a signer: there is no
pure signer, by construction rather than by convention. (The proof field
already made a WRONG signature impossible; the private constructor makes an
UNSANCTIONED signer impossible.)

This module links nothing (pinned in `CryptoAll`): a Worker's module names the
interface and the values, never a backend.
-/

namespace Crypto

universe u

namespace Rs256

/-- **An RS256 signature over `m` that RFC 8017 §8.2.2 accepts under `pub`**
(RSASSA-PKCS1-v1_5 / SHA-256). The proof is a field: bytes that do not verify
are not a `Signed`. -/
structure Signed (pub : PublicKey) (m : ByteArray) where
  bytes : ByteArray
  valid : verifySpec pub m bytes = true

/-- **An RS256 signer**: one key a host holds — its public half (canonical,
as published) and, per message, the host's signature with its proof, or a
refusal. See the module docstring. -/
structure Signer (M : Type → Type u) where
  private mk ::
  publicKey : PublicKey
  /-- The public half is written in RFC 7518 §2's minimal octets — the key the
  signer's JWK publishes. -/
  canonical : publicKey.canonical = publicKey
  sign : (m : ByteArray) → M (Option (Signed publicKey m))

/-- **The one mint** of `Signer`: private, so only this module and the host
modules that reach it by `import all Crypto.Sign` build a signer
(`Signer.openssl`, `Signer.prim`; pinned in `CryptoAll` by `#uses`). The
constructor itself is applied only here — fl-audit refuses a private
constructor applied from another module. -/
private def Signer.ofHost {M : Type → Type u} (publicKey : PublicKey) (canonical : publicKey.canonical = publicKey)
    (sign : (m : ByteArray) → M (Option (Signed publicKey m))) : Signer M :=
  ⟨publicKey, canonical, sign⟩

end Rs256

namespace Es256

/-- **An ES256 signature over `m` that FIPS 186-5 §6.4.2 accepts at the point
`pub`** (ECDSA P-256 / SHA-256). The value, not an encoding: JOSE writes it
as `R ‖ S` (`raw`), WebAuthn as DER. -/
structure Signed (pub : PublicKey) (m : ByteArray) where
  signature : Signature
  valid : verifySpec pub.x pub.y m signature = true

/-- The signature in RFC 7518 §3.4's 64-octet `R ‖ S`. `@[expose]`: a projection
onto the wire layout, no algorithm behind it. -/
@[expose] def Signed.raw {pub : PublicKey} {m : ByteArray} (s : Signed pub m) : Sig.Raw := ⟨s.signature⟩

/-- **An ES256 signer**: one key a host holds — its public point and, per
message, the host's signature with its proof, or a refusal. -/
structure Signer (M : Type → Type u) where
  private mk ::
  publicKey : PublicKey
  sign : (m : ByteArray) → M (Option (Signed publicKey m))

/-- **The one mint** of `Signer`, as `Rs256.Signer.ofHost`. -/
private def Signer.ofHost {M : Type → Type u} (publicKey : PublicKey)
    (sign : (m : ByteArray) → M (Option (Signed publicKey m))) : Signer M :=
  ⟨publicKey, sign⟩

end Es256

end Crypto
