# formality-crypto

The crypto interface of the Formality stack and its specifications, in pure Lean: the operations a host answers (`Crypto.Prim.Core`), SHA-256 and HMAC as definitions, HKDF, purpose-bound keys, the formats of sealed tokens and AEAD, the RSA and P-256 key types. It links no C, states no axiom about C, and builds with neither Nix nor OpenSSL. Whoever answers the operations natively is a host in a separate package (OpenSSL), which is not part of this release; on a Cloudflare Worker it is WebCrypto.

## Status

Working. Split from the OpenSSL host on 2026-11-18, so that a release can carry the interface with no C. The host's modules are `CryptoOpenssl.*` (two packages cannot share a module root); this package keeps `Crypto.*`, and namespaces did not change. `Crypto.Pure` imports them all.

- `Crypto.Prim.Core` — the interface: `Op`, `Answers`, each answer a verdict carrying the proof it is the specification's; the one axiom here, `standard_lawful`, says the functions the standards define obey the interface's laws (consistent by `model_lawful`).
- `Crypto.Fips180_4`, `Crypto.Sha256` — SHA-256 as a definition, and `Sha256.Backend`, "a SHA-256 with the proof it is that definition".
- `Crypto.TimingSafeEq` — "a timing-safe equality": a comparison with the proof it decides byte equality (`TimingSafeEq.pure` is `decide (a = b)`; `TimingSafeEq.openssl` is `CRYPTO_memcmp` in the host). Timing is prose, not a law.
- `Crypto.HmacSha256`, `Crypto.HmacSha256.Secret`, `Crypto.Hkdf` — RFC 2104 over it, the secret-side backend, RFC 5869.
- `Crypto.MacKey`, `Crypto.SealKey`, `Crypto.RootKey.InProcess`, `Crypto.Purpose` — keys by purpose and algorithm, derived from a root.
- `Crypto.Sealed.Core`, `Crypto.Sealed.Prim`, `Crypto.Aead.Core` — the sealed-token format and the AEAD interface over any host's cipher.
- `Crypto.RsaKey`, `Crypto.Es256Key`, `Crypto.Es256Sig`, `Crypto.P256`, `Crypto.Sign` — key types (RS256 at least 2048 bits, P-256 points checked), the exact ES256 signature reader, signers with private constructors.
- `Crypto.Random`, `Crypto.BigEndian`, `Crypto.TokenPayload` — the CSPRNG's typed entry (libuv's), big-endian integers, the token payload.

The honest wall: nothing here says a host is correct. A host's verdicts are assumed to meet the specifications, and that assumption lives in the host: natively as named axioms in the OpenSSL host package (`rs256Verify_standard`, `sha256_standard`, …), which show in `#print axioms` of every theorem about a native answer. The theorems of this package, and of formality-jose over it, state nothing of any host.

## Building and using

```
lake build
```

builds the library from the package directory; its lakefile is declarative (`lakefile.toml`), runs nothing at elaboration, and needs only Lean and Lake. The suite is `cryptopuretest` (`lake exe cryptopuretest`): published vectors run through the pure definitions as compiled code, with no host consulted — NIST CAVP SHA-256 (`SHA256ShortMsg` 65, `SHA256LongMsg` 64, `SHA256Monte` 100 checkpoints; files and hashes in `test/nist-cavp/PROVENANCE.md`), RFC 4231 HMAC-SHA256 cases 1–7 (case 5 as the published 128-bit truncation), and RFC 5869 HKDF-SHA256 A.1–A.3. A host's suite runs the same vectors against its own answers. This package's kernel-decided vectors (FIPS 180-4's digests, RFC 4231's tags) are elaborated when `Crypto.PureAll` builds.

## Depending on it

`formality-crypto` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-crypto"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-crypto"
```

or in a `lakefile.lean`:

```lean
require «formality-crypto» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-crypto"
```

It requires `formality-core`, `formality-rfc4648`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
