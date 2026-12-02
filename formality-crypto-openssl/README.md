# formality-crypto-openssl

The OpenSSL host of the Formality stack's crypto interface, in Lean 4: the
operations a host answers (`Crypto.Prim.Core`, in
[formality-crypto](../formality-crypto)), implemented over OpenSSL through
`@[extern]` bindings, with the C in `c/crypto.c` and the trust each binding
rests on stated as a named axiom beside it. HMAC-SHA256, SHA-256, HKDF,
constant-time comparison, AEAD, RS256 and ES256, MAC'd and sealed tokens.

Cryptography is never hand-rolled here: every primitive is OpenSSL's, and the
randomness is libuv's CSPRNG. What this package adds is the part OpenSSL
cannot give — the Lean types and theorems a caller needs, and a statement of
exactly what is assumed.

## What it provides, by module

- `Crypto.Hmac`, `Crypto.Sha256`, `Crypto.Fips180_4` — HMAC-SHA256,
  PBKDF2-HMAC-SHA256, and SHA-256 both as a pure FIPS 180-4 definition and as
  an OpenSSL backend proved equal to it (`Crypto.Prim.Openssl.sha256_standard`);
  protocol code takes either as a `Crypto.Sha256.Backend`.
- `Crypto.Hkdf`, `Crypto.MacKey` — HKDF-SHA256 (RFC 5869) and purpose-bound MAC
  keys derived from a deployment's root key.
- `Crypto.Token`, `Crypto.Sealed`, `Crypto.Aead` — MAC'd tokens with the expiry
  inside the MAC, sealed tokens, AES-256-GCM and ChaCha20-Poly1305.
- `Crypto.Rsa`, `Crypto.RsaSign` — RS256 verification, and signing for an
  authorization server (not imported by `Crypto`).
- `Crypto.Es256`, `Crypto.Es256Sign` — ES256 verification with P-256 point
  validation, and signing for a software authenticator (not imported by
  `Crypto`).
- `Crypto.Prim` — cryptography as an effect: the operations as a typed
  interface with an OpenSSL interpreter (`CryptoOpenssl.Prim.Openssl`), and the
  ticketed verdicts a Worker host answers with its own crypto
  (`CryptoOpenssl.Prim.Ticket`).
- `Crypto.TimingSafeEq` — byte equality as an interface, whose OpenSSL backend
  is `CRYPTO_memcmp` (`CryptoOpenssl.TimingSafeEq`).

Base64, base64url and hex are not here: they are
[formality-rfc4648](../formality-rfc4648), one proved codec for all five
encodings.

The modules are `CryptoOpenssl.*`; the namespaces are `Crypto.*`, so
`Crypto.rs256Verify` is declared by module `CryptoOpenssl.Rsa`. The umbrella
module is `CryptoOpenssl`, which also brings the pure `Crypto.*` modules;
`CryptoAll` is the audit root, which imports the ones `Crypto` deliberately
does not (the signing halves) so `lake build` elaborates every binding.

## What is assumed, and what is checked

Three kinds of statement live here, and they are kept apart:

| statement | where | how it is known |
|---|---|---|
| the functional law of a primitive (what a caller may conclude) | a theorem over the binding, e.g. `Crypto.verifyTokenAt_checked_under`, `OpenSsl.ofCoords?_isSome`, `OpenSsl.open_sealWith`, `OpenSsl.eq_seal_of_open` | kernel-checked, from the axiom or as a definition |
| OpenSSL answers as the standard says for this primitive | a named axiom beside the `@[extern]`, e.g. `Crypto.Prim.Openssl.rs256Verify_standard`, `…es256Verify_standard`, `…aesGcm_standard`, `…hmacSha256_standard`, `…sha256_standard`, `…constantTimeEq_standard`, `Crypto.Aead.Raw.opensslLawful` | a stated assumption: `#print axioms` names it on every theorem that rests on it |
| the answers are right on published vectors | `cryptotest` | RFC 4231 (HMAC), RFC 5869 (HKDF), FIPS 180-4 (SHA-256), NIST CAVP SP 800-38D (AES-256-GCM), Project Wycheproof (ECDSA P-256, ECDH P-256 points, AES-GCM, ChaCha20-Poly1305), plus round trips, decode rejections and tamper tests |

So a proof about a protocol built on this package says which OpenSSL facts it
rests on, rather than hiding them. `#print axioms` is the audit: Lean's three
(`propext`, `Classical.choice`, `Quot.sound`) plus the axioms named above, and
nothing else.

Base64's canonical-decoding strictness, the API tags and the point encodings
(`Sig.Der` for WebAuthn's ASN.1 DER, `Sig.Raw` for JOSE's `R ‖ S`) are Lean
definitions with `…_iff` theorems, not assumptions.

## The honest wall

- **The FFI's behaviour is an assumption, not a theorem.** A named axiom says
  what OpenSSL is claimed to compute; nothing in Lean checks C. That is the
  whole point of naming them, and why the vector corpus is the other half of
  the evidence.
- **The constant-time claim cannot be tested here.** `CRYPTO_memcmp` is
  constant-time, so far as OpenSSL is concerned; this suite cannot measure
  timing, and makes no claim about it. A pure-Lean comparison cannot be
  constant-time at all — the compiler may short-circuit and Lean's semantics
  allow a branch on the data — which is why equality is an interface here with
  the OpenSSL backend, and not a fold.
- **Entropy quality is the platform's.** Randomness is libuv's CSPRNG
  (`Crypto.randomBytes`), not this package's.
- The trust statements are per binding. Two of them
  (`pointCheck_iff`, `verify_negS`) say what P-256 point validation and ECDSA
  verification compute; the rest are the `_standard` axioms above.

## Building and using

From the package directory, in a release checkout of the repository:

```
lake build
lake exe cryptotest      # runs the vectors; exits non-zero on any failure
```

The C is compiled with the Lean toolchain's own `leanc`, so no system `cc` is
needed. Dependents inherit the link arguments through the `opensslLink`
response file, so they need no link flags of their own.

## Finding OpenSSL

The lakefile discovers OpenSSL at elaboration, taking the first of these that
answers:

1. `OPENSSL_DIR` — a prefix with `include/` and `lib/` (or `lib64/`) under it.
2. `FORMALITY_OPENSSL_DEV` / `FORMALITY_OPENSSL_OUT` — what this tree's flake
   dev shell exports. They are pinned by `flake.lock` and outrank pkg-config,
   so a `PKG_CONFIG_PATH` entry cannot quietly name a different OpenSSL than the
   one the tree is tested against.
3. `pkg-config openssl` — the distribution's development package, or whatever
   `PKG_CONFIG_PATH` names.
4. `nix-build '<nixpkgs>' -A openssl.{dev,out}`, with a GC root per store path
   under `.nix-gcroots/`.

Whichever answers is printed, once, with the version its headers declare. **The
floor is OpenSSL 3.5 (LTS)**, and a lower one is refused by name of the version
found: the bindings themselves need only the 3.0 provider API (`EVP_PKEY_fromdata`),
so 3.5 is a deliberate restriction to the line this tree states its OpenSSL
facts over.

### Building without Nix

`libssl-dev` (or `openssl-devel`) and `pkg-config` are enough — the
distribution's OpenSSL is found by pkg-config, no environment variable needed:

```
apt install build-essential pkg-config libssl-dev
pkg-config --modversion openssl     # 3.5.0 or later, or see below
lake build
lake exe cryptotest
```

Debian 12 (bookworm) and Ubuntu 24.04 ship OpenSSL 3.0.x, which the floor
refuses. There, build 3.5 or newer into a prefix and name it (in an OpenSSL
source tree):

```
./Configure --prefix=/opt/openssl-3.6 --libdir=lib shared
make -j && make install_sw
OPENSSL_DIR=/opt/openssl-3.6 lake build
```

`OPENSSL_DIR` set but unusable is an error, never a silent fallback — the same
holds for a half-set `FORMALITY_OPENSSL_DEV`/`_OUT` pair.

On a distribution no `nix-build` is run and no glibc include directory is added:
the compiler's own defaults are right there. If the toolchain's `leanc` cannot
see them, `FORMALITY_GLIBC_DEV` names one or more include directories or
prefixes (colon-separated) to pass as `-isystem`.

The discovery is exercised by `bin/discovery-selftest` — seven cases, each
asserted in both directions, including the empty-`OPENSSL_DIR` refusal and the
3.5 floor. It is not a gate suite, but the gate does reach this code: the
generator loads every lakefile through Lake, so regenerating the workspace
elaborates them and runs the discovery. What neither runs is the C object and
link jobs, which build this package's C from `native.toml` against the build's
own OpenSSL repositories. Run the selftest inside `nix develop`.

## Test data

`test/nist-cavp/` holds NIST CAVP vectors and `test/wycheproof/` holds Project
Wycheproof vectors, both copied unmodified; each directory's `PROVENANCE.md`
states where they came from, the commit or archive, and the SHA-256 of every
file. The suite refuses to pass if a file is missing or its case count changes:
an empty corpus is a failure, not a skip.

## Depending on it

`formality-crypto-openssl` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-crypto-openssl"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-crypto-openssl"
```

or in a `lakefile.lean`:

```lean
require «formality-crypto-openssl» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-crypto-openssl"
```

It requires `formality-core`, `formality-crypto`, `formality-rfc4648`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
