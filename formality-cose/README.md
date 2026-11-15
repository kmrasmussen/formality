# formality-cose

COSE (RFC 9052 structures, RFC 9053 algorithms), as much of it as WebAuthn needs: the COSE_Key, the EC2 key type on curve P-256, the algorithm identifiers WebAuthn names (ES256, EdDSA, RS256), and the checks that admit a key for ES256 verification. A pure codec over the CBOR of [formality-rfc8949](../formality-rfc8949), with no FFI; it is the second rung of the passkey ladder (CBOR, COSE, ES256, WebAuthn L3, passkey login).

## Status

Working within its scope (FP-8g151tme, 2026-11-07). Built: `Cose.Rfc9052.Key` (the COSE_Key and its common parameters), `Cose.Rfc9053.Ec2` (EC2 on P-256, read by `Ec2.ofValue`, which accepts exactly a stated `Accepts` predicate), `Cose.Use` (ES256 admission, `Es256Key`), `Cose.Registry` (algorithm and key-type identifiers) and `Cose.Vectors` (RFC 9052 Appendix C.7's keys, checked by the kernel). Not built: any COSE message (Sign, Sign1, Encrypt, Mac), key sets, and the OKP and RSA key types, which are named in the registry and refused by `kty`. The requirement-by-requirement evidence is [formality-standards](../formality-standards)' `RFC9052-MATRIX.md` and `RFC9053-MATRIX.md`.

Two declared strengthenings, proposed in NOTES.md and awaiting Kasper's acceptance: a key with an unknown label is refused (COSE has no criticality mechanism for keys, so skipping a label can widen a key's use), and ES256 is admitted only over P-256.

The honest wall: whether a point is on P-256 is curve arithmetic, which is [formality-crypto](../formality-crypto)'s (OpenSSL) and is called by [formality-webauthn](../formality-webauthn), never here; every theorem in this package is about bytes. Non-malleability at the COSE level (one key, one encoding) is not proved.

## Building and using

From the package directory:

```
lake build             # the Cose library and the cosetest suite
lake exe cosetest
```

The library imports only formality-rfc8949 and Lean core; the `formality-core` requirement is for the suite's `Check` and `Formality.Spec` only.

[NOTES.md](NOTES.md) is the reviewer's document: why a package of its own, the ecosystem check, the scope and design, the declared strengthenings, what is proved, the honest wall, and the decisions left for Kasper.

## Depending on it

`formality-cose` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.1.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-cose"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.1.0"
subDir = "formality-cose"
```

or in a `lakefile.lean`:

```lean
require «formality-cose» from git "https://github.com/kmrasmussen/formality" @ "v0.1.0" / "formality-cose"
```

It requires `formality-rfc8949`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
