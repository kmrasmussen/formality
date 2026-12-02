# formality-cose

COSE (RFC 9052 structures, RFC 9053 algorithms), as much of it as WebAuthn needs: the COSE_Key, the EC2 key type on curve P-256, the algorithm identifiers WebAuthn names (ES256, EdDSA, RS256), and the checks that admit a key for ES256 verification. A pure codec over the CBOR of [formality-rfc8949](../formality-rfc8949), with no FFI.

## Status

Working within its scope (2026-11-07). Built: `Cose.Rfc9052.Key` (the COSE_Key and its common parameters), `Cose.Rfc9053.Ec2` (EC2 on P-256, read by `Ec2.ofValue`, which accepts exactly a stated `Accepts` predicate), `Cose.Use` (ES256 admission, `Es256Key`), `Cose.Registry` (algorithm and key-type identifiers) and `Cose.Vectors` (RFC 9052 Appendix C.7's keys, checked by the kernel). Not built: any COSE message (Sign, Sign1, Encrypt, Mac), key sets, and the OKP and RSA key types, which are named in the registry and refused by `kty`.

Two declared strengthenings, stricter than the RFCs (see "Declared strengthenings" below): a key with an unknown label is refused, and ES256 is admitted only over P-256.

The honest wall: whether a point is on P-256 is curve arithmetic, which belongs to a cryptography library (OpenSSL, through FFI) called by whatever verifies the signature, never here; every theorem in this package is about bytes. Non-malleability at the COSE level (one key, one encoding) is not proved.

## Building and using

From the package directory:

```
lake build             # the Cose library and the cosetest suite
lake exe cosetest
```

The library imports only formality-rfc8949 and Lean core; the `formality-core` requirement is for the suite's `Check` and `Formality.Spec` only.

## Declared strengthenings

Each is stricter than the standard, refines it (every key this package accepts is one the RFCs allow), and is stated with the attack it blocks.

* **`cose-unknown-labels`.** *RFC 9052 §7 permits* a reader to skip a label it does not know (the grammar is `* label => values`). *This package* refuses a key with any label outside RFC 9052 Table 4's common parameters and RFC 9053 Table 19's `crv`, `x`, `y` (`Error.unknownLabel`), and refuses a private key `d` with its own error (`Error.privateKey`). *Attack blocked:* COSE has no criticality mechanism for keys (`crit` is a header parameter, §3.1, and §3 excludes keys from the header buckets), so an unknown label may restrict the key, as `key_ops` does, and a reader that skips it silently widens the key's use; a `d` in a public key is private material that a reader storing what it gets would store. It follows §7's own rule for a key "not understood by an application": "that key is ignored". *Cost:* a conforming peer may send a private-use label (below −65536); its key is refused.
* **`es256-p256-only`.** *RFC 9053 §2.1 permits* ECDSA on P-256, P-384 and P-521, and only "suggests" SHA-256 with P-256. *This package* admits ES256 only over P-256 (`Es256Key` holds a `P256Key`). *Attack blocked:* §2.1.1's curve substitution, for which the RFC's own remedy is "to restrict the overall set of curves". *Cost:* none for WebAuthn, whose ES256 is P-256.

## Depending on it

`formality-cose` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-cose"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-cose"
```

or in a `lakefile.lean`:

```lean
require «formality-cose» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-cose"
```

It requires `formality-rfc8949`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
