# formality-rfc8949

RFC 8949, Concise Binary Object Representation (CBOR), as a verified library that imports nothing but Lean core: a total decoder that accepts exactly the well-formed encodings, the encoder it inverts, the §2 data model with §5.3 validity as a separate predicate, §4.2.1 deterministic encoding as a decided predicate with an encoder proved to produce it, and the CTAP2 canonical profile that WebAuthn uses. It is the first rung of the passkey ladder (CBOR, COSE, ES256, WebAuthn L3, passkey login).

## Status

Working. Built 2026-11-07 (FP-vy95q2w0), with a `ByteArray` fast path added 2026-11-11. The theorems include `decode_encode` (the decoder inverts the encoder), `decodeDet_unique` (non-malleability at the byte level), `toDet_deterministic`, `Ctap2.decode_iff`, and the Appendix A vectors checked by the kernel (`Rfc8949.Vectors`). The `ByteArray` entry points (`Rfc8949.Bytes`) are proved equal to the `List UInt8` reference and replace it at run time by `@[csimp]`. The requirement-by-requirement evidence is [formality-standards](../formality-standards)' `RFC8949-MATRIX.md`.

The honest wall (NOTES.md): floats rest on the binary16/32 widening being IEEE's, which is tested, not proved; byte and text strings are held as lists inside `Item` and `Value`, which costs time on large payloads; the reference encoder is not tail recursive. Not built: the length-first profile (§4.2.3), CBOR to JSON (§6), diagnostic notation (§8), streaming (§5.1), and tags beyond 1–5.

Its dependents are [formality-cose](../formality-cose) and [formality-webauthn](../formality-webauthn).

## Building and using

From the package directory:

```
lake build                  # the Rfc8949 library and the rfc8949test suite
lake exe rfc8949test
lake exe rfc8949bench       # timings for NOTES.md; not a default target and not in the gate
```

The library itself requires nothing; the `formality-core` requirement is for the suite's `Check` and `Formality.Spec` only. `tool/mutations.sh` holds the hand mutations.

[NOTES.md](NOTES.md) is the reviewer's document: why a package of its own, the ecosystem check, the design, what is proved, where CTAP2 departs from §4.2.1, the `ByteArray` path, the honest wall, and the decisions left for Kasper.

## Depending on it

`formality-rfc8949` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.1.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc8949"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.1.0"
subDir = "formality-rfc8949"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc8949» from git "https://github.com/kmrasmussen/formality" @ "v0.1.0" / "formality-rfc8949"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
