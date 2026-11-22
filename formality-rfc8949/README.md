# formality-rfc8949

RFC 8949, Concise Binary Object Representation (CBOR), as a verified library that imports nothing but Lean core: a total decoder that accepts exactly the well-formed encodings, the encoder it inverts, the §2 data model with §5.3 validity as a separate predicate, §4.2.1 deterministic encoding as a decided predicate with an encoder proved to produce it, and the CTAP2 canonical profile that WebAuthn uses.

## Status

Working. Built 2026-11-07, with a `ByteArray` fast path added 2026-11-11. The theorems include `decode_encode` (the decoder inverts the encoder), `decodeDet_unique` (non-malleability at the byte level), `toDet_deterministic`, `Ctap2.decode_iff`, and the Appendix A vectors checked by the kernel (`Rfc8949.Vectors`). The `ByteArray` entry points (`Rfc8949.Bytes`) are proved equal to the `List UInt8` reference and replace it at run time by `@[csimp]`. Every encoder takes only what CBOR can spell: an `EncodableValue` for a data-model value, a `ShapedItem` for an encoded item (an item whose every head fits its width), so `.uint (2 ^ 64)` and the reserved two-byte simple values are not inputs.

The honest wall: floats rest on the binary16/32 widening being IEEE's, which is tested, not proved; byte and text strings are held as lists inside `Item` and `Value`, which costs time on large payloads; the reference encoder is not tail recursive. Not built: the length-first profile (§4.2.3), CBOR to JSON (§6), diagnostic notation (§8), streaming (§5.1), and tags beyond 1–5.

In this release, [formality-cose](../formality-cose) depends on it.

## Building and using

From the package directory:

```
lake build                  # the Rfc8949 library and the rfc8949test suite
lake exe rfc8949test
lake exe rfc8949bench       # timings; not a default target and not run by CI
```

The library itself requires nothing; the `formality-core` requirement is for the suite's `Check` and `Formality.Spec` only. `tool/mutations.sh` holds the hand mutations.

## Depending on it

`formality-rfc8949` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.3.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc8949"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.3.0"
subDir = "formality-rfc8949"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc8949» from git "https://github.com/kmrasmussen/formality" @ "v0.3.0" / "formality-rfc8949"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
