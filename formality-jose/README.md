# formality-jose

JOSE for the Formality stack, in pure Lean: JWS (RFC 7515), JWK Sets (RFC 7517), RS256 and ES256 (RFC 7518), JWT (RFC 7519) and JWK Thumbprints (RFC 7638). It decides whether a token is verified and against which key: the algorithm comes from the key, never the token, an `UnverifiedJwt` has no claims accessor, and a `VerifiedJwt jwks` is minted only by the verifier. It links no C: the signature primitive is an evaluator it is handed; the native one is in a separate host package, which is not part of this release.

## Status

Working. Split out of the OAuth layer on 2026-10-15; split again on 2026-11-18 into this pure package and the native JOSE host package (the host's modules are `JoseOpenssl.*`; this package keeps `Jose.*`, and `Jose.Pure` imports its part). Its earlier history is the OAuth layer's. The main modules:

- `Jose.Rfc.Rfc7519` — `parseJwt`, refusing duplicate member names **at every depth** (I-JSON, a declared strengthening), `crit`, and a non-string `kid`; and the RFC 7519 time window.
- `Jose.Rfc.Rfc7519.Claims` — the claims set **as a value** (`JwtClaims`, RFC 7519 §4): the text it was read from, the object it reads as, and the proofs — so a payload handed to the builder is a type, not bytes to be re-checked.
- `Jose.Rfc.Rfc7517` — `parseJwks`, which drops and reports defective keys (including one whose `key_ops` omits `verify`, one whose `use` and `key_ops` disagree, and one whose `kid` or `use` is not a string), and refuses a set carrying private key material; `PublishedJwks`, the only JWK Set this package serializes, has no field a private member could come from.
- `Jose.Rfc.Rfc7518` — `Alg` and `VerificationKey`, key material bound to its one algorithm.
- `Jose.Rfc.Rfc7515.Core` — `checkSignature`, `verifyCompact`, `verifyBy` (the one mint of the `VerifiedJwt` certificate, over any `SigCheck`) and `Jose.Rfc.Rfc7515.Prim`'s `verifyByPrim` (over any crypto host); `Jose.verify`, the native evaluator, is the native JOSE host package's; `Jose.Rfc.Rfc7515.Sign` is the signing half (`SigningKey a`, `signCompact`), not imported by `Jose`.
- `Jose.Rfc.Rfc7638` — the thumbprint, used by DPoP.
- `Jose.Rfc.Rfc7515.HeaderJwk` — reading a JWS's own `jwk` as a verification key, and `verifyWithHeaderJwkSpec`/`verifyWithHeaderJwkBy` (DPoP's decision; the native evaluator is the host package's).
- `Jose.Theory` — what is proved, e.g. `alg_none_always_rejected`, with a `#print axioms` block.

There is no cryptography here, and no C: RSA and ECDSA verification are a host's, asked through [formality-crypto](../formality-crypto)'s interface, so "the signature verified" means "the host answered with a verdict carrying the specification's law" (natively OpenSSL, whose two assumed laws are the OpenSSL host package's named axioms). The JSON value and parser are [formality-parse](../formality-parse)'s. The requirement-by-requirement evidence for RFC 7515, 7517, 7518 and 7519 is kept in the workspace this package is exported from, not in this release.

## Building and using

```
lake build
```

builds the library from the package directory (a declarative `lakefile.toml`; no Nix, no OpenSSL). The suite, `josetest`, drives the native verifier and signers and is the native JOSE host package's; this package's evidence is the theorems `lake build` elaborates, and `tool/mutations.sh`, whose mutations must each break that build.

## Depending on it

`formality-jose` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.4.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-jose"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.4.0"
subDir = "formality-jose"
```

or in a `lakefile.lean`:

```lean
require «formality-jose» from git "https://github.com/kmrasmussen/formality" @ "v0.4.0" / "formality-jose"
```

It requires `formality-core`, `formality-crypto`, `formality-parse`, `formality-rfc8259`, `formality-rfc3986`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
