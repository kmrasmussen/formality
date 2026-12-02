# formality-jose-openssl

JOSE verification and signing answered by OpenSSL: the native host of [formality-jose](../formality-jose). It holds what names C: `Jose.verify`, the header-`jwk` verification a proof of possession needs, the native signer, the `Jose` umbrella (`import Jose` means what it always did), `Jose.All` (the audit of the whole family) and the suite. Its primitives are [formality-crypto-openssl](../formality-crypto-openssl)'s.

## Status

Working. Its modules are `JoseOpenssl.*`; the namespaces are unchanged, so `Jose.verify` is declared by `JoseOpenssl.Rfc.Rfc7515.Openssl`. What it adds to the pure package:

- `Jose.Rfc.Rfc7515.Openssl`, `Jose.Rfc.Rfc7518.Openssl` — `opensslCheck` and `Jose.verify`: the verdict's law is `verifyOpenssl_eq`, so every theorem about `Jose.verify` lists the two axioms `Crypto.Prim.Openssl.rs256Verify_standard` and `es256Verify_standard` in `#print axioms` and nothing else.
- `Jose.Rfc.Rfc7515.HeaderJwk` — `verifyWithHeaderJwk`: RFC 7515 §4.1.3's header key, bound to its algorithm, private members refused, and the `Formality.Spec` that rules out the MAC-trusting verifier (whose "proof" is signed with a secret the forger chose).
- `Jose.Rfc.Rfc7515.SignOpenssl` — the native signer for the producer's half (`Jose.Rfc.Rfc7515.Sign` is formality-jose's, over any signer): every JWS the native producer builds verifies through `Jose.verify`.
- `Jose`, `Jose.All` — the umbrella and the audit: the mint set (`#mints`), the import closures (the certificate links neither OpenSSL nor `Lean`), and the `#print axioms` census.

The theorems about `Jose.verifyBy` and `Jose.verifyByPrim` are formality-jose's and assume nothing of any host; a Worker evaluates the same certificate through WebCrypto and this package is not on its path.

The honest wall: two named axioms relate OpenSSL's verifiers to the specifications (`rs256Verify_standard`, `es256Verify_standard`), and they are the whole of this package's trust in C. That OpenSSL's answers meet them is an assumption stated where the externs are bound; it is not a theorem, and no test can make it one. Everything above a native verdict — the certificate, the header-key rules, the thumbprint's input, the time window — is proved of the specification.

## Building and using

From the package directory, with a C toolchain and OpenSSL 3 available:

```
lake build
lake exe josetest        # reads spec/ and test/wycheproof/: run from the package root
```

`josetest` covers JSON hardening, Google's real JWKS, key-size refusals, the Wycheproof ES256 corpus through the JWS path, an OpenSSL-made key end to end, and the time window. `tool/mutations.sh` holds this package's hand mutations (formality-jose's table holds the pure half's), each of which must break the build.

## Depending on it

`formality-jose-openssl` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-jose-openssl"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-jose-openssl"
```

or in a `lakefile.lean`:

```lean
require «formality-jose-openssl» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-jose-openssl"
```

It requires `formality-core`, `formality-jose`, `formality-crypto-openssl`, `formality-rfc4648`, `formality-rfc8259`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
