# formality-jose-openssl/test/wycheproof — Project Wycheproof test vectors

One file of Project Wycheproof (https://github.com/C2SP/wycheproof), copied
**unmodified** from commit `d17cc89fa5c8f4f4d378b5385ebf75da5d0926c9`
(2026-10-23), directory `testvectors_v1/` — the same commit, and the same
bytes, as formality-crypto's copy (`formality-crypto-openssl/test/wycheproof/PROVENANCE.md`,
fetched 2026-11-07). Vendored here 2026-11-09 for ES256 in the JWS verifier:

| file | what the suite does with it | SHA-256 |
|---|---|---|
| `ecdsa_secp256r1_sha256_p1363_test.json` | 262 ECDSA P-256 / SHA-256 verifications of **IEEE P1363 `r ‖ s`** signatures — JOSE's encoding (RFC 7518 §3.4). Each group's key enters as a JWK (Wycheproof's own `publicKeyJwk` for 103 of the 112 groups, built from `wx`/`wy` for the other 9) through `Jose.parseJwks`; each case is decided by `Jose.checkSignature` under an `ES256` header, and again under an `RS256` header, which must be refused as `keyAlgorithmMismatch` | `c60de693930e386c3a5472d08081623ef8504decc54b38ac01ec6b2a2575c986` |

`LICENSE` is the repository's licence file at the same commit (Apache License
2.0, SHA-256 `58d1e17ffe5109a7ae296caafcadfdbe6a7d176f0bc4ab01e12a689b0499d8bd`).
Apache-2.0 §4 permits redistribution with the licence included, which is why
it is here beside the file.

**Why a second copy rather than a path into formality-crypto.** Each package
keeps the data its suite reads (as `spec/` keeps each RFC "with the package
that implements it"): a path into `../formality-crypto-openssl/test/` would tie this
suite to another package's *test* layout, which that package is free to
reorganise. The copy is checked rather than trusted: the suite computes the
file's SHA-256 and FAILS unless it is the value above, so the two copies cannot
drift apart silently.

These files are data: nothing builds them, nothing edits them. The suite
refuses to pass if the file is missing or holds a number of tests other than
its own `numberOfTests` field — a vacuous run over an empty corpus is a
failure, not a skip.
