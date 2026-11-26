# test/wycheproof — Project Wycheproof test vectors

Five files of Project Wycheproof (https://github.com/C2SP/wycheproof), copied
**unmodified** from commit `d17cc89fa5c8f4f4d378b5385ebf75da5d0926c9`
(2026-10-23), directory `testvectors_v1/`, fetched 2026-11-07 (the three P-256
files for ES256) and 2026-11-12 (the AES-GCM file, from the same commit):

| file | what the suite does with it | SHA-256 |
|---|---|---|
| `ecdsa_secp256r1_sha256_test.json` | 484 ECDSA P-256/SHA-256 verifications of **ASN.1 DER** signatures — WebAuthn's encoding — through `Sig.Der.parse` and `verifyDer` | `182db4f3e230f6f9fa9f800d2a614dede30284b8e8438bbfe1171905402e9332` |
| `ecdsa_secp256r1_sha256_p1363_test.json` | 262 verifications of **IEEE P1363 `r ‖ s`** signatures — JOSE's encoding — through `Sig.Raw.parse` and `verifyRaw` | `c60de693930e386c3a5472d08081623ef8504decc54b38ac01ec6b2a2575c986` |
| `ecdh_secp256r1_ecpoint_test.json` | its uncompressed public points (valid, off-curve, out-of-range) as the differential test of `OpenSsl.pointCheck_iff` against `P256.OnCurve`; the ECDH computation itself is not used | `648f16d077caf2400d02331ca51f44744c72c799830c8d0595d0b18b6dd9f886` |
| `aes_gcm_test.json` | 316 AES-GCM cases: the 66 AES-256 cases with a 96-bit IV through `Crypto.Aead`'s seal and open (39 valid, 27 invalid); the 211 AES-128/192 cases counted as refused by type; the 39 AES-256 cases with other IV sizes counted as refused, both ways | `985e5ecc172e181eaf49e89508b9470dcf478002eb7e8559c707eb42dc97dfe7` |
| `chacha20_poly1305_test.json` | 325 ChaCha20-Poly1305 cases (256 valid, 60 modified tags, 9 wrong nonce sizes) through `Crypto.Aead`'s seal and open, then carried onto `Crypto.Sealed` tokens (key and nonce; tag modifications) | `fe61d25f90e1bde4461d00eafe61049e5f29bd999f36b766df9cda90906ad53d` |

`LICENSE` is the repository's licence file at the same commit (Apache License
2.0, SHA-256 `58d1e17ffe5109a7ae296caafcadfdbe6a7d176f0bc4ab01e12a689b0499d8bd`).
Apache-2.0 §4 permits redistribution with the licence included, which is why
it is here beside the files.

These files are data: nothing builds them, nothing edits them. To re-verify:
`curl -s https://raw.githubusercontent.com/C2SP/wycheproof/<commit>/testvectors_v1/<file> | sha256sum`.
The suite refuses to pass if a file is missing or holds a number of tests other
than its own `numberOfTests` field — a vacuous run over an empty corpus is a
failure, not a skip.

Not vendored: `xchacha20_poly1305_test.json` (same commit, SHA-256
`a79de072571b90eb40c3a63ce0c7f75dcb4b62323c8870228e1f61dcc61d63a9`). The
binding has no XChaCha20-Poly1305 — OpenSSL does not provide it — so every
case, valid ones included, would be refused for its 24-byte nonce: a count,
not a conformance result.
