# test/nist-cavp — NIST CAVP test vectors (GCM, SHA-256)

Two files of the NIST Cryptographic Algorithm Validation Program's *GCM Test
Vectors (SP 800-38D)*, copied **unmodified** from `gcmtestvectors.zip`,
fetched 2026-11-12 from

    https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/mac/gcmtestvectors.zip

(zip SHA-256 `f9fc479e134cde2980b3bb7cddbcb567b2cd96fd753835243ed067699f26a023`;
the files' headers say CAVS 14.0, generated 2012-08-31). Only the AES-256 files
are vendored: `Crypto.Aead` binds AES-256-GCM and no other key size.

| file | what the suite does with it | SHA-256 |
|---|---|---|
| `gcmEncryptExtIV256.rsp` | 7875 cases; the 375 with a 96-bit IV and a 128-bit tag must seal to `CT ‖ Tag` and open to `PT`; the other 7500 (IVs of 8 and 1024 bits, tags of 32–120 bits) are outside the interface — counted, their IVs refused by the raw layer | `4448b4998c3f58cd9f5542ddf7c573189a721ff3d3ac24cd5177bb4910a787f8` |
| `gcmDecrypt256.rsp` | 7875 cases; of the 375 with a 96-bit IV and a 128-bit tag, the 191 marked `FAIL` must be refused and the other 184 must open to `PT` | `ed318735a517d5a85c82d2846c23dcf56e57a352fb0f0a163d9e7617a7bd12ad` |

The files have CRLF line endings, as published; the reader strips `\r`.

These files are data: nothing builds them, nothing edits them. NIST publishes
them for validation testing; no licence file accompanies the zip. To re-verify:
download the zip, check its hash, extract, and compare the two hashes above.

The suite refuses to pass if a file is missing or holds a number of cases, or of
applicable cases, other than stated above: an empty corpus must not pass.

## SHA-256

Three files of the NIST CAVP *SHA Test Vectors for Hashing Byte-Oriented
Messages* (FIPS 180-4), copied **unmodified** from `shabytetestvectors.zip`,
fetched 2026-11-13 from

    https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/shabytetestvectors.zip

(zip SHA-256 `929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8`;
the files' headers say CAVS 11.0 / 11.1, generated 2011). Only the SHA-256
files are vendored.

| file | what the suite does with it | SHA-256 |
|---|---|---|
| `SHA256ShortMsg.rsp` | 65 messages of 0–64 bytes; each digest, through the pure definition AND OpenSSL | `75e1cb83994638481808e225b9eb0c1ebd0c232d952ac42b61abce6363be283c` |
| `SHA256LongMsg.rsp` | 64 messages of up to 6 400 bytes; the same | `6fac36f37360bcf74ffcf4465c18e30d6d5a04cc90885b901fc3130c16060974` |
| `SHA256Monte.rsp` | the Monte Carlo test (SHAVS §6.4): 100 checkpoints of 1 000 chained digests from the seed, through both | `29ea30c6bb4b84e425fb8c1d731c6bb852dac935825f2bd1143e5d3c4f10bfb9` |

`Len` is in bits; the `Len = 0` case's `Msg = 00` is a placeholder, not the
message (the reader takes `Len / 8` bytes). CRLF line endings, as published.
The suite refuses to pass if a file is missing or holds a number of cases
other than stated above.
