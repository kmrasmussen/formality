# test/nist-cavp — NIST CAVP SHA-256 test vectors

Three files of the NIST Cryptographic Algorithm Validation Program's *SHA Test
Vectors for Hashing Byte-Oriented Messages* (FIPS 180-4), copied **unmodified**
from `shabytetestvectors.zip`, fetched 2026-11-13 from

    https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/shabytetestvectors.zip

(zip SHA-256 `929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8`;
the files' headers say CAVS 11.0 / 11.1, generated 2011). Only the SHA-256 files
are vendored.

| file | what `cryptopuretest` does with it | SHA-256 |
|---|---|---|
| `SHA256ShortMsg.rsp` | 65 messages of 0–64 bytes; each digest through `Sha256.Backend.pure` | `75e1cb83994638481808e225b9eb0c1ebd0c232d952ac42b61abce6363be283c` |
| `SHA256LongMsg.rsp` | 64 messages of up to 6 400 bytes; the same | `6fac36f37360bcf74ffcf4465c18e30d6d5a04cc90885b901fc3130c16060974` |
| `SHA256Monte.rsp` | the Monte Carlo test (SHAVS §6.4): 100 checkpoints of 1 000 chained digests from the seed | `29ea30c6bb4b84e425fb8c1d731c6bb852dac935825f2bd1143e5d3c4f10bfb9` |

`Len` is in bits; the `Len = 0` case's `Msg = 00` is a placeholder, not the
message (the reader takes `Len / 8` bytes). CRLF line endings, as published.
The suite refuses to pass if a file is missing or holds a number of cases other
than stated above. These files are data: nothing builds them, nothing edits
them. To re-verify: download the zip, check its hash, extract, compare the
three hashes above.

The same three files, byte for byte, are the corpus of a native host's suite;
this package keeps its own copy because a released package cannot read
another's directory.

The corpus is NIST's, not this project's: US Government work, redistributed
unmodified with this notice, and the project claims no copyright in it. The
release's `REUSE.toml` annotates it because a `.rsp` file has no comment syntax
to carry an SPDX line. The suite, the reader and `PROVENANCE.md` are the
Formality Project's, under the repository's Apache-2.0.
