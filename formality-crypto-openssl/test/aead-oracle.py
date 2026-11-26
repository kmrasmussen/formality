#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
"""aead-oracle.py -- the differential oracle behind the AEAD vectors in CryptoTest.lean.

Run at AUTHORING time, never at build or test time: its output is pasted into
`test/CryptoTest.lean` (the `aeadDiffVectors` table), so the suite stays
hermetic. Re-run it to regenerate; the inputs are deterministic (seeded).

    python3 -I test/aead-oracle.py /path/to/libsodium.so /path/to/openssl

Two references, neither of them the code under test:

1. **libsodium** (`crypto_aead_chacha20poly1305_ietf_encrypt`,
   `crypto_aead_aes256gcm_encrypt`), via ctypes. An independent codebase from
   OpenSSL -- this is the real differential. Its AES-GCM needs AES-NI; the
   script refuses rather than skips when it is unavailable.

2. **The `openssl` CLI, composed by hand per RFC 8439 s2.8** -- because
   `openssl enc` REFUSES AEAD ciphers outright ("AEAD ciphers not supported";
   checked on OpenSSL 3.6.2). What the CLI does expose:
     * `enc -chacha20` (raw ChaCha20; IV = 32-bit LE counter || 96-bit nonce),
       which gives the Poly1305 one-time key (block 0) and the ciphertext body
       (blocks 1..);
     * `mac Poly1305`, over RFC 8439 s2.8's mac_data
       (aad || pad16 || ct || pad16 || le64(|aad|) || le64(|ct|));
     * `enc -aes-256-ctr` with IV = nonce || 00000002, which is GCM's
       ciphertext body (SP 800-38D s7.1: J0 = nonce || 0^31 || 1, body from
       inc32(J0));
     * `mac GMAC`, which is GCM's tag for an EMPTY plaintext only.
   So ChaCha20-Poly1305 is reconstructed IN FULL from CLI primitives, and for
   AES-256-GCM the CLI checks the ciphertext body always and the tag only when
   the plaintext is empty. GHASH over a non-empty ciphertext is not reachable
   from the CLI; for those tags libsodium is the only reference.

This composition is test code reconstructing a published construction to check
a binding against it. It is not used to encrypt anything, and it is not a
second implementation of the AEAD in this tree.
"""

import ctypes
import random
import subprocess
import sys


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    sod = ctypes.CDLL(sys.argv[1])
    ossl = sys.argv[2]
    if sod.sodium_init() < 0:
        raise SystemExit("sodium_init failed")
    if sod.crypto_aead_aes256gcm_is_available() != 1:
        raise SystemExit("libsodium AES-GCM unavailable (no AES-NI); refusing to emit half a table")

    def sodium(fn, k, n, a, p):
        out = ctypes.create_string_buffer(len(p) + 16)
        olen = ctypes.c_ulonglong()
        rc = fn(out, ctypes.byref(olen), p, ctypes.c_ulonglong(len(p)),
                a, ctypes.c_ulonglong(len(a)), None, n, k)
        assert rc == 0
        return out.raw[:olen.value]

    def cli(args, data):
        r = subprocess.run([ossl] + args, input=data, capture_output=True, check=True)
        return r.stdout

    def chacha_cli(k, n, a, p):
        ks0 = cli(["enc", "-chacha20", "-K", k.hex(), "-iv", "00000000" + n.hex()], bytes(32))
        body = cli(["enc", "-chacha20", "-K", k.hex(), "-iv", "01000000" + n.hex()], p)
        pad = lambda x: bytes((16 - len(x) % 16) % 16)
        mac_data = a + pad(a) + body + pad(body) + len(a).to_bytes(8, "little") + len(body).to_bytes(8, "little")
        tag = cli(["mac", "-binary", "-macopt", "hexkey:" + ks0.hex(), "Poly1305"], mac_data)
        return body + tag

    def gcm_cli_body(k, n, p):
        return cli(["enc", "-aes-256-ctr", "-K", k.hex(), "-iv", n.hex() + "00000002"], p)

    def gmac_cli(k, n, a):
        return cli(["mac", "-binary", "-macopt", "cipher:AES-256-GCM", "-macopt", "hexkey:" + k.hex(),
                    "-macopt", "hexiv:" + n.hex(), "GMAC"], a)

    rng = random.Random(8439)
    shapes = [(0, 0), (0, 12), (1, 0), (15, 16), (16, 1), (17, 17), (63, 0),
              (64, 64), (65, 100), (255, 7), (256, 256), (1000, 33)]
    rows = []
    cli_checked = {"chacha": 0, "gcm_body": 0, "gcm_tag": 0}
    for alg in ("chacha20Poly1305", "aes256Gcm"):
        for (plen, alen) in shapes:
            k = bytes(rng.randrange(256) for _ in range(32))
            n = bytes(rng.randrange(256) for _ in range(12))
            a = bytes(rng.randrange(256) for _ in range(alen))
            p = bytes(rng.randrange(256) for _ in range(plen))
            if alg == "chacha20Poly1305":
                ct = sodium(sod.crypto_aead_chacha20poly1305_ietf_encrypt, k, n, a, p)
                assert chacha_cli(k, n, a, p) == ct, ("libsodium and openssl CLI disagree", plen, alen)
                cli_checked["chacha"] += 1
            else:
                ct = sodium(sod.crypto_aead_aes256gcm_encrypt, k, n, a, p)
                assert gcm_cli_body(k, n, p) == ct[:plen], ("GCM body disagrees", plen, alen)
                cli_checked["gcm_body"] += 1
                if plen == 0:
                    assert gmac_cli(k, n, a) == ct, ("GMAC disagrees", alen)
                    cli_checked["gcm_tag"] += 1
            rows.append((alg, k, n, a, p, ct))

    for (alg, k, n, a, p, ct) in rows:
        print(f'  , ⟨.{alg}, "{k.hex()}", "{n.hex()}", "{a.hex()}", "{p.hex()}",\n'
              f'     "{ct.hex()}"⟩')
    print(f"-- cross-checked against the openssl CLI: {cli_checked}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
