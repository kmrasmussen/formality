-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core
public import CryptoOpenssl.Aead.Openssl
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all CryptoOpenssl.Aead.Openssl

public section

/-!
# AEAD — AES-256-GCM (NIST SP 800-38D) and ChaCha20-Poly1305 (RFC 8439)

Authenticated encryption with associated data, over OpenSSL's EVP interface
(`lean_aead_seal` / `lean_aead_open` in `c/crypto.c`). Nothing about either
cipher is implemented here: the keystream, Poly1305/GHASH, the length block and
the **constant-time tag comparison** are all OpenSSL's. What this module owns is
the *discipline around* the primitive, because that is where AEAD is misused in
practice.

## The catastrophe this API is shaped around: nonce reuse

Both algorithms are stream ciphers with a one-time authenticator. Sealing two
different plaintexts under the same key **and the same nonce**:

* reveals `p₁ ⊕ p₂` to anyone holding both ciphertexts, and
* for AES-GCM, reveals enough of the GHASH key `H` to forge tags **for every
  nonce under that key** (Joux's "forbidden attack"); for ChaCha20-Poly1305 it
  reveals that nonce's one-time Poly1305 key, so forgeries under that nonce.

So the API makes "a nonce typed in by hand" unrepresentable in ordinary use:

* `Nonce` has a **private constructor**. The only way to obtain one is
  `Nonce.fresh : IO Nonce`, 96 bits from the CSPRNG (`Crypto.randomBytes`,
  `getrandom(2)`). There is no `Nonce.ofBytes`, no `Inhabited Nonce`, no
  `default`.
* A nonce *read off the wire* is a `ByteArray` inside `Box`, never a `Nonce`,
  so a received nonce cannot be fed back into `sealWith`. (Had the two been one
  type, "echo the client's nonce" would type-check.)
* `seal` (the `IO` one) draws its own nonce; a caller never sees one.
* `sealWith` exists for code that must stay pure — a dispatcher that takes its
  randomness as an argument exactly as it takes the time. It still only takes a
  `Nonce`, i.e. something `Nonce.fresh` produced.

**The residual, stated plainly.** Lean has no linear types, so nothing stops a
caller from drawing ONE `Nonce` and passing it to `sealWith` twice. The type
removes the hand-typed nonce, the zero nonce, the counter that resets on
restart, and the echoed nonce; it does not remove reuse of a fresh one.

### Random 96-bit nonces: the birthday bound, in numbers

With `q` sealings under one key and independent uniform 96-bit nonces, the
probability that any two collide is at most `q(q−1)/2⁹⁷`:

| sealings under one key | collision probability (≤) |
|---|---|
| 2²⁰ (≈ 1 million) | 2⁻⁵⁷ |
| 2²⁸ (≈ 268 million) | 2⁻⁴¹ |
| **2³² (≈ 4.3 billion)** | **2⁻³³ (≈ 1.2 × 10⁻¹⁰)** |
| 2⁴⁰ | 2⁻¹⁷ — unacceptable |

**2³² sealings per key is the limit** — it is NIST SP 800-38D §8.3's cap for
random 96-bit IVs, and the same arithmetic applies to ChaCha20-Poly1305 (RFC
8439 makes no allowance for collisions; the nonce MUST NOT repeat). At 1 000
sealings per second continuously, 2³² is reached in about **50 days**; at 10
per second, about 13.6 years. **Rotate the key before then.** This module does
not count sealings and does not rotate keys (no key ring yet), so that duty is
the deployment's.

**Why random rather than a counter.** A counter is collision-free up to 2⁹⁶ but
must never go backwards: it must survive restarts (persisted before use) and be
partitioned between every process sharing the key. A stateless HTTP service
behind a load balancer is precisely the deployment where every replica shares a
key and none shares memory — a per-process counter there is a nonce-reuse bug
waiting for the second replica. Random nonces need no coordination; their cost
is the bound above. XChaCha20-Poly1305 (192-bit nonces, collision-safe for ~2⁸⁰
messages) would remove the bound, but **OpenSSL does not provide it**, and the
standing rule forbids building it ourselves from HChaCha20.

## The default: AES-256-GCM (since 2026-11-12; ChaCha20-Poly1305 before)

**Kasper's decision, 2026-11-12: `Alg.default = .aes256Gcm`**,
and every sealed value the stack issues — the sign-in cookies, MCP's sealed
`requestState` — moves to it, on both hosts. The reasons:

1. **It is the one AEAD both hosts serve.** On a Cloudflare Worker crypto is
   WebCrypto (`crypto.subtle`), which has AES-GCM and no ChaCha20-Poly1305.
   `Portable` is the type of what both serve; AES-256-GCM is its only member.
2. **Keys never sit in wasm memory.** On the Worker a key is a
   non-extractable `CryptoKey`, imported once; the module holds a reference.
   ChaCha20 on a Worker would mean C compiled to wasm, with the key in the
   module's linear memory.
3. **Constant time where it runs.** Cloudflare's native AES (BoringSSL,
   AES-NI/ARMv8 Crypto Extensions) is constant-time on a multi-tenant host;
   C compiled to wasm under a JIT carries no such claim. Our own servers have
   AES-NI or the ARMv8 Crypto Extensions too — on the Neoverse-N1 hosts, `aes`
   and `pmull` are in `/proc/cpuinfo` — which OpenSSL's AES-GCM uses; on a CPU
   without them OpenSSL falls back to its constant-time vector-permute AES
   (`vpaes`), not a table.

**What the change gives up, stated rather than hidden** — the two reasons
ChaCha20-Poly1305 was the default from 2026-10-15:

* *Nonce reuse fails less locally in ChaCha20-Poly1305.* A repeated GCM nonce
  leaks the GHASH subkey and with it universal forgery under that key (Joux);
  a repeated ChaCha20-Poly1305 nonce leaks one Poly1305 key. The nonce
  discipline above (private `Nonce`, CSPRNG only, the 2³² bound) is what
  stands between us and either, and is unchanged.
* *Constant time on every CPU.* Replaced by "constant time on every CPU we
  and Cloudflare deploy to", which is reason 3.

ChaCha20-Poly1305 stays bound (`Alg.chacha20Poly1305`): its vectors stay in
the suite, and `Crypto.Sealed` keeps reading its format number (version byte
`0x01`) as *another format*, refused before any key is used. AES-256-GCM is
also the FIPS 140-approved one of the two, which was the only reason given for
choosing it before.

Neither algorithm is **key-committing**: a ciphertext can be crafted to open
under two different keys. That matters only when a receiver tries several keys
(a key ring) and treats "it opened" as "it was meant for this key"; nothing in
this tree does that today. Recorded so the future key ring does not
rediscover it.

## What is proved, and what is assumed

`Raw.Scheme.Lawful` states the two **functional** laws every AEAD satisfies:

* `decrypt_encrypt` — opening what was sealed (same key, nonce, AAD) yields the
  plaintext;
* `encrypt_of_decrypt` — anything that opens is exactly the sealing of what it
  opened to. (True of both algorithms: decryption is the keystream XOR, so
  re-sealing the recovered plaintext reproduces the body, and the tag that was
  accepted is the tag that is recomputed.)

`Raw.opensslLawful` is the **axiom** that OpenSSL's two functions satisfy them,
in the `Tls.opensslVerifiesPeer` pattern: it does not make the FFI safe, but
every theorem resting on it says so in `#print axioms`.

What the laws deliberately do **not** say is *unforgeability* — that nobody
without the key can produce a ciphertext that opens. That is a computational
statement (probability over a bounded adversary), and Lean's logic has no
adversary to quantify over. It is also not a functional truth: tag collisions
exist, they are merely infeasible to find. Stating it as an axiom would assert
something false. So it is stated here, in prose, as the assumption that turns
`encrypt_of_decrypt` into security: **only the key holder can compute `seal`**.

The axiom is consistent because the raw functions are `opaque`: the kernel
never unfolds them, so no proof can observe their placeholder value, and the
laws have a model (the identity "cipher" `Raw.transparent` below satisfies both
— which is also why the laws alone say nothing about secrecy).
-/

/-! Since the split of 2026-11-12 this module only gathers the two halves:
`Crypto.Aead.Core` (everything without a cipher; no foreign symbol) and
`Crypto.Aead.Openssl` (the cipher, its axiom, the typed API). Every name is
where it was, in namespace `Crypto.Aead`. -/
