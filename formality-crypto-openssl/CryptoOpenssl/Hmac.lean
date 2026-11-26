-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
/-!
# HMAC-SHA256, SHA-256 and constant-time comparison

All three are thin wrappers over OpenSSL (`c/crypto.c`): Lean's standard
library has no cryptography, and a hand-rolled implementation is not an
option, so the primitive is OpenSSL's. The exact scope of the constant-time
claim is stated at `constantTimeEq`.
-/

namespace Crypto

/-- Raw FFI. Returns a 32-byte digest, or an EMPTY ByteArray if OpenSSL
    failed (OOM / internal error). Never call this directly — use `hmacSha256`,
    which turns the empty result into a panic. -/
@[extern "lean_hmac_sha256"]
private opaque hmacSha256Raw (key : @& ByteArray) (message : @& ByteArray) : ByteArray

/-- Raw FFI; same empty-means-failure convention as `hmacSha256Raw`. -/
@[extern "lean_sha256"]
private opaque sha256Raw (message : @& ByteArray) : ByteArray

/--
HMAC-SHA256 (RFC 2104) over `message` with `key`, via OpenSSL.

Always returns exactly 32 bytes. Keys of any length are accepted: RFC 2104
hashes keys longer than the 64-byte block size and zero-pads shorter ones,
and OpenSSL does that for us.

Panics if OpenSSL's HMAC fails — which in practice means allocation failure.
Panicking is deliberate: silently returning a wrong-but-plausible tag would
turn an infrastructure failure into a signature forgery.
-/
def hmacSha256 (key : ByteArray) (message : ByteArray) : ByteArray :=
  let d := hmacSha256Raw key message
  if d.size == 32 then d
  else panic! "Crypto.hmacSha256: OpenSSL HMAC failed"

/-- SHA-256 of `message`, via OpenSSL. Always 32 bytes; panics on failure for
    the same reason as `hmacSha256`. -/
def sha256 (message : ByteArray) : ByteArray :=
  let d := sha256Raw message
  if d.size == 32 then d
  else panic! "Crypto.sha256: OpenSSL SHA-256 failed"

/-- Raw FFI over `CRYPTO_memcmp`. -/
@[extern "lean_constant_time_eq"]
private opaque constantTimeEqRaw (a : @& ByteArray) (b : @& ByteArray) : Bool

/--
Compare two byte strings in time independent of their *contents*, via
OpenSSL's `CRYPTO_memcmp`. Use this — never `==` — when one side is a secret
or a MAC tag being verified.

**What is and is not guaranteed** (read this; do not upgrade the claim):

* For inputs of EQUAL length, the running time does not depend on the bytes,
  so an attacker cannot binary-search a valid tag byte-by-byte off the timing.
  That is the property signature verification actually needs.
* Lengths ARE compared first and returned on immediately, so this leaks
  *whether the two lengths match*. For the intended use — comparing a 32-byte
  HMAC tag against a 32-byte HMAC tag — the length is a public constant, so
  nothing secret leaks. If you ever compare secrets of attacker-varying
  length, that leak is real.
* This says nothing about cache, branch-predictor or speculative side channels
  in the surrounding Lean code, nor about how the ByteArrays got there.
-/
def constantTimeEq (a : ByteArray) (b : ByteArray) : Bool :=
  constantTimeEqRaw a b

/-! ## PBKDF2-HMAC-SHA256

Added for a PostgreSQL client, whose SCRAM-SHA-256 handshake needs RFC 5802's
`Hi(str, salt, i)`. RFC 5802 §2.2 states outright that

> *"Hi() is, essentially, PBKDF2 [RFC2898] with HMAC() as the pseudorandom
> function (PRF) and with dkLen == output length of HMAC() == output length
> of H()."*

so `Hi` for SCRAM-SHA-256 **is** `pbkdf2Sha256 password salt i 32`, not an
approximation of it. -/

/-- Raw FFI over OpenSSL's `PKCS5_PBKDF2_HMAC`. Empty result means failure,
    same convention as `hmacSha256Raw`. -/
@[extern "lean_pbkdf2_sha256"]
private opaque pbkdf2Sha256Raw (password : @& ByteArray) (salt : @& ByteArray)
    (iterations : UInt32) (dkLen : UInt32) : ByteArray

/--
PBKDF2 (RFC 8018 §5.2) with HMAC-SHA-256 as the PRF, via OpenSSL.

Returns `dkLen` bytes. **Not** implemented by iterating `hmacSha256` in Lean:
the standing rule is never to hand-roll crypto that exists at a reputable
level, and a Lean loop would additionally allocate one `ByteArray` per
iteration — at SCRAM's default 4096 iterations per connection, that is the
wrong kind of slow. (PBKDF2's job is to be slow in a *specific* way; being
slow for an unrelated reason does not help.)

`iterations` must be in `1 .. 100_000_000` and `dkLen` in `1 .. 4096`; both
are checked here and again in C. Panics if OpenSSL fails, for the same reason
`hmacSha256` does: a silently-wrong derived key surfaces as an authentication
failure that looks like a wrong password, which is a miserable thing to debug.
-/
def pbkdf2Sha256 (password : ByteArray) (salt : ByteArray)
    (iterations : Nat) (dkLen : Nat) : ByteArray :=
  if iterations == 0 || iterations > 100000000 then
    panic! s!"Crypto.pbkdf2Sha256: iteration count out of range: {iterations}"
  else if dkLen == 0 || dkLen > 4096 then
    panic! s!"Crypto.pbkdf2Sha256: dkLen out of range: {dkLen}"
  else
    let d := pbkdf2Sha256Raw password salt iterations.toUInt32 dkLen.toUInt32
    if d.size == dkLen then d
    else panic! "Crypto.pbkdf2Sha256: OpenSSL PKCS5_PBKDF2_HMAC failed"

end Crypto
