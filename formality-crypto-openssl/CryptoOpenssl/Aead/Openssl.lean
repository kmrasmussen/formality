-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Aead.Core

public section

/-!
# `Crypto.Aead.Openssl` — the AEAD, over OpenSSL

OpenSSL's ChaCha20-Poly1305 and AES-256-GCM as a `Raw.Scheme`
(`lean_aead_seal` / `lean_aead_open` in `c/crypto.c`), the one axiom about
them (`Raw.opensslLawful`), and the typed `seal`/`sealWith`/`open`. The only
`Crypto.Aead*` module whose compiled C names a foreign symbol, so a run-time
closure that must link without OpenSSL (a Worker) forbids exactly this one
(`#forbid_runtime_imports … : Crypto.Aead.Openssl`). The design is
`Crypto.Aead`'s module docstring.
-/

namespace Crypto
namespace Aead

/-- OpenSSL's fetch name. The only place the strings are written. -/
def Alg.opensslName : Alg → String
  | .chacha20Poly1305 => "ChaCha20-Poly1305"
  | .aes256Gcm => "AES-256-GCM"

/-! ## The raw layer: OpenSSL as Lean sees it -/

namespace Raw

/-- Raw FFI. `ciphertext ‖ tag`, or EMPTY on any failure (an empty result is
never a valid sealing: every sealing carries a 16-byte tag). -/
@[extern "lean_aead_seal"]
private opaque sealFfi (name : @& String) (key nonce aad plaintext : @& ByteArray) : ByteArray

/-- Raw FFI. `some plaintext` iff the tag verifies; `none` for a bad tag, input
shorter than a tag, wrong key/nonce length, and every internal failure alike.
On failure the C cleanses the unverified plaintext before freeing it. -/
@[extern "lean_aead_open"]
private opaque openFfi (name : @& String) (key nonce aad sealed : @& ByteArray) :
    Option ByteArray

/-- OpenSSL's implementation of `alg`. -/
def openssl (alg : Alg) : Scheme where
  encrypt := sealFfi alg.opensslName
  decrypt := openFfi alg.opensslName

/-- **The assumption.** OpenSSL's ChaCha20-Poly1305 and AES-256-GCM satisfy the
two functional AEAD laws, as bound by `c/crypto.c`.

This is an assumption about OpenSSL and about the binding together: that
`lean_aead_seal` drives `EVP_Encrypt*` and returns `ciphertext ‖ tag`, that
`lean_aead_open` returns plaintext only after `EVP_DecryptFinal_ex` accepted
the tag, and that OpenSSL implements RFC 8439 §2.8 and SP 800-38D. It is checked
— not proved — by the known-answer tests (RFC 8439 §2.8.2, the GCM
specification's AES-256 test cases 13–16), the libsodium differential vectors,
and the tamper tests in `test/CryptoTest.lean`.

It also assumes OpenSSL does not fail on well-sized inputs. In practice the only
failure left is allocation failure, which the Lean runtime itself treats as
fatal. It says **nothing** about secrecy or unforgeability. -/
axiom opensslLawful (alg : Alg) : (openssl alg).Lawful

end Raw

/-! ## The typed API -/

/-- **Seal** `pt` with associated data `aad`, under a nonce drawn here from the
CSPRNG. The ordinary entry point: the caller never sees a nonce.

Throws if OpenSSL failed (allocation failure, or an input over
`maxInputBytes`), rather than returning a box that can never open. -/
def «seal» {alg : Alg} (k : Key alg) (aad pt : ByteArray) : IO Box := do
  if aad.size > maxInputBytes || pt.size > maxInputBytes then
    throw <| IO.userError s!"Crypto.Aead.seal: input over {maxInputBytes} bytes"
  let b := (Raw.openssl alg).sealBox k.bytes (← Nonce.fresh) aad pt
  if b.sealed.size != pt.size + tagBytes then
    throw <| IO.userError "Crypto.Aead.seal: OpenSSL failed"
  return b

/-- Seal under a nonce the caller drew with `Nonce.fresh` — for code that must
stay pure and takes its randomness as an argument, as it takes the time.
**Use each `Nonce` once**; see the module docstring for what the type does and
does not enforce. An input over `maxInputBytes` yields a box that never opens
(the failure is closed, not open). -/
def sealWith {alg : Alg} (k : Key alg) (n : Nonce) (aad pt : ByteArray) : Box :=
  (Raw.openssl alg).sealBox k.bytes n aad pt

/-- **Open** a box: `some plaintext` iff its tag verifies under `k` and `aad`.
Every failure is the same `none` — no oracle separating a bad tag from a
truncated box. -/
def «open» {alg : Alg} (k : Key alg) (aad : ByteArray) (b : Box) : Option ByteArray :=
  (Raw.openssl alg).openBox k.bytes aad b

/-- Round trip, relative to `Raw.opensslLawful`. -/
theorem open_sealWith {alg : Alg} (k : Key alg) (n : Nonce) {aad pt : ByteArray}
    (ha : aad.size ≤ maxInputBytes) (hp : pt.size ≤ maxInputBytes) :
    «open» k aad (sealWith k n aad pt) = some pt :=
  (Raw.opensslLawful alg).openBox_sealBox k.size_eq n ha hp

/-- Anything `open` accepts under `k` and `aad` is OpenSSL's sealing of what it
opened to, under `k`, `aad` and the nonce it carries — relative to
`Raw.opensslLawful`. Together with unforgeability (prose, not a law), this is
"only the key holder made it". -/
theorem eq_seal_of_open {alg : Alg} (k : Key alg) {aad pt : ByteArray} {b : Box}
    (h : «open» k aad b = some pt) :
    b = ⟨b.nonce, (Raw.openssl alg).encrypt k.bytes b.nonce aad pt⟩ :=
  (Raw.opensslLawful alg).eq_of_openBox h

end Aead
end Crypto
