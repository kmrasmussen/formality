-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.HmacSha256
public import Spec
public import KernelDecide
-- `import all`: this package's own proofs see its own bodies; no other package does.
-- The kernel evaluates `Prim.hmacOver` over `Prim.sha256Spec`.
import all Crypto.HmacSha256
import all Crypto.Sha256

public section

/-!
# `Crypto.HmacSha256.Vectors` — RFC 4231's tags, decided by the kernel

The evidence that `Prim.hmacSha256Spec` is RFC 2104's HMAC over FIPS 180-4's
SHA-256: `examplesSpec`, a `Formality.Spec` over RFC 4231's published vectors
(cases 1, 2 and 6: the basic case, a key shorter than the block, a key longer
than it), decided by the kernel for the definition, whose counter is the
plausible wrong "keyed hash" `SHA-256(key ‖ msg)` — the secret-prefix MAC that
HMAC exists to replace (it admits length extension). `truncatesLongKey`, the
HMAC that cuts a long key to the block instead of hashing it (RFC 2104 §2), is
refused by RFC 4231 case 6, and `blockKey_example` fixes the boundary those
cases cannot see (a key of exactly one block). `notHmac_keyedHash` and
`notHmac_truncatesLongKey` lift the refutations to backends.

## Why its own module

Deciding these tags means running HMAC-SHA256 in the kernel — two SHA-256
evaluations per tag, three for case 6, whose 131-byte key is hashed first —
and the counter's digests besides: about a minute of CPU, cold. Until 2026-11-16 that ran inside `Crypto.HmacSha256`, the interface
every package that MACs or derives a key imports, so it was the longest link
of each of their cold critical paths (measured on the workspace's Bazel build). Nothing those packages prove uses it — the vectors
are evidence about the *definition*, consumed by no other theorem — so it
lives here, imported only by the package's audit root `CryptoAll`, which still
elaborates it on every gate. `CryptoAll` pins that no library root reaches
this module (`#forbid_runtime_imports`).

The names are unchanged (`Crypto.HmacSha256.examplesSpec`, …): only the
module moved.
-/

namespace Crypto
namespace HmacSha256

/-- `n` copies of the byte `b`: RFC 4231's keys. -/
def bytesOf (b : UInt8) (n : Nat) : ByteArray := ⟨Array.replicate n b⟩

/-- RFC 4231 §4.2, test case 1: the key, twenty `0x0b`. -/
def case1Key : ByteArray := bytesOf 0x0b 20
/-- RFC 4231 §4.2: "Hi There". Bytes, so the kernel decodes no string. -/
def case1Data : ByteArray := ⟨#[0x48, 0x69, 0x20, 0x54, 0x68, 0x65, 0x72, 0x65]⟩
/-- RFC 4231 §4.3, test case 2: the key "Jefe" — shorter than the block. -/
def case2Key : ByteArray := ⟨#[0x4a, 0x65, 0x66, 0x65]⟩
/-- RFC 4231 §4.3: "what do ya want for nothing?". -/
def case2Data : ByteArray := ⟨#[
  0x77, 0x68, 0x61, 0x74, 0x20, 0x64, 0x6f, 0x20, 0x79, 0x61, 0x20, 0x77, 0x61, 0x6e,
  0x74, 0x20, 0x66, 0x6f, 0x72, 0x20, 0x6e, 0x6f, 0x74, 0x68, 0x69, 0x6e, 0x67, 0x3f]⟩
/-- RFC 4231 §4.7, test case 6: 131 bytes of `0xaa` — longer than the block,
so RFC 2104 hashes it first. -/
def case6Key : ByteArray := bytesOf 0xaa 131
/-- RFC 4231 §4.7: "Test Using Larger Than Block-Size Key - Hash Key First". -/
def case6Data : ByteArray := ⟨#[
  0x54, 0x65, 0x73, 0x74, 0x20, 0x55, 0x73, 0x69, 0x6e, 0x67, 0x20, 0x4c, 0x61, 0x72,
  0x67, 0x65, 0x72, 0x20, 0x54, 0x68, 0x61, 0x6e, 0x20, 0x42, 0x6c, 0x6f, 0x63, 0x6b,
  0x2d, 0x53, 0x69, 0x7a, 0x65, 0x20, 0x4b, 0x65, 0x79, 0x20, 0x2d, 0x20, 0x48, 0x61,
  0x73, 0x68, 0x20, 0x4b, 0x65, 0x79, 0x20, 0x46, 0x69, 0x72, 0x73, 0x74]⟩

/-- RFC 4231 §4.2's HMAC-SHA-256 for test case 1. -/
def case1Mac : ByteArray := ⟨#[
  0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53, 0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b,
  0xf1, 0x2b, 0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7, 0x26, 0xe9, 0x37, 0x6c,
  0x2e, 0x32, 0xcf, 0xf7]⟩
/-- RFC 4231 §4.3's HMAC-SHA-256 for test case 2. -/
def case2Mac : ByteArray := ⟨#[
  0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e, 0x6a, 0x04, 0x24, 0x26, 0x08, 0x95,
  0x75, 0xc7, 0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83, 0x9d, 0xec, 0x58, 0xb9,
  0x64, 0xec, 0x38, 0x43]⟩
/-- RFC 4231 §4.7's HMAC-SHA-256 for test case 6. -/
def case6Mac : ByteArray := ⟨#[
  0x60, 0xe4, 0x31, 0x59, 0x1e, 0xe0, 0xb6, 0x7f, 0x0d, 0x8a, 0x26, 0xaa, 0xcb, 0xf5,
  0xb7, 0x7f, 0x8e, 0x0b, 0xc6, 0x21, 0x37, 0x28, 0xc5, 0x14, 0x05, 0x46, 0x04, 0x0f,
  0x0e, 0xe3, 0x7f, 0x54]⟩

/-- **`f` gives RFC 4231's published tags** for test cases 1 (the basic case),
2 (a key shorter than the block) and 6 (a key longer than the block). -/
@[expose] def Examples (f : ByteArray → ByteArray → ByteArray) : Prop :=
  f case1Key case1Data = case1Mac ∧ f case2Key case2Data = case2Mac ∧
  f case6Key case6Data = case6Mac

/-- **The secret-prefix MAC**: `SHA-256(key ‖ msg)`. Plausible — it is the
"obvious" keyed hash, and what HMAC was designed to replace: with
Merkle–Damgård it admits length extension (a tag for `m` gives one for
`m ‖ pad ‖ m'` without the key). -/
def keyedHash (key msg : ByteArray) : ByteArray := Prim.sha256Spec (key ++ msg)

/-- **The definition gives RFC 4231's tags**, decided by the kernel; the
secret-prefix MAC does not. -/
def examplesSpec : Formality.Spec (ByteArray → ByteArray → ByteArray) where
  prop := Examples
  impl := Prim.hmacSha256Spec
  satisfies := by unfold Examples; kernel_decide
  counter := keyedHash
  rejects := by unfold Examples; kernel_decide

/-- Every HMAC-SHA256 gives the examples. -/
theorem IsHmacSha256.examples {f : ByteArray → ByteArray → ByteArray} (h : IsHmacSha256 f) :
    Examples f := by
  have : f = Prim.hmacSha256Spec := funext fun k => funext (h k)
  exact this ▸ examplesSpec.satisfies

/-- **No backend is the secret-prefix MAC.** -/
theorem notHmac_keyedHash : ¬ IsHmacSha256 keyedHash :=
  fun h => examplesSpec.rejects h.examples

/-- **The HMAC that truncates a long key** to the block instead of hashing it
(RFC 2104 §2: "Applications that use keys longer than B bytes will first hash
the key"). Plausible: "the key must be B bytes", read as an instruction to cut. -/
def truncatesLongKey (key msg : ByteArray) : ByteArray :=
  Prim.hmacOver Prim.sha256Spec (key.extract 0 Prim.blockBytes) msg

/-- **The key of exactly one block is used as is, not hashed** (RFC 2104 §2
hashes only keys *longer* than `B`): HMAC-SHA256 under 64 bytes of `0xaa` of
the message "m". RFC 4231 has no 64-byte key, so its cases cannot see the
boundary — the mutation `key.size ≥ B` survived them.
**Not a published vector**: the value is OpenSSL 3.6.2's (`HMAC()`, computed
by `cryptotest`'s `hmac_rfc2104 natively: 64-byte key` check), decided here by
the kernel for the definition — so the two agree at the boundary. -/
theorem blockKey_example :
    Prim.hmacSha256Spec (bytesOf 0xaa 64) ⟨#[0x6d]⟩ = ⟨#[
      0xcd, 0xb5, 0xd9, 0xca, 0xb7, 0xaf, 0xaa, 0x5a, 0xba, 0xbb, 0x13, 0xc0, 0x58, 0xc1,
      0x74, 0x4b, 0xfc, 0x88, 0xf7, 0xb7, 0xfc, 0x84, 0x86, 0x16, 0xdb, 0xb9, 0x04, 0xd3,
      0xfc, 0x05, 0x8a, 0x1e]⟩ := by
  kernel_decide

/-- **No backend truncates a long key**: refused by RFC 4231 case 6, whose
key is 131 bytes. (Cases 1 and 2 cannot see it: their keys are short.) -/
theorem notHmac_truncatesLongKey : ¬ IsHmacSha256 truncatesLongKey := fun h => by
  have := h.examples.2.2
  revert this
  kernel_decide

end HmacSha256
end Crypto
