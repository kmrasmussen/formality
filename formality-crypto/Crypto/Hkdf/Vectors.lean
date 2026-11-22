-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Hkdf
public import Spec
public import KernelDecide
-- `import all`: the kernel evaluates HKDF over HMAC over SHA-256 from their bodies.
import all Crypto.Hkdf.Core
import all Crypto.HmacSha256
import all Crypto.Sha256

public section

/-!
# `Crypto.Hkdf.Vectors` — RFC 5869's output keying material, decided by the kernel

The evidence that `Hkdf.hkdfSpec` is RFC 5869's HKDF-SHA256: `examplesSpec`, a
`Formality.Spec` over Appendix A's test cases 1 (a salt and an `info`, an
output of two blocks) and 3 (neither salt nor `info`), decided by the kernel
for the definition. Its counter is the plausible wrong Extract that takes its
arguments as `(IKM, salt)`: it still computes an HMAC, of the right length,
and is refused only by a published vector. Case 1's 42 bytes are two blocks, so
they also fix the order in which a block hashes the previous block, `info` and
the counter, which a one-block output cannot see.

Why a module of its own: running HKDF in the kernel is five SHA-256
evaluations per case, and `Crypto.Hkdf` is on the import path of every package
that derives a key (the reasoning of `Crypto.HmacSha256.Vectors`). Imported by
the audit root `Crypto.PureAll` only.
-/

namespace Crypto
namespace Hkdf

/-- RFC 5869 A.1 and A.3 share this IKM: twenty-two `0x0b`. -/
def ikm : ByteArray := ⟨Array.replicate 22 0x0b⟩

/-- A.1's salt `0x000102…0c` (13 octets). -/
def salt1 : ByteArray := ⟨#[0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c]⟩

/-- A.1's `info` `0xf0f1…f9` (10 octets). -/
def info1 : ByteArray := ⟨#[0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9]⟩

/-- A.1's OKM, L = 42 (two blocks). -/
def okm1 : ByteArray := ⟨#[
  0x3c, 0xb2, 0x5f, 0x25, 0xfa, 0xac, 0xd5, 0x7a, 0x90, 0x43, 0x4f, 0x64, 0xd0, 0x36,
  0x2f, 0x2a, 0x2d, 0x2d, 0x0a, 0x90, 0xcf, 0x1a, 0x5a, 0x4c, 0x5d, 0xb0, 0x2d, 0x56,
  0xec, 0xc4, 0xc5, 0xbf, 0x34, 0x00, 0x72, 0x08, 0xd5, 0xb8, 0x87, 0x18, 0x58, 0x65]⟩

/-- A.3's OKM, L = 42: empty salt, empty `info`. -/
def okm3 : ByteArray := ⟨#[
  0x8d, 0xa4, 0xe7, 0x75, 0xa5, 0x63, 0xc1, 0x8f, 0x71, 0x5f, 0x80, 0x2a, 0x06, 0x3c,
  0x5a, 0x31, 0xb8, 0xa1, 0x1f, 0x5c, 0x5e, 0xe1, 0x87, 0x9e, 0xc3, 0x45, 0x4e, 0x5f,
  0x3c, 0x73, 0x8d, 0x2d, 0x9d, 0x20, 0x13, 0x95, 0xfa, 0xa4, 0xb6, 0x1a, 0x96, 0xc8]⟩

/-- **RFC 5869 Appendix A, cases 1 and 3**, for a function of (salt, IKM, info)
producing 42 bytes. -/
def Examples (f : ByteArray → ByteArray → ByteArray → ByteArray) : Prop :=
  f salt1 ikm info1 = okm1 ∧ f .empty ikm .empty = okm3

/-- The wrong Extract: `HMAC(IKM, salt)`, the arguments transposed. -/
def swappedExtract (salt ikm info : ByteArray) : ByteArray :=
  expandSpec (Prim.hmacSha256Spec ikm salt) info 42

set_option maxHeartbeats 2000000 in
/-- **The definition gives RFC 5869's keying material**, decided by the kernel;
the transposed Extract does not. -/
def examplesSpec : Formality.Spec (ByteArray → ByteArray → ByteArray → ByteArray) where
  prop := Examples
  impl := fun s i n => hkdfSpec s i n 42
  satisfies := by unfold Examples; kernel_decide
  counter := swappedExtract
  rejects := by unfold Examples; kernel_decide

end Hkdf
end Crypto
