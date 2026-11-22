-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Sha256
public import Spec
public import KernelDecide
-- `import all`: this package's own proofs see its own bodies; no other package does.
-- The kernel evaluates `Fips180_4.sha256` and `skipsPadding` runs its block loop.
import all Crypto.Fips180_4

public section

/-!
# `Crypto.Sha256.Vectors` — the standard's published digests, decided by the kernel

The evidence that `Crypto.Fips180_4.sha256` is FIPS 180-4's SHA-256:
`examplesSpec`, a `Formality.Spec` whose property is the standard's published
examples ("abc", the two-block 448-bit message, and the empty message),
decided by the kernel for the definition and refuted for a plausible wrong one
— the implementation that pads with zeros and forgets the `1` bit and the
length (§5.1.1). It is the property every mutation of `Crypto.Fips180_4` was
checked against. `notSha256_skipsPadding`
lifts the refutation to backends: no `Sha256.Backend` skips the padding.

## Why its own module

Deciding these digests means running SHA-256 in the kernel: tens of seconds,
cold. Until 2026-11-16 that ran inside `Crypto.Sha256`, the interface every
hashing package imports, so it sat on the cold critical path of each of them
(measured on the workspace's Bazel build). Nothing
those packages prove uses it — the vectors are evidence about the
*definition*, consumed by no other theorem — so it lives here, imported only
by the package's audit root `CryptoAll`, which still elaborates it on every
gate. `CryptoAll` pins that no library root reaches this module
(`#forbid_runtime_imports`).

The names are unchanged (`Crypto.Sha256.examplesSpec`, …): only the module
moved.
-/

namespace Crypto
namespace Sha256

/-- `"abc"` (NIST's FIPS 180-4 example, "SHA256.pdf": one block). -/
def exampleAbc : ByteArray := ⟨#[0x61, 0x62, 0x63]⟩

/-- `"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"` (NIST's
FIPS 180-4 example, "SHA256.pdf"): 448 bits, so the `1` bit and the length
do not fit in its block and the padding makes a second one. Written as
bytes, not `String.toUTF8`, so the kernel reads it without decoding a string. -/
def exampleTwoBlock : ByteArray := ⟨#[
  0x61, 0x62, 0x63, 0x64, 0x62, 0x63, 0x64, 0x65, 0x63, 0x64, 0x65, 0x66, 0x64, 0x65,
  0x66, 0x67, 0x65, 0x66, 0x67, 0x68, 0x66, 0x67, 0x68, 0x69, 0x67, 0x68, 0x69, 0x6a,
  0x68, 0x69, 0x6a, 0x6b, 0x69, 0x6a, 0x6b, 0x6c, 0x6a, 0x6b, 0x6c, 0x6d, 0x6b, 0x6c,
  0x6d, 0x6e, 0x6c, 0x6d, 0x6e, 0x6f, 0x6d, 0x6e, 0x6f, 0x70, 0x6e, 0x6f, 0x70, 0x71]⟩

/-- **`f` gives the standard's published digests**: NIST's two FIPS 180-4
examples, and the empty message (CAVP `SHA256ShortMsg.rsp`, `Len = 0`). -/
@[expose] def Examples (f : ByteArray → ByteArray) : Prop :=
  f exampleAbc = ⟨#[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde,
      0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff,
      0x61, 0xf2, 0x00, 0x15, 0xad]⟩ ∧
  f exampleTwoBlock = ⟨#[0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93,
      0x0c, 0x3e, 0x60, 0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed,
      0xd4, 0x19, 0xdb, 0x06, 0xc1]⟩ ∧
  f .empty = ⟨#[0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99,
      0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
      0x78, 0x52, 0xb8, 0x55]⟩

/-- **The implementation that skips the padding**: the message filled with
zero bytes to a whole block, without §5.1.1's `1` bit and without the length.
Plausible — it is the "obvious" block loop — and broken: it hashes `m` and
`m ‖ 0x00` alike. -/
def skipsPadding (M : ByteArray) : ByteArray :=
  let padded := M ++ ⟨Array.replicate ((64 - M.size % 64) % 64) 0⟩
  (Fips180_4.forUpTo (padded.size / 64)
    (fun i H => Fips180_4.compress H (Fips180_4.block padded i)) Fips180_4.H0).bytes

/-- **The definition gives the standard's examples**, decided by the kernel;
the implementation that skips the padding does not. -/
def examplesSpec : Formality.Spec (ByteArray → ByteArray) where
  prop := Examples
  impl := Fips180_4.sha256
  satisfies := by unfold Examples; kernel_decide
  counter := skipsPadding
  rejects := by unfold Examples; kernel_decide

/-- Every SHA-256 gives the examples. -/
theorem IsSha256.examples {f : ByteArray → ByteArray} (h : IsSha256 f) : Examples f := by
  have : f = Fips180_4.sha256 := funext h
  exact this ▸ examplesSpec.satisfies

/-- **No backend skips the padding.** -/
theorem notSha256_skipsPadding : ¬ IsSha256 skipsPadding :=
  fun h => examplesSpec.rejects h.examples

end Sha256
end Crypto
