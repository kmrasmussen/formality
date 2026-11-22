-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.BigEndian
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.BigEndian

public section

/-!
# `Crypto.Fips180_4` — SHA-256, as FIPS 180-4 defines it

**This module is the specification of SHA-256**: the hash function NIST FIPS
180-4 (*Secure Hash Standard*, August 2015) defines in §6.2, transcribed
section by section so that it reads beside the standard. It is a definition,
not an axiom about one: anyone can read it, the kernel can evaluate it, and a
compiled program runs it. `Crypto.Prim.sha256Spec` is this function.

| FIPS 180-4 | here |
|---|---|
| §2.1, §3.1 — 32-bit words, big-endian | `Word`, `word` |
| §3.2 — addition mod 2³², `ROTR`, `SHR` | `UInt32`'s `+`, `ROTR`, `SHR` |
| §4.1.2 — `Ch`, `Maj`, `Σ₀`, `Σ₁`, `σ₀`, `σ₁` | `Ch`, `Maj`, `Sigma0`, `Sigma1`, `sigma0`, `sigma1` |
| §4.2.2 — the 64 constants `K` | `K` |
| §5.1.1 — padding | `k`, `pad` |
| §5.2.1 — parsing into 512-bit blocks | `blockCount`, `block` |
| §5.3.3 — the initial hash value `H⁽⁰⁾` | `H0` |
| §6.2.2 — the hash computation, steps 1–4 | `schedule`, `Working`, `round`, `compress` |
| §6.2.2 — the digest `H₀⁽ᴺ⁾ ‖ … ‖ H₇⁽ᴺ⁾` | `HashValue.bytes`, `sha256` |

## Why this is ours, and not OpenSSL's

The workspace's rules forbid hand-rolled cryptography, with one earlier
exception (base64: no secret). SHA-256 is the second, a declared exception: it has **no key**, its control flow and
memory access depend only on the message's *length* (the code below has no
branch and no index computed from a message byte or a word), and what is
being written is the **specification** — the function OpenSSL is *claimed* to
compute (`Crypto.Prim.Openssl.sha256_standard`). Before this module that
claim was about an uninterpreted constant; now it is about this definition.

## Byte-oriented

FIPS 180-4 hashes bit strings. This module hashes byte strings — the
"byte-oriented" mode NIST CAVP validates and every caller in this tree uses —
so the message length `ℓ` is `8 · |M|`, a multiple of 8.

**One departure, stated.** FIPS 180-4 defines SHA-256 for `ℓ < 2⁶⁴` only
(§1). Beyond that, the length field below is `ℓ mod 2⁶⁴`, as every
implementation's 64-bit counter wraps. No `ByteArray` in a 64-bit address space
reaches 2⁶¹ bytes, so no caller can observe it.

## Why every body here is exposed

FIPS 180-4 is a standard written as a procedure: its §4–§6 *are* the
algorithm, so the transliteration below is the specification, not an
implementation of one. The implementation is OpenSSL's, behind FFI and hidden
(`Crypto.Sha256.Openssl`); `Crypto.Prim.Openssl.sha256_standard` states that
it computes this function. The rule this package follows for a procedural
standard: **expose the reference transliteration, hide the fast
implementation, relate them** (the survey's refinement of "expose data, hide
algorithms", 2026-11-15).

There is also a client reason, and it would hold alone: a closed digest inside
a module's proof — formality-jose's RFC 9449 thumbprint, the OAuth layer's RFC
7636 Appendix B — is the kernel running `sha256`, and the kernel needs every
body in its evaluation closure (`forUpTo`, `word`, `wordBytes`,
`BigEndian.toBytes` included). Hiding any one of them refuses those proofs.

What a reader gets besides the text: `ROTR_toBitVec`, `SHR_toBitVec` (§3.2's
formulas are rotation and shift), `Ch_bit`, `Maj_bit` (§4.1.2's formulas
choose and take the majority, bit by bit), `forUpTo_zero`/`forUpTo_succ` (the
combinator is the standard's "for" loop), `k_spec`/`k_lt`, `pad_size_mod`,
`sha256_size`.

## Evidence

* `cavpSpec` (in `Crypto.Sha256`) — a `Formality.Spec` whose property is the
  standard's own published examples, decided by the kernel;
* `cryptotest` — NIST CAVP's byte-oriented `SHA256ShortMsg.rsp`,
  `SHA256LongMsg.rsp` and `SHA256Monte.rsp`, and a differential against
  OpenSSL over every length from 0 to 1 000 bytes and random messages.
-/

namespace Crypto
namespace Fips180_4

/-! ## §2.1, §3.1 — words -/

/-- A **word** (§2.1, `w = 32`): 32 bits. `UInt32`'s `+` is §3.2 item 1's
addition modulo 2³². -/
abbrev Word := UInt32

/-- §3.2 item 3: the right shift `SHRⁿ(x) = x >> n`, for `0 ≤ n < 32`. -/
@[expose] def SHR (n : UInt32) (x : Word) : Word := x >>> n

/-- §3.2 item 4 (§2.2.2): the rotate right
`ROTRⁿ(x) = (x >> n) ∨ (x << w − n)`, for `0 ≤ n < 32`. -/
@[expose] def ROTR (n : UInt32) (x : Word) : Word := (x >>> n) ||| (x <<< (32 - n))

/-! ## §4.1.2 — the SHA-256 functions -/

/-- (4.2) `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
@[expose] def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)

/-- (4.3) `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
@[expose] def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- (4.4) `Σ₀²⁵⁶(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`. -/
@[expose] def Sigma0 (x : Word) : Word := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x

/-- (4.5) `Σ₁²⁵⁶(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)`. -/
@[expose] def Sigma1 (x : Word) : Word := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x

/-- (4.6) `σ₀²⁵⁶(x) = ROTR⁷(x) ⊕ ROTR¹⁸(x) ⊕ SHR³(x)`. -/
@[expose] def sigma0 (x : Word) : Word := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x

/-- (4.7) `σ₁²⁵⁶(x) = ROTR¹⁷(x) ⊕ ROTR¹⁹(x) ⊕ SHR¹⁰(x)`. -/
@[expose] def sigma1 (x : Word) : Word := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-! ## §4.2.2 — the constants -/

/-- §4.2.2: `K₀²⁵⁶ … K₆₃²⁵⁶`, the first 32 bits of the fractional parts of
the cube roots of the first 64 primes. Copied from the standard's table, in
its order (eight to a row, as printed there). -/
@[expose] def K : Vector Word 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-! ## §5.1.1 — padding the message -/

/-- §5.1.1: the number of zero **bits** `k` — the smallest non-negative
solution to `ℓ + 1 + k ≡ 448 (mod 512)`. -/
@[expose] def k (ℓ : Nat) : Nat := (448 + 512 - (ℓ + 1) % 512) % 512

/-- §5.1.1, byte-oriented. Append the bit `1`, then `k` zero bits, then the
64-bit block that is `ℓ` in binary (big-endian, §3.1). With `ℓ = 8 · |M|` the
bit `1` and the first seven zero bits are the byte `0x80`, and the remaining
`k − 7` zero bits are `(k − 7) / 8` zero bytes. -/
@[expose] def pad (M : ByteArray) : ByteArray :=
  let ℓ := 8 * M.size
  M ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate ((k ℓ - 7) / 8) 0⟩
    ++ ⟨(BigEndian.toBytes 8 ℓ).toArray⟩

/-! ## §5.2.1 — parsing the padded message -/

/-- The word at byte offset `o` of a byte string, big-endian (§3.1 item 3:
"the most significant byte is stored in the left-most byte position"). -/
@[expose] def word (b : ByteArray) (o : Nat) : Word :=
  (b.get! o).toUInt32 <<< 24 ||| (b.get! (o + 1)).toUInt32 <<< 16 |||
  (b.get! (o + 2)).toUInt32 <<< 8 ||| (b.get! (o + 3)).toUInt32

/-- §5.2.1: the padded message is `N` blocks of 512 bits (64 bytes). -/
@[expose] def blockCount (padded : ByteArray) : Nat := padded.size / 64

/-- §5.2.1: block `M⁽ⁱ⁺¹⁾` (counting from zero here) as its sixteen words
`M₀⁽ⁱ⁺¹⁾ … M₁₅⁽ⁱ⁺¹⁾`. -/
@[expose] def block (padded : ByteArray) (i : Nat) : Vector Word 16 :=
  Vector.ofFn fun t : Fin 16 => word padded (64 * i + 4 * t.val)

/-! ## "For i = 0 to n − 1"

The standard's loops (§6.2.2: "For i = 1 to N", "For t = 0 to 63"), as one
combinator. Structural and tail-recursive: the kernel reduces it (core's
`Nat.fold` does not unfold for the kernel inside a `module`, its body not
being exposed), and compiled code runs it in constant stack whatever the
message length. -/

/-- `f (n − 1) (… (f 1 (f 0 a)))`: the loop `for i = 0 to n − 1`, in order.
`@[specialize]`, so the compiled loop calls its body directly. Not FIPS text:
the loop the text's "For" means, stated as `forUpTo_zero`/`forUpTo_succ`;
exposed because it is in `sha256`'s kernel-evaluation closure. -/
@[specialize, expose] def forUpTo (n : Nat) (f : Nat → α → α) (a : α) : α := go 0 n a
where
  /-- From `i`, `r` iterations remaining. -/
  @[specialize] go (i : Nat) : Nat → α → α
    | 0, a => a
    | r + 1, a => go (i + 1) r (f i a)

/-! ## §5.3.3 — the initial hash value -/

/-- The hash value `H₀ … H₇` (§6.2: "eight 32-bit words"). -/
structure HashValue where
  H₀ : Word
  H₁ : Word
  H₂ : Word
  H₃ : Word
  H₄ : Word
  H₅ : Word
  H₆ : Word
  H₇ : Word
deriving @[expose] DecidableEq, Repr

/-- §5.3.3: `H⁽⁰⁾`, the first 32 bits of the fractional parts of the square
roots of the first eight primes. -/
@[expose] def H0 : HashValue :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-! ## §6.2.2 — the hash computation -/

/-- §6.2.2 step 1: the message schedule `W₀ … W₆₃` of one block:
`Wₜ = Mₜ` for `0 ≤ t ≤ 15`, and
`Wₜ = σ₁(Wₜ₋₂) + Wₜ₋₇ + σ₀(Wₜ₋₁₅) + Wₜ₋₁₆` for `16 ≤ t ≤ 63`.

Built by appending `W₁₆ … W₆₃` in order, so each `Wₜ` reads entries already
present (`t − 16 ≤ t − 2 < t`). -/
@[expose] def schedule (M : Vector Word 16) : Array Word :=
  (List.range' 16 48).foldl
    (fun W t => W.push (sigma1 W[t - 2]! + W[t - 7]! + sigma0 W[t - 15]! + W[t - 16]!))
    M.toArray

/-- The eight working variables `a, b, c, d, e, f, g, h` of §6.2.2. -/
structure Working where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  f : Word
  g : Word
  h : Word

/-- §6.2.2 step 2: initialise the working variables with `H⁽ⁱ⁻¹⁾`. -/
@[expose] def HashValue.working (H : HashValue) : Working :=
  ⟨H.H₀, H.H₁, H.H₂, H.H₃, H.H₄, H.H₅, H.H₆, H.H₇⟩

/-- §6.2.2 step 3, one iteration `t`, with `Kₜ` and `Wₜ`:

```
T₁ = h + Σ₁(e) + Ch(e, f, g) + Kₜ + Wₜ
T₂ = Σ₀(a) + Maj(a, b, c)
h = g;  g = f;  f = e;  e = d + T₁;  d = c;  c = b;  b = a;  a = T₁ + T₂
``` -/
@[expose] def round (v : Working) (Kt Wt : Word) : Working :=
  let T₁ := v.h + Sigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T₂ := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T₁, d := v.c, c := v.b, b := v.a, a := T₁ + T₂ }

/-- §6.2.2 steps 1–4 for one block: `H⁽ⁱ⁾` from `H⁽ⁱ⁻¹⁾` and `M⁽ⁱ⁾`.
Step 4 is the feed-forward `Hⱼ⁽ⁱ⁾ = xⱼ + Hⱼ⁽ⁱ⁻¹⁾` of each working variable. -/
@[expose] def compress (H : HashValue) (M : Vector Word 16) : HashValue :=
  let W := schedule M
  let v := forUpTo 64 (fun t v => round v K[t]! W[t]!) H.working
  ⟨v.a + H.H₀, v.b + H.H₁, v.c + H.H₂, v.d + H.H₃, v.e + H.H₄, v.f + H.H₅, v.g + H.H₆,
   v.h + H.H₇⟩

/-- A word as four bytes, big-endian (§3.1). -/
@[expose] def wordBytes (x : Word) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- §6.2.2, after the last block: the 256-bit digest
`H₀⁽ᴺ⁾ ‖ H₁⁽ᴺ⁾ ‖ … ‖ H₇⁽ᴺ⁾`. -/
@[expose] def HashValue.bytes (H : HashValue) : ByteArray :=
  ⟨([H.H₀, H.H₁, H.H₂, H.H₃, H.H₄, H.H₅, H.H₆, H.H₇].flatMap wordBytes).toArray⟩

/-- **SHA-256 (FIPS 180-4 §6.2)**: pad (§5.1.1), parse (§5.2.1), and process
the blocks `M⁽¹⁾ … M⁽ᴺ⁾` in order from `H⁽⁰⁾` (§5.3.3, §6.2.2). -/
@[expose] def sha256 (M : ByteArray) : ByteArray :=
  let padded := pad M
  (forUpTo (blockCount padded) (fun i H => compress H (block padded i)) H0).bytes

/-! ## Facts -/

/-- **A digest is 256 bits** (§1, Figure 1): 32 bytes, for every message. -/
theorem sha256_size (M : ByteArray) : (sha256 M).size = 32 := (rfl)

/-- §5.1.1's `k` solves the congruence: `ℓ + 1 + k ≡ 448 (mod 512)`. -/
theorem k_spec (ℓ : Nat) : (ℓ + 1 + k ℓ) % 512 = 448 := by
  unfold k; omega

/-- And it is the smallest solution. -/
theorem k_lt (ℓ : Nat) : k ℓ < 512 := by
  unfold k; omega

/-- **The padded message is a whole number of 512-bit blocks** (§5.1.1:
"the length of the padded message should now be a multiple of 512 bits"). -/
theorem pad_size (M : ByteArray) : (pad M).size = M.size + 9 + (k (8 * M.size) - 7) / 8 := by
  have hz : (⟨Array.replicate ((k (8 * M.size) - 7) / 8) 0⟩ : ByteArray).size
      = (k (8 * M.size) - 7) / 8 := Array.size_replicate
  have hl : (⟨(BigEndian.toBytes 8 (8 * M.size)).toArray⟩ : ByteArray).size = 8 :=
    List.size_toArray.trans (BigEndian.length_toBytes 8 _)
  simp only [pad, ByteArray.size_append, hz, hl]
  show M.size + 1 + _ + 8 = _
  omega

theorem pad_size_mod (M : ByteArray) : (pad M).size % 64 = 0 := by
  rw [pad_size]; unfold k; omega

/-! ### The formulas mean what the standard calls them

§3.2 writes `ROTRⁿ` and `SHRⁿ` as shift-and-or formulas and §4.1.2 writes `Ch`
and `Maj` as `∧`/`⊕` formulas. The definitions above transcribe the formulas;
these theorems say the formulas are the operations named — a rotation, a
shift, a bitwise choice and a bitwise majority — so a transcription slip in a
formula (an `∧` for an `⊕`, `32 − n` for `n`) breaks a theorem rather than
only a test vector. -/

/-- §3.2 item 4: `ROTRⁿ` is the circular right shift by `n` (§2.2.2). -/
theorem ROTR_toBitVec (n : UInt32) (x : Word) (hn : n.toNat < 32) :
    (ROTR n x).toBitVec = x.toBitVec.rotateRight n.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [ROTR, BitVec.getLsbD_rotateRight, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft]
  have hk : n.toNat % 32 = n.toNat := Nat.mod_eq_of_lt hn
  have hw : (4294967296 - n.toNat) % 32 = (32 - n.toNat) % 32 := by omega
  rw [hk, hw]
  by_cases h0 : n.toNat = 0
  · simp [h0, hi]
  · rw [Nat.mod_eq_of_lt (by omega : 32 - n.toNat < 32)]
    by_cases hlt : i < 32 - n.toNat
    · simp [hlt, hi]
    · simp [hlt, hi, BitVec.getLsbD_of_ge x.toBitVec (n.toNat + i) (by omega)]

/-- §3.2 item 3: `SHRⁿ` is the logical right shift by `n`. -/
theorem SHR_toBitVec (n : UInt32) (x : Word) (hn : n.toNat < 32) :
    (SHR n x).toBitVec = x.toBitVec >>> n.toNat := by
  simp [SHR, UInt32.toBitVec_shiftRight, Nat.mod_eq_of_lt hn]

/-- (4.2) `Ch` **chooses**: bit `i` of `Ch(x, y, z)` is `y`'s where `x` is
set and `z`'s where it is not. -/
theorem Ch_bit (x y z : Word) {i : Nat} (hi : i < 32) :
    (Ch x y z).toBitVec.getLsbD i
      = if x.toBitVec.getLsbD i then y.toBitVec.getLsbD i else z.toBitVec.getLsbD i := by
  simp only [Ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.toBitVec.getLsbD i <;> simp

/-- (4.3) `Maj` is the bitwise **majority** of its three arguments: the
standard's `⊕` of the three pairwise `∧`s is their `∨`. -/
theorem Maj_bit (x y z : Word) (i : Nat) :
    (Maj x y z).toBitVec.getLsbD i
      = ((x.toBitVec.getLsbD i && y.toBitVec.getLsbD i) ||
          (x.toBitVec.getLsbD i && z.toBitVec.getLsbD i) ||
          (y.toBitVec.getLsbD i && z.toBitVec.getLsbD i)) := by
  simp only [Maj, UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

/-- "For i = 0 to −1" does nothing. -/
theorem forUpTo_zero {α : Type u} (f : Nat → α → α) (a : α) : forUpTo 0 f a = a := (rfl)

private theorem forUpTo_go_succ {α : Type u} (f : Nat → α → α) :
    ∀ (r i : Nat) (a : α), forUpTo.go f i (r + 1) a = f (i + r) (forUpTo.go f i r a)
  | 0, i, a => by simp [forUpTo.go]
  | r + 1, i, a => by
    rw [forUpTo.go, forUpTo_go_succ f r (i + 1)]
    conv => rhs; rw [forUpTo.go]
    rw [show i + 1 + r = i + (r + 1) by omega]

/-- **`forUpTo` is the loop** "for i = 0 to n": the first `n` iterations,
then iteration `n`. With `forUpTo_zero` this determines it. -/
theorem forUpTo_succ {α : Type u} (n : Nat) (f : Nat → α → α) (a : α) :
    forUpTo (n + 1) f a = f n (forUpTo n f a) := by
  simp only [forUpTo]; rw [forUpTo_go_succ]; simp

end Fips180_4
end Crypto
