-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# HKDF (RFC 5869) over an HMAC given as an argument — no HMAC in it

RFC 5869 §2.2–§2.3 are two equations over an HMAC:

```
PRK  = HMAC-Hash(salt, IKM)                          -- Extract
T(0) = ""
T(i) = HMAC-Hash(PRK, T(i-1) ‖ info ‖ i)             -- Expand, i = 1 … N
OKM  = first L octets of T(1) ‖ T(2) ‖ … ‖ T(N)
```

This module states them over **any** HMAC function `H` (`extractOver`,
`expandOver`), and imports nothing. `Crypto.Hkdf` is
the same construction at the specification's HMAC (`expandSpec`) and at the
host's HMAC backend (`expand := expandOver HmacSha256.mac`); its
module docstring has why HKDF is Lean over an HMAC and not OpenSSL's
`EVP_KDF`.

**Why generic.** A Cloudflare Worker derives its AEAD keys with WebCrypto's
`crypto.subtle.deriveKey({name: "HKDF", …})`, never holding the bytes. To say
what it derived — "the key for purpose `p` is RFC 5869's expansion of the
root's PRK under `0x03 ‖ label`, over the standard's HMAC" — the statement
must name HKDF *without* naming OpenSSL's HMAC, which a Worker does not link:
`expandOver Crypto.Prim.standard.hmacSha256 prk (p.info …) 32`. That is the
Worker's key-derivation axiom (slice 2's driver), and with this module it is
statable in a module that links no OpenSSL. It is `Hkdf.expandSpec` by
definition, and `Hkdf.expand` at every backend (`Hkdf.expand_eq`).

Nothing here claims HKDF's security (RFC 5869, Krawczyk 2010: computational,
assuming HMAC is a PRF).
-/

namespace Crypto
namespace Hkdf

/-- SHA-256's output length, RFC 5869's `HashLen`. `@[expose]`: the standard's
constant (`maxOutput`'s reason below). -/
@[expose] def hashLen : Nat := 32

/-- The longest output Expand may produce: `255 · HashLen` (RFC 5869 §2.3).

`@[expose]`d with `hashLen`: RFC constants; every caller's
default argument `h : len ≤ maxOutput := by decide` computes with them. -/
@[expose] def maxOutput : Nat := 255 * hashLen

/-- **The block counter fits its octet**: every output length Expand accepts
needs at most 255 blocks, so `T(i)`'s counter `i` (one octet, RFC 5869 §2.3)
never wraps to repeat an earlier block's input. The ceiling is stated by what
it protects, not by its spelling: `256 * hashLen` would make the 256th block
reuse the counter of the first, and `expandOver` would still compute.

TheoDD-comment-required: regression theorem added — `maxOutput_counter_fits`;
a ceiling of 256 blocks survived every other check in this package (mutation
K5 of `tool/mutations.sh`) and now fails it. -/
theorem maxOutput_counter_fits {len : Nat} (h : len ≤ maxOutput) :
    (len + hashLen - 1) / hashLen ≤ 255 := by
  unfold maxOutput hashLen at *
  omega

/-- **HKDF-Extract** (RFC 5869 §2.2) over the HMAC `H`: `PRK = H(salt, IKM)`. -/
def extractOver (H : ByteArray → ByteArray → ByteArray) (salt ikm : ByteArray) : ByteArray :=
  H salt ikm

/-- One block of Expand over `H`: `T(i) = H(PRK, T(i-1) ‖ info ‖ i)`. -/
def blockOver (H : ByteArray → ByteArray → ByteArray) (prk prev info : ByteArray) (i : UInt8) :
    ByteArray :=
  H prk (prev ++ info ++ ByteArray.mk #[i])

/-- `T(i) ‖ … ‖ T(i+n-1)` appended to `acc`, given `prev = T(i-1)`. Structural
in `n`, so total. -/
def blocksOver (H : ByteArray → ByteArray → ByteArray) (prk info : ByteArray) :
    (n : Nat) → (prev acc : ByteArray) → (i : Nat) → ByteArray
  | 0, _, acc, _ => acc
  | n + 1, prev, acc, i =>
    let t := blockOver H prk prev info i.toUInt8
    blocksOver H prk info n t (acc ++ t) (i + 1)

/-- **HKDF-Expand** (RFC 5869 §2.3) over `H`: the first `len` bytes of
`T(1) ‖ … ‖ T(N)`, `N = ⌈len / HashLen⌉`. `len ≤ 255 · HashLen` is an
argument: the counter is one octet, so a longer output does not exist. -/
def expandOver (H : ByteArray → ByteArray → ByteArray) (prk info : ByteArray) (len : Nat)
    (_h : len ≤ maxOutput := by decide) : ByteArray :=
  let n := (len + hashLen - 1) / hashLen
  (blocksOver H prk info n .empty .empty 1).extract 0 len

/-- **HKDF** (RFC 5869 §2) over `H`: Extract, then Expand. -/
def hkdfOver (H : ByteArray → ByteArray → ByteArray) (salt ikm info : ByteArray) (len : Nat)
    (h : len ≤ maxOutput := by decide) : ByteArray :=
  expandOver H (extractOver H salt ikm) info len h

/-- A one-block output is literally `T(1) = H(PRK, info ‖ 0x01)`, truncated. -/
theorem expandOver_one_block (H : ByteArray → ByteArray → ByteArray) (prk info : ByteArray)
    (len : Nat) (h₁ : 0 < len) (h₂ : len ≤ hashLen) :
    expandOver H prk info len (Nat.le_trans h₂ (by decide)) =
      (H prk (ByteArray.empty ++ info ++ ByteArray.mk #[1])).extract 0 len := by
  unfold expandOver
  have hn : (len + hashLen - 1) / hashLen = 1 := by
    unfold hashLen at *
    omega
  rw [hn]
  simp only [blocksOver, blockOver]
  congr 1

/-- **Two HMACs that agree give one HKDF** — what carries a host's axiom about
its HMAC (natively `hmacSha256_standard`) to the keys it derives. -/
theorem expandOver_congr {H H' : ByteArray → ByteArray → ByteArray} (hH : H = H')
    (prk info : ByteArray) (len : Nat) (h : len ≤ maxOutput) :
    expandOver H prk info len h = expandOver H' prk info len h := by
  subst hH; rfl

end Hkdf
end Crypto
