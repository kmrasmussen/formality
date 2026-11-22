-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.BigEndian
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.BigEndian

public section

/-!
# P-256, as a specification

The curve NIST calls P-256 (SP 800-186 §3.2.1.3; SEC 2 v2 §2.4.2 `secp256r1`;
OpenSSL `prime256v1`): `y² ≡ x³ − 3x + b (mod p)` over the prime field of
`p = 2²⁵⁶ − 2²²⁴ + 2¹⁹² + 2⁹⁶ − 1`, with a base point `G` of prime order `n`
and cofactor 1.

**This module computes nothing that protects anything.** It states the curve's
constants and its equation, so that two things can be *said*:

* what OpenSSL's public-key check is claimed to decide
  (`Crypto.Es256.OpenSsl.pointCheck_iff`, an axiom, and the suite's
  differential test of it against `OnCurve` on Wycheproof's points), and
* what an ECDSA scalar is (`Crypto.Es256.Scalar`: an integer in `[1, n − 1]`,
  FIPS 186-5 §6.4.2 step 1).

No point arithmetic is written here, and none may be: addition, doubling and
scalar multiplication are the code CLAUDE.md forbids hand-rolling, and they are
OpenSSL's (`c/crypto.c`, `lean_es256_verify`). `OnCurve` is one polynomial
identity modulo `p` — the *definition* of the set the check accepts. It is
also decidable, and since 2026-11-09 one production path evaluates it:
`Crypto.Es256.PublicKey.ofPoint?`, which builds a key from the definition's
own verdict instead of from OpenSSL's check and so needs no axiom (the reasons
are at that constructor). Evaluating a polynomial identity over public
integers is not point arithmetic. The test suite evaluates it too, as the
oracle `pointCheck_iff` is tested against.

The constants were checked against OpenSSL 3.6.2's
`openssl ecparam -name prime256v1 -param_enc explicit -text` (2026-11-07), and
`onCurve_generator` checks `p`, `a` and `b` against `G` in the kernel. `n` is
not checkable without scalar multiplication; it is pinned in practice by the
Wycheproof vectors whose `r` or `s` is `n − 1`, `n` or `n + 1`.

**Cofactor 1, so a point on the curve is a point of the group.** SP 800-56A
§5.6.2.3.3's full public-key validation is: not the point at infinity,
coordinates in `[0, p − 1]`, on the curve, and `n·Q = O`. For P-256 the last
follows from the third (the group of points has prime order `n`), and the
first cannot be written in the 64-octet uncompressed form (`(0, 0)` is not on
the curve: `b ≠ 0`). So `OnCurve` *is* full validation for the keys this
package reads.
-/

namespace Crypto.P256

/-! `p`, `a`, `b` are `@[expose]`d: the standard's curve constants
are data, and dependents decide `OnCurve` on concrete points
(`formality-jose`'s `Theory.Read`). -/

/-- The field prime, `2²⁵⁶ − 2²²⁴ + 2¹⁹² + 2⁹⁶ − 1`. -/
@[expose] def p : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- The curve coefficient `a = −3 mod p`. -/
@[expose] def a : Nat := p - 3

/-- The curve coefficient `b`. -/
@[expose] def b : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- The base point's coordinates. -/
@[expose] def gx : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
@[expose] def gy : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- The order of `G`, prime. Every ECDSA scalar (`r`, `s`) lies in `[1, n − 1]`. -/
@[expose] def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- `(x, y)` is an affine point of P-256: both coordinates are field elements
(SEC1 §2.3.4 step 2.2 refuses a coordinate `≥ p`) and they satisfy the curve
equation. -/
@[expose] def OnCurve (x y : Nat) : Prop :=
  x < p ∧ y < p ∧ (y * y) % p = (x * x * x + a * x + b) % p

instance (x y : Nat) : Decidable (OnCurve x y) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The constants agree with each other: `G` is on the curve they define. -/
theorem onCurve_generator : OnCurve gx gy := by decide

/-- `(0, 0)` is not a point, so the uncompressed form has no spelling of the
point at infinity that `OnCurve` would admit. -/
theorem not_onCurve_zero : ¬ OnCurve 0 0 := by decide

/-- `n` is odd, so `s ↦ n − s` has no fixed point on `[1, n − 1]`
(`Crypto.Es256.Signature.negS_ne`). -/
theorem n_odd : n % 2 = 1 := by decide

/-- Scalars fit in 32 octets. -/
theorem n_lt : n < 256 ^ 32 := by decide

theorem p_lt : p < 256 ^ 32 := by decide

/-- A P-256 field element as SEC1 §2.3.5 writes it: exactly 32 octets,
leading zeros kept. The same shape as `Cose.Ec2.Coord` (RFC 9053 §7.1.1), so
a COSE key's coordinates are this type's values without conversion. -/
abbrev Coord := { c : List UInt8 // c.length = 32 }

/-- The integer a coordinate encodes (SEC1 §2.3.6, `OS2IP`). Stated by
`Coord.val_eq`; hidden. -/
def Coord.val (c : Coord) : Nat := BigEndian.ofBytes c.1

/-- A coordinate's value is OS2IP of its octets (SEC1 §2.3.6). -/
theorem Coord.val_eq (c : Coord) : c.val = BigEndian.ofBytes c.1 := (rfl)

theorem Coord.val_lt (c : Coord) : c.val < 256 ^ 32 := by
  have := BigEndian.ofBytes_lt c.1
  rw [c.2] at this
  exact this

/-- The coordinate's 32 octets as a `ByteArray` — SEC1 §2.3.5's field-element
encoding, **leading zeros kept**. The one writer: the FFI
(`Crypto.Es256.OpenSsl.coordBytes`), the signer (`Crypto.Es256Sign`) and a
JWK's `x`/`y` (formality-jose; RFC 7518 §6.2.1.2: "the full size of a
coordinate") all print through it. Stated by `Coord.bytes_toList` and
`Coord.bytes_eq_iff`. `@[expose]`: the SEC1 octets themselves, a layout with
no algorithm behind it. -/
@[expose] def Coord.bytes (c : Coord) : ByteArray := ⟨c.1.toArray⟩

theorem Coord.bytes_toList (c : Coord) : c.bytes.data.toList = c.1 := by
  simp [Coord.bytes]

/-- A coordinate's octets are always 32: a minimal (leading-zero-stripped)
encoding is not something `bytes` can produce. -/
theorem Coord.size_bytes (c : Coord) : c.bytes.size = 32 := by
  show c.bytes.data.size = 32
  rw [← Array.length_toList, Coord.bytes_toList]; exact c.2

/-- **The one reader**: a coordinate from exactly 32 octets, or `none`. Never
re-padded and never truncated — a reader that took 31 octets would give one
point two spellings. Specified by `Coord.ofBytes?_eq_some_iff` (it reads
exactly what `bytes` writes) and `Coord.ofBytes?_eq_none_iff` (it refuses
exactly the wrong length); hidden. -/
def Coord.ofBytes? (b : ByteArray) : Option Coord :=
  if h : b.data.toList.length = 32 then some ⟨b.data.toList, h⟩ else none

/-- What `bytes` writes, `ofBytes?` reads back. -/
theorem Coord.ofBytes?_bytes (c : Coord) : Coord.ofBytes? c.bytes = some c := by
  simp [Coord.ofBytes?, Coord.bytes_toList, c.2]

/-- **What `ofBytes?` accepts, `bytes` prints back** — the second half of the
round trip, so a coordinate crosses a byte boundary as a lawful codec
(`Effects.Codec.refine`; the Worker host' crypto wire). -/
theorem Coord.bytes_of_ofBytes? {b : ByteArray} {c : Coord} (h : Coord.ofBytes? b = some c) :
    c.bytes = b := by
  unfold Coord.ofBytes? at h
  split at h
  · cases h; cases b; simp [Coord.bytes]
  · cases h

/-- `ofBytes?` accepts exactly 32 octets. -/
theorem Coord.size_of_ofBytes? {b : ByteArray} {c : Coord} (h : Coord.ofBytes? b = some c) :
    b.size = 32 := by
  unfold Coord.ofBytes? at h
  split at h
  · rename_i hl; show b.data.size = 32; rw [← Array.length_toList]; exact hl
  · cases h

/-- **`ofBytes?` characterized**: it returns `c` exactly when `c` prints as
`b` — the reader is the inverse of the one writer, and nothing else. -/
theorem Coord.ofBytes?_eq_some_iff {b : ByteArray} {c : Coord} :
    Coord.ofBytes? b = some c ↔ c.bytes = b :=
  ⟨Coord.bytes_of_ofBytes?, fun h => h ▸ Coord.ofBytes?_bytes c⟩

/-- `bytes` is the coordinate's octets, as a `ByteArray`, and nothing more. -/
theorem Coord.bytes_eq_iff {c : Coord} {b : ByteArray} : c.bytes = b ↔ c.1 = b.data.toList := by
  constructor
  · rintro rfl; exact (Coord.bytes_toList c).symm
  · intro h
    cases b with
    | mk d => simp [Coord.bytes, h]

/-- `ofBytes?` in octets: it returns the coordinate whose octets are `b`'s. -/
theorem Coord.ofBytes?_eq_some_iff_toList {b : ByteArray} {c : Coord} :
    Coord.ofBytes? b = some c ↔ c.1 = b.data.toList :=
  Coord.ofBytes?_eq_some_iff.trans Coord.bytes_eq_iff

/-- …and it refuses exactly the octet strings that are not 32 long. -/
theorem Coord.ofBytes?_eq_none_iff {b : ByteArray} : Coord.ofBytes? b = none ↔ b.size ≠ 32 := by
  unfold Coord.ofBytes?
  have : b.data.toList.length = b.size := Array.length_toList
  split <;> simp_all

end Crypto.P256
