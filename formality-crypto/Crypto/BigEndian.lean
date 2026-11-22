-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# Big-endian unsigned integers as octet strings

The one conversion every elliptic-curve encoding is written in: SEC1 §2.3.7's
Integer-to-Octet-String (RFC 8017's `I2OSP`, RFC 7518 §3.4's "big-endian
octet sequence") and its inverse, `OS2IP`.

* `ofBytes l` — the integer whose big-endian digits base 256 are `l`.
* `toBytes w n` — `n` written in exactly `w` octets (leading zeros kept);
  `n` must be below `256 ^ w` for this to be `I2OSP(n, w)` (otherwise it is
  `n mod 256 ^ w`, `ofBytes_toBytes`).

Pure Lean, over `List UInt8`, so the codecs built on it (`Crypto.Es256.Sig`)
can be proved, and their `Formality.Spec`s decided by the kernel. Nothing here
is secret-dependent: signatures and public keys are public values.

The laws a codec needs, and nothing more:

* `ofBytes_toBytes` — `OS2IP (I2OSP n w) = n mod 256^w`;
* `toBytes_ofBytes` — `I2OSP (OS2IP l) |l| = l` (the width is the length:
  leading zeros are digits);
* `ofBytes_lt` — `l` holds an integer below `256 ^ |l|`;
* `ofBytes_dropWhile_zero`, `ofBytes_zero_cons` — leading zero octets do not
  change the value (which is why a DER integer's *minimality* is a separate
  rule from its value).
-/

namespace Crypto.BigEndian

/-- `OS2IP`: the integer whose big-endian base-256 digits are `l`.

Hidden: its specification is `ofBytes_nil`/`ofBytes_cons`
(`ofBytes [1, 0, 1] = 65537` is `by simp [ofBytes_cons]`); a client deciding
a closed value rewrites with those first (formality-jose's
`Theory.Read.witnessEc_onCurve` does). -/
def ofBytes (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

/-- `I2OSP(n, w)` for `n < 256 ^ w`: `n` in exactly `w` big-endian octets.

`@[expose]`: FIPS 180-4's padding (`Crypto.Fips180_4.pad`) writes the message
length with it, and the reference SHA-256 is evaluated by the kernel in
clients' module proofs (formality-jose's RFC 9449 thumbprint, the OAuth layer's
RFC 7636 Appendix B), which needs every body in its closure. Its
characterization, for proofs, is `toBytes_eq_iff`. -/
@[expose] def toBytes : (w : Nat) → Nat → List UInt8
  | 0, _ => []
  | w + 1, n => toBytes w (n / 256) ++ [UInt8.ofNat (n % 256)]

theorem length_toBytes (w n : Nat) : (toBytes w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [toBytes, ih]

theorem foldl_acc (l : List UInt8) (a : Nat) :
    l.foldl (fun a b => a * 256 + b.toNat) a = a * 256 ^ l.length + ofBytes l := by
  induction l generalizing a with
  | nil => simp [ofBytes]
  | cons b l ih =>
    simp only [List.foldl_cons, ofBytes, List.length_cons]
    rw [ih, ih (0 * 256 + b.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 256 (256 ^ l.length)]

@[simp] theorem ofBytes_nil : ofBytes [] = 0 := (rfl)

theorem ofBytes_cons (b : UInt8) (l : List UInt8) :
    ofBytes (b :: l) = b.toNat * 256 ^ l.length + ofBytes l := by
  simp only [ofBytes, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact foldl_acc l b.toNat

theorem ofBytes_append_single (l : List UInt8) (b : UInt8) :
    ofBytes (l ++ [b]) = ofBytes l * 256 + b.toNat := by
  simp [ofBytes, List.foldl_append]

@[simp] theorem ofBytes_zero_cons (l : List UInt8) : ofBytes (0 :: l) = ofBytes l := by
  rw [ofBytes_cons]; simp

theorem ofBytes_toBytes (w n : Nat) : ofBytes (toBytes w n) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [toBytes, Nat.mod_one]
  | succ w ih =>
    rw [toBytes, ofBytes_append_single, ih, UInt8.toNat_ofNat']
    have h8 : n % 256 % 2 ^ 8 = n % 256 := Nat.mod_eq_of_lt (by omega)
    rw [h8, show 256 ^ (w + 1) = 256 * 256 ^ w by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul,
      Nat.add_comm, Nat.mul_comm]

theorem ofBytes_lt (l : List UInt8) : ofBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [ofBytes_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat ≤ 255 := by have := b.toNat_lt; omega
    have : b.toNat * 256 ^ l.length ≤ 255 * 256 ^ l.length := Nat.mul_le_mul_right _ hb
    omega

theorem toBytes_ofBytes (l : List UInt8) : toBytes l.length (ofBytes l) = l := by
  -- On the length, peeling the LAST octet: `toBytes` writes the low digit last.
  suffices h : ∀ k (l : List UInt8), l.length = k → toBytes k (ofBytes l) = l from h _ l rfl
  intro k
  induction k with
  | zero => intro l hl; simp [List.length_eq_zero_iff.mp hl, toBytes]
  | succ k ih =>
    intro l hl
    rcases List.eq_nil_or_concat l with h | ⟨l', b, rfl⟩
    · subst h; simp at hl
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hl ⊢
      have hb := b.toNat_lt
      rw [toBytes, ofBytes_append_single]
      have h1 : (ofBytes l' * 256 + b.toNat) / 256 = ofBytes l' := by omega
      have h2 : (ofBytes l' * 256 + b.toNat) % 256 = b.toNat := by omega
      rw [h1, h2, ih l' hl]
      simp

/-- **Two octet strings of one length and one value are equal**: OS2IP is
injective at a fixed width. -/
theorem eq_of_ofBytes_eq {l l' : List UInt8} (hlen : l.length = l'.length)
    (hv : ofBytes l = ofBytes l') : l = l' := by
  rw [← toBytes_ofBytes l, ← toBytes_ofBytes l', hlen, hv]

/-- **I2OSP characterized** (RFC 8017 §4.1): `toBytes w n` is the one octet
string of length `w` whose value is `n mod 256 ^ w` — the specification of
`toBytes`, and why it has exactly one. -/
theorem toBytes_eq_iff {w n : Nat} {l : List UInt8} :
    toBytes w n = l ↔ l.length = w ∧ ofBytes l = n % 256 ^ w :=
  ⟨fun h => h ▸ ⟨length_toBytes w n, ofBytes_toBytes w n⟩,
   fun ⟨hl, hv⟩ => eq_of_ofBytes_eq (by rw [length_toBytes, hl]) (by rw [ofBytes_toBytes, hv])⟩

theorem ofBytes_dropWhile_zero (l : List UInt8) :
    ofBytes (l.dropWhile (· == 0)) = ofBytes l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = 0
    · subst hb; simp [ih]
    · simp [hb]

theorem length_dropWhile_le (l : List UInt8) (p : UInt8 → Bool) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.dropWhile_cons]
    split
    · simp only [List.length_cons]; omega
    · simp

/-- An octet string with no leading zero of a positive value is not empty. -/
theorem dropWhile_zero_ne_nil {l : List UInt8} (h : 0 < ofBytes l) :
    l.dropWhile (· == 0) ≠ [] := by
  intro he
  have := ofBytes_dropWhile_zero l
  rw [he] at this
  simp at this
  omega

/-! ## The minimal encoding: unsigned, fewest octets

`toBytes w n` writes `n` in a width the caller chooses (RFC 7518 §3.4's `R`
and `S` are 32 octets *with* their leading zeros). The other big-endian rule
in the JOSE family is the opposite one — RFC 7518 §2's **Base64urlUInt**: "The
octet sequence MUST utilize the minimum number of octets needed to represent
the value. Zero is represented as BASE64URL(single zero-valued octet), which
is "AA"." It is the encoding of a JWK's `n` and `e` (§6.3.1.1, §6.3.1.2).

It is *unsigned* minimality, and that is the point where implementations go
wrong: a two's-complement serializer (Java's `BigInteger.toByteArray`, an
ASN.1 DER `INTEGER`) prepends a zero octet whenever the top bit is set, to keep
the value positive. That octet is a sign, not a digit, and Base64urlUInt has no
sign — so every RSA modulus, whose top bit is set by construction, comes out
one octet too long. `Jose.Theory.base64urlUIntSpec` refutes that encoder.

* `IsMinimal l` — the rule, stated on the octets: one octet (zero included),
  or a first octet that is not zero.
* `minimize l` — the minimal encoding of the value `l` holds.
* `ofBytes_minimize`, `minimize_isMinimal` — it is that value, minimally.
* `IsMinimal.length_le` — the RFC's words: no non-empty encoding of the value
  is shorter.
* `IsMinimal.unique` — there is exactly one minimal encoding per value, so the
  rule makes the representation canonical (`minimize_of_isMinimal`). -/

/-- **RFC 7518 §2's rule on the octets**: a single octet (zero is `[0]`,
"AA"), or more than one with a first octet that is not zero. The empty
sequence is not an encoding: zero is one octet. -/
@[expose] def IsMinimal : List UInt8 → Prop
  | [] => False
  | [_] => True
  | b :: _ :: _ => b ≠ 0

instance : DecidablePred IsMinimal := fun l =>
  match l with
  | [] => isFalse id
  | [_] => isTrue trivial
  | b :: _ :: _ => inferInstanceAs (Decidable (b ≠ 0))

/-- **The minimal encoding of the value `l` holds**: its leading zero octets
dropped, and zero written as the one octet `[0]`.

Its specification is `minimize_eq_iff` — the one `IsMinimal` octet string
of `l`'s value. Hidden: a closed instance is `minimize_eq_iff.mpr ⟨by
decide, …⟩` (formality-jose's `Rfc7518` examples cite `minimalBytes_eq_iff`). -/
def minimize (l : List UInt8) : List UInt8 :=
  match l.dropWhile (· == 0) with
  | [] => [0]
  | b :: t => b :: t

/-- `minimize` keeps the value. -/
theorem ofBytes_minimize (l : List UInt8) : ofBytes (minimize l) = ofBytes l := by
  rw [← ofBytes_dropWhile_zero l]
  unfold minimize
  split <;> rename_i h <;> rw [h]; rfl

private theorem dropWhile_zero_head {l : List UInt8} {b : UInt8} {t : List UInt8}
    (h : l.dropWhile (· == 0) = b :: t) : b ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    by_cases hc : c = 0
    · subst hc; simp only [List.dropWhile_cons, beq_self_eq_true, ite_true] at h; exact ih h
    · have : (c == 0) = false := by simpa using hc
      simp only [List.dropWhile_cons, this] at h
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      exact h.1 ▸ hc

/-- `minimize` meets the rule. -/
theorem minimize_isMinimal (l : List UInt8) : IsMinimal (minimize l) := by
  unfold minimize
  split
  · exact trivial
  · rename_i b t h
    have hb := dropWhile_zero_head h
    cases t with
    | nil => exact trivial
    | cons _ _ => exact hb

/-- `minimize` never lengthens a non-empty encoding (the empty one, which is
zero, becomes `[0]`). -/
theorem length_minimize_le (l : List UInt8) : (minimize l).length ≤ max 1 l.length := by
  unfold minimize
  split
  · simp only [List.length_singleton]; omega
  · rename_i b t h
    have := length_dropWhile_le l (· == 0)
    rw [h] at this
    omega

/-- **"The minimum number of octets needed to represent the value"** (RFC 7518
§2), as the RFC says it: a minimal encoding is no longer than any non-empty
encoding of the same value. -/
theorem IsMinimal.length_le {l l' : List UInt8} (hl : IsMinimal l) (hne : l' ≠ [])
    (hv : ofBytes l' = ofBytes l) : l.length ≤ l'.length := by
  match l, hl with
  | [_], _ =>
    cases l' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  | b :: c :: t, hb =>
    have hb : b ≠ 0 := hb
    have hpos : 1 ≤ b.toNat := by
      rcases Nat.eq_zero_or_pos b.toNat with h | h
      · exact absurd (UInt8.toNat_inj.mp (by simpa using h)) hb
      · exact h
    have hlow : 256 ^ (c :: t).length ≤ ofBytes (b :: c :: t) := by
      rw [ofBytes_cons]
      have := Nat.mul_le_mul_right (256 ^ (c :: t).length) hpos
      omega
    have hup := ofBytes_lt l'
    rw [hv] at hup
    have hlt : 256 ^ (c :: t).length < 256 ^ l'.length := Nat.lt_of_le_of_lt hlow hup
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 256)).mp hlt
    simp only [List.length_cons] at this ⊢
    omega

/-- **One value, one minimal encoding.** Two minimal encodings of the same
value are the same octets — which is what makes the rule a canonical form, and
a reader's comparison of encodings a comparison of values. -/
theorem IsMinimal.unique {l l' : List UInt8} (hl : IsMinimal l) (hl' : IsMinimal l')
    (hv : ofBytes l = ofBytes l') : l = l' := by
  have ne : ∀ {m : List UInt8}, IsMinimal m → m ≠ [] := by
    intro m hm h; subst h; exact hm
  have h1 := hl.length_le (ne hl') hv.symm
  have h2 := hl'.length_le (ne hl) hv
  have hlen : l.length = l'.length := Nat.le_antisymm h1 h2
  rw [← toBytes_ofBytes l, ← toBytes_ofBytes l', hlen, hv]

/-- A minimal encoding is its own `minimize`: the canonical form is a fixed
point, so re-encoding what a conforming peer sent changes nothing. -/
theorem minimize_of_isMinimal {l : List UInt8} (hl : IsMinimal l) : minimize l = l :=
  IsMinimal.unique (minimize_isMinimal l) hl (ofBytes_minimize l)

/-- **`minimize` characterized**: `minimize l` is the one minimal encoding
(`IsMinimal`, RFC 7518 §2) of the value `l` holds. With `IsMinimal.unique`
this is the whole specification — a reader computes `minimize [0, 0x80]` as
`minimize_eq_iff.mpr ⟨by decide, by simp [ofBytes_cons]⟩`, never by running
the body. -/
theorem minimize_eq_iff {l m : List UInt8} :
    minimize l = m ↔ IsMinimal m ∧ ofBytes m = ofBytes l :=
  ⟨fun h => h ▸ ⟨minimize_isMinimal l, ofBytes_minimize l⟩,
   fun ⟨hm, hv⟩ => IsMinimal.unique (minimize_isMinimal l) hm (by rw [ofBytes_minimize, hv])⟩

/-- `minimize` is a function of the value alone. -/
theorem minimize_eq_of_ofBytes_eq {l l' : List UInt8} (hv : ofBytes l = ofBytes l') :
    minimize l = minimize l' :=
  IsMinimal.unique (minimize_isMinimal l) (minimize_isMinimal l')
    (by rw [ofBytes_minimize, ofBytes_minimize, hv])

/-- **RFC 7518 §6.3.1.2's example, as a fact about every encoding**: the
only minimal encoding of 65537 is `[1, 0, 1]`, whose base64url is `AQAB`. -/
theorem isMinimal_65537 {l : List UInt8} (hl : IsMinimal l) (hv : ofBytes l = 65537) :
    l = [1, 0, 1] :=
  hl.unique (by decide) (by rw [hv]; rfl)

/-! ### On a `ByteArray` -/

/-- The octet string of the value `b` holds, minimally (RFC 7518 §2).
Specified by `minimalBytes_eq_iff`, `minimalBytes_toList` and
`minimalBytes_congr`; hidden. -/
def minimalBytes (b : ByteArray) : ByteArray := ⟨(minimize b.data.toList).toArray⟩

@[simp] theorem minimalBytes_toList (b : ByteArray) :
    (minimalBytes b).data.toList = minimize b.data.toList := by
  simp [minimalBytes]

theorem ofBytes_minimalBytes (b : ByteArray) :
    ofBytes (minimalBytes b).data.toList = ofBytes b.data.toList := by
  simp [ofBytes_minimize]

/-- **`minimalBytes` characterized**: the one octet string that is minimal
(RFC 7518 §2) and holds `b`'s value. -/
theorem minimalBytes_eq_iff {b c : ByteArray} :
    minimalBytes b = c ↔ IsMinimal c.data.toList ∧ ofBytes c.data.toList = ofBytes b.data.toList := by
  rw [← minimize_eq_iff]
  constructor
  · rintro rfl; exact minimalBytes_toList b
  · intro h
    cases c with
    | mk d => simp only [minimalBytes, h]

/-- `minimalBytes` is a function of the value alone (RFC 7518 §2: two octet
strings holding one integer are written the same). -/
theorem minimalBytes_congr {a b : ByteArray} (h : ofBytes a.data.toList = ofBytes b.data.toList) :
    minimalBytes a = minimalBytes b := by
  unfold minimalBytes
  rw [minimize_eq_of_ofBytes_eq h]

theorem size_minimalBytes_le {b : ByteArray} {k : Nat} (hk : 1 ≤ k) (h : b.size ≤ k) :
    (minimalBytes b).size ≤ k := by
  have := length_minimize_le b.data.toList
  simp only [ByteArray.size, Array.length_toList, minimalBytes, List.size_toArray] at *
  omega

end Crypto.BigEndian
