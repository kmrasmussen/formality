-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# `Rfc4648.Digits` — fixed-width, most-significant-first digit expansions

Every encoding of RFC 4648 is one operation seen at two radices: a group of
bytes is a number written in base 256, and the same number written in base
`2^k` (64, 32 or 16) is the group's characters. §4: *"a 24-bit input group is
formed by concatenating 3 8-bit input groups. These 24 bits are then treated as
4 concatenated 6-bit groups"*. So the arithmetic the codec needs is exactly
two functions and their inverse laws:

* `value b ds` — the number a most-significant-first digit list denotes;
* `expand b w n` — the `w` lowest base-`b` digits of `n`, most significant first;

and the facts `value_expand` (reading back what was written gives `n mod b^w`)
and `expand_value` (writing what was read gives the digits back, when they are
digits). `expand_add` splits an expansion, which is how `Rfc4648.Codec`
proves that the encoding *is* the bit string of its input followed by zero
bits (§3.5), and how a 6-bit digit is seen to be six bits.

Plain structural recursion on `Nat` and `List`, so the proofs are inductions
and the arithmetic per step is `Nat.div_add_mod` and friends.
-/

public section

namespace Rfc4648.Digits

/-- The number a most-significant-first digit list denotes in base `b`. -/
def value (b : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * b + d) 0

/-- The `w` lowest base-`b` digits of `n`, most significant first. -/
def expand (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => expand b w (n / b) ++ [n % b]

theorem value_nil (b : Nat) : value b [] = 0 := (rfl)

theorem value_append (b : Nat) (ds es : List Nat) :
    value b (ds ++ es) = es.foldl (fun acc d => acc * b + d) (value b ds) := by
  simp [value, List.foldl_append]

theorem value_snoc (b : Nat) (ds : List Nat) (d : Nat) :
    value b (ds ++ [d]) = value b ds * b + d := by
  simp [value_append]

theorem length_expand (b w n : Nat) : (expand b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [expand, ih]

theorem expand_lt {b : Nat} (hb : 0 < b) (w n : Nat) : ∀ d ∈ expand b w n, d < b := by
  induction w generalizing n with
  | zero => simp [expand]
  | succ w ih =>
    intro d hd
    simp only [expand, List.mem_append, List.mem_singleton] at hd
    rcases hd with h | h
    · exact ih _ d h
    · subst h; exact Nat.mod_lt _ hb

/-- Reading back an expansion gives the number modulo `b ^ w`. -/
theorem value_expand (b w n : Nat) :
    value b (expand b w n) = n % b ^ w := by
  induction w generalizing n with
  | zero => simp [expand, value_nil, Nat.mod_one]
  | succ w ih =>
    rw [expand, value_snoc, ih, Nat.pow_succ, Nat.mul_comm (b ^ w) b, Nat.mod_mul]
    rw [Nat.mul_comm, Nat.add_comm]

/-- The accumulator of `value`'s fold is shifted past every digit. -/
theorem foldl_acc (b : Nat) : ∀ (ds : List Nat) (acc : Nat),
    ds.foldl (fun acc d => acc * b + d) acc = acc * b ^ ds.length + value b ds
  | [], acc => by simp [value]
  | d :: ds, acc => by
    simp only [List.foldl_cons, value, List.length_cons]
    rw [foldl_acc b ds, foldl_acc b ds (0 * b + d)]
    simp only [Nat.zero_mul, Nat.zero_add, value, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc]

/-- The leading digit weighs `b ^ (number of digits after it)`. -/
theorem value_cons (b d : Nat) (ds : List Nat) :
    value b (d :: ds) = d * b ^ ds.length + value b ds := by
  simp only [value, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact foldl_acc b ds d

/-- A digit list denotes a number below `b ^ length`. -/
theorem value_lt {b : Nat} : ∀ {ds : List Nat}, (∀ d ∈ ds, d < b) → value b ds < b ^ ds.length
  | [], _ => by simp [value]
  | d :: ds, h => by
    have hd : d < b := h d (by simp)
    have hds := value_lt (b := b) (ds := ds) (fun x hx => h x (by simp [hx]))
    rw [value_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (b ^ ds.length) b]
    calc d * b ^ ds.length + value b ds < d * b ^ ds.length + b ^ ds.length := by omega
      _ = (d + 1) * b ^ ds.length := by rw [Nat.succ_mul]
      _ ≤ b * b ^ ds.length := Nat.mul_le_mul_right _ hd

/-- An expansion splits: the high `u` digits of `n` are the expansion of
`n / b ^ w`, the low `w` are the expansion of `n % b ^ w`. -/
theorem expand_add {b : Nat} (hb : 0 < b) (u w n : Nat) :
    expand b (u + w) n = expand b u (n / b ^ w) ++ expand b w (n % b ^ w) := by
  induction w generalizing n with
  | zero => simp [expand]
  | succ w ih =>
    rw [← Nat.add_assoc, expand, ih, expand, List.append_assoc]
    have hm : n % b ^ (w + 1) = n / b % b ^ w * b + n % b := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ w) b, Nat.mod_mul, Nat.mul_comm, Nat.add_comm]
    have hq : (n / b % b ^ w * b + n % b) / b = n / b % b ^ w := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb),
        Nat.zero_add]
    have hr : (n / b % b ^ w * b + n % b) % b = n % b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [hm, hq, hr, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (b ^ w) b]

/-- Expanding what a digit list denotes, at its own width, gives it back. -/
theorem expand_value {b : Nat} : ∀ {ds : List Nat}, (∀ d ∈ ds, d < b) →
    expand b ds.length (value b ds) = ds
  | [], _ => rfl
  | d :: ds, h => by
    have hd : d < b := h d (by simp)
    have hb : 0 < b := by omega
    have hds := value_lt (b := b) (ds := ds) (fun x hx => h x (by simp [hx]))
    have hp : 0 < b ^ ds.length := Nat.pow_pos hb
    rw [List.length_cons, Nat.add_comm, expand_add hb, value_cons]
    have h1 : (d * b ^ ds.length + value b ds) / b ^ ds.length = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hds, Nat.zero_add]
    have h2 : (d * b ^ ds.length + value b ds) % b ^ ds.length = value b ds := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hds]
    rw [h1, h2, expand_value (fun x hx => h x (by simp [hx]))]
    simp [expand, Nat.mod_eq_of_lt hd]

/-- The expansion of zero is all zeros. -/
theorem expand_zero (b w : Nat) : expand b w 0 = List.replicate w 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [expand, ih, List.replicate_succ']

/-- Regrouping: `s` digits of base `b ^ k`, each written as `k` digits of base
`b`, are the `k * s` base-`b` digits of the same number. The 6-bit groups of
§4 are the bit string; nothing is reordered. -/
theorem flatMap_expand_pow {b : Nat} (hb : 0 < b) (k s n : Nat) :
    (expand (b ^ k) s n).flatMap (expand b k) = expand b (k * s) n := by
  induction s generalizing n with
  | zero => simp [expand]
  | succ s ih =>
    rw [expand, List.flatMap_append, ih, Nat.mul_succ, expand_add hb]
    simp

end Rfc4648.Digits
