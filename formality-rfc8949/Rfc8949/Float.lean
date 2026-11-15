-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# `Rfc8949.Float` — binary16 and binary32 widened to binary64, exactly, and back

§3.3 carries floats in three IEEE 754 formats; §4.1 and §4.2.1 ask for "the
shortest floating-point encoding that preserves the value", and for NaN
"a shorter encoding is preferred if zero-padding the shorter significand
towards the right reconstitutes the original NaN value". Both are statements
about one map: *widening* a binary16 or binary32 to binary64. Every binary16
and binary32 value is a binary64 value (IEEE 754 §5.4.2 "formatOf-convert" is
exact when widening), so the data model (`Rfc8949.Value`) holds every float
as its binary64 bits, and "preserves the value" is "widens to the same
binary64".

* `widen16`, `widen32` — the widenings, on bit patterns (`Nat`s below 2^16,
  2^32), written field by field: sign, exponent re-biased (binary16 bias 15,
  binary32 127, binary64 1023), significand zero-padded on the right; a
  subnormal binary16 or binary32 becomes a normal binary64 (its leading one
  shifted out, `Nat.log2`); infinities and NaNs keep exponent all-ones and
  their (zero-padded) payload. No hardware float is involved: the definitions
  are the arithmetic.
* `narrow16?`, `narrow32?` — the way back. `narrow16? x = some h` *only if*
  `widen16 h = x` (`widen_narrow16`, true by construction: the candidate is
  checked), and *whenever* some `h` widens to `x` (`narrow_widen16`, the real
  theorem). So `narrow16? x = none` decides "no binary16 has this value".

That pair is what makes §4.2.1's float rule a decided predicate
(`Rfc8949.Deterministic`) and lets the deterministic encoder be proved to
pick the shortest width.

What is *not* proved here: that `widen16`/`widen32` are IEEE 754's
conversions. They are the textbook field arithmetic, checked against the
hardware's binary32 → binary64 conversion on every exponent and a sweep of
significands by the suite (`rfc8949test`), and against Appendix A's float
vectors (`Rfc8949.Vectors`); the hardware quiets signalling NaNs, so NaN
payloads are checked against the RFC's rule (zero-padding) instead.
-/

public section

namespace Rfc8949.Float

/-! ## Widening -/

/-- A binary64 bit pattern from its fields.
`@[expose]`d: RFC data — IEEE 754 binary64's field layout (sign, 11-bit
exponent, 52-bit significand). -/
@[expose] def f64 (s e m : Nat) : Nat := s * 2 ^ 63 + e * 2 ^ 52 + m

/-- binary16 → binary64, exactly (sign, exponent bias 15 → 1023, 10-bit
significand zero-padded to 52 bits). -/
def widen16 (h : Nat) : Nat :=
  let s := h / 2 ^ 15 % 2
  let e := h / 2 ^ 10 % 32
  let m := h % 2 ^ 10
  if e = 0 then
    if m = 0 then f64 s 0 0
    else
      -- subnormal: m · 2^-24 = 2^k · (m / 2^k) · 2^-24, k = ⌊log₂ m⌋, normal in binary64
      let k := m.log2
      f64 s (999 + k) ((m - 2 ^ k) * 2 ^ (52 - k))
  else if e = 31 then f64 s 2047 (m * 2 ^ 42)
  else f64 s (e + 1008) (m * 2 ^ 42)

/-- binary32 → binary64, exactly (bias 127 → 1023, 23-bit significand
zero-padded to 52 bits). -/
def widen32 (f : Nat) : Nat :=
  let s := f / 2 ^ 31 % 2
  let e := f / 2 ^ 23 % 256
  let m := f % 2 ^ 23
  if e = 0 then
    if m = 0 then f64 s 0 0
    else
      let k := m.log2
      f64 s (874 + k) ((m - 2 ^ k) * 2 ^ (52 - k))
  else if e = 255 then f64 s 2047 (m * 2 ^ 29)
  else f64 s (e + 896) (m * 2 ^ 29)

/-! ## Narrowing: a candidate, checked -/

/-- The binary16 that `x` would be if it were one (inverting each case of
`widen16`); `narrow16?` checks it. -/
def cand16 (x : Nat) : Nat :=
  let s := x / 2 ^ 63 % 2
  let e := x / 2 ^ 52 % 2048
  let m := x % 2 ^ 52
  if e = 0 then s * 2 ^ 15
  else if e = 2047 then s * 2 ^ 15 + 31 * 2 ^ 10 + m / 2 ^ 42
  else if 1009 ≤ e then s * 2 ^ 15 + (e - 1008) * 2 ^ 10 + m / 2 ^ 42
  else s * 2 ^ 15 + (2 ^ (e - 999) + m / 2 ^ (52 - (e - 999)))

/-- The binary32 that `x` would be if it were one. -/
def cand32 (x : Nat) : Nat :=
  let s := x / 2 ^ 63 % 2
  let e := x / 2 ^ 52 % 2048
  let m := x % 2 ^ 52
  if e = 0 then s * 2 ^ 31
  else if e = 2047 then s * 2 ^ 31 + 255 * 2 ^ 23 + m / 2 ^ 29
  else if 897 ≤ e then s * 2 ^ 31 + (e - 896) * 2 ^ 23 + m / 2 ^ 29
  else s * 2 ^ 31 + (2 ^ (e - 874) + m / 2 ^ (52 - (e - 874)))

/-- The binary16 with the same value as the binary64 `x`, if there is one. -/
def narrow16? (x : Nat) : Option Nat :=
  let h := cand16 x
  if h < 2 ^ 16 ∧ widen16 h = x then some h else none

/-- The binary32 with the same value as the binary64 `x`, if there is one. -/
def narrow32? (x : Nat) : Option Nat :=
  let f := cand32 x
  if f < 2 ^ 32 ∧ widen32 f = x then some f else none

theorem widen_narrow16 {x h : Nat} (e : narrow16? x = some h) : h < 2 ^ 16 ∧ widen16 h = x := by
  simp only [narrow16?] at e
  split at e
  · rename_i hc; simp only [Option.some.injEq] at e; subst e; exact hc
  · cases e

theorem widen_narrow32 {x f : Nat} (e : narrow32? x = some f) : f < 2 ^ 32 ∧ widen32 f = x := by
  simp only [narrow32?] at e
  split at e
  · rename_i hc; simp only [Option.some.injEq] at e; subst e; exact hc
  · cases e

private theorem ite_false' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem ite_true' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-! ## The real theorem: narrowing finds every value that has a shorter form -/

theorem f64_fields (s e m : Nat) (hs : s < 2) (he : e < 2048) (hm : m < 2 ^ 52) :
    f64 s e m / 2 ^ 63 % 2 = s ∧ f64 s e m / 2 ^ 52 % 2048 = e ∧ f64 s e m % 2 ^ 52 = m := by
  simp only [f64]
  refine ⟨by omega, by omega, by omega⟩

/-- A subnormal's shifted significand fits binary64's 52 bits. -/
theorem sub_lt {m k : Nat} (hk : k = m.log2) (hm : m ≠ 0) (hk52 : k ≤ 52) :
    (m - 2 ^ k) * 2 ^ (52 - k) < 2 ^ 52 := by
  have h1 : m < 2 ^ (k + 1) := by rw [hk]; exact Nat.lt_log2_self
  have h2 : 2 ^ k ≤ m := by rw [hk]; exact Nat.log2_self_le hm
  have h3 : m - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at h1; omega
  have : (m - 2 ^ k) * 2 ^ (52 - k) < 2 ^ k * 2 ^ (52 - k) :=
    Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by decide))
  rwa [← Nat.pow_add, Nat.add_sub_cancel' hk52] at this

theorem sub_div {m k : Nat} (hk : k = m.log2) (hm : m ≠ 0) :
    2 ^ k + (m - 2 ^ k) * 2 ^ (52 - k) / 2 ^ (52 - k) = m := by
  have h2 : 2 ^ k ≤ m := by rw [hk]; exact Nat.log2_self_le hm
  rw [Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  omega

theorem cand16_widen16 (h : Nat) (hh : h < 2 ^ 16) : cand16 (widen16 h) = h := by
  have hs : h / 2 ^ 15 % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [widen16]
  split
  · rename_i he
    split
    · rename_i hm
      obtain ⟨h1, h2, h3⟩ := f64_fields (h / 2 ^ 15 % 2) 0 0 hs (by decide) (by decide)
      simp only [cand16, h1, h2, h3]
      simp only [↓reduceIte]
      omega
    · rename_i hm
      have hml : h % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
      have hk : (h % 2 ^ 10).log2 < 10 := (Nat.log2_lt hm).mpr hml
      obtain ⟨h1, h2, h3⟩ := f64_fields (h / 2 ^ 15 % 2) (999 + (h % 2 ^ 10).log2)
        ((h % 2 ^ 10 - 2 ^ (h % 2 ^ 10).log2) * 2 ^ (52 - (h % 2 ^ 10).log2)) hs (by omega)
        (sub_lt rfl hm (by omega))
      simp only [cand16, h1, h2, h3]
      rw [ite_false' (by omega), ite_false' (by omega), ite_false' (by omega)]
      rw [Nat.add_sub_cancel_left]
      rw [sub_div rfl hm]
      omega
  · rename_i he
    split
    · rename_i he31
      obtain ⟨h1, h2, h3⟩ := f64_fields (h / 2 ^ 15 % 2) 2047 (h % 2 ^ 10 * 2 ^ 42) hs (by decide)
        (by omega)
      simp only [cand16, h1, h2, h3]
      simp only [show (2047 : Nat) ≠ 0 by decide, ↓reduceIte]
      omega
    · rename_i he31
      have : h / 2 ^ 10 % 32 < 32 := Nat.mod_lt _ (by decide)
      obtain ⟨h1, h2, h3⟩ := f64_fields (h / 2 ^ 15 % 2) (h / 2 ^ 10 % 32 + 1008)
        (h % 2 ^ 10 * 2 ^ 42) hs (by omega) (by omega)
      simp only [cand16, h1, h2, h3]
      rw [ite_false' (by omega), ite_false' (by omega), ite_true' (by omega)]
      omega

theorem cand32_widen32 (f : Nat) (hf : f < 2 ^ 32) : cand32 (widen32 f) = f := by
  have hs : f / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [widen32]
  split
  · rename_i he
    split
    · rename_i hm
      obtain ⟨h1, h2, h3⟩ := f64_fields (f / 2 ^ 31 % 2) 0 0 hs (by decide) (by decide)
      simp only [cand32, h1, h2, h3]
      simp only [↓reduceIte]
      omega
    · rename_i hm
      have hml : f % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
      have hk : (f % 2 ^ 23).log2 < 23 := (Nat.log2_lt hm).mpr hml
      obtain ⟨h1, h2, h3⟩ := f64_fields (f / 2 ^ 31 % 2) (874 + (f % 2 ^ 23).log2)
        ((f % 2 ^ 23 - 2 ^ (f % 2 ^ 23).log2) * 2 ^ (52 - (f % 2 ^ 23).log2)) hs (by omega)
        (sub_lt rfl hm (by omega))
      simp only [cand32, h1, h2, h3]
      rw [ite_false' (by omega), ite_false' (by omega), ite_false' (by omega)]
      rw [Nat.add_sub_cancel_left]
      rw [sub_div rfl hm]
      omega
  · rename_i he
    split
    · rename_i he255
      obtain ⟨h1, h2, h3⟩ := f64_fields (f / 2 ^ 31 % 2) 2047 (f % 2 ^ 23 * 2 ^ 29) hs (by decide)
        (by omega)
      simp only [cand32, h1, h2, h3]
      simp only [show (2047 : Nat) ≠ 0 by decide, ↓reduceIte]
      omega
    · rename_i he255
      have : f / 2 ^ 23 % 256 < 256 := Nat.mod_lt _ (by decide)
      obtain ⟨h1, h2, h3⟩ := f64_fields (f / 2 ^ 31 % 2) (f / 2 ^ 23 % 256 + 896)
        (f % 2 ^ 23 * 2 ^ 29) hs (by omega) (by omega)
      simp only [cand32, h1, h2, h3]
      rw [ite_false' (by omega), ite_false' (by omega), ite_true' (by omega)]
      omega

/-- Narrowing finds every binary16 value: if `h` widens to `x`, `narrow16? x`
is `h`. -/
theorem narrow_widen16 (h : Nat) (hh : h < 2 ^ 16) : narrow16? (widen16 h) = some h := by
  simp [narrow16?, cand16_widen16 h hh, hh]

theorem narrow_widen32 (f : Nat) (hf : f < 2 ^ 32) : narrow32? (widen32 f) = some f := by
  simp [narrow32?, cand32_widen32 f hf, hf]

/-- Widening loses nothing: distinct binary16 patterns widen to distinct
binary64 patterns (NaN payloads included). -/
theorem widen16_injective {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
    (h : widen16 a = widen16 b) : a = b := by
  rw [← cand16_widen16 a ha, h, cand16_widen16 b hb]

theorem widen32_injective {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : widen32 a = widen32 b) : a = b := by
  rw [← cand32_widen32 a ha, h, cand32_widen32 b hb]

/-- `narrow16? x = none` says exactly that no binary16 has the value `x`. -/
theorem narrow16_none_iff (x : Nat) : narrow16? x = none ↔ ∀ h, h < 2 ^ 16 → widen16 h ≠ x := by
  constructor
  · intro hn h hh he
    rw [← he, narrow_widen16 h hh] at hn
    cases hn
  · intro hall
    cases hn : narrow16? x with
    | none => rfl
    | some h =>
      obtain ⟨hh, he⟩ := widen_narrow16 hn
      exact absurd he (hall h hh)

theorem narrow32_none_iff (x : Nat) : narrow32? x = none ↔ ∀ f, f < 2 ^ 32 → widen32 f ≠ x := by
  constructor
  · intro hn f hf he
    rw [← he, narrow_widen32 f hf] at hn
    cases hn
  · intro hall
    cases hn : narrow32? x with
    | none => rfl
    | some f =>
      obtain ⟨hf, he⟩ := widen_narrow32 hn
      exact absurd he (hall f hf)

theorem widen16_lt (h : Nat) : widen16 h < 2 ^ 64 := by
  have hs : h / 2 ^ 15 % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [widen16]
  split
  · split
    · simp only [f64]; omega
    · rename_i hm
      have hml : h % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
      have hk : (h % 2 ^ 10).log2 < 10 := (Nat.log2_lt hm).mpr hml
      have := sub_lt (m := h % 2 ^ 10) rfl hm (by omega)
      simp only [f64]; omega
  · split
    · simp only [f64]; omega
    · have : h / 2 ^ 10 % 32 < 32 := Nat.mod_lt _ (by decide)
      simp only [f64]; omega

theorem widen32_lt (f : Nat) : widen32 f < 2 ^ 64 := by
  have hs : f / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [widen32]
  split
  · split
    · simp only [f64]; omega
    · rename_i hm
      have hml : f % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
      have hk : (f % 2 ^ 23).log2 < 23 := (Nat.log2_lt hm).mpr hml
      have := sub_lt (m := f % 2 ^ 23) rfl hm (by omega)
      simp only [f64]; omega
  · split
    · simp only [f64]; omega
    · have : f / 2 ^ 23 % 256 < 256 := Nat.mod_lt _ (by decide)
      simp only [f64]; omega

end Rfc8949.Float
