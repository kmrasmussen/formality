-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Ctap2
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Ctap2

/-!
# `Rfc8949.Ctap2Order` — CTAP2's key order is bytewise order on scalar keys

CTAP 2.1 §8 says of its key order (`Ctap2.ctap2Lt`: major type, then encoded
length, then bytes) that it agrees with RFC 8949 §4.2.1's bytewise order for
keys of major types 0–3 and 7, and differs for 4–6. `Rfc8949.Ctap2` proved the
disagreement (`ctap2_vs_bytewise_arrays`, `ctap2_vs_bytewise_tags`) and left
the agreement as CTAP's claim. This module proves it:

* `ctap2Lt_eq_lexLt` — for two keys that are integers, byte strings, text
  strings, simple values or floats (`scalar`), well-formed (`shaped`) and in
  CTAP2's form (`form`: shortest heads; a float keeps its width), the two
  orders are the same function of their encodings;
* `sortedCtap2_eq_sortedKeys` — so a map whose keys are all scalar is sorted
  in CTAP2's order exactly when it is sorted in §4.2.1's.

That is the fact COSE (formality-cose) needs: COSE labels are integers and text
strings (RFC 9052 §1.5), so a COSE map is CTAP2-sorted iff it is
§4.2.1-sorted, and one encoder serves both profiles.

**Why it holds.** A shortest head's initial byte is `32 * major + ai`, and
`ai` grows with the head's width (an immediate argument is below 24; widths
1, 2, 4, 8 are 24–27). So a different major type, or a shorter head of the
same major type, already shows in the first byte. Two heads of one width
carry their argument big-endian, so a longer string's length bytes compare
higher (`lexLt_be`). Floats and simple values are heads with no payload, and
their additional information (0–23, 24, 25, 26, 27) also grows with length.
Major types 4–6 break it because an array's, map's or tag's encoded length
is its *content's*, which the head does not bound.
-/

public section

namespace Rfc8949.Ctap2

open Rfc8949

/-! ## Bytewise order, in pieces -/

theorem lexLt_cons_lt {a b : UInt8} (as bs : List UInt8) (h : a < b) :
    lexLt (a :: as) (b :: bs) = true := by
  simp [lexLt, h]

theorem lexLt_cons_same (a : UInt8) (as bs : List UInt8) :
    lexLt (a :: as) (a :: bs) = lexLt as bs := by
  simp [lexLt, UInt8.lt_irrefl]

theorem ofNat_lt_ofNat {a b : Nat} (hb : b < 256) (h : a < b) : UInt8.ofNat a < UInt8.ofNat b := by
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have : a % 2 ^ 8 = a := Nat.mod_eq_of_lt (by omega)
  have : b % 2 ^ 8 = b := Nat.mod_eq_of_lt (by omega)
  omega

/-- Big-endian is order-preserving: of two arguments of one width, the
smaller one's bytes sort first, whatever follows them. -/
theorem lexLt_be : ∀ (k n m : Nat) (r s : List UInt8), n < m → m < 256 ^ k →
    lexLt (be k n ++ r) (be k m ++ s) = true
  | 0, n, m, _, _, h, hm => by simp at hm; omega
  | k + 1, n, m, r, s, h, hm => by
    simp only [be, List.cons_append]
    have hp : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hqm : m / 256 ^ k < 256 := by
      rw [Nat.div_lt_iff_lt_mul hp, ← Nat.pow_succ']; exact hm
    have hq : n / 256 ^ k ≤ m / 256 ^ k := Nat.div_le_div_right (by omega)
    rw [Nat.mod_eq_of_lt hqm, Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_eq_of_le hq with hlt | heq
    · exact lexLt_cons_lt _ _ (ofNat_lt_ofNat hqm hlt)
    · rw [heq, lexLt_cons_same, be_mod k n, be_mod k m]
      have hn := Nat.div_add_mod n (256 ^ k)
      have hm' := Nat.div_add_mod m (256 ^ k)
      rw [heq] at hn
      exact lexLt_be k _ _ r s (by omega) (Nat.mod_lt _ hp)

/-! ## Heads -/

theorem _root_.Rfc8949.Width.bytes_inj {w w' : Width} (h : w.bytes = w'.bytes) : w = w' := by
  cases w <;> cases w' <;> simp_all [Width.bytes]

/-- A longer head has a larger additional information. -/
theorem _root_.Rfc8949.Width.ai_lt_of_bytes_lt {w w' : Width} {n m : Nat} (h : w.fits n = true)
    (hb : w.bytes < w'.bytes) : w.ai n < w'.ai m := by
  cases w <;> cases w' <;> simp_all [Width.bytes, Width.ai, Width.fits_iff, Width.bound] <;> omega

/-- `shortest` is monotone. -/
theorem _root_.Rfc8949.Width.shortest_mono {n m : Nat} (h : n ≤ m) : (Width.shortest n).bytes ≤ (Width.shortest m).bytes := by
  simp only [Width.shortest]
  repeat' split
  all_goals simp only [Width.bytes]; omega

/-- The major type is the initial byte's top three bits. -/
theorem majorOf_head (mt : Nat) (w : Width) (n : Nat) (r : List UInt8) (hmt : mt < 8)
    (h : w.fits n = true) : majorOf (head mt w n ++ r) = mt := by
  have := ai_lt_of_fits w n h
  simp only [head_cons, majorOf, UInt8.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Of two heads, a lower major type sorts first bytewise. -/
theorem lexLt_head_major {mt mt' : Nat} {w w' : Width} {n m : Nat} (r s : List UInt8)
    (hmt : mt < mt') (hmt' : mt' < 8) (h : w.fits n = true) (h' : w'.fits m = true) :
    lexLt (head mt w n ++ r) (head mt' w' m ++ s) = true := by
  have := ai_lt_of_fits w n h
  have := ai_lt_of_fits w' m h'
  simp only [head_cons]
  exact lexLt_cons_lt _ _ (ofNat_lt_ofNat (by omega) (by omega))

/-- Of two heads of one major type, a shorter one sorts first bytewise. -/
theorem lexLt_head_width {mt : Nat} {w w' : Width} {n m : Nat} (r s : List UInt8)
    (hmt : mt < 8) (h : w.fits n = true) (h' : w'.fits m = true) (hb : w.bytes < w'.bytes) :
    lexLt (head mt w n ++ r) (head mt w' m ++ s) = true := by
  have := Width.ai_lt_of_bytes_lt (m := m) h hb
  have := ai_lt_of_fits w' m h'
  simp only [head_cons]
  exact lexLt_cons_lt _ _ (ofNat_lt_ofNat (by omega) (by omega))

/-- Of two heads of one major type and one width, a smaller argument sorts
first bytewise. -/
theorem lexLt_head_arg {mt : Nat} {w : Width} {n m : Nat} (r s : List UInt8)
    (hmt : mt < 8) (h' : w.fits m = true) (hnm : n < m) :
    lexLt (head mt w n ++ r) (head mt w m ++ s) = true := by
  rw [Width.fits_iff] at h'
  cases w with
  | imm =>
    simp only [head_cons, Width.ai]
    simp only [Width.bound] at h'
    exact lexLt_cons_lt _ _ (ofNat_lt_ofNat (by omega) (by omega))
  | w1 | w2 | w4 | w8 =>
    simp only [head_cons, Width.ai, lexLt_cons_same]
    exact lexLt_be _ n m r s hnm (by rw [← Width.bound_eq_pow _ (by simp)]; exact h')

/-! ## Scalar keys -/

/-- Keys of major types 0–3 and 7: integers, byte and text strings, simple
values, floats. -/
def scalar : Item → Bool
  | .uint .. | .nint .. | .bytes .. | .text .. | .simple .. | .float .. => true
  | _ => false

/-- A head-only scalar's major type, width and argument; a string's head and
its bytes. -/
inductive Shape : List UInt8 → Nat → Prop where
  /-- Major types 0, 1, 7: the head is the whole encoding. -/
  | bare (mt : Nat) (w : Width) (n : Nat) (hmt : mt = 0 ∨ mt = 1 ∨ mt = 7) (h : w.fits n = true) :
      Shape (head mt w n) mt
  /-- Major types 2, 3: a shortest head, then that many bytes. -/
  | str (mt : Nat) (b : List UInt8) (hmt : mt = 2 ∨ mt = 3)
      (h : (Width.shortest b.length).fits b.length = true) :
      Shape (head mt (Width.shortest b.length) b.length ++ b) mt

theorem shape (x : Item) (hs : shaped x = true) (hf : form x = true) (hk : scalar x = true) :
    ∃ mt, Shape (encode x) mt := by
  cases x with
  | uint w n => exact ⟨0, .bare 0 w n (by omega) hs⟩
  | nint w n => exact ⟨1, .bare 1 w n (by omega) hs⟩
  | bytes w b =>
    simp only [form, beq_iff_eq] at hf; subst hf
    exact ⟨2, .str 2 b (by omega) hs⟩
  | text w b =>
    simp only [form, beq_iff_eq] at hf; subst hf
    exact ⟨3, .str 3 b (by omega) hs⟩
  | simple w v =>
    refine ⟨7, .bare 7 w v (by omega) ?_⟩
    rw [Width.fits_iff]
    cases w <;> simp_all [shaped, simpleShaped, Width.bound] <;> omega
  | float p b => exact ⟨7, .bare 7 p.width b (by omega) hs⟩
  | _ => simp [scalar] at hk

theorem Shape.mt_lt {e : List UInt8} {mt : Nat} (h : Shape e mt) : mt < 8 := by
  cases h <;> omega

theorem Shape.majorOf {e : List UInt8} {mt : Nat} (h : Shape e mt) : majorOf e = mt := by
  cases h with
  | bare mt w n hmt h' => simpa using majorOf_head mt w n [] (by omega) h'
  | str mt b hmt h' => exact majorOf_head mt _ _ b (by omega) h'

/-- Two scalars of different major types: the lower one sorts first. -/
theorem Shape.lexLt_major {a b : List UInt8} {mt mt' : Nat} (ha : Shape a mt) (hb : Shape b mt')
    (h : mt < mt') : lexLt a b = true := by
  have hmt' := hb.mt_lt
  cases ha <;> cases hb <;>
    first
    | simpa using lexLt_head_major [] [] h hmt' ‹_› ‹_›
    | simpa using lexLt_head_major [] _ h hmt' ‹_› ‹_›
    | simpa using lexLt_head_major _ [] h hmt' ‹_› ‹_›
    | exact lexLt_head_major _ _ h hmt' ‹_› ‹_›

/-- Two scalars of one major type: the shorter encoding sorts first. -/
theorem Shape.lexLt_length {a b : List UInt8} {mt : Nat} (ha : Shape a mt) (hb : Shape b mt)
    (h : a.length < b.length) : lexLt a b = true := by
  cases ha with
  | bare mt w n hmt hn =>
    cases hb with
    | bare _ w' m _ hm =>
      simp only [length_head] at h
      simpa using lexLt_head_width [] [] (by omega) hn hm (by omega)
    | str _ c hmt' _ => omega
  | str mt b' hmt hn =>
    cases hb with
    | bare _ w' m hmt' _ => omega
    | str _ c _ hm =>
      simp only [List.length_append, length_head] at h
      rcases Nat.lt_or_ge (Width.shortest b'.length).bytes (Width.shortest c.length).bytes with hw | hw
      · exact lexLt_head_width _ _ (by omega) hn hm hw
      · -- the head is no wider, so the string is longer, so the heads are one width
        have hlen : b'.length < c.length := by
          rcases Nat.lt_or_ge b'.length c.length with h' | h'
          · exact h'
          · have := Width.shortest_mono h'; omega
        have hweq : Width.shortest b'.length = Width.shortest c.length := by
          apply Width.bytes_inj
          have := Width.shortest_mono (Nat.le_of_lt hlen)
          omega
        rw [hweq]
        exact lexLt_head_arg _ _ (by omega) hm hlen

/-- **CTAP2's key order is bytewise order on scalar keys** (CTAP 2.1 §8's
note, proved): for keys of major types 0–3 and 7 in CTAP2's form, `ctap2Lt`
and `lexLt` are the same function of their encodings. -/
theorem ctap2Lt_eq_lexLt (a b : Item) (hsa : shaped a = true) (hsb : shaped b = true)
    (hfa : form a = true) (hfb : form b = true) (hka : scalar a = true) (hkb : scalar b = true) :
    ctap2Lt (encode a) (encode b) = lexLt (encode a) (encode b) := by
  obtain ⟨mt, ha⟩ := shape a hsa hfa hka
  obtain ⟨mt', hb⟩ := shape b hsb hfb hkb
  simp only [ctap2Lt, ha.majorOf, hb.majorOf]
  rcases Nat.lt_trichotomy mt mt' with h | rfl | h
  · simp [h, ha.lexLt_major hb h]
  · simp only [Nat.lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and]
    rcases Nat.lt_trichotomy (encode a).length (encode b).length with hl | hl | hl
    · simp [hl, ha.lexLt_length hb hl]
    · simp [hl]
    · have := lexLt_asymm _ _ (hb.lexLt_length ha hl)
      simp [this, Nat.lt_asymm hl, Nat.ne_of_gt hl]
  · have := lexLt_asymm _ _ (hb.lexLt_major ha h)
    simp [this, Nat.lt_asymm h, Nat.ne_of_gt h]

/-- So a list of scalar keys is sorted in CTAP2's order exactly when it is
sorted in §4.2.1's bytewise order. -/
theorem sortedCtap2_eq_sortedKeys : ∀ ks : List Item,
    (∀ k ∈ ks, shaped k = true ∧ form k = true ∧ scalar k = true) →
    sortedCtap2 (ks.map encode) = sortedKeys (ks.map encode)
  | [], _ => rfl
  | [_], _ => rfl
  | k₁ :: k₂ :: ks, h => by
    have h₁ := h k₁ (by simp)
    have h₂ := h k₂ (by simp)
    simp only [List.map_cons, sortedCtap2, sortedKeys]
    rw [ctap2Lt_eq_lexLt k₁ k₂ h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2]
    have := sortedCtap2_eq_sortedKeys (k₂ :: ks) (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons] at this
    rw [this]

end Rfc8949.Ctap2
