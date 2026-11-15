-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Parse.Bytes.Utf8
-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# The decimal digits of a `Nat`, as bytes

`toString (n : Nat)` is how this tree prints a number — JSON's mantissas, HTTP's
`Content-Length` — and every printer/parser round trip over one needs the same
handful of facts about its UTF-8 bytes: each is an ASCII digit
(`toString_bytes_mem`, `toString_bytes_digit`), there is at least one
(`toString_size_pos`), a positive number has no leading `0`
(`toDigits_head_ne_zero`, `toString_head_range`), and folding
`acc * 10 + (b - '0')` over them gives `n` back (`foldl_digitBytes_toString`).

None of them is about a grammar: each grammar's own digit predicate (JSON's
`isDigit`, `isDigit1to9`, `digitVal`; HTTP's `isDigit`, `digitsToNat`) is
connected to these by a one-line corollary in its own module. They were in
`Parse.Rfc.Rfc8259.Number`, whence `Rfc9112` borrowed them, until
2026-11-12 (FP-wm6mdjn5); names unchanged, namespace `Parse.Rfc8259` →
`Parse`. `toString_bytes_digit`, `toString_head_range` and the byte fold are
new with the move: they are the grammar-free statements HTTP had been reaching
JSON's `isDigit1to9` and `digitVal` for.

Built on core's `Nat.toDigits` theory (`Nat.isDigit_of_mem_toDigits`,
`Nat.toDigits_eq_ite`, `Nat.ofDigitChars_ten_toDigits`) rather than re-derived.
-/

namespace Parse

/-! ## The bytes of `toString n` -/

/-- Every character of `Nat.toDigits 10 n` is a decimal digit character. Its
code point is therefore in `[48, 57]`, hence ASCII. Follows from core's
`Nat.isDigit_of_mem_toDigits`. -/
theorem toDigits_range {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hd := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  exact ⟨hd.1, hd.2⟩

/-- Every byte of the printed decimal of a `Nat` is a member of the mapped
digit-char list. The shape all the "these bytes are digits" facts go through. -/
theorem toString_bytes_mem (k : Nat) {b : UInt8} (h : b ∈ (toString k).toUTF8.data.toList) :
    ∃ c ∈ Nat.toDigits 10 k, b = UInt8.ofNat c.toNat := by
  have hrepr : (toString k) = String.ofList (Nat.toDigits 10 k) := rfl
  have hdig : ∀ c ∈ Nat.toDigits 10 k, 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    fun c hc => toDigits_range hc
  have hascii : ∀ c ∈ Nat.toDigits 10 k, c.toNat ≤ 127 :=
    fun c hc => by have := hdig c hc; omega
  have hlist := toUTF8_data_ofList_ascii (Nat.toDigits 10 k) hascii
  rw [← hrepr] at hlist
  rw [hlist, List.mem_map] at h
  obtain ⟨c, hc, hbc⟩ := h
  exact ⟨c, hc, hbc.symm⟩

/-- `Nat.toDigits 10 k` is never empty, and for `k > 0` its head is a nonzero
digit character. Proved by strong induction on `k` through `toDigits_eq_if`. -/
theorem toDigits_head_ne_zero : ∀ (k : Nat), 0 < k →
    ∃ (d : Char) (t : List Char), Nat.toDigits 10 k = d :: t ∧ d ≠ '0' := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    rw [Nat.toDigits_eq_ite (by decide : (1:Nat) < 10)]
    by_cases hlt : k < 10
    · rw [ite_eq_left hlt]
      refine ⟨Nat.digitChar k, [], rfl, ?_⟩
      -- `digitChar k = '0'` forces `k = 0`, contradicting `0 < k`. Finitely
      -- many cases (`1 ≤ k < 10`), so `decide` after `omega` picks the value.
      match k, hk, hlt with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _
      | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ => decide
    · rw [ite_eq_right hlt]
      have hq : 0 < k / 10 := Nat.div_pos (Nat.not_lt.mp hlt) (by decide)
      obtain ⟨d, t, hdt, hne⟩ := ih (k / 10) (Nat.div_lt_self hk (by decide)) hq
      exact ⟨d, t ++ [Nat.digitChar (k % 10)], by rw [hdt]; rfl, hne⟩

/-- The printed decimal of a `Nat` is nonempty. -/
theorem toString_size_pos (k : Nat) : 0 < (toString k).toUTF8.size := by
  have hrepr : (toString k) = String.ofList (Nat.toDigits 10 k) := rfl
  have hdig : ∀ c ∈ Nat.toDigits 10 k, 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    fun c hc => toDigits_range hc
  have hascii : ∀ c ∈ Nat.toDigits 10 k, c.toNat ≤ 127 :=
    fun c hc => by have := hdig c hc; omega
  have hlist := toUTF8_data_ofList_ascii (Nat.toDigits 10 k) hascii
  rw [← hrepr] at hlist
  have hlen : (toString k).toUTF8.data.toList.length = (Nat.toDigits 10 k).length := by
    rw [hlist, List.length_map]
  show 0 < (toString k).toUTF8.data.size
  rw [← Array.length_toList, hlen]
  exact Nat.length_toDigits_pos

/-- The `k = 0` case: `toString 0` is the single byte `'0'`. -/
theorem toString_zero_bytes : (toString (0 : Nat)).toUTF8 = ByteArray.mk #[0x30] := (rfl)

/-- Splitting the printed decimal of a positive `Nat` into its leading digit and
the rest, at the level of bytes. -/
theorem toString_split (k : Nat) (h0 : 0 < (toString k).toUTF8.size) :
    (toString k).toUTF8
      = ByteArray.mk #[(toString k).toUTF8[0]] ++ (toString k).toUTF8.extract 1 (toString k).toUTF8.size := by
  refine ByteArray.ext_getElem ?_ (fun i hi hi' => ?_)
  · simp only [ByteArray.size_append, ByteArray.size_extract]
    show (toString k).toUTF8.size = 1 + (min (toString k).toUTF8.size (toString k).toUTF8.size - 1)
    omega
  · by_cases hi0 : i = 0
    · subst hi0
      rw [ByteArray.getElem_append_left (a := ByteArray.mk #[(toString k).toUTF8[0]])
            (by show 0 < 1; omega)]
      rfl
    · rw [ByteArray.getElem_append_right (a := ByteArray.mk #[(toString k).toUTF8[0]])
            (by show 1 ≤ i; omega)]
      rw [ByteArray.getElem_extract]
      congr 1
      show i = 1 + (i - 1)
      omega

/-- **Every byte of the printed decimal of a `Nat` is an ASCII digit**, `0x30`–`0x39`. -/
theorem toString_bytes_digit (n : Nat) :
    ∀ b ∈ (toString n).toUTF8.data.toList, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := toString_bytes_mem n hb
  obtain ⟨h1, h2⟩ := toDigits_range hc
  rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256)]
  exact ⟨h1, h2⟩

/-- **The printed decimal of a positive `Nat` has no leading zero**: its first
byte is `0x31`–`0x39`. With `toString_zero_bytes` this is the canonical form
both JSON's `int` (RFC 8259 §6) and HTTP's canonical `Content-Length` demand. -/
theorem toString_head_range (k : Nat) (hk : 0 < k) (h0 : 0 < (toString k).toUTF8.size) :
    49 ≤ (toString k).toUTF8[0].toNat ∧ (toString k).toUTF8[0].toNat ≤ 57 := by
  obtain ⟨d, t, hdt, hne⟩ := toDigits_head_ne_zero k hk
  have hrepr : (toString k) = String.ofList (Nat.toDigits 10 k) := rfl
  have hdig : ∀ c ∈ Nat.toDigits 10 k, 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    fun c hc => toDigits_range hc
  have hlist := toUTF8_data_ofList_ascii (Nat.toDigits 10 k)
    (fun c hc => by have := hdig c hc; omega)
  rw [← hrepr, hdt] at hlist
  have hb0 : (toString k).toUTF8[0] = UInt8.ofNat d.toNat := by
    have hh : (toString k).toUTF8.data.toList[0]'(by rw [hlist]; simp)
        = UInt8.ofNat d.toNat := by rw [List.getElem_of_eq hlist]; simp
    exact hh
  obtain ⟨h1, h2⟩ := hdig d (by rw [hdt]; simp)
  have hd48 : d.toNat ≠ 48 := by
    intro hc
    exact hne (Char.ext (by
      have : d.val.toNat = (48 : Nat) := hc
      have h48 : ('0' : Char).val.toNat = 48 := rfl
      exact UInt32.toNat.inj (by rw [this, h48])))
  rw [hb0, UInt8.toNat_ofNat_of_lt' (by omega : d.toNat < 256)]
  omega

/-! ## Reading a decimal back -/

/-- Folding `acc * 10 + (b - '0')` over the bytes of an ASCII digit list is
`Nat.ofDigitChars 10` over its characters. Stated with an explicit accumulator
so the induction goes through. -/
theorem foldl_digitBytes_eq_ofDigitChars :
    ∀ (l : List Char), (∀ c ∈ l, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → ∀ (init : Nat),
      (l.map (fun c => UInt8.ofNat c.toNat)).foldl
        (fun acc b => acc * 10 + (b.toNat - 48)) init
      = Nat.ofDigitChars 10 l init := by
  intro l
  induction l with
  | nil => intro _ init; simp [Nat.ofDigitChars]
  | cons a t ih =>
    intro hall init
    obtain ⟨ha1, ha2⟩ := hall a (by simp)
    rw [List.map_cons, List.foldl_cons, Nat.ofDigitChars_cons,
        UInt8.toNat_ofNat_of_lt' (by omega : a.toNat < 256),
        ih (fun c hc => hall c (by simp [hc]))]
    congr 1
    show init * 10 + (a.toNat - 48) = 10 * init + (a.toNat - '0'.toNat)
    rw [show ('0' : Char).toNat = 48 from rfl]
    omega

/-- **Reading the printed decimal of a `Nat` digit by digit gives the `Nat`
back.** The arithmetic every decimal round trip rests on: what a printer wrote
with `toString`, a reader folding `acc * 10 + (b - '0')` over the bytes reads
back unchanged. Built on core's `Nat.ofDigitChars_ten_toDigits` rather than
re-derived. -/
theorem foldl_digitBytes_toString (n : Nat) :
    (toString n).toUTF8.data.toList.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0 = n := by
  have hrepr : (toString n) = String.ofList (Nat.toDigits 10 n) := rfl
  have hdig : ∀ c ∈ Nat.toDigits 10 n, 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    fun c hc => toDigits_range hc
  rw [hrepr, toUTF8_data_ofList_ascii (Nat.toDigits 10 n) (fun c hc => by have := hdig c hc; omega),
    foldl_digitBytes_eq_ofDigitChars (Nat.toDigits 10 n) hdig 0, Nat.ofDigitChars_ten_toDigits]

/-! ## `Nat.ofDigitChars` -/

/-- `Nat.ofDigitChars` threads its accumulator through an append. This is why
JSON's `digitsToNat (intPart ++ fracPart)` sees the undivided decimal. -/
theorem ofDigitChars_append (l1 l2 : List Char) (init : Nat) :
    Nat.ofDigitChars 10 (l1 ++ l2) init
      = Nat.ofDigitChars 10 l2 (Nat.ofDigitChars 10 l1 init) := by
  induction l1 generalizing init with
  | nil => simp [Nat.ofDigitChars]
  | cons a t ih => simp [Nat.ofDigitChars]

/-- Leading zeros are invisible to `Nat.ofDigitChars` from a zero accumulator:
each contributes `10 * 0 + 0`. This is what makes a printer's zero padding
harmless to the value read back. -/
theorem ofDigitChars_replicate_zero (k : Nat) (l : List Char) :
    Nat.ofDigitChars 10 (List.replicate k '0' ++ l) 0 = Nat.ofDigitChars 10 l 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    show Nat.ofDigitChars 10 (List.replicate n '0' ++ l) (10 * 0 + _) = _
    simpa using ih

end Parse
