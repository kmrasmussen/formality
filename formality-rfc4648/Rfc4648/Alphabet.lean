-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# `Rfc4648.Alphabet` — the RFC's five tables, as the RFC writes them

An alphabet is a table: index → character, `2 ^ bits` entries. RFC 4648
prints five of them (Tables 1–5). Here each is written as the string of its
characters in index order — the table read down its columns — so the
definition can be compared with the RFC by eye, character for character:

| table | section | here |
|---|---|---|
| 1, The Base 64 Alphabet | §4 | `base64` |
| 2, The "URL and Filename safe" Base 64 Alphabet | §5 | `base64url` |
| 3, The Base 32 Alphabet | §6 | `base32` |
| 4, The "Extended Hex" Base 32 Alphabet | §7 | `base32hex` |
| 5, The Base 16 Alphabet | §8 | `base16` |

plus `base16Lower`, Table 5 in lower case: §8 calls Base 16 *"the standard
case-insensitive hex encoding"*, and common hex consumers (git object ids,
SHA-256 as coreutils' sha256sum prints it, AWS SigV4) all write lower case. The
pad character `=` is in no table.

Everything a codec needs of an alphabet — decoding a character is the inverse
of encoding an index, a character that decodes is the table's character for
that index, every character is printable US-ASCII and none is `=` — is ONE
boolean check, `wellFormed`, decided by the kernel once per table
(`decide +kernel`, no `native_decide`), and turned into the four
propositions below. A table that broke any of them would not elaborate.
-/

public section

namespace Rfc4648

/-- `=`, the pad character (§3.2): the "extra 65th character" of §4, the
"33rd" of §6. In no alphabet.

`@[expose]`d: the RFC's pad character is normative data, and a dependent
decides facts about it by evaluation (for instance, that `=` is a character
of the grammar it embeds an encoding in, such as HTTP's token68 rule, RFC 9110 §11.2). -/
@[expose] def pad : UInt8 := 61

/-- Character → index in `chars`, `none` for a byte no entry has. Bytes from
128 up become non-ASCII characters, which no table holds. -/
def tableDec (chars : List Char) (b : UInt8) : Option Nat := chars.idxOf? (Char.ofNat b.toNat)

/-- Index → the table's character, as its byte. Meaningful below the table's
length; `0` beyond it, where no theorem speaks.

`@[expose]`d with `Alphabet.enc`: index ↦ character IS the RFC's table
(Table 1: "Value Encoding"), and a dependent decides facts over the 64
values (for instance, that HTTP's token68 rule, RFC 9110 §11.2, admits every one).
Such a client can instead cite `Alphabet.enc_mem_chars` and decide over
`chars`. -/
@[expose] def tableEnc (chars : List Char) (i : Nat) : UInt8 := ((chars[i]?).getD (Char.ofNat 0)).toNat.toUInt8

/-- Printable US-ASCII, space excluded (`!` … `~`): what §4 calls the
"printable characters" of an alphabet. Excludes CR and LF (§3.1). -/
def printable (c : Char) : Bool := 33 ≤ c.toNat && c.toNat ≤ 126

/-- Everything a codec relies on, as one decidable check. -/
def wellFormed (chars : List Char) (bits : Nat) : Bool :=
  chars.length == 2 ^ bits
  && (List.range (2 ^ bits)).all (fun i => tableDec chars (tableEnc chars i) == some i)
  && (List.range 256).all (fun n =>
      match tableDec chars n.toUInt8 with
      | some v => decide (v < 2 ^ bits) && tableEnc chars v == n.toUInt8
      | none => true)
  && chars.all (fun c => printable c && c.toNat != 61)

/-- An RFC 4648 alphabet: the table, how many bits a character carries, and
the kernel's verdict that the table is a bijection onto printable ASCII
without `=`. -/
structure Alphabet where
  /-- The table, in index order, as the RFC prints it. -/
  chars : List Char
  /-- Bits per character: 6, 5 or 4. -/
  bits : Nat
  wf : wellFormed chars bits = true

namespace Alphabet

variable (A : Alphabet)

/-- The table's character for index `i`, as its byte. `@[expose]`d: see `tableEnc`. -/
@[expose] def enc (i : Nat) : UInt8 := tableEnc A.chars i
def dec (b : UInt8) : Option Nat := tableDec A.chars b

private theorem wf_parts :
    A.chars.length = 2 ^ A.bits
    ∧ (List.range (2 ^ A.bits)).all (fun i => tableDec A.chars (tableEnc A.chars i) == some i) = true
    ∧ (List.range 256).all (fun n =>
        match tableDec A.chars n.toUInt8 with
        | some v => decide (v < 2 ^ A.bits) && tableEnc A.chars v == n.toUInt8
        | none => true) = true
    ∧ A.chars.all (fun c => printable c && c.toNat != 61) = true := by
  have h := A.wf
  simp only [wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Decoding the character of an index gives the index. -/
theorem dec_enc {i : Nat} (h : i < 2 ^ A.bits) : A.dec (A.enc i) = some i := by
  have := List.all_eq_true.mp (A.wf_parts.2.1) i (List.mem_range.mpr h)
  simpa [dec, enc] using this

/-- A character that decodes is the table's character for its index, and the
index is in range. -/
theorem dec_sound {b : UInt8} {i : Nat} (h : A.dec b = some i) : i < 2 ^ A.bits ∧ A.enc i = b := by
  have hb : b.toNat.toUInt8 = b := by simp
  have := List.all_eq_true.mp (A.wf_parts.2.2.1) b.toNat (List.mem_range.mpr b.toNat_lt)
  rw [hb] at this
  simp only [dec] at h
  rw [h] at this
  simpa [enc] using this

/-- Every table character is printable ASCII and not `=`. -/
theorem enc_printable {i : Nat} (h : i < 2 ^ A.bits) :
    33 ≤ (A.enc i).toNat ∧ (A.enc i).toNat ≤ 126 ∧ A.enc i ≠ pad := by
  have hl : i < A.chars.length := by rw [A.wf_parts.1]; exact h
  have hm : A.chars[i] ∈ A.chars := List.getElem_mem hl
  have := List.all_eq_true.mp (A.wf_parts.2.2.2) _ hm
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  have hc : (A.chars[i]).toNat < 256 := by omega
  simp only [enc, tableEnc, List.getElem?_eq_getElem hl, Option.getD_some]
  have ht : (A.chars[i].toNat.toUInt8).toNat = A.chars[i].toNat := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hc]
  refine ⟨by omega, by omega, ?_⟩
  intro heq
  apply h3
  rw [← ht, heq]; rfl

/-- **The character of an index is a table character.** The fact a client
needs to reason about an alphabet's output by its `chars` alone (the printed
table), without evaluating `enc`. -/
theorem enc_mem_chars {i : Nat} (h : i < 2 ^ A.bits) : Char.ofNat (A.enc i).toNat ∈ A.chars := by
  have hl : i < A.chars.length := by rw [A.wf_parts.1]; exact h
  have hm : A.chars[i] ∈ A.chars := List.getElem_mem hl
  have := List.all_eq_true.mp (A.wf_parts.2.2.2) _ hm
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq] at this
  have hc : (A.chars[i]).toNat < 256 := by omega
  have ht : (A.chars[i].toNat.toUInt8).toNat = A.chars[i].toNat := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hc]
  simp only [enc, tableEnc, List.getElem?_eq_getElem hl, Option.getD_some, ht, Char.ofNat_toNat]
  exact hm

/-- `=` is not a digit of any alphabet. -/
theorem dec_pad : A.dec pad = none := by
  cases h : A.dec pad with
  | none => rfl
  | some i =>
    obtain ⟨hi, he⟩ := A.dec_sound h
    exact absurd he (A.enc_printable hi).2.2

/-- Line feed and carriage return are not digits of any alphabet (§3.1). -/
theorem dec_lf : A.dec 10 = none ∧ A.dec 13 = none := by
  constructor
  all_goals
    cases h : A.dec _ with
    | none => rfl
    | some i =>
      obtain ⟨hi, he⟩ := A.dec_sound h
      have := (A.enc_printable hi).1
      rw [he] at this
      exact absurd this (by decide)

end Alphabet

/-! ## The five tables

Each table is `@[expose]`d: the table IS the RFC's normative
data, not an implementation of it. Public statements compute its `bits`
(`Rfc4648.base64url_scheme` elaborates `{ … with alphabet := … }`, which
needs `bits` to reduce), and dependents decide facts over its characters. -/

set_option maxRecDepth 100000

/-- Table 1, The Base 64 Alphabet (§4). -/
@[expose] def Alphabet.base64 : Alphabet where
  chars := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
  bits := 6
  wf := by decide +kernel

/-- Table 2, The "URL and Filename safe" Base 64 Alphabet (§5). -/
@[expose] def Alphabet.base64url : Alphabet where
  chars := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList
  bits := 6
  wf := by decide +kernel

/-- Table 3, The Base 32 Alphabet (§6). -/
@[expose] def Alphabet.base32 : Alphabet where
  chars := "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567".toList
  bits := 5
  wf := by decide +kernel

/-- Table 4, The "Extended Hex" Base 32 Alphabet (§7). -/
@[expose] def Alphabet.base32hex : Alphabet where
  chars := "0123456789ABCDEFGHIJKLMNOPQRSTUV".toList
  bits := 5
  wf := by decide +kernel

/-- Table 5, The Base 16 Alphabet (§8). -/
@[expose] def Alphabet.base16 : Alphabet where
  chars := "0123456789ABCDEF".toList
  bits := 4
  wf := by decide +kernel

/-- Table 5 in lower case: §8's Base 16 is "case-insensitive", and lower case
is the spelling git, sha256sum and AWS SigV4 use. -/
@[expose] def Alphabet.base16Lower : Alphabet where
  chars := "0123456789abcdef".toList
  bits := 4
  wf := by decide +kernel

/-- §5: *"This encoding is technically identical to the previous one, except
for the 62:nd and 63:rd alphabet character, as indicated in Table 2."* -/
theorem Alphabet.base64url_differs_at_62_63 :
    Alphabet.base64url.chars = (Alphabet.base64.chars.take 62) ++ ['-', '_']
    ∧ Alphabet.base64.chars = (Alphabet.base64url.chars.take 62) ++ ['+', '/'] := by
  decide +kernel

end Rfc4648
