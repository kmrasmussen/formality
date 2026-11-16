-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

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
import all Init.Data.Nat.ToString
import all Init.Prelude
import all Init.Data.Array.Basic
public import Rfc8259.Lexical
import Parse.Bytes.Utf8
public import Parse.RoundTrip
import Parse.Laws
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical

public section

/-!
# The string case of the round-trip law (RFC 8259 §7)

## The finding that shapes this file

`stringChar` is **byte-oriented, not character-oriented**, and that is not
obvious from reading it. Its first alternative is
`satisfy isUnescaped`, which consumes **one byte**. So for a character above
U+007F — whose UTF-8 encoding is two to four bytes, every one of which
satisfies `isUnescaped` — `many stringChar` calls `stringChar` *once per byte*,
each call returning a one-element array. The bytes are reassembled only at the
end, by `jsonString`'s `String.fromUTF8?`.

Measured, not guessed: running `stringChar` on the printer's output for U+1F600
consumes **1** byte and returns `#[240]`, not 4 bytes and the whole sequence.

The consequence for the proof is structural. The obvious decomposition — one
`stringChar` unit per source character — is **false**, and a proof attempt built
on it cannot be repaired. The true decomposition is:

* a character the printer **escapes** (`"`, `\`, and everything below `0x20`)
  becomes exactly **one** `stringChar` unit, consuming the whole escape sequence
  and returning that character's UTF-8 bytes;
* a character the printer emits **literally** becomes **one unit per UTF-8
  byte**, each returning that single byte.

`charUnits` below is that decomposition, and `escapeChar_eq_concat` is the
theorem that it is faithful to the printer.

## What is proved here, and what is not

Proved: the literal (unescaped) half, in full — for every character the printer
does not escape, at every position, over every suffix.

Not proved: the escape half. See the "Stated, not proved" section at the foot of
the file for exactly where it stops and why. Nothing below rests on it.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser

/-! ## Which characters the printer escapes

`escapeChar` is a seven-way conditional. `isEscaped` is the predicate that says
which branch is taken: the first seven branches all escape, the last does not.
Reading the definition, the escaped set is exactly `"`, `\`, and the C0 controls
— everything §7 requires and nothing more (`/` is deliberately absent). -/

/-- Does `escapeChar` emit an escape sequence for this character? -/
def isEscaped (c : Char) : Bool :=
  c == '"' || c == '\\' || c.toNat < 0x20

/-- **The printer escapes exactly `isEscaped`.** For every other character it
emits the character itself, unchanged. -/
theorem escapeChar_of_not_isEscaped (c : Char) (h : isEscaped c = false) :
    escapeChar c = String.singleton c := by
  simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
    Nat.not_lt] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hn : ¬ (c.toNat < 0x20) := Nat.not_lt.mpr h3
  -- Each of the seven escape branches is excluded.
  have e1 : (c == '"') = false := by simp [h1]
  have e2 : (c == '\\') = false := by simp [h2]
  have e3 : (c == '\n') = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_); subst hc; exact hn (by decide)
  have e4 : (c == '\r') = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_); subst hc; exact hn (by decide)
  have e5 : (c == '\t') = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_); subst hc; exact hn (by decide)
  have e6 : (c.toNat == 0x08) = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_); rw [hc] at h3; omega
  have e7 : (c.toNat == 0x0C) = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_); rw [hc] at h3; omega
  simp only [escapeChar, e1, e2, e3, e4, e5, e6, e7, Bool.false_eq_true, ite_false]
  rw [ite_eq_right hn]

/-! ## The byte-level decomposition

`charUnits c` lists the `stringChar` invocations the printer's output for `c`
provokes, each paired with what that invocation returns. -/

/-- One `stringChar` unit per byte, for a character emitted literally. -/
def literalUnits (bs : List UInt8) : List (ByteArray × Array UInt8) :=
  bs.map (fun b => (ByteArray.mk #[b], (#[b] : Array UInt8)))

/-- The `stringChar` units the printer's output for `c` provokes. An escaped
character is one unit; a literal one is one unit per UTF-8 byte. -/
def charUnits (c : Char) : List (ByteArray × Array UInt8) :=
  if isEscaped c then [((escapeChar c).toUTF8, (String.singleton c).toUTF8.data)]
  else literalUnits (String.singleton c).toUTF8.data.toList

/-! ## `String.toUTF8` on a one-character string

The bridge between `escapeChar`'s `String` output and the `ByteArray` the parser
sees. -/

/-- The bytes of a literally-emitted character are exactly its own UTF-8. -/
theorem toUTF8_escapeChar_of_not_isEscaped (c : Char) (h : isEscaped c = false) :
    (escapeChar c).toUTF8 = (String.singleton c).toUTF8 := by
  rw [escapeChar_of_not_isEscaped c h]

/-! ## Every byte of a literally-emitted character is `isUnescaped`

The parser's first alternative accepts a byte iff `isUnescaped` holds. For a
character the printer did not escape, every one of its UTF-8 bytes qualifies:
the ASCII case because `isEscaped` excluded exactly the disqualifying values,
and the multi-byte case because every non-leading UTF-8 byte is `≥ 0x80`, hence
`≥ 0x20` and equal to neither `0x22` nor `0x5C`. -/

/-- The bytes of a one-character string are its UTF-8 encoding. The bridge
between the printer's `String` output and the `ByteArray` the parser sees. -/
theorem singleton_toUTF8_data (c : Char) :
    (String.singleton c).toUTF8.data.toList = String.utf8EncodeChar c := by
  simp [String.singleton, String.push, String.toUTF8, List.utf8Encode_singleton]

/-- `isUnescaped` in terms of the byte's `Nat` value: what the arithmetic
proofs below need, since `UInt8`'s order is not something `omega` reduces. -/
theorem isUnescaped_iff (b : UInt8) :
    isUnescaped b = true ↔ (0x20 ≤ b.toNat ∧ b.toNat ≠ 0x22 ∧ b.toNat ≠ 0x5C) := by
  simp only [isUnescaped, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    UInt8.le_iff_toNat_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have n34 : (34 : UInt8).toNat = 34 := rfl
    have n92 : (92 : UInt8).toNat = 92 := rfl
    exact ⟨h1, fun hc => h2 (UInt8.toNat_inj.mp (by rw [n34]; omega)),
      fun hc => h3 (UInt8.toNat_inj.mp (by rw [n92]; omega))⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun hc => h2 (by rw [hc]; rfl)⟩, fun hc => h3 (by rw [hc]; rfl)⟩



/-- `UInt8.ofNat n` has `toNat = n` when `n < 256`. -/
theorem toNat_ofNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

/-- Every UTF-8 continuation / lead byte of a multi-byte sequence is at least
`0x80`, hence `isUnescaped`. -/
theorem isUnescaped_of_ge_128 (n : Nat) (h1 : 128 <= n) (h2 : n < 256) :
    isUnescaped (UInt8.ofNat n) = true := by
  rw [isUnescaped_iff, toNat_ofNat_lt n h2]
  omega


/-- **Every byte the printer emits for a non-escaped character is accepted by
`stringChar`'s unescaped alternative.**

The proof unfolds `String.utf8EncodeChar`'s *arithmetic* definition rather than
its bit-twiddling `_eq_` lemmas: every byte of a multi-byte sequence is built as
`UInt8.ofNat (... + 128)` or `(... + 192)` or `(... + 224)` or `(... + 240)`, so
`128 <= v < 256` is immediate from `%` bounds, and the single-byte case is
exactly what `isEscaped` ruled out. -/
theorem isUnescaped_utf8EncodeChar (c : Char) (h : isEscaped c = false) :
    ∀ b ∈ String.utf8EncodeChar c, isUnescaped b = true := by
  intro b hb
  simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
    Nat.not_lt] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hval : c.toNat = c.val.toNat := rfl
  rw [String.utf8EncodeChar] at hb
  split at hb
  · next hle =>
    simp only [List.mem_singleton] at hb
    subst hb
    rw [isUnescaped_iff, toNat_ofNat_lt _ (by omega)]
    refine ⟨by omega, ?_, ?_⟩
    · intro hc
      refine h1 (Char.ext (UInt32.toNat_inj.mp ?_))
      show c.val.toNat = (34 : UInt32).toNat
      rw [show (34 : UInt32).toNat = 34 from rfl]
      omega
    · intro hc
      refine h2 (Char.ext (UInt32.toNat_inj.mp ?_))
      show c.val.toNat = (92 : UInt32).toNat
      rw [show (92 : UInt32).toNat = 92 from rfl]
      omega
  · split at hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
      · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)
        · exact isUnescaped_of_ge_128 _ (by omega) (by omega)


/-- `ByteArray.mk #[b]` has size one. Used everywhere below. -/
theorem size_mk_singleton (b : UInt8) : (ByteArray.mk #[b]).size = 1 := rfl

/-- The `Runs` fact for one unescaped byte. -/
theorem runs_stringChar_byte {b : UInt8} (h : isUnescaped b = true) :
    Runs stringChar (ByteArray.mk #[b]) (#[b] : Array UInt8) := by
  apply runs_orElse_left
  exact runs_map _ (runs_satisfy h)

/-! ## Literal units run

For a character the printer emits literally, `many stringChar` reads it one byte
at a time, and each of those reads is `runs_stringChar_byte`. -/

/-- Every unit of a literal decomposition runs, given that every byte is
acceptable. -/
theorem runs_literalUnits {bs : List UInt8} (h : ∀ b ∈ bs, isUnescaped b = true) :
    ∀ q ∈ literalUnits bs, Runs stringChar q.1 q.2 := by
  intro q hq
  simp only [literalUnits, List.mem_map] at hq
  obtain ⟨b, hb, rfl⟩ := hq
  exact runs_stringChar_byte (h b hb)

/-- Every unit of a literal decomposition is nonempty — the side condition
`runs_many` needs, since a zero-width unit would not make `manyAux` progress. -/
theorem literalUnits_pos {bs : List UInt8} : ∀ q ∈ literalUnits bs, 0 < q.1.size := by
  intro q hq
  simp only [literalUnits, List.mem_map] at hq
  obtain ⟨b, _, rfl⟩ := hq
  exact Nat.zero_lt_one

/-- The bytes a literal decomposition consumes are the bytes it was built from. -/
theorem baConcat_literalUnits (bs : List UInt8) :
    baConcat ((literalUnits bs).map (·.1)) = ByteArray.mk bs.toArray := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    simp only [literalUnits, List.map_cons, List.map_map, baConcat_cons] at ih ⊢
    rw [ih]
    apply ByteArray.ext
    simp


/-! ## The literal case, assembled

For a character the printer emits literally, `charUnits` is one unit per UTF-8
byte, each of which `runs_stringChar_byte` handles. -/

/-- The bytes a literally-emitted character's units consume are exactly what the
printer emitted for it. -/
theorem baConcat_charUnits_of_literal (c : Char) (h : isEscaped c = false) :
    baConcat ((charUnits c).map (·.1)) = (escapeChar c).toUTF8 := by
  rw [charUnits, ite_eq_right (by simp [h]), toUTF8_escapeChar_of_not_isEscaped c h,
      baConcat_literalUnits]

/-- Every unit of a literally-emitted character runs. -/
theorem runs_charUnits_of_literal (c : Char) (h : isEscaped c = false) :
    ∀ q ∈ charUnits c, Runs stringChar q.1 q.2 := by
  rw [charUnits, ite_eq_right (by simp [h])]
  refine runs_literalUnits ?_
  intro b hb
  refine isUnescaped_utf8EncodeChar c h b ?_
  rw [← singleton_toUTF8_data c]
  exact hb

/-- Every unit of a literally-emitted character is nonempty. -/
theorem charUnits_pos_of_literal (c : Char) (h : isEscaped c = false) :
    ∀ q ∈ charUnits c, 0 < q.1.size := by
  rw [charUnits, ite_eq_right (by simp [h])]
  exact literalUnits_pos

/-! ## `stringChar` fails at the closing quote

The terminator obligation `runs_many` demands. `"` fails `isUnescaped`, and it
is not `\`, so both alternatives of `stringChar` refuse it. -/

/-- `stringChar` fails at any cursor whose next byte is `"`. -/
theorem stringChar_fails_quote (tail : ByteArray) :
    Fails stringChar (ByteArray.mk #[0x22] ++ tail) := by
  intro c hs hle
  have hq : Sees c (ByteArray.mk #[0x22]) := sees_prefix hs
  have hb : 0 < (ByteArray.mk #[0x22] : ByteArray).size := Nat.zero_lt_one
  have hleq : c.pos + (ByteArray.mk #[0x22] : ByteArray).size ≤ c.input.size := by
    rw [ByteArray.size_append] at hle; omega
  have hidx : (ByteArray.mk #[0x22] : ByteArray)[0] = 0x22 := rfl
  refine orElse_fails (map_fails _ (satisfy_fails hq hb hleq ?_)) ?_
  · rw [hidx]; decide
  refine cast_fails _ (bind_seqRight_fails ?_)
  refine bytes1_fails (lit := "\\".toUTF8) hq hb hleq ?_
  rw [hidx]
  decide


/-! ## The escape case

A character the printer escapes becomes one `stringChar` unit. The parser path
is: `satisfy isUnescaped` refuses `\` (0x5C is excluded by `isUnescaped`), so
the second alternative runs — `bytes1 "\\"`, then `satisfy` on the escape
character, then either `simpleEscape` (the seven short forms) or
`unicodeEscape` (the `\u00XX` form).

### The short escapes

Seven characters, each a fixed two-byte sequence. Stated one at a time,
symbolically, rather than by a `decide` over a finite set: the parser reaches
`bytesAux`, which is well-founded and therefore irreducible to the elaborator's
`decide` (the kernel would evaluate it — `Rfc8259/KernelChecked.lean`). -/

/-- `stringChar` runs a two-byte short escape `\c₂` yielding the character
`simpleEscape c₂` denotes. The seven instances below are the whole short-escape
family; each supplies its own decidable side conditions. -/
theorem runs_stringChar_simple {e : UInt8} {ch : Char}
    (hesc : simpleEscape e = some ch) (he : e ≠ 0x75)
    (hsat : ((simpleEscape e).isSome || e == 0x75) = true) :
    Runs stringChar (ByteArray.mk #[0x5C, e]) (String.singleton ch).toUTF8.data := by
  refine runs_orElse_right ?_ ?_
  · -- The escape branch. `bytes1 "\\"` then `satisfy` then the `simpleEscape` case.
    refine runs_cast rfl ?_
    have hsplit : (ByteArray.mk #[0x5C, e] : ByteArray)
        = ByteArray.mk #[0x5C] ++ ByteArray.mk #[e] := ByteArray.ext (by simp)
    refine runs_congr hsplit.symm ?_
    refine runs_congr (ba_append_empty _) ?_
    refine runs_bind (bs1 := ByteArray.mk #[0x5C] ++ ByteArray.mk #[e])
      (bs2 := ByteArray.empty) (v := e) ?_ ?_
    · exact runs_seqRight (runs_bytes1 _ (by decide)) (runs_satisfy hsat)
    · -- The continuation, at the escape byte `e`.
      simp only [beq_iff_eq]
      rw [ite_eq_right he, hesc]
      exact runs_pure _
  · -- The unescaped alternative refuses `\`.
    intro c hs hle
    have hb : 0 < (ByteArray.mk #[0x5C, e] : ByteArray).size := Nat.zero_lt_two
    have hidx : (ByteArray.mk #[0x5C, e] : ByteArray)[0] = 0x5C := rfl
    exact map_fails _ (satisfy_fails hs hb hle (by rw [hidx]; decide))

/-! ### The seven instances

Each is `runs_stringChar_simple` at a fixed escape byte. The escaped character
and the byte pair are both determined by `escapeChar`'s definition, so the
statements are `escapeChar c` on the left and the parser's answer on the right
with nothing transcribed by hand. -/

theorem runs_stringChar_quote :
    Runs stringChar ((escapeChar '"').toUTF8) (String.singleton '"').toUTF8.data := by
  refine runs_congr ?_ (runs_stringChar_simple (e := 0x22) (ch := '"') rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_backslash :
    Runs stringChar ((escapeChar '\\').toUTF8) (String.singleton '\\').toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x5C) (ch := '\\') rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_newline :
    Runs stringChar ((escapeChar '\n').toUTF8) (String.singleton '\n').toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x6E) (ch := '\n') rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_return :
    Runs stringChar ((escapeChar '\r').toUTF8) (String.singleton '\r').toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x72) (ch := '\r') rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_tab :
    Runs stringChar ((escapeChar '\t').toUTF8) (String.singleton '\t').toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x74) (ch := '\t') rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_backspace :
    Runs stringChar ((escapeChar (Char.ofNat 0x08)).toUTF8)
      (String.singleton (Char.ofNat 0x08)).toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x62) (ch := Char.ofNat 0x08) rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)

theorem runs_stringChar_formfeed :
    Runs stringChar ((escapeChar (Char.ofNat 0x0C)).toUTF8)
      (String.singleton (Char.ofNat 0x0C)).toUTF8.data := by
  refine runs_congr ?_
    (runs_stringChar_simple (e := 0x66) (ch := Char.ofNat 0x0C) rfl (by decide) (by decide))
  exact ByteArray.ext (by decide)


/-! ### The `\u00XX` family

Every control character without a short escape — 27 of the 32 — is printed as
`\u00` followed by two lowercase hex digits. The parser reads it through
`hex4`, so the proof needs `hex4` to run four hex digit bytes and return the
value they denote.

`hex2` builds its digits by indexing `"0123456789abcdef"`, so the bridge is
`hexVal (hexDigitByte k) = k` for `k < 16` — a finite fact, but one stated over
a `Nat` rather than proved 16 times, since `hex2` is a function of `n`. -/

/-- The byte `hex2` emits for a nibble. Extracted so the two digits of `hex2`
can be named without going through `String.ofList`. -/
def hexDigitByte (k : Nat) : UInt8 :=
  if k < 10 then UInt8.ofNat (0x30 + k) else UInt8.ofNat (0x61 + (k - 10))

set_option maxRecDepth 40000 in
/-- `hex2 n`, for `n < 256`, is the two bytes of its nibbles.

Proved by `decide` over the 256 inputs rather than by case analysis on the
nibbles: `hex2` is a table lookup and `Nat.decidableBallLT` turns "for all
`n < 256`" into a finite check the kernel performs. Nothing in the path is
well-founded — `hex2` is a `List.getD` — so this is kernel-checked, not
`native_decide`. -/
theorem hex2_toUTF8 : ∀ n : Nat, n < 256 →
    (hex2 n).toUTF8 = ByteArray.mk #[hexDigitByte (n / 16), hexDigitByte (n % 16)] := by
  decide

/-- A hex digit byte is recognised by the parser's class. -/
theorem isHexDigit_hexDigitByte : ∀ k : Nat, k < 16 → isHexDigit (hexDigitByte k) = true := by
  decide

/-- And the parser's `hexVal` inverts it. -/
theorem hexVal_hexDigitByte : ∀ k : Nat, k < 16 → hexVal (hexDigitByte k) = k := by
  decide

/-- **`hex4` runs four hex digits.** The value is reassembled most-significant
first, exactly as `hex2` laid it out. -/
theorem runs_hex4 (a b c d : Nat) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    Runs hex4 (ByteArray.mk #[hexDigitByte a, hexDigitByte b, hexDigitByte c, hexDigitByte d])
      (((a * 16 + b) * 16 + c) * 16 + d) := by
  refine runs_cast rfl ?_
  have hsplit : (ByteArray.mk #[hexDigitByte a, hexDigitByte b, hexDigitByte c, hexDigitByte d]
      : ByteArray)
      = ByteArray.mk #[hexDigitByte a] ++ (ByteArray.mk #[hexDigitByte b]
        ++ (ByteArray.mk #[hexDigitByte c] ++ (ByteArray.mk #[hexDigitByte d]
          ++ ByteArray.empty))) := ByteArray.ext (by simp)
  refine runs_congr hsplit.symm ?_
  refine runs_bind (v := hexDigitByte a) (runs_satisfy (isHexDigit_hexDigitByte a ha)) ?_
  refine runs_bind (v := hexDigitByte b) (runs_satisfy (isHexDigit_hexDigitByte b hb)) ?_
  refine runs_bind (v := hexDigitByte c) (runs_satisfy (isHexDigit_hexDigitByte c hc)) ?_
  refine runs_bind (v := hexDigitByte d) (runs_satisfy (isHexDigit_hexDigitByte d hd)) ?_
  rw [hexVal_hexDigitByte a ha, hexVal_hexDigitByte b hb, hexVal_hexDigitByte c hc,
      hexVal_hexDigitByte d hd]
  exact runs_pure _


/-! ### `\u00XX` assembled

For a control character with no short escape, the printer emits
`\u00` + `hex2 n`, and the parser reads `\`, `u`, then four hex digits through
`unicodeEscape`. The value is below `0x20`, so it is neither a high nor a low
surrogate and `unicodeEscape` takes its plain branch. -/

/-- `unicodeEscape` runs the four hex digits of a non-surrogate code point. -/
theorem runs_unicodeEscape_low (n : Nat) (hn : n < 256) :
    Runs unicodeEscape
      (ByteArray.mk #[hexDigitByte 0, hexDigitByte 0,
        hexDigitByte (n / 16), hexDigitByte (n % 16)])
      (Char.ofNat n) := by
  have h1 : n / 16 < 16 := by omega
  have h2 : n % 16 < 16 := by omega
  refine runs_cast rfl ?_
  refine runs_congr (ba_append_empty _) ?_
  refine runs_bind (v := ((0 * 16 + 0) * 16 + n / 16) * 16 + n % 16)
    (runs_hex4 0 0 (n / 16) (n % 16) (by omega) (by omega) h1 h2) ?_
  have hval : ((0 * 16 + 0) * 16 + n / 16) * 16 + n % 16 = n := by omega
  rw [hval]
  rw [ite_eq_right (by simp only [isHighSurrogate, Bool.and_eq_true, decide_eq_true_eq]; omega),
      ite_eq_right (by simp only [isLowSurrogate, Bool.and_eq_true, decide_eq_true_eq]; omega)]
  exact runs_pure _

/-- **`stringChar` runs a `\u00XX` escape.** For a code point below `0x100`
that the printer chose to spell out — which, given `escapeChar`, means a control
character with no short escape. -/
theorem runs_stringChar_uEscape (n : Nat) (hn : n < 256) :
    Runs stringChar (("\\u00" ++ hex2 n).toUTF8)
      (String.singleton (Char.ofNat n)).toUTF8.data := by
  have hbytes : ("\\u00" ++ hex2 n).toUTF8
      = (ByteArray.mk #[0x5C] ++ ByteArray.mk #[0x75]) ++
          ByteArray.mk #[hexDigitByte 0, hexDigitByte 0,
            hexDigitByte (n / 16), hexDigitByte (n % 16)] := by
    have hpre : ("\\u00" ++ hex2 n).toUTF8
        = "\\u00".toUTF8 ++ (hex2 n).toUTF8 := by
      simp [String.toUTF8]
    rw [hpre, hex2_toUTF8 n hn]
    refine ByteArray.ext ?_
    have h4 : "\\u00".toByteArray.data = #[0x5C, 0x75, 0x30, 0x30] := rfl
    have hz : hexDigitByte 0 = 0x30 := rfl
    simp [h4, hz]
  refine runs_congr hbytes.symm ?_
  refine runs_orElse_right ?_ ?_
  · refine runs_cast rfl ?_
    refine runs_bind (v := (0x75 : UInt8))
      (bs1 := ByteArray.mk #[0x5C] ++ ByteArray.mk #[0x75]) ?_ ?_
    · exact runs_seqRight (runs_bytes1 _ (by decide)) (runs_satisfy (by decide))
    · simp only [beq_iff_eq, ite_eq_left]
      refine runs_weaken ?_
      exact runs_map _ (runs_unicodeEscape_low n hn)
  · intro c hs hle
    have hb : 0 < ((ByteArray.mk #[0x5C] ++ ByteArray.mk #[0x75]) ++
        ByteArray.mk #[hexDigitByte 0, hexDigitByte 0,
          hexDigitByte (n / 16), hexDigitByte (n % 16)] : ByteArray).size := by
      simp only [ByteArray.size_append]
      show 0 < (1 + 1) + 4
      omega
    have hidx : ((ByteArray.mk #[0x5C] ++ ByteArray.mk #[0x75]) ++
        ByteArray.mk #[hexDigitByte 0, hexDigitByte 0,
          hexDigitByte (n / 16), hexDigitByte (n % 16)] : ByteArray)[0] = 0x5C := by
      rw [ByteArray.getElem_append_left (i := 0)
            (a := ByteArray.mk #[0x5C] ++ ByteArray.mk #[0x75])
            (by simp only [ByteArray.size_append]; exact Nat.zero_lt_two)]
      exact ByteArray.getElem_append_left (by decide)
    exact map_fails _ (satisfy_fails hs hb hle (by rw [hidx]; decide))


/-! ## The escape case, complete

Every escaped character falls into one of the eight cases proved above. The
case split follows `escapeChar`'s own conditional exactly, so no case can be
missed and none can be spurious. -/

/-- **Every escaped character is one `stringChar` unit that runs.** The eight
branches of `escapeChar`, one theorem each, assembled. -/
theorem runs_stringChar_escaped (c : Char) (h : isEscaped c = true) :
    Runs stringChar (escapeChar c).toUTF8 (String.singleton c).toUTF8.data := by
  by_cases h1 : c = '"'
  · subst h1; exact runs_stringChar_quote
  by_cases h2 : c = '\\'
  · subst h2; exact runs_stringChar_backslash
  -- Not `"` or `\`, so `isEscaped` forces a control character.
  have hctl : c.toNat < 0x20 := by
    simp only [isEscaped, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  by_cases h3 : c = '\n'
  · subst h3; exact runs_stringChar_newline
  by_cases h4 : c = '\r'
  · subst h4; exact runs_stringChar_return
  by_cases h5 : c = '\t'
  · subst h5; exact runs_stringChar_tab
  by_cases h6 : c.toNat = 0x08
  · rw [show c = Char.ofNat 0x08 from Char.ext (by
      rw [show (Char.ofNat 0x08).val = (8 : UInt32) from rfl]
      exact UInt32.toNat_inj.mp (by rw [show (8 : UInt32).toNat = 8 from rfl]; exact h6))]
    exact runs_stringChar_backspace
  by_cases h7 : c.toNat = 0x0C
  · rw [show c = Char.ofNat 0x0C from Char.ext (by
      rw [show (Char.ofNat 0x0C).val = (12 : UInt32) from rfl]
      exact UInt32.toNat_inj.mp (by rw [show (12 : UInt32).toNat = 12 from rfl]; exact h7))]
    exact runs_stringChar_formfeed
  -- The remaining 27 control characters take the `\u00XX` branch.
  have hesc : escapeChar c = "\\u00" ++ hex2 c.toNat := by
    simp only [escapeChar, beq_iff_eq]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
        ite_eq_right (by simpa using h6), ite_eq_right (by simpa using h7), ite_eq_left hctl]
  rw [hesc]
  have hchar : c = Char.ofNat c.toNat := by
    refine Char.ext ?_
    have hvalid : c.val.toNat.isValidChar := c.valid
    have : (Char.ofNat c.toNat).val = c.val := by
      simp only [Char.ofNat, Char.toNat]
      rw [dite_eq_left hvalid]
      simp only [Char.ofNatAux]
      exact UInt32.toNat_inj.mp (by simp)
    exact this.symm
  refine runs_congr rfl ?_
  rw [show (String.singleton c).toUTF8.data
        = (String.singleton (Char.ofNat c.toNat)).toUTF8.data from by rw [← hchar]]
  exact runs_stringChar_uEscape c.toNat (by omega)

/-! ## `charUnits`, for every character

The two halves joined. `runs_charUnits` is the statement the string-level
induction consumes. -/

/-- The bytes `charUnits c` consumes are exactly the printer's output for `c`. -/
theorem baConcat_charUnits (c : Char) :
    baConcat ((charUnits c).map (·.1)) = (escapeChar c).toUTF8 := by
  by_cases h : isEscaped c
  · rw [charUnits, ite_eq_left h]
    simp only [List.map_cons, List.map_nil, baConcat_cons, baConcat_nil]
    exact ba_append_empty _
  · exact baConcat_charUnits_of_literal c (by simpa using h)

/-- **Every `charUnits` unit runs.** -/
theorem runs_charUnits (c : Char) : ∀ q ∈ charUnits c, Runs stringChar q.1 q.2 := by
  by_cases h : isEscaped c
  · rw [charUnits, ite_eq_left h]
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact runs_stringChar_escaped c h
  · exact runs_charUnits_of_literal c (by simpa using h)

/-- An escape sequence is nonempty: every branch of `escapeChar` that fires for
an escaped character emits at least the leading `\`. -/
theorem escapeChar_size_pos (c : Char) (h : isEscaped c = true) :
    0 < (escapeChar c).toUTF8.size := by
  by_cases h1 : c = '"'
  · subst h1; decide
  by_cases h2 : c = '\\'
  · subst h2; decide
  have hctl : c.toNat < 0x20 := by
    simp only [isEscaped, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  by_cases h3 : c = '\n'
  · subst h3; decide
  by_cases h4 : c = '\r'
  · subst h4; decide
  by_cases h5 : c = '\t'
  · subst h5; decide
  by_cases h6 : c.toNat = 0x08
  · simp only [escapeChar, beq_iff_eq]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6]
    decide
  by_cases h7 : c.toNat = 0x0C
  · simp only [escapeChar, beq_iff_eq]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
        ite_eq_right (by simpa using h6), ite_eq_left h7]
    decide
  simp only [escapeChar, beq_iff_eq]
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
      ite_eq_right (by simpa using h6), ite_eq_right (by simpa using h7), ite_eq_left hctl]
  have h4 : "\\u00".utf8ByteSize = 4 := rfl
  have : ("\\u00" ++ hex2 c.toNat).toUTF8.size = 4 + (hex2 c.toNat).toUTF8.size := by
    simp [String.toUTF8, h4]
  omega

/-- Every `charUnits` unit is nonempty — the `manyAux` progress side condition.
For an escape it is because `escapeChar` emits at least two bytes; for a literal
because `utf8EncodeChar` is never empty. -/
theorem charUnits_pos (c : Char) : ∀ q ∈ charUnits c, 0 < q.1.size := by
  by_cases h : isEscaped c
  · rw [charUnits, ite_eq_left h]
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact escapeChar_size_pos c h
  · exact charUnits_pos_of_literal c (by simpa using h)


/-! ## From one character to a whole string

`printString s` is `"` ++ every character's escaping ++ `"`, so the units for
the body are `charUnits` concatenated over `s.toList`. -/

/-- The `stringChar` units the printer's output for a whole string provokes. -/
def strUnits (l : List Char) : List (ByteArray × Array UInt8) :=
  l.flatMap charUnits

@[simp] theorem strUnits_nil : strUnits [] = [] := (rfl)

@[simp] theorem strUnits_cons (c : Char) (l : List Char) :
    strUnits (c :: l) = charUnits c ++ strUnits l := (rfl)

/-- Every unit of a whole string runs. -/
theorem runs_strUnits (l : List Char) : ∀ q ∈ strUnits l, Runs stringChar q.1 q.2 := by
  intro q hq
  simp only [strUnits, List.mem_flatMap] at hq
  obtain ⟨c, _, hc⟩ := hq
  exact runs_charUnits c q hc

/-- Every unit of a whole string is nonempty. -/
theorem strUnits_pos (l : List Char) : ∀ q ∈ strUnits l, 0 < q.1.size := by
  intro q hq
  simp only [strUnits, List.mem_flatMap] at hq
  obtain ⟨c, _, hc⟩ := hq
  exact charUnits_pos c q hc

/-- `String.join` is a left fold with an accumulator, so `join (x :: xs)` is not
syntactically `x ++ join xs`. This is the cons equation, proved by generalising
the accumulator. -/
theorem join_cons (x : String) (xs : List String) :
    String.join (x :: xs) = x ++ String.join xs := by
  have gen : ∀ (l : List String) (a : String),
      l.foldl (fun r s => r ++ s) a = a ++ l.foldl (fun r s => r ++ s) "" := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons y t ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (a ++ y), ih ("" ++ y), String.append_assoc]
      simp
  simp only [String.join, List.foldl_cons]
  rw [gen xs ("" ++ x)]
  simp

/-- **The units consume exactly the printer's body.** `String.join` of the
per-character escapings, as bytes. -/
theorem baConcat_strUnits (l : List Char) :
    baConcat ((strUnits l).map (·.1)) = (String.join (l.map escapeChar)).toUTF8 := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    simp only [strUnits_cons, List.map_append, baConcat_append, ih, List.map_cons]
    rw [baConcat_charUnits c, join_cons]
    exact String.toByteArray_append.symm


/-! ## What the units return, reassembled

`jsonString` folds the parts together with `Array.append` and hands the result
to `String.fromUTF8?`. So the last thing the string case needs is that the
concatenated outputs are the original string's own UTF-8 bytes — after which
`fromUTF8?_toUTF8` (in `Equiv.lean`) finishes the job. -/

/-- The outputs of one character's units, concatenated. -/
theorem outputs_charUnits (c : Char) :
    ((charUnits c).map (fun q => q.2.toList)).flatten
      = (String.singleton c).toUTF8.data.toList := by
  by_cases h : isEscaped c
  · rw [charUnits, ite_eq_left h]
    simp
  · rw [charUnits, ite_eq_right (by simpa using h)]
    simp only [literalUnits, List.map_map]
    -- One unit per byte, each returning that byte.
    generalize (String.singleton c).toUTF8.data.toList = bs
    induction bs with
    | nil => rfl
    | cons b t ih => simpa using ih

/-- The outputs of a whole string's units, concatenated: the string's own UTF-8
bytes. -/
theorem outputs_strUnits (l : List Char) :
    ((strUnits l).map (fun q => q.2.toList)).flatten
      = (String.ofList l).toUTF8.data.toList := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    simp only [strUnits_cons, List.map_append, List.flatten_append, ih, outputs_charUnits]
    rw [String.ofList_cons]
    show _ = ((String.singleton c) ++ String.ofList t).toByteArray.data.toList
    rw [String.toByteArray_append]
    simp

/-- `Array.foldl (· ++ ·)` over the parts is the same as flattening them.
`jsonString` uses the former; every lemma above produces the latter. -/
theorem foldl_append_eq_flatten (parts : List (Array UInt8)) :
    parts.toArray.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
      = ((parts.map (fun a => a.toList)).flatten).toArray := by
  have gen : ∀ (l : List (Array UInt8)) (a : Array UInt8),
      l.foldl (fun acc x => acc ++ x) a
        = a ++ ((l.map (fun x => x.toList)).flatten).toArray := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x t ih =>
      intro a
      simp only [List.foldl_cons, ih, List.map_cons, List.flatten_cons]
      have ha : ∀ (u v : List UInt8), (u ++ v).toArray = u.toArray ++ v.toArray := by
        intro u v; apply Array.ext' ; simp
      rw [ha, Array.toArray_toList, Array.append_assoc]
  rw [show parts.toArray.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
        = parts.foldl (fun acc x => acc ++ x) #[] from by simp, gen parts #[]]
  simp



/-! ## `jsonString`, assembled

Everything above meets here:

* `runs_bytes1` for the opening `"`;
* `runsUpTo_many` for the body, with `strUnits` supplying the parts,
  `runs_strUnits` that each runs, `strUnits_pos` that each is nonempty, and
  `stringChar_fails_quote` the terminator obligation;
* `runsUpTo_seqRight` to thread that terminator out through the opening quote;
* `runsUpTo_bind_terminator` to discharge it against the closing `"` — the
  parser that actually consumes the terminator is the one that supplies the
  evidence, which is the whole point of the `RunsUpTo` shape;
* `foldl_append_eq_flatten` and `outputs_strUnits` to reassemble the bytes;
* `fromUTF8?_toUTF8` (from `Equiv.lean`) to decode them back.
-/

/-- `printString s`, as bytes: quote, body, quote — associated to match the
parser's own nesting. -/
theorem printString_bytes (s : String) :
    (printString s).toUTF8
      = (ByteArray.mk #[0x22] ++ (String.join (s.toList.map escapeChar)).toUTF8)
        ++ ByteArray.mk #[0x22] := by
  simp only [printString, String.toUTF8, String.toByteArray_append]
  rfl

/-- `stringChar` refuses the closing quote. The terminator obligation, in the
exact form `runsUpTo_many` wants. -/
theorem stringChar_fails_at_quote : Fails stringChar (ByteArray.mk #[0x22]) := by
  refine fun c hs hle => stringChar_fails_quote ByteArray.empty c ?_ ?_
  · exact sees_congr (ba_append_empty _).symm hs
  · rw [ByteArray.size_append]; simpa using hle

/-- **`jsonString` runs the printer's output for any string.**

The string case of the round-trip law, over every suffix, with **propositional
equality** — no `Equiv` is needed here, because a `String` carries no
representation slack of the kind `TreeMap.Raw` does. -/
theorem runs_jsonString (s : String) : Runs jsonString (printString s).toUTF8 s := by
  refine runs_congr (printString_bytes s).symm ?_
  refine runs_cast rfl ?_
  -- The body, in both forms.
  have hbody : baConcat ((strUnits s.toList).map (·.1))
      = (String.join (s.toList.map escapeChar)).toUTF8 := baConcat_strUnits s.toList
  -- `bytes1 "\"" *>> many stringChar`, carrying the closing quote as terminator.
  have hleft : RunsUpTo
      (Parser.seqRight (Parser.bytes1 "\"".toUTF8 (by first | decide | (simp; decide)))
        (Parser.many stringChar))
      (ByteArray.mk #[0x22] ++ (String.join (s.toList.map escapeChar)).toUTF8)
      ((strUnits s.toList).map (·.2)).toArray (ByteArray.mk #[0x22]) := by
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by first | decide | (simp; decide))) ?_
    have := runsUpTo_many (strUnits s.toList) (ByteArray.mk #[0x22])
      (runs_strUnits s.toList) (strUnits_pos s.toList) stringChar_fails_at_quote
    rw [hbody] at this
    exact this
  -- The closing quote, then the decode.
  refine runsUpTo_bind_terminator hleft ?_
  -- `bytes1 "\"" *>> (fromUTF8? of the folded parts)`.
  refine runs_congr (ba_append_empty _) ?_
  refine runs_bind (bs1 := ByteArray.mk #[0x22]) (bs2 := ByteArray.empty) (v := ())
    (runs_bytes1 _ (by first | decide | (simp; decide))) ?_
  -- The decode. The folded parts are exactly `s`'s own UTF-8.
  have hfold : Array.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
      ((strUnits s.toList).map (·.2)).toArray = s.toUTF8.data := by
    rw [show ((strUnits s.toList).map (·.2)).toArray
          = (List.map (fun q : ByteArray × Array UInt8 => q.2) (strUnits s.toList)).toArray
        from rfl]
    rw [foldl_append_eq_flatten]
    rw [show (List.map (fun q : ByteArray × Array UInt8 => q.2) (strUnits s.toList)).map
              (fun a => a.toList)
          = (strUnits s.toList).map (fun q => q.2.toList) from by simp]
    rw [outputs_strUnits s.toList, String.ofList_toList]
  simp only [hfold]
  rw [show (ByteArray.mk s.toUTF8.data) = s.toUTF8 from rfl, fromUTF8?_toUTF8 s]
  exact runs_pure _


/-- The printed form of a string is nonempty — it is at least two quotes. -/
theorem printString_size_pos (s : String) : 0 < (printString s).toUTF8.size := by
  rw [printString_bytes s, ByteArray.size_append, ByteArray.size_append,
      show (ByteArray.mk #[0x22] : ByteArray).size = 1 from rfl]
  omega

/-- The first byte of a printed string is `"`, which no literal begins with. -/
theorem printString_head (s : String) : (printString s).toUTF8[0]? = some 0x22 := by
  rw [printString_bytes s]
  rw [ba_getElem?_append_left _ _ 0 (by
        rw [ByteArray.size_append, show (ByteArray.mk #[0x22] : ByteArray).size = 1 from rfl]
        omega)]
  rw [ba_getElem?_append_left _ _ 0 (by
        rw [show (ByteArray.mk #[0x22] : ByteArray).size = 1 from rfl]; omega)]
  rfl

/-! ## The top level, for the string case

`parse` is `parseCompleteStr (ws *>> parseValue maxDepth <<* ws)`, so getting
from `Runs (parseValue d)` to `parse` needs three more facts:

1. the leading `ws` consumes nothing (the first byte of printed output is never
   whitespace);
2. the trailing `ws` consumes nothing (at end of input there is nothing to
   consume);
3. the cursor ends exactly at the input's size, which is what
   `parseComplete` checks.

All three are about the *whole document*, so they are stated once here and
reused by every constructor's top-level corollary. -/

/-- **One value, nothing around it, is the whole document.** If the first byte
is not whitespace (so the leading `ws` consumes nothing), and `p` runs from the
start to the very end of the input (so the trailing `ws` has nothing to consume
and `parseComplete`'s end check passes), then the document reads as `p`'s
value. Stated through `Parse.Laws`; every constructor's top-level corollary
goes through it. -/
theorem parseCompleteStr_ws_of_run {k : Bool} {α : Type} {p : Parser k α} {s : String}
    {v : α} {r : Cursor}
    (hws : ∃ e, (Parser.satisfy isWs "whitespace").run (Cursor.ofByteArray s.toUTF8) = .err e)
    (hrun : p.run (Cursor.ofByteArray s.toUTF8) = .ok v r)
    (hend : r.pos = r.input.size) (hin : r.input = s.toUTF8) :
    Parser.parseCompleteStr (ws *>> p <<* ws) s = .ok v := by
  obtain ⟨e, he⟩ := hws
  have h1 : (ws *>> p).run (Cursor.ofByteArray s.toUTF8) = .ok v r := by
    rw [Parser.seqRight_eq, Parser.run_bind_of_ok (by rw [ws]; exact Parser.run_skipMany_of_err he)]
    exact hrun
  have hwe : (Parser.satisfy isWs "whitespace").run r =
      .err { pos := r.pos, expected := "whitespace" ++ " (got end of input)" } := by
    rw [Parser.run_satisfy, (Cursor.rest_eq_nil_iff_pos r).mpr hend]
  have h2 : (ws *>> p <<* ws).run (Cursor.ofByteArray s.toUTF8) = .ok v r := by
    rw [Parser.seqLeft_eq, Parser.run_bind_of_ok h1,
      Parser.run_map_of_ok (by rw [ws]; exact Parser.run_skipMany_of_err hwe)]
  rw [Parser.parseCompleteStr_eq, Parser.parseComplete_of_run_ok h2, ite_eq_left (by rw [hend, hin])]

end Rfc8259
