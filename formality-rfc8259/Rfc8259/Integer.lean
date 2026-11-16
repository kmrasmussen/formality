-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Number
import Parse.Laws
public import Rfc8259.ScalarRT
public import Rfc8259.ContainerRT
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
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
import all Init.Data.Array.Basic
import Parse.Bytes.Decimal
import Rfc8259.StringRT
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Equiv
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.RoundTrip
import all Rfc8259.ScalarRT
import all Rfc8259.StringRT

public section

/-!
# The integer case, at the top level (RFC 8259 §6)

`Number.lean` proves `runsBefore_number_exp_zero`: `number` consumes exactly
`printNumber ⟨m, 0⟩` **provided the following byte does not extend the number**.
That side condition is real — `number` is greedy, and `Runs number` without it
is false (see `Number.lean`'s header for the three-byte counterexample).

At the top level the condition is discharged for free: `parse` requires end of
input, so there *is* no following byte, and `RunsBefore`'s `= some x → …`
phrasing makes that the vacuous case.

This file does that discharge, adds the `orElse`-chain failure lemmas that let
`parseValue` reach its `number` branch, and states the top-level integer round
trip.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser
open Lean (Json JsonNumber)

/-! ## Reaching the `number` branch

`parseValue`'s chain is `literal`, then `jsonString`, then `number`. So a
printed integer must be refused by the first two, and both refusals are
first-byte discrimination: an integer begins with `-` or a digit, and no
literal or string does. -/

/-- A printed integer is nonempty. `toString_size_pos` gives it for the
magnitude, and the optional `-` only makes it longer. -/
theorem printNumber_int_size_pos (m : Int) : 0 < (printNumber ⟨m, 0⟩).toUTF8.size := by
  have hstr : printNumber ⟨m, 0⟩ = toString m := by simp only [printNumber]; rfl
  rw [hstr, toString_int_eq m, ByteArray.size_append]
  have := toString_size_pos m.natAbs
  omega

/-- **The first byte of a printed integer is `-` or a digit** — never `t`, `f`,
`n` or `"`. Read off `Int.repr`: a negative integer starts with `0x2D`, a
non-negative one with the leading digit of `Nat.repr`. -/
theorem printNumber_int_head (m : Int) (hpos : 0 < (printNumber ⟨m, 0⟩).toUTF8.size) :
    (printNumber ⟨m, 0⟩).toUTF8[0]'hpos = 0x2D
      ∨ isDigit ((printNumber ⟨m, 0⟩).toUTF8[0]'hpos) = true := by
  have hstr : printNumber ⟨m, 0⟩ = toString m := by simp only [printNumber]; rfl
  have hsplit := toString_int_eq m
  have hmag := toString_size_pos m.natAbs
  by_cases hneg : m < 0
  · left
    have h0 : (printNumber ⟨m, 0⟩).toUTF8[0]? = some 0x2D := by
      rw [hstr, hsplit, ite_eq_left hneg,
          ba_getElem?_append_left _ _ 0 (by decide)]
      rfl
    exact ba_getElem_of_getElem? h0 hpos
  · right
    obtain ⟨x, hx, hd⟩ : ∃ x, (printNumber ⟨m, 0⟩).toUTF8[0]? = some x ∧ isDigit x = true := by
      refine ⟨(toString m.natAbs).toUTF8[0]'hmag, ?_, ?_⟩
      · rw [hstr, hsplit, ite_eq_right hneg, ba_empty_append]
        simp
      · exact toString_head_isDigit m.natAbs _ (by simp)
    rw [ba_getElem_of_getElem? hx hpos]
    exact hd

/-- **`parseValue` runs a printed integer**, given that nothing follows it that
could extend the number. The two earlier alternatives are refused by first-byte
discrimination. -/
theorem runsBefore_parseValue_int (d : Nat) (m : Int) :
    RunsBefore (parseValue (d + 1)) (printNumber ⟨m, 0⟩).toUTF8 (Json.num ⟨m, 0⟩)
      extendsNumber := by
  have hpos := printNumber_int_size_pos m
  have hhead := printNumber_int_head m hpos
  -- The first byte is `-` or a digit, so it is none of `t`, `f`, `n`, `"`.
  have hne : ∀ x : UInt8, (x = 0x2D ∨ isDigit x = true) →
      x ≠ 0x74 ∧ x ≠ 0x66 ∧ x ≠ 0x6E ∧ x ≠ 0x22 := by
    intro x hx
    rcases hx with rfl | hd
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
      rw [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl] at hd
      refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
      · rw [hc, show (0x74 : UInt8).toNat = 116 from rfl] at hd; omega
      · rw [hc, show (0x66 : UInt8).toNat = 102 from rfl] at hd; omega
      · rw [hc, show (0x6E : UInt8).toNat = 110 from rfl] at hd; omega
      · rw [hc, show (0x22 : UInt8).toNat = 34 from rfl] at hd; omega
  obtain ⟨ht, hf, hn, hq⟩ := hne _ hhead
  rw [parseValue]
  refine runsBefore_label _ ?_
  refine runsBefore_orElse_right ?_ ?_
  · refine runsBefore_orElse_right ?_ ?_
    · exact runsBefore_orElse_left (runsBefore_weaken
        (runsBefore_map _ (runsBefore_number_exp_zero m)))
    · intro c hs hle
      exact map_fails _ (jsonString_fails hs hpos hle hq)
  · intro c hs hle
    exact literal_fails hs hpos hle ht hf hn

/-! ## From `RunsBefore` to `parse`

`parse_of_runs` demands a full `Runs`, which a greedy parser cannot supply — and
that is not a gap to route around, it is the point. But at the top level the
side condition is *vacuous*: `parse` runs on a cursor over **exactly** the
printed bytes, so `c.input[c.pos + bs.size]?` is `none` and `RunsBefore`'s
`= some x → …` premise is never triggered.

That is why `RunsBefore` is phrased with `getElem?` and an implication rather
than with a byte: end of input falls out as the free case instead of needing a
branch of its own. -/

/-- **From `RunsBefore` to `parse`.** The greedy side condition is discharged by
`parse`'s own end-of-input requirement, so a greedy parser reaches the top level
with no residual hypothesis. -/
theorem parse_of_runsBefore {out : String} {j : Json} {d : Nat} {bad : UInt8 → Bool}
    (hrun : RunsBefore (parseValue d) out.toUTF8 j bad)
    (hpos : 0 < out.toUTF8.size)
    (hnw : isWs (out.toUTF8[0]'hpos) = false) :
    Parser.parseCompleteStr (ws *>> parseValue d <<* ws) out = .ok j := by
  have hsee : Sees (Cursor.ofByteArray out.toUTF8) out.toUTF8 := sees_self _
  have hle : (Cursor.ofByteArray out.toUTF8).pos + out.toUTF8.size
      ≤ (Cursor.ofByteArray out.toUTF8).input.size := by
    simp
  -- The side condition, at the only cursor that matters.
  have hval := hrun (Cursor.ofByteArray out.toUTF8) hsee hle
    (fun x hx => by
      rw [Cursor.input_ofByteArray _,
          getElem?_past_end out.toUTF8] at hx
      simp at hx)
  exact parseCompleteStr_ws_of_run (satisfy_fails hsee hpos hle hnw) hval
    (by simp [advCur_pos, advCur_input]) (by simp [advCur_input])

/-- The first byte of a printed integer is not whitespace — so `parse`'s
leading `ws` consumes nothing. -/
theorem printNumber_int_head_not_ws (m : Int) (hpos : 0 < (printNumber ⟨m, 0⟩).toUTF8.size) :
    isWs ((printNumber ⟨m, 0⟩).toUTF8[0]'hpos) = false := by
  rcases printNumber_int_head m hpos with hz | hd
  · rw [hz]; decide
  · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
    rw [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl] at hd
    simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc => ?_⟩, fun hc => ?_⟩
    · rw [hc, show (0x20 : UInt8).toNat = 32 from rfl] at hd; omega
    · rw [hc, show (0x09 : UInt8).toNat = 9 from rfl] at hd; omega
    · rw [hc, show (0x0A : UInt8).toNat = 10 from rfl] at hd; omega
    · rw [hc, show (0x0D : UInt8).toNat = 13 from rfl] at hd; omega

/-- **The integer case of the round-trip law, at the top level.**

For every `Int`, `parse` accepts `printNumber ⟨m, 0⟩` and returns exactly
`Json.num ⟨m, 0⟩` — propositional equality on `JsonNumber`, both fields. -/
theorem parse_printNumber_int (m : Int) (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) (printNumber ⟨m, 0⟩)
      = .ok (Json.num ⟨m, 0⟩) :=
  parse_of_runsBefore (runsBefore_parseValue_int d m) (printNumber_int_size_pos m)
    (printNumber_int_head_not_ws m _)

/-- **Round trip for every integer**, through the printer, at the default
depth. `printD (Json.num ⟨m, 0⟩)` is `printNumber ⟨m, 0⟩` by `rfl`. -/
theorem parse_printD_int (m : Int) :
    parse (printD (Json.num ⟨m, 0⟩)) = .ok (Json.num ⟨m, 0⟩) :=
  parse_printNumber_int m 511

end Rfc8259
