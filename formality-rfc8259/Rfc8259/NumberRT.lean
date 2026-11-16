-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Integer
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
import all Init.Data.Array.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Equiv
import all Rfc8259.Integer
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.RoundTrip
import all Rfc8259.ScalarRT
import all Rfc8259.StringRT

public section

/-!
# The number case of the round-trip law, at the top level

`Number.lean` proves `runsBefore_number` — `number` runs the printed form of
*any* `JsonNumber`, provided the byte after it does not extend the number.
`Integer.lean` proves `parse_of_runsBefore`, which discharges that side
condition at the top level from `parse`'s own end-of-input requirement.

This file joins them, generalizing `Integer.lean`'s `parse_printD_int` from
`exponent = 0` to every `JsonNumber`. The proof is `runsBefore_parseValue_int`'s,
with `runsBefore_number_exp_zero` replaced by the general `runsBefore_number`
and the head-byte facts by their general counterparts — which is the whole
point of having proved those in the general form.

`Integer.lean`'s theorems are left untouched: they are still the statements a
reader wants for the integer case specifically, and other files depend on them.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser
open Lean (Json JsonNumber)

/-- **`parseValue` runs any printed number**, given that nothing follows it that
could extend the number. The three earlier alternatives (`literal`, `jsonString`)
are refused by first-byte discrimination: a number starts with `-` or a digit,
never with `t`, `f`, `n` or `"`. -/
theorem runsBefore_parseValue_number (d : Nat) (n : JsonNumber) :
    RunsBefore (parseValue (d + 1)) (printNumber (.ofLean n)).toUTF8 (Json.num n)
      extendsNumber := by
  have hpos := printNumber_size_pos (.ofLean n)
  have hhead := printNumber_head (.ofLean n) hpos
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
        (runsBefore_map _ (runsBefore_number (.ofLean n))))
    · intro c hs hle
      exact map_fails _ (jsonString_fails hs hpos hle hq)
  · intro c hs hle
    exact literal_fails hs hpos hle ht hf hn

/-- **The number case of the round-trip law, at the top level.**

For every `JsonNumber` — integer *and* fractional — `parse` accepts
`printNumber n` and returns exactly `Json.num n`. Propositional equality on
`JsonNumber`: both `mantissa` and `exponent` come back unchanged, not merely a
numerically equivalent pair. -/
theorem parse_printNumber (n : JsonNumber) (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) (printNumber (.ofLean n))
      = .ok (Json.num n) :=
  parse_of_runsBefore (runsBefore_parseValue_number d n) (printNumber_size_pos (.ofLean n))
    (printNumber_head_not_ws (.ofLean n) _)

/-- **Round trip for every JSON number**, through the printer, at the default
depth. `printD (Json.num n)` is `printNumber (.ofLean n)` by `rfl`. -/
theorem parse_printD_num (n : JsonNumber) :
    parse (printD (Json.num n)) = .ok (Json.num n) :=
  parse_printNumber n 511

/-! ## Axioms

The axiom audit is done by a tool outside this package that computes each
declaration's axioms from the bodies. The `#print axioms` lines that stood here
went when this file became a `module`: inside a module they read Lean's
exported axiom summary, a cache that can under-report (Lean 4.33's
`exportedAxiomsExt` is inexact on cyclic dependencies, so an imported
theorem's `#print axioms` can say it uses none). -/

end Rfc8259
