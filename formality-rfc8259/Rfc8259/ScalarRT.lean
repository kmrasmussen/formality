-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.StringRT
public import Rfc8259.Equiv
import Parse.Laws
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
public import Parse.RoundTrip
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Equiv
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.StringRT

public section

/-!
# The `Lean.Json` group's scalar round trips: literals and strings

Split out of `RoundTrip.lean` and `StringRT.lean` on 2026-11-11,
unchanged: every declaration here names the `Lean.Json`-valued
parser (`Rfc8259.literal`, `Rfc8259.parseValue`, `Rfc8259.parse`, `printD`),
so it lives on the bridge side. What it was split from is now Lean-free —
`RoundTrip` (the `Runs`/`RunsUpTo` calculus), `StringRT` (`jsonString` reads
back `printString`) and `Number` — which is what lets `Rfc9112`'s
HTTP parsers, which reuse that calculus, run without libLean. The
`JsonValue` counterparts of these lemmas are in `ValueRoundTrip.lean`.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser
open Lean (Json)

/-! ## The literals, in `Runs` form

The same three facts as `literal_roundTrip_*` above, restated so they compose:
these hold at *any* cursor position, not only at offset 0 of a
`Cursor.ofByteArray`. These are the ones the induction uses; the readable
statements, from the start of a document, follow as corollaries. -/

/-- `bytesAux` on a literal whose first byte differs fails, stated over `Sees`
of the literal that is actually there. Used three times below. -/
private theorem lit_ne (a : ByteArray) (ha : 0 < a.size) {b : ByteArray} {c : Cursor}
    (hs : Sees c b) (hb : 0 < b.size) (hle : c.pos + b.size ≤ c.input.size)
    (hne : b[0] ≠ a[0]) : ∃ e, (Parser.bytes1 a ha).run c = .err e :=
  bytes1_fails hs hb hle hne

/-- `true` runs to `Json.bool true`, from any position. -/
theorem runs_literal_tru : Runs literal "true".toUTF8 (Json.bool true) := by
  apply runs_orElse_left
  exact runs_map _ (runs_bytes1 _ (by decide))

/-- `false` runs to `Json.bool false`, from any position. -/
theorem runs_literal_fls : Runs literal "false".toUTF8 (Json.bool false) := by
  refine runs_orElse_right (runs_orElse_left (runs_map _ (runs_bytes1 _ (by decide)))) ?_
  intro c hs hle
  exact map_fails _ (lit_ne "true".toUTF8 (by decide) hs (by decide) hle (by decide))

/-- `null` runs to `Json.null`, from any position. -/
theorem runs_literal_nul : Runs literal "null".toUTF8 Json.null := by
  refine runs_orElse_right (runs_orElse_right
    (runs_map _ (runs_bytes1 _ (by decide))) ?_) ?_
  · intro c hs hle
    exact map_fails _ (lit_ne "false".toUTF8 (by decide) hs (by decide) hle (by decide))
  · intro c hs hle
    exact map_fails _ (lit_ne "true".toUTF8 (by decide) hs (by decide) hle (by decide))


/-- `true` parses back to `(Json.bool true)`, over **every** suffix. -/
theorem literal_roundTrip_tru (rest : ByteArray) :
    ∃ r, literal.run (Cursor.ofByteArray ("true".toUTF8 ++ rest))
        = .ok (Json.bool true) r :=
  ⟨_, runs_literal_tru _ (sees_of_append _ rest) (by simp [ByteArray.size_append])⟩

/-- `false` parses back to `(Json.bool false)`, over **every** suffix. -/
theorem literal_roundTrip_fls (rest : ByteArray) :
    ∃ r, literal.run (Cursor.ofByteArray ("false".toUTF8 ++ rest))
        = .ok (Json.bool false) r :=
  ⟨_, runs_literal_fls _ (sees_of_append _ rest) (by simp [ByteArray.size_append])⟩

/-- `null` parses back to `Json.null`, over **every** suffix. -/
theorem literal_roundTrip_nul (rest : ByteArray) :
    ∃ r, literal.run (Cursor.ofByteArray ("null".toUTF8 ++ rest))
        = .ok Json.null r :=
  ⟨_, runs_literal_nul _ (sees_of_append _ rest) (by simp [ByteArray.size_append])⟩

/-! ## Reaching a branch of `parseValue`

`parseValue (d+1)` is a four-deep `orElse` chain — `literal`, `jsonString`,
`number`, `parseArray`, `parseObject` — under a `label`. Reaching the `n`th
alternative means proving the first `n-1` fail, and `orElse` backtracks fully,
so those proofs are about the *cursor*, not about how far a branch got.

Every such proof is first-byte discrimination: the printer's output for a value
of one shape begins with a byte no other shape's parser accepts. That is the
grammar being unambiguous, made into a proof obligation. -/

/-- `literal` fails at any cursor whose next byte is none of `t`, `f`, `n`. -/
theorem literal_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size)
    (h1 : bs[0] ≠ 0x74) (h2 : bs[0] ≠ 0x66) (h3 : bs[0] ≠ 0x6E) :
    ∃ e, literal.run c = .err e := by
  refine orElse_fails (map_fails _ ?_) (orElse_fails (map_fails _ ?_) (map_fails _ ?_))
  · exact bytes1_fails (lit := "true".toUTF8) hs hb hle
      (by rw [show "true".toUTF8[0] = 0x74 from rfl]; exact h1)
  · exact bytes1_fails (lit := "false".toUTF8) hs hb hle
      (by rw [show "false".toUTF8[0] = 0x66 from rfl]; exact h2)
  · exact bytes1_fails (lit := "null".toUTF8) hs hb hle
      (by rw [show "null".toUTF8[0] = 0x6E from rfl]; exact h3)

/-- **`parseValue` runs a printed string.** The first case of the value-level
law: the `literal` branch is refused (a printed string starts with `"`), so the
`jsonString` branch is reached, and `runs_jsonString` finishes. -/
theorem runs_parseValue_str (d : Nat) (s : String) :
    Runs (parseValue (d + 1)) (printString s).toUTF8 (Json.str s) := by
  have hpos := printString_size_pos s
  have hq : (printString s).toUTF8[0]'hpos = 0x22 :=
    ba_getElem_of_getElem? (printString_head s) hpos
  rw [parseValue]
  refine runs_label _ ?_
  refine runs_orElse_right ?_ ?_
  · exact runs_orElse_left (runs_weaken (runs_map _ (runs_jsonString s)))
  · intro c hs hle
    exact literal_fails hs (printString_size_pos s) hle
      (by rw [hq]; decide) (by rw [hq]; decide) (by rw [hq]; decide)


/-- **From `Runs` to `parse`.** The bridge every constructor's top-level
corollary goes through: a parser that runs the whole printed document, whose
first byte is not whitespace, is accepted by `parse` with that value.

The `hnw` hypothesis is not decoration — `parse` puts a `ws` in front, and a
document beginning with whitespace would have it consumed there rather than by
`parseValue`. The printer never emits leading whitespace, so every caller has
it. -/
theorem parse_of_runs {out : String} {j : Json} {d : Nat}
    (hrun : Runs (parseValue d) out.toUTF8 j)
    (hpos : 0 < out.toUTF8.size)
    (hnw : isWs (out.toUTF8[0]'hpos) = false) :
    Parser.parseCompleteStr (ws *>> parseValue d <<* ws) out = .ok j := by
  have hsee : Sees (Cursor.ofByteArray out.toUTF8) out.toUTF8 := sees_self _
  have hle : (Cursor.ofByteArray out.toUTF8).pos + out.toUTF8.size
      ≤ (Cursor.ofByteArray out.toUTF8).input.size := by
    simp
  exact parseCompleteStr_ws_of_run (satisfy_fails hsee hpos hle hnw) (hrun (Cursor.ofByteArray out.toUTF8) hsee hle)
    (by simp [advCur_pos, advCur_input]) (by simp [advCur_input])

/-- **The string case of the round-trip law, at the top level.**

For every string `s` and every depth budget `d`, `parse` accepts `printString s`
and returns exactly `Json.str s` — propositional equality, not `Equiv`. -/
theorem parse_printString (s : String) (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) (printString s)
      = .ok (Json.str s) := by
  have hpos := printString_size_pos s
  have hq : (printString s).toUTF8[0]'hpos = 0x22 :=
    ba_getElem_of_getElem? (printString_head s) hpos
  exact parse_of_runs (runs_parseValue_str d s) hpos (by rw [hq]; decide)

/-- The user-facing form: `parse` itself, at the default depth. -/
theorem parse_printString' (s : String) : parse (printString s) = .ok (Json.str s) := by
  show Parser.parseCompleteStr (ws *>> parseValue defaultMaxDepth <<* ws) (printString s) = _
  exact parse_printString s 511


/-! ## The literals, at the top level

`literal` is `parseValue`'s **first** alternative, so these need no failure
lemmas at all — `runs_orElse_left` reaches them directly. -/

/-- `parseValue` runs a printed literal. -/
theorem runs_parseValue_null (d : Nat) :
    Runs (parseValue (d + 1)) "null".toUTF8 Json.null := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_nul))

theorem runs_parseValue_true (d : Nat) :
    Runs (parseValue (d + 1)) "true".toUTF8 (Json.bool true) := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_tru))

theorem runs_parseValue_false (d : Nat) :
    Runs (parseValue (d + 1)) "false".toUTF8 (Json.bool false) := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_fls))

/-- **`parse` accepts the printer's output for `null`.** The printer emits
`"null"` (`printD_literals` in `Theory.lean` says so, by `rfl`), and `parse`
returns `Json.null`. -/
theorem parse_print_null (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) "null" = .ok Json.null :=
  parse_of_runs (runs_parseValue_null d) (by decide) (by decide)

theorem parse_print_true (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) "true"
      = .ok (Json.bool true) :=
  parse_of_runs (runs_parseValue_true d) (by decide) (by decide)

theorem parse_print_false (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) "false"
      = .ok (Json.bool false) :=
  parse_of_runs (runs_parseValue_false d) (by decide) (by decide)

/-- The user-facing forms, at the default depth, phrased as round trips through
the printer rather than through transcribed literals: `printD` produces the
bytes and `parse` consumes them, so nothing is written down by hand.

**These superseded `roundTrip_literals` in `Theory.lean`, which rested on
`native_decide`.** They are kernel-checked and about the *real* `parse`. -/
theorem parse_printD_null : parse (printD Json.null) = .ok Json.null :=
  parse_print_null 511

theorem parse_printD_true : parse (printD (Json.bool true)) = .ok (Json.bool true) :=
  parse_print_true 511

theorem parse_printD_false : parse (printD (Json.bool false)) = .ok (Json.bool false) :=
  parse_print_false 511

/-- **Round trip for every boolean**, quantified over the value rather than
proved twice. -/
theorem parse_printD_bool (b : Bool) : parse (printD (Json.bool b)) = .ok (Json.bool b) := by
  cases b
  · exact parse_printD_false
  · exact parse_printD_true

/-- **Round trip for every string**, through the printer. -/
theorem parse_printD_str (s : String) : parse (printD (Json.str s)) = .ok (Json.str s) :=
  parse_printString' s


/-! ## The law as `Equiv`, for uniformity

The scalar cases above are proved with **propositional equality**, which is
strictly stronger than the `Equiv` the general law must use. They are restated
here in `Equiv` form so that the eventual uniform statement — one theorem
covering every constructor — has these as instances rather than as exceptions.

Nothing is lost: `Equiv` is implied by equality (`equiv_of_eq`), and the
equality versions remain available for callers who want them. -/

/-- Propositional equality implies `Equiv`, given that the value prints. The
`print?` hypothesis is what `equiv_refl_of_print?` needs; every caller here has
it, because it is the round-trip law's own hypothesis. -/
theorem equiv_of_eq_of_print? {d : Nat} {j j' : Json} {out : String}
    (heq : j' = j) (hp : print? d j = some out) : Equiv j' j := by
  subst heq
  exact equiv_refl_of_print? d j' out hp

/-- **The round-trip law, in `Equiv` form, for `null`.** -/
theorem parse_print_equiv_null {out : String} (h : print Json.null = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' Json.null := by
  have hout : out = "null" := by
    simp only [print] at h
    exact (Option.some.inj h).symm
  subst hout
  exact ⟨Json.null, parse_printD_null, .null⟩

/-- **The round-trip law, in `Equiv` form, for every `bool`.** -/
theorem parse_print_equiv_bool (b : Bool) {out : String} (h : print (Json.bool b) = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' (Json.bool b) := by
  refine ⟨Json.bool b, ?_, .bool b⟩
  have hout : out = printD (Json.bool b) := by
    simp only [printD, h]
    rfl
  rw [hout]
  exact parse_printD_bool b

/-- **The round-trip law, in `Equiv` form, for every `String`.** -/
theorem parse_print_equiv_str (s : String) {out : String} (h : print (Json.str s) = some out) :
    ∃ j', parse out = .ok j' ∧ Equiv j' (Json.str s) := by
  refine ⟨Json.str s, ?_, .str s⟩
  have hout : out = printD (Json.str s) := by
    simp only [printD, h]
    rfl
  rw [hout]
  exact parse_printD_str s

end Rfc8259
