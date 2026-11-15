-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.ContainerRT
import Parse.Laws
public import Rfc8259.Value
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
import Rfc8259.StringRT
public import Rfc8259.Number
import Rfc8259.RoundTrip
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.RoundTrip
import all Rfc8259.StringRT
import all Rfc8259.Value


public section

/-!
# The round trip for `JsonValue`, propositionally

**The law** (`JsonValue.parse_print`, FP-3zqf1b9n criterion (b)):

```
print j = some out → parse out = .ok j
```

for **every** `JsonValue` — objects inside objects, repeated names, every
string, every number — with `=`, not a content equivalence, and with no side
condition beyond the one `print` already carries: `print j = some _` exactly
when `j` nests at most `defaultMaxDepth` deep (`print?_isSome_of_depth_le`),
which is exactly the nesting `parse` accepts.

**Why it can be stated at all.** Over `Lean.Json` the same law is false: an
object is a `TreeMap.Raw` whose shape depends on insertion order, so the
parser rebuilds a different tree with the same members (606 counterexamples,
smallest at four keys; `Equiv.lean`). There, the law is proved only up to
`Equiv` and only for objects at the root or inside arrays (`ObjLeaf`,
`Object.lean`). `JsonValue` holds a member list in document order, the printer
writes it in that order, and the parser reads it back in that order — so the
value comes back *equal*, and the `Equiv`/`WFObj`/`ObjLeaf` apparatus has no
counterpart here.

**Repeated names need no side condition**, though the issue anticipated one:
the parser keeps repeats (`{"a":1,"a":2}` reads as both members), so a value
with repeats prints and parses back to itself. A *decoder* that refuses
repeats (decision point 4, not taken) would add the side condition there, in
the decode layer, not here.

**How.** The `Runs`/`RunsUpTo`/`RunsBefore` calculus of `RoundTrip.lean`,
`Number.lean` and `Array.lean` is about parsers, not values, and is reused as
is; this file restates on `JsonValue`'s mutual group the lemmas that name a
`Lean.Json` group (`Array.lean`'s and `Object.lean`'s container lemmas, the
scalar leaves of `StringRT.lean` and `NumberRT.lean`). Each is that file's
proof with the value changed; the object case is the array case one delimiter
over, with no `TreeMap` rebuild to identify.

**Teeth.** `printerSpec`: the law, as a property of printers, separates
`print` from `printNoEscape` — the printer that writes a string's characters
without escaping them, which is the mistake someone makes who has only ever
printed identifiers. Mutation-checked: NOTES.md, "A Lean-free JSON value".
-/

namespace Rfc8259
open Parse
namespace JsonValue

open Parse Parse.Parser

/-! ## The literals -/

theorem runs_literal_tru : Runs literal "true".toUTF8 (JsonValue.bool true) := by
  apply runs_orElse_left
  exact runs_map _ (runs_bytes1 _ (by decide))

theorem runs_literal_fls : Runs literal "false".toUTF8 (JsonValue.bool false) := by
  refine runs_orElse_right (runs_orElse_left (runs_map _ (runs_bytes1 _ (by decide)))) ?_
  intro c hs hle
  exact map_fails _ (bytes1_fails (lit := "true".toUTF8) hs (by decide) hle (by decide))

theorem runs_literal_nul : Runs literal "null".toUTF8 JsonValue.null := by
  refine runs_orElse_right (runs_orElse_right
    (runs_map _ (runs_bytes1 _ (by decide))) ?_) ?_
  · intro c hs hle
    exact map_fails _ (bytes1_fails (lit := "false".toUTF8) hs (by decide) hle (by decide))
  · intro c hs hle
    exact map_fails _ (bytes1_fails (lit := "true".toUTF8) hs (by decide) hle (by decide))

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

/-! ## The scalar cases of `parseValue` -/

theorem runs_parseValue_null (d : Nat) :
    Runs (parseValue (d + 1)) "null".toUTF8 JsonValue.null := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_nul))

theorem runs_parseValue_true (d : Nat) :
    Runs (parseValue (d + 1)) "true".toUTF8 (JsonValue.bool true) := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_tru))

theorem runs_parseValue_false (d : Nat) :
    Runs (parseValue (d + 1)) "false".toUTF8 (JsonValue.bool false) := by
  rw [parseValue]
  exact runs_label _ (runs_orElse_left (runs_weaken runs_literal_fls))

/-- `parseValue` runs a printed string: the literal branch is refused (a printed
string starts with `"`), the string branch runs. -/
theorem runs_parseValue_str (d : Nat) (s : String) :
    Runs (parseValue (d + 1)) (printString s).toUTF8 (JsonValue.str s) := by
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

/-- `parseValue` runs any printed number, given that nothing extending a number
follows it. -/
theorem runsBefore_parseValue_number (d : Nat) (n : Decimal) :
    RunsBefore (parseValue (d + 1)) (printNumber n).toUTF8 (JsonValue.num n)
      extendsNumber := by
  have hpos := printNumber_size_pos n
  have hhead := printNumber_head n hpos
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
        (runsBefore_map _ (runsBefore_number n)))
    · intro c hs hle
      exact map_fails _ (jsonString_fails hs hpos hle hq)
  · intro c hs hle
    exact literal_fails hs hpos hle ht hf hn

/-! ## The empty containers -/

theorem runs_parseArray_empty (d : Nat) :
    Runs (parseArray d) "[]".toUTF8 (JsonValue.arr []) := by
  refine runs_congr emptyArr_bytes.symm ?_
  rw [parseArray]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator
    (bs1 := ByteArray.mk #[0x5B]) (bs2 := ByteArray.mk #[0x5D])
    (runs_open_ws (close_ := 0x5D) (by decide) _ rfl (by decide)) ?_
  refine runs_orElse_left ?_
  refine runs_congr (ba_append_empty _) ?_
  exact runs_bind (v := ()) (bs2 := ByteArray.empty)
    (runs_weaken (runs_bytes1 _ (by decide))) (runs_pure _)

theorem runs_parseObject_empty (d : Nat) :
    Runs (parseObject d) "{}".toUTF8 (JsonValue.obj []) := by
  refine runs_congr emptyObj_bytes.symm ?_
  rw [parseObject]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator
    (bs1 := ByteArray.mk #[0x7B]) (bs2 := ByteArray.mk #[0x7D])
    (runs_open_ws (close_ := 0x7D) (by decide) _ rfl (by decide)) ?_
  refine runs_orElse_left ?_
  refine runs_congr (ba_append_empty _) ?_
  exact runs_bind (v := ()) (bs2 := ByteArray.empty)
    (runs_weaken (runs_bytes1 _ (by decide))) (runs_pure _)

/-- `parseArray` fails when the next byte is not `[`. -/
theorem parseArray_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hlb : bs[0] ≠ 0x5B) (d : Nat) :
    ∃ e, (parseArray d).run c = .err e := by
  rw [parseArray]
  refine weaken_fails (bind_fails_left _ (bind_fails_left _ ?_))
  refine bytes1_fails (lit := "[".toUTF8) hs hb hle ?_
  rw [show "[".toUTF8[0] = 0x5B from rfl]
  exact hlb

/-- **The array branch of `parseValue`**, reached past the three scalar
alternatives, which a text starting with `[` refuses. -/
theorem runsBefore_parseValue_of_arr {d : Nat} {bs : ByteArray} {v : JsonValue}
    (hpos : 0 < bs.size) (h0 : bs[0]'hpos = 0x5B)
    (h : RunsBefore (parseArray d) bs v extendsNumber) :
    RunsBefore (parseValue (d + 1)) bs v extendsNumber := by
  rw [parseValue]
  refine runsBefore_label _ ?_
  refine runsBefore_orElse_right ?_ ?_
  · refine runsBefore_orElse_right ?_ ?_
    · refine runsBefore_orElse_right ?_ ?_
      · exact runsBefore_orElse_left h
      · intro c hs hle
        exact map_fails _ (number_fails hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide))
    · intro c hs hle
      exact map_fails _ (jsonString_fails hs hpos hle (by rw [h0]; decide))
  · intro c hs hle
    exact literal_fails hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide)

/-- **The object branch of `parseValue`**, reached past all four earlier
alternatives, which a text starting with `{` refuses. -/
theorem runsBefore_parseValue_of_obj {d : Nat} {bs : ByteArray} {v : JsonValue}
    (hpos : 0 < bs.size) (h0 : bs[0]'hpos = 0x7B)
    (h : RunsBefore (parseObject d) bs v extendsNumber) :
    RunsBefore (parseValue (d + 1)) bs v extendsNumber := by
  rw [parseValue]
  refine runsBefore_label _ ?_
  refine runsBefore_orElse_right ?_ ?_
  · refine runsBefore_orElse_right ?_ ?_
    · refine runsBefore_orElse_right ?_ ?_
      · refine runsBefore_orElse_right h ?_
        intro c hs hle
        exact parseArray_fails hs hpos hle (by rw [h0]; decide) d
      · intro c hs hle
        exact map_fails _ (number_fails hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide))
    · intro c hs hle
      exact map_fails _ (jsonString_fails hs hpos hle (by rw [h0]; decide))
  · intro c hs hle
    exact literal_fails hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide)

/-! ## The loop units fail at their closing delimiters -/

theorem arrayTail_fails (d : Nat) {bs : ByteArray} {c : Cursor} (hs : Sees c bs)
    (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size)
    (hnw : isWs bs[0] = false) (hcomma : bs[0] ≠ 0x2C) :
    ∃ e, (arrayTail d).run c = .err e := by
  rw [arrayTail]
  refine cast_fails _ ?_
  refine bind_fails_left _ (bind_fails_left _ ?_)
  refine bind_fails_right_of_pure (ws_run_id hs hb hle hnw) ?_
  refine bytes1_fails (lit := ",".toUTF8) hs hb hle ?_
  rw [show ",".toUTF8[0] = 0x2C from rfl]
  exact hcomma

theorem memberTail_fails (d : Nat) {bs : ByteArray} {c : Cursor} (hs : Sees c bs)
    (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size)
    (hnw : isWs bs[0] = false) (hcomma : bs[0] ≠ 0x2C) :
    ∃ e, (memberTail d).run c = .err e := by
  rw [memberTail]
  refine cast_fails _ ?_
  refine bind_fails_left _ (bind_fails_left _ ?_)
  refine bind_fails_right_of_pure (ws_run_id hs hb hle hnw) ?_
  refine bytes1_fails (lit := ",".toUTF8) hs hb hle ?_
  rw [show ",".toUTF8[0] = 0x2C from rfl]
  exact hcomma

theorem arrayTail_fails_at_rbracket (d : Nat) : Fails (arrayTail d) (ByteArray.mk #[0x5D]) := by
  intro c hs hle
  exact arrayTail_fails d hs Nat.zero_lt_one hle (by decide) (by decide)

theorem memberTail_fails_at_rbrace (d : Nat) : Fails (memberTail d) (ByteArray.mk #[0x7D]) := by
  intro c hs hle
  exact memberTail_fails d hs Nat.zero_lt_one hle (by decide) (by decide)

/-! ## `arrayTail` and `member`/`memberTail` run one printed unit -/

theorem runsUpTo_arrayTail (d : Nat) (part : String) (j : JsonValue) (term : ByteArray)
    (hterm : 0 < term.size) (hbad : extendsNumber (term[0]'hterm) = false)
    (helem : RunsBefore (parseValue d) part.toUTF8 j extendsNumber)
    (hhead : HeadOk part.toUTF8 (term[0]'hterm)) :
    RunsUpTo (arrayTail d) ("," ++ part).toUTF8 j term := by
  obtain ⟨hne, hnw, _⟩ := hhead
  refine runsUpTo_congr (comma_part_bytes part).symm ?_
  rw [arrayTail]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := part.toUTF8) _ ?_ (runsUpTo_of_runsBefore hterm hbad helem)
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x2C])
      (runs_ws_nil (bs := ByteArray.mk #[0x2C]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · intro c hs hle
    refine runs_ws_nil (bs := part.toUTF8) hne hnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega

theorem runsUpTo_member (d : Nat) (k : String) (vs : String) (v : JsonValue)
    (term : ByteArray) (hterm : 0 < term.size)
    (hbad : extendsNumber (term[0]'hterm) = false)
    (hval : RunsBefore (parseValue d) vs.toUTF8 v extendsNumber)
    (hvhead : HeadOk vs.toUTF8 (term[0]'hterm)) :
    RunsUpTo (member d) (printString k ++ ":" ++ vs).toUTF8 (k, v) term := by
  obtain ⟨hvne, hvnw, _⟩ := hvhead
  refine runsUpTo_congr (member_bytes k vs).symm ?_
  rw [member]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_bind (bs1 := (printString k).toUTF8)
    (bs2 := ByteArray.mk #[0x3A] ++ vs.toUTF8) (v := k)
    (runs_jsonString k) ?_
  refine runsUpTo_bind_pure (v := v) ?_ (Parser.run_pure _)
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A])
    (bs2 := vs.toUTF8) _ ?_ (runsUpTo_of_runsBefore hterm hbad hval)
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x3A])
      (runs_ws_nil (bs := ByteArray.mk #[0x3A]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · intro c hs hle
    refine runs_ws_nil (bs := vs.toUTF8) hvne hvnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega

theorem runsUpTo_memberTail (d : Nat) (k vs : String) (v : JsonValue) (term : ByteArray)
    (hterm : 0 < term.size) (hbad : extendsNumber (term[0]'hterm) = false)
    (hval : RunsBefore (parseValue d) vs.toUTF8 v extendsNumber)
    (hvhead : HeadOk vs.toUTF8 (term[0]'hterm)) :
    RunsUpTo (memberTail d) ("," ++ (printString k ++ ":" ++ vs)).toUTF8 (k, v) term := by
  refine runsUpTo_congr (comma_part_bytes _).symm ?_
  rw [memberTail]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := (printString k ++ ":" ++ vs).toUTF8) _ ?_
    (runsUpTo_member d k vs v term hterm hbad hval hvhead)
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x2C])
      (runs_ws_nil (bs := ByteArray.mk #[0x2C]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · intro c hs hle
    refine runs_ws_nil (bs := (printString k ++ ":" ++ vs).toUTF8)
      (printedMember_size_pos k vs) ?_ c ?_ ?_
    · rw [ba_getElem_of_getElem? (printedMember_head k vs)
          (printedMember_size_pos k vs)]
      decide
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega

/-! ## Array elements as `many`'s parts -/

/-- One `many` iteration per tail element: `","` and the printed element. -/
def tailUnits (l : List (String × JsonValue)) : List (ByteArray × JsonValue) :=
  l.map (fun p => (("," ++ p.1).toUTF8, p.2))

theorem tailUnits_pos (l : List (String × JsonValue)) :
    ∀ q ∈ tailUnits l, 0 < q.1.size := by
  intro q hq
  simp only [tailUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp only [comma_part_bytes, ByteArray.size_append,
    show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
  omega

theorem tailUnits_head? (l : List (String × JsonValue)) :
    ∀ q ∈ tailUnits l, q.1[0]? = some 0x2C := by
  intro q hq
  simp only [tailUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  rw [comma_part_bytes]
  exact ba_getElem?_append_left _ _ 0 (by decide)

theorem baConcat_tailUnits (l : List (String × JsonValue)) :
    baConcat ((tailUnits l).map (·.1))
      = (String.join (l.map (fun p => "," ++ p.1))).toUTF8 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [tailUnits, List.map_cons, baConcat_cons] at ih ⊢
    rw [ih, join_cons]
    exact String.toByteArray_append.symm

theorem values_tailUnits (l : List (String × JsonValue)) :
    (tailUnits l).map (·.2) = l.map (·.2) := by
  simp only [tailUnits, List.map_map]
  rfl

theorem runsUpTo_tailUnits (d : Nat) (term : ByteArray)
    (l : List (String × JsonValue))
    (hruns : ∀ p ∈ l, RunsBefore (parseValue d) p.1.toUTF8 p.2 extendsNumber)
    (hrest : ∀ i : Nat, ∀ h : i < (tailUnits l).length,
      ∃ hp : 0 < (restBytes' ((tailUnits l).drop (i + 1)) term).size,
        extendsNumber ((restBytes' ((tailUnits l).drop (i + 1)) term)[0]'hp) = false
        ∧ HeadOk (l[i]'(by simpa [tailUnits] using h)).1.toUTF8
            ((restBytes' ((tailUnits l).drop (i + 1)) term)[0]'hp)) :
    ∀ i : Nat, ∀ h : i < (tailUnits l).length,
      RunsUpTo (arrayTail d) ((tailUnits l)[i]'h).1 ((tailUnits l)[i]'h).2
        (restBytes' ((tailUnits l).drop (i + 1)) term) := by
  intro i h
  obtain ⟨hp, hbad, hok⟩ := hrest i h
  have hli : i < l.length := by simpa [tailUnits] using h
  have hidx : (tailUnits l)[i]'h = (("," ++ (l[i]'hli).1).toUTF8, (l[i]'hli).2) := by
    simp only [tailUnits, List.getElem_map]
  rw [hidx]
  exact runsUpTo_arrayTail d (l[i]'hli).1 (l[i]'hli).2 _ hp hbad
    (hruns _ (List.getElem_mem hli)) hok

/-- **A non-empty array runs**, given that each element does and starts with a
byte that is neither whitespace, `]`, nor `,`. `Array.lean`'s
`runs_parseArray_cons`, on `JsonValue`'s group. -/
theorem runs_parseArray_cons (d : Nat) (part : String) (j : JsonValue)
    (tail : List (String × JsonValue))
    (hhead : RunsBefore (parseValue d) part.toUTF8 j extendsNumber)
    (hheadOk : ElemHead part.toUTF8 0x5D)
    (htails : ∀ p ∈ tail, RunsBefore (parseValue d) p.1.toUTF8 p.2 extendsNumber)
    (htailOks : ∀ p ∈ tail, ElemHead p.1.toUTF8 0x5D) :
    Runs (parseArray d)
      ("[" ++ String.intercalate "," (part :: tail.map (·.1)) ++ "]").toUTF8
      (JsonValue.arr (j :: tail.map (·.2))) := by
  obtain ⟨hne, hnw, hnb, _⟩ := hheadOk
  have hafter : 0 < ((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x5D]).size := by
    rw [ByteArray.size_append,
        show (ByteArray.mk #[0x5D] : ByteArray).size = 1 from rfl]
    omega
  have hab : ((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x5D])[0]'hafter = 0x2C
      ∨ ((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x5D])[0]'hafter = 0x5D := by
    rcases tail_head_byte? (tail.map (·.1)) with hc | hc
    · exact Or.inl (ba_getElem_of_getElem? hc hafter)
    · exact Or.inr (ba_getElem_of_getElem? hc hafter)
  have hafterBad : extendsNumber
      (((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x5D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  have hafterNw : isWs
      (((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x5D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  have htbytes : baConcat ((tailUnits tail).map (·.1))
      = (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8 := by
    rw [baConcat_tailUnits tail]
    simp only [List.map_map]
    rfl
  have hrest : ∀ i : Nat, ∀ h : i < (tailUnits tail).length,
      ∃ hp : 0 < (restBytes' ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D])).size,
        extendsNumber ((restBytes' ((tailUnits tail).drop (i + 1))
          (ByteArray.mk #[0x5D]))[0]'hp) = false
        ∧ HeadOk (tail[i]'(by simpa [tailUnits] using h)).1.toUTF8
            ((restBytes' ((tailUnits tail).drop (i + 1))
              (ByteArray.mk #[0x5D]))[0]'hp) := by
    intro i h
    have hli : i < tail.length := by simpa [tailUnits] using h
    have hdrop_pos : ∀ q ∈ (tailUnits tail).drop (i + 1), 0 < q.1.size :=
      fun q hq => tailUnits_pos tail q (List.mem_of_mem_drop hq)
    have hhd : (restBytes' ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D]))[0]?
        = some 0x2C
        ∨ (restBytes' ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D]))[0]?
        = some 0x5D := by
      rw [restBytes'_head? _ _ hdrop_pos]
      cases hdl : (tailUnits tail).drop (i + 1) with
      | nil => exact Or.inr rfl
      | cons q t =>
        refine Or.inl (tailUnits_head? tail q ?_)
        have hmem : q ∈ (tailUnits tail).drop (i + 1) := by rw [hdl]; simp
        exact List.mem_of_mem_drop hmem
    have hp : 0 < (restBytes' ((tailUnits tail).drop (i + 1))
        (ByteArray.mk #[0x5D])).size := by
      rcases Nat.lt_or_ge 0 (restBytes' ((tailUnits tail).drop (i + 1))
        (ByteArray.mk #[0x5D])).size with hx | hx
      · exact hx
      · exfalso
        have hnone : (restBytes' ((tailUnits tail).drop (i + 1))
            (ByteArray.mk #[0x5D]))[0]? = none :=
          (getElem?_eq_none_iff _ 0).mpr (Nat.not_lt.mpr (by omega))
        rcases hhd with hc | hc <;> rw [hnone] at hc <;> simp at hc
    have hb : (restBytes' ((tailUnits tail).drop (i + 1))
          (ByteArray.mk #[0x5D]))[0]'hp = 0x2C
        ∨ (restBytes' ((tailUnits tail).drop (i + 1))
          (ByteArray.mk #[0x5D]))[0]'hp = 0x5D := by
      rcases hhd with hc | hc
      · exact Or.inl (ba_getElem_of_getElem? hc hp)
      · exact Or.inr (ba_getElem_of_getElem? hc hp)
    obtain ⟨e1, e2, e3, e4⟩ := htailOks (tail[i]'hli) (List.getElem_mem hli)
    refine ⟨hp, ?_, e1, e2, ?_⟩
    · rcases hb with hc | hc <;> rw [hc] <;> decide
    · rcases hb with hc | hc
      · rw [hc]; exact e4
      · rw [hc]; exact e3
  have hmany : RunsUpTo (Parser.many (arrayTail d))
      (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
      (tail.map (·.2)).toArray (ByteArray.mk #[0x5D]) := by
    have h := runsUpTo_many'' (p := arrayTail d) (tailUnits tail) (ByteArray.mk #[0x5D])
      (runsUpTo_tailUnits d (ByteArray.mk #[0x5D]) tail htails hrest)
      (tailUnits_pos tail) (arrayTail_fails_at_rbracket d)
    rw [htbytes, values_tailUnits] at h
    exact h
  refine runs_congr (printArr_cons_bytes part (tail.map (·.1))).symm ?_
  rw [parseArray]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.mk #[0x5B])
    (bs2 := part.toUTF8
      ++ ((String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x5D])) ?_ ?_
  · refine runsUpTo_congr (ba_append_empty _) ?_
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by decide)) ?_
    intro c hs hle
    refine runs_ws_nil (bs := part.toUTF8) hne hnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append,
        show (ByteArray.mk #[0x5D] : ByteArray).size = 1 from rfl,
        ba_empty_append] at hle
      simp only [ba_empty_append]
      omega
  · refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator (bs1 := part.toUTF8)
        (bs2 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x5D])
        (runsUpTo_of_runsBefore hafter hafterBad hhead) ?_
      refine runsUpTo_bind_terminator (v := (tail.map (·.2)).toArray)
        (bs1 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8)
        (bs2 := ByteArray.mk #[0x5D]) ?_ ?_
      · refine runsUpTo_congr (ba_empty_append _) ?_
        refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.empty)
          (bs2 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8)
          _ ?_ hmany
        intro c hs hle
        refine runs_ws_nil (bs := (String.join
          ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8 ++ ByteArray.mk #[0x5D])
          hafter hafterNw c ?_ ?_
        · exact sees_congr (ba_empty_append _) hs
        · simp only [ba_empty_append] at hle
          exact hle
      · refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) (bs1 := ByteArray.mk #[0x5D])
          (bs2 := ByteArray.empty) ?_ ?_
        · refine runs_congr (ba_empty_append _) ?_
          refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
            (bs2 := ByteArray.mk #[0x5D])
            (runs_ws_nil (bs := ByteArray.mk #[0x5D]) Nat.zero_lt_one (by decide)) ?_
          exact runs_weaken (runs_bytes1 _ (by decide))
        · rw [show (j :: tail.map (·.2)) = (tail.map (·.2)).toArray.toList.cons j by simp]
          exact runs_pure _
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "]".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · rw [ByteArray.getElem_append_left hne, show "]".toUTF8[0] = 0x5D from rfl]
        exact hnb

/-! ## Object members as `many`'s parts -/

/-- `(key, printedValue, value)`: what one printed member is built from. -/
abbrev Spec := String × String × JsonValue

/-- The printed form of one member. -/
def specStr (p : Spec) : String := printString p.1 ++ ":" ++ p.2.1

/-- The member it contributes. -/
def specVal (p : Spec) : String × JsonValue := (p.1, p.2.2)

/-- One `many` iteration per tail member. -/
def memberUnits (l : List Spec) : List (ByteArray × (String × JsonValue)) :=
  l.map (fun p => (("," ++ specStr p).toUTF8, specVal p))

theorem memberUnits_pos (l : List Spec) :
    ∀ q ∈ memberUnits l, 0 < q.1.size := by
  intro q hq
  simp only [memberUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp only [comma_part_bytes, ByteArray.size_append,
    show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
  omega

theorem memberUnits_head? (l : List Spec) :
    ∀ q ∈ memberUnits l, q.1[0]? = some 0x2C := by
  intro q hq
  simp only [memberUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  rw [comma_part_bytes]
  exact ba_getElem?_append_left _ _ 0 (by decide)

theorem baConcat_memberUnits (l : List Spec) :
    baConcat ((memberUnits l).map (·.1))
      = (String.join (l.map (fun p => "," ++ specStr p))).toUTF8 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [memberUnits, List.map_cons, baConcat_cons] at ih ⊢
    rw [ih, join_cons]
    exact String.toByteArray_append.symm

theorem values_memberUnits (l : List Spec) :
    (memberUnits l).map (·.2) = l.map specVal := by
  simp only [memberUnits, List.map_map]
  rfl

theorem runsUpTo_memberUnits (d : Nat) (term : ByteArray) (l : List Spec)
    (hruns : ∀ p ∈ l, RunsBefore (parseValue d) p.2.1.toUTF8 p.2.2 extendsNumber)
    (hrest : ∀ i : Nat, ∀ h : i < (memberUnits l).length,
      ∃ hp : 0 < (restBytes' ((memberUnits l).drop (i + 1)) term).size,
        extendsNumber ((restBytes' ((memberUnits l).drop (i + 1)) term)[0]'hp) = false
        ∧ HeadOk (l[i]'(by simpa [memberUnits] using h)).2.1.toUTF8
            ((restBytes' ((memberUnits l).drop (i + 1)) term)[0]'hp)) :
    ∀ i : Nat, ∀ h : i < (memberUnits l).length,
      RunsUpTo (memberTail d) ((memberUnits l)[i]'h).1 ((memberUnits l)[i]'h).2
        (restBytes' ((memberUnits l).drop (i + 1)) term) := by
  intro i h
  obtain ⟨hp, hbad, hok⟩ := hrest i h
  have hli : i < l.length := by simpa [memberUnits] using h
  have hidx : (memberUnits l)[i]'h
      = (("," ++ specStr (l[i]'hli)).toUTF8, specVal (l[i]'hli)) := by
    simp only [memberUnits, List.getElem_map]
  rw [hidx]
  exact runsUpTo_memberTail d (l[i]'hli).1 (l[i]'hli).2.1 (l[i]'hli).2.2 _ hp hbad
    (hruns _ (List.getElem_mem hli)) hok

/-- **A non-empty object runs** — `runs_parseArray_cons` one delimiter over,
and, unlike `Object.lean`'s, with nothing to rebuild: the value is the member
list in the order it was printed. -/
theorem runs_parseObject_cons (d : Nat) (hd : Spec) (tail : List Spec)
    (hhead : RunsBefore (parseValue d) hd.2.1.toUTF8 hd.2.2 extendsNumber)
    (hheadOk : ∀ close_ : UInt8, close_ = 0x2C ∨ close_ = 0x7D →
      HeadOk hd.2.1.toUTF8 close_)
    (htails : ∀ p ∈ tail, RunsBefore (parseValue d) p.2.1.toUTF8 p.2.2 extendsNumber)
    (htailOks : ∀ p ∈ tail, ∀ close_ : UInt8, close_ = 0x2C ∨ close_ = 0x7D →
      HeadOk p.2.1.toUTF8 close_) :
    Runs (parseObject d)
      ("{" ++ String.intercalate "," (specStr hd :: tail.map specStr) ++ "}").toUTF8
      (JsonValue.obj (specVal hd :: tail.map specVal)) := by
  have hne := printedMember_size_pos hd.1 hd.2.1
  have hhq : (specStr hd).toUTF8[0]'hne = 0x22 :=
    ba_getElem_of_getElem? (printedMember_head hd.1 hd.2.1) hne
  have hafter : 0 < ((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D]).size := by
    rw [ByteArray.size_append,
        show (ByteArray.mk #[0x7D] : ByteArray).size = 1 from rfl]
    omega
  have hab : ((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]'hafter = 0x2C
      ∨ ((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]'hafter = 0x7D := by
    rcases objTail_head_byte? (tail.map specStr) with hc | hc
    · exact Or.inl (ba_getElem_of_getElem? hc hafter)
    · exact Or.inr (ba_getElem_of_getElem? hc hafter)
  have hafterBad : extendsNumber
      (((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x7D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  have hafterNw : isWs
      (((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
        ++ ByteArray.mk #[0x7D])[0]'hafter) = false := by
    rcases hab with hc | hc <;> rw [hc] <;> decide
  have htbytes : baConcat ((memberUnits tail).map (·.1))
      = (String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8 := by
    rw [baConcat_memberUnits tail]
    simp only [List.map_map]
    rfl
  have hrest : ∀ i : Nat, ∀ h : i < (memberUnits tail).length,
      ∃ hp : 0 < (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D])).size,
        extendsNumber ((restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp) = false
        ∧ HeadOk (tail[i]'(by simpa [memberUnits] using h)).2.1.toUTF8
            ((restBytes' ((memberUnits tail).drop (i + 1))
              (ByteArray.mk #[0x7D]))[0]'hp) := by
    intro i h
    have hli : i < tail.length := by simpa [memberUnits] using h
    have hdrop_pos : ∀ q ∈ (memberUnits tail).drop (i + 1), 0 < q.1.size :=
      fun q hq => memberUnits_pos tail q (List.mem_of_mem_drop hq)
    have hhd : (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D]))[0]? = some 0x2C
        ∨ (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D]))[0]? = some 0x7D := by
      rw [restBytes'_head? _ _ hdrop_pos]
      cases hdl : (memberUnits tail).drop (i + 1) with
      | nil => exact Or.inr rfl
      | cons q t =>
        refine Or.inl (memberUnits_head? tail q ?_)
        have hmem : q ∈ (memberUnits tail).drop (i + 1) := by rw [hdl]; simp
        exact List.mem_of_mem_drop hmem
    have hp : 0 < (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D])).size := by
      rcases Nat.lt_or_ge 0 (restBytes' ((memberUnits tail).drop (i + 1))
        (ByteArray.mk #[0x7D])).size with hx | hx
      · exact hx
      · exfalso
        have hnone : (restBytes' ((memberUnits tail).drop (i + 1))
            (ByteArray.mk #[0x7D]))[0]? = none :=
          (getElem?_eq_none_iff _ 0).mpr (Nat.not_lt.mpr (by omega))
        rcases hhd with hc | hc <;> rw [hnone] at hc <;> simp at hc
    have hb : (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp = 0x2C
        ∨ (restBytes' ((memberUnits tail).drop (i + 1))
          (ByteArray.mk #[0x7D]))[0]'hp = 0x7D := by
      rcases hhd with hc | hc
      · exact Or.inl (ba_getElem_of_getElem? hc hp)
      · exact Or.inr (ba_getElem_of_getElem? hc hp)
    refine ⟨hp, ?_, ?_⟩
    · rcases hb with hc | hc <;> rw [hc] <;> decide
    · rcases hb with hc | hc
      · exact htailOks (tail[i]'hli) (List.getElem_mem hli) _ (by rw [hc]; exact Or.inl rfl)
      · exact htailOks (tail[i]'hli) (List.getElem_mem hli) _ (by rw [hc]; exact Or.inr rfl)
  have hmany : RunsUpTo (Parser.many (memberTail d))
      (String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
      (tail.map specVal).toArray (ByteArray.mk #[0x7D]) := by
    have h := runsUpTo_many'' (p := memberTail d) (memberUnits tail)
      (ByteArray.mk #[0x7D])
      (runsUpTo_memberUnits d (ByteArray.mk #[0x7D]) tail htails hrest)
      (memberUnits_pos tail) (memberTail_fails_at_rbrace d)
    rw [htbytes, values_memberUnits] at h
    exact h
  refine runs_congr (printObj_cons_bytes (specStr hd) (tail.map specStr)).symm ?_
  rw [parseObject]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.mk #[0x7B])
    (bs2 := (specStr hd).toUTF8
      ++ ((String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x7D])) ?_ ?_
  · refine runsUpTo_congr (ba_append_empty _) ?_
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by decide)) ?_
    intro c hs hle
    refine runs_ws_nil (bs := (specStr hd).toUTF8) hne ?_ c ?_ ?_
    · rw [hhq]; decide
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append,
        show (ByteArray.mk #[0x7D] : ByteArray).size = 1 from rfl,
        ba_empty_append] at hle ⊢
      omega
  · refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator (bs1 := (specStr hd).toUTF8)
        (bs2 := (String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x7D])
        (runsUpTo_member d hd.1 hd.2.1 hd.2.2 _ hafter hafterBad hhead
          (by rcases hab with hc | hc
              · exact hheadOk _ (by rw [hc]; exact Or.inl rfl)
              · exact hheadOk _ (by rw [hc]; exact Or.inr rfl))) ?_
      refine runsUpTo_bind_terminator (v := (tail.map specVal).toArray)
        (bs1 := (String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8)
        (bs2 := ByteArray.mk #[0x7D]) ?_ ?_
      · refine runsUpTo_congr (ba_empty_append _) ?_
        refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.empty)
          (bs2 := (String.join ((tail.map specStr).map (fun y => "," ++ y))).toUTF8)
          _ ?_ hmany
        intro c hs hle
        refine runs_ws_nil (bs := (String.join
          ((tail.map specStr).map (fun y => "," ++ y))).toUTF8 ++ ByteArray.mk #[0x7D])
          hafter hafterNw c ?_ ?_
        · exact sees_congr (ba_empty_append _) hs
        · simp only [ba_empty_append] at hle
          exact hle
      · refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) (bs1 := ByteArray.mk #[0x7D])
          (bs2 := ByteArray.empty) ?_ ?_
        · refine runs_congr (ba_empty_append _) ?_
          refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
            (bs2 := ByteArray.mk #[0x7D])
            (runs_ws_nil (bs := ByteArray.mk #[0x7D]) Nat.zero_lt_one (by decide)) ?_
          exact runs_weaken (runs_bytes1 _ (by decide))
        · rw [show (specVal hd :: tail.map specVal)
              = (tail.map specVal).toArray.toList.cons (hd.1, hd.2.2) by simp [specVal]]
          exact runs_pure _
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "}".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · have hne' : 0 < (specStr hd).toUTF8.size := hne
        rw [ByteArray.getElem_append_left hne']
        rw [show (specStr hd).toUTF8[0]'hne' = 0x22 from hhq,
            show "}".toUTF8[0] = 0x7D from rfl]
        decide

/-! ## What the printer emits -/

/- The printer's equations: its specification, one per constructor and one per
entry point — what a client cites instead of reducing the body, which is
hidden (formality-jose's `JwsHeader.text_eq_printD` is proved from these
alone). They are stated HERE, beside the round trip, rather than beside the
definition in `Value.lean`, for the mutation table's sake: each restates the
body, so it refuses a printer mutant (V1–V5) by itself; in this module the
round trip (`parse_print?`) is checked against the same mutant, while in
`Value.lean` the mutant would stop the build before the round trip is
reached. -/

theorem print?_zero (j : JsonValue) : print? 0 j = none := by cases j <;> rfl
theorem print?_null (d : Nat) : print? (d + 1) JsonValue.null = some "null" := (rfl)
theorem print?_true (d : Nat) : print? (d + 1) (JsonValue.bool true) = some "true" := (rfl)
theorem print?_false (d : Nat) : print? (d + 1) (JsonValue.bool false) = some "false" := (rfl)
theorem print?_num (d : Nat) (n : Decimal) :
    print? (d + 1) (JsonValue.num n) = some (printNumber n) := (rfl)
theorem print?_str (d : Nat) (s : String) :
    print? (d + 1) (JsonValue.str s) = some (printString s) := (rfl)
/-- An array prints its items in order, comma-separated, inside brackets —
`none` if any item is too deep. -/
theorem print?_arr (d : Nat) (items : List JsonValue) :
    print? (d + 1) (JsonValue.arr items) = (do
      let parts ← items.mapM (print? d)
      some ("[" ++ String.intercalate "," parts ++ "]")) := (rfl)
/-- An object prints its members **in the order it holds them**, each as its
name's string literal, `:`, and its value — `none` if any value is too deep. -/
theorem print?_obj (d : Nat) (ms : List (String × JsonValue)) :
    print? (d + 1) (JsonValue.obj ms) = (do
      let parts ← ms.mapM (fun kv => do
        let v ← print? d kv.2
        some (printString kv.1 ++ ":" ++ v))
      some ("{" ++ String.intercalate "," parts ++ "}")) := (rfl)
theorem print_eq (j : JsonValue) : print j = print? defaultMaxDepth j := (rfl)
theorem printD_eq (j : JsonValue) : printD j = (print j).getD "null" := (rfl)

/-- Printing an array names its parts. -/
theorem arr_parts_of_print? {d : Nat} {items : List JsonValue} {out : String}
    (h : print? (d + 1) (JsonValue.arr items) = some out) :
    ∃ parts, items.mapM (print? d) = some parts
      ∧ out = "[" ++ String.intercalate "," parts ++ "]" := by
  rw [print?] at h
  cases hm : items.mapM (print? d) with
  | none => rw [hm] at h; simp at h
  | some parts =>
    rw [hm] at h
    exact ⟨parts, rfl, (Option.some.inj (by simpa using h)).symm⟩

/-- Printing an object names its parts. -/
theorem obj_parts_of_print? {d : Nat} {ms : List (String × JsonValue)} {out : String}
    (h : print? (d + 1) (JsonValue.obj ms) = some out) :
    ∃ parts, ms.mapM
        (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
        = some parts
      ∧ out = "{" ++ String.intercalate "," parts ++ "}" := by
  rw [print?] at h
  cases hm : ms.mapM
      (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
  | none => rw [hm] at h; simp at h
  | some parts =>
    rw [hm] at h
    exact ⟨parts, rfl, (Option.some.inj (by simpa using h)).symm⟩

/-- **Every printed value begins with one of `t f n " - 0-9 [ {`.** -/
theorem print?_head? : ∀ (d : Nat) (j : JsonValue) (out : String), print? d j = some out →
    ∃ b, out.toUTF8[0]? = some b ∧
      (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E ∨ b = 0x22 ∨ b = 0x2D ∨ isDigit b = true
        ∨ b = 0x5B ∨ b = 0x7B) := by
  intro d
  cases d with
  | zero => intro j out h; simp [print?] at h
  | succ n =>
    intro j out h
    match j with
    | .null =>
      rw [print?_null] at h
      exact ⟨0x6E, by rw [← Option.some.inj h]; rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    | .bool true =>
      rw [print?_true] at h
      exact ⟨0x74, by rw [← Option.some.inj h]; rfl, Or.inl rfl⟩
    | .bool false =>
      rw [print?_false] at h
      exact ⟨0x66, by rw [← Option.some.inj h]; rfl, Or.inr (Or.inl rfl)⟩
    | .str s =>
      rw [print?_str] at h
      refine ⟨0x22, ?_, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      rw [← Option.some.inj h]
      exact printString_head s
    | .num m =>
      rw [print?_num] at h
      have hpos := printNumber_size_pos m
      rcases printNumber_head m hpos with hz | hd
      · exact ⟨0x2D, by rw [← Option.some.inj h, ← hz]; simp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact ⟨(printNumber m).toUTF8[0]'hpos, by rw [← Option.some.inj h]; simp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd)))))⟩
    | .arr items =>
      obtain ⟨parts, _, hout⟩ := arr_parts_of_print? h
      refine ⟨0x5B, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
      rw [hout]
      exact (ba_getElem_of_getElem? (b := 0x5B) (by
          rw [← arrHead_is_lbracket parts]; simp) (arrHead_size_pos parts)) ▸ by simp
    | .obj ms =>
      obtain ⟨parts, _, hout⟩ := obj_parts_of_print? h
      refine ⟨0x7B, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
      rw [hout]
      exact (ba_getElem_of_getElem? (b := 0x7B) (by
          rw [← objHead_is_lbrace parts]; simp) (objHead_size_pos parts)) ▸ by simp

/-- A printed value is nonempty. -/
theorem print?_size_pos {d : Nat} {j : JsonValue} {out : String} (h : print? d j = some out) :
    0 < out.toUTF8.size := by
  obtain ⟨b, hb, _⟩ := print?_head? d j out h
  rcases Nat.lt_or_ge 0 out.toUTF8.size with hlt | hle
  · exact hlt
  · exfalso
    have hn : out.toUTF8[0]? = none :=
      (getElem?_eq_none_iff out.toUTF8 0).mpr (Nat.not_lt.mpr (by omega))
    rw [hn] at hb
    simp at hb

/-- `ElemHead` for every printed value, at either closing delimiter. -/
theorem elemHead_of_print? {d : Nat} {j : JsonValue} {out : String} (h : print? d j = some out)
    (close_ : UInt8) (hc : close_ = 0x5D ∨ close_ = 0x7D) :
    ElemHead out.toUTF8 close_ := by
  obtain ⟨b, hb, hcases⟩ := print?_head? d j out h
  have hpos := print?_size_pos h
  have hbeq : out.toUTF8[0]'hpos = b := ba_getElem_of_getElem? hb hpos
  obtain ⟨hw, h5D, h7D, h2C⟩ := elemHead_of_head hcases
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [hbeq]; exact hw
  · rw [hbeq]; rcases hc with rfl | rfl
    · exact h5D
    · exact h7D
  · rw [hbeq]; exact h2C

/-- `HeadOk` at `,` or `}` for every printed value — a member value's
obligation. -/
theorem headOk_of_print?_obj {d : Nat} {j : JsonValue} {out : String}
    (h : print? d j = some out) (close_ : UInt8) (hc : close_ = 0x2C ∨ close_ = 0x7D) :
    HeadOk out.toUTF8 close_ := by
  obtain ⟨h1, h2, h3, h4⟩ := elemHead_of_print? h 0x7D (Or.inr rfl)
  refine ⟨h1, h2, ?_⟩
  rcases hc with rfl | rfl
  · exact h4
  · exact h3

/-- The first byte of a printed value is not whitespace. -/
theorem print?_head_not_ws {d : Nat} {j : JsonValue} {out : String} (h : print? d j = some out) :
    isWs (out.toUTF8[0]'(print?_size_pos h)) = false := by
  obtain ⟨b, hb, hcases⟩ := print?_head? d j out h
  rw [ba_getElem_of_getElem? hb (print?_size_pos h)]
  exact (elemHead_of_head hcases).1

/-! ## From `mapM` to the unit lists -/

/-- Pair each value with its printed form. -/
def zipParts : List JsonValue → List String → List (String × JsonValue)
  | _, [] => []
  | [], _ => []
  | j :: js, p :: ps => (p, j) :: zipParts js ps

theorem zipParts_fst : ∀ (l : List JsonValue) (ps : List String),
    l.length = ps.length → (zipParts l ps).map (·.1) = ps
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | j :: js, p :: ps, h => by
    simp only [zipParts, List.map_cons]
    rw [zipParts_fst js ps (by simpa using h)]

theorem zipParts_snd : ∀ (l : List JsonValue) (ps : List String),
    l.length = ps.length → (zipParts l ps).map (·.2) = l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | j :: js, p :: ps, h => by
    simp only [zipParts, List.map_cons]
    rw [zipParts_snd js ps (by simpa using h)]

theorem zipParts_mem : ∀ (l : List JsonValue) (ps : List String) (d : Nat),
    l.mapM (print? d) = some ps → ∀ q ∈ zipParts l ps, print? d q.2 = some q.1
  | [], ps, _, _ => by
    intro q hq
    cases ps <;> simp [zipParts] at hq
  | j :: js, ps, d, hm => by
    rw [List.mapM_cons] at hm
    cases hj : print? d j with
    | none => rw [hj] at hm; simp at hm
    | some pj =>
      rw [hj] at hm
      cases hjs : js.mapM (print? d) with
      | none => rw [hjs] at hm; simp at hm
      | some rest =>
        rw [hjs] at hm
        simp at hm
        subst hm
        intro q hq
        simp only [zipParts, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hj
        · exact zipParts_mem js rest d hjs q hq

/-- Pair each member with the printing of its value. -/
def zipSpecs : List (String × JsonValue) → List String → List Spec
  | _, [] => []
  | [], _ => []
  | kv :: kvs, p :: ps => (kv.1, p, kv.2) :: zipSpecs kvs ps

theorem zipSpecs_vals : ∀ (l : List (String × JsonValue)) (ps : List String),
    l.length = ps.length → (zipSpecs l ps).map specVal = l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | kv :: kvs, p :: ps, h => by
    simp only [zipSpecs, List.map_cons, specVal]
    rw [zipSpecs_vals kvs ps (by simpa using h)]

theorem zipSpecs_mem : ∀ (l : List (String × JsonValue)) (ps : List String) (d : Nat),
    l.mapM (print? d ∘ (·.2)) = some ps → ∀ q ∈ zipSpecs l ps, print? d q.2.2 = some q.2.1
  | [], ps, _, _ => by
    intro q hq
    cases ps <;> simp [zipSpecs] at hq
  | kv :: kvs, ps, d, hm => by
    rw [List.mapM_cons] at hm
    cases hj : (print? d ∘ (·.2)) kv with
    | none => rw [hj] at hm; simp at hm
    | some pj =>
      rw [hj] at hm
      cases hjs : kvs.mapM (print? d ∘ (·.2)) with
      | none => rw [hjs] at hm; simp at hm
      | some rest =>
        rw [hjs] at hm
        simp at hm
        subst hm
        intro q hq
        simp only [zipSpecs, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hj
        · exact zipSpecs_mem kvs rest d hjs q hq

theorem zipSpecs_specStr : ∀ (l : List (String × JsonValue)) (ps parts : List String) (d : Nat),
    l.mapM (print? d ∘ (·.2)) = some ps →
    l.mapM (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
      = some parts →
    (zipSpecs l ps).map specStr = parts
  | [], ps, parts, _, hv, hp => by
    simp at hv hp
    subst hv; subst hp; rfl
  | kv :: kvs, ps, parts, d, hv, hp => by
    rw [List.mapM_cons] at hv hp
    cases hj : print? d kv.2 with
    | none =>
      rw [show (print? d ∘ (·.2)) kv = none from hj] at hv
      simp at hv
    | some pj =>
      rw [show (print? d ∘ (·.2)) kv = some pj from hj] at hv
      rw [hj] at hp
      cases hvs : kvs.mapM (print? d ∘ (·.2)) with
      | none => rw [hvs] at hv; simp at hv
      | some vrest =>
        rw [hvs] at hv
        cases hps : kvs.mapM
            (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
        | none => rw [hps] at hp; simp at hp
        | some prest =>
          rw [hps] at hp
          simp at hv hp
          subst hv; subst hp
          simp only [zipSpecs, List.map_cons, specStr]
          rw [zipSpecs_specStr kvs vrest prest d hvs hps]

theorem mapM_values_of_members : ∀ (l : List (String × JsonValue)) (parts : List String) (d : Nat),
    l.mapM (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
      = some parts →
    ∃ ps, l.mapM (print? d ∘ (·.2)) = some ps ∧ l.length = ps.length
  | [], _, _, _ => ⟨[], rfl, rfl⟩
  | kv :: kvs, parts, d, hp => by
    rw [List.mapM_cons] at hp
    cases hj : print? d kv.2 with
    | none => rw [hj] at hp; simp at hp
    | some pj =>
      rw [hj] at hp
      cases hps : kvs.mapM
          (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hps] at hp; simp at hp
      | some prest =>
        obtain ⟨ps, hps', hlen⟩ := mapM_values_of_members kvs prest d hps
        refine ⟨pj :: ps, ?_, by simp [hlen]⟩
        rw [List.mapM_cons, show (print? d ∘ (·.2)) kv = some pj from hj, hps']
        rfl

/-! ## The containers, given the induction hypothesis -/

theorem runs_parseArray_of_ih (d : Nat) (items : List JsonValue) (parts : List String)
    (hm : items.mapM (print? d) = some parts)
    (ih : ∀ (j : JsonValue) (s : String), print? d j = some s →
            RunsBefore (parseValue d) s.toUTF8 j extendsNumber)
    (hne : items ≠ []) :
    Runs (parseArray d) ("[" ++ String.intercalate "," parts ++ "]").toUTF8
      (JsonValue.arr items) := by
  have hlen : items.length = parts.length := mapM_length (print? d) _ _ hm
  have hz := zipParts_mem items parts d hm
  have hfst := zipParts_fst items parts hlen
  have hsnd := zipParts_snd items parts hlen
  match hzl : zipParts items parts with
  | [] =>
    exfalso
    rw [hzl] at hsnd
    exact hne hsnd.symm
  | (p, j) :: tail =>
    rw [hzl] at hz hfst hsnd
    have hcons := runs_parseArray_cons d p j tail
      (ih j p (hz (p, j) (by simp)))
      (elemHead_of_print? (hz (p, j) (by simp)) 0x5D (Or.inl rfl))
      (fun q hq => ih q.2 q.1 (hz q (by simp [hq])))
      (fun q hq => elemHead_of_print? (hz q (by simp [hq])) 0x5D (Or.inl rfl))
    simp only [List.map_cons] at hfst hsnd
    rw [hfst, hsnd] at hcons
    exact hcons

theorem runs_parseObject_of_ih (d : Nat) (ms : List (String × JsonValue)) (parts : List String)
    (hm : ms.mapM
        (fun kv => do let v ← print? d kv.2; some (printString kv.1 ++ ":" ++ v))
        = some parts)
    (ih : ∀ (j : JsonValue) (s : String), print? d j = some s →
            RunsBefore (parseValue d) s.toUTF8 j extendsNumber)
    (hne : ms ≠ []) :
    Runs (parseObject d) ("{" ++ String.intercalate "," parts ++ "}").toUTF8
      (JsonValue.obj ms) := by
  obtain ⟨ps, hps, hlen⟩ := mapM_values_of_members ms parts d hm
  have hspecs := zipSpecs_mem ms ps d hps
  have hvals := zipSpecs_vals ms ps hlen
  have hstrs := zipSpecs_specStr ms ps parts d hps hm
  match hz : zipSpecs ms ps with
  | [] =>
    exfalso
    rw [hz] at hvals
    exact hne hvals.symm
  | hd :: tail =>
    rw [hz] at hspecs hvals hstrs
    have hcons := runs_parseObject_cons d hd tail
      (ih _ _ (hspecs hd (by simp)))
      (fun c hc => headOk_of_print?_obj (hspecs hd (by simp)) c hc)
      (fun p hp => ih _ _ (hspecs p (by simp [hp])))
      (fun p hp c hc => headOk_of_print?_obj (hspecs p (by simp [hp])) c hc)
    simp only [List.map_cons] at hvals hstrs
    rw [hstrs, hvals] at hcons
    exact hcons

/-! ## The induction -/

/-- **`parseValue d` reads back exactly what `print? d` wrote**, for every
value, from any cursor, provided the byte after it cannot extend a number
(inside a container it is `,`, `]` or `}`; at the top level there is none). -/
theorem runsBefore_parseValue : ∀ (d : Nat) (j : JsonValue) (out : String),
    print? d j = some out → RunsBefore (parseValue d) out.toUTF8 j extendsNumber := by
  intro d
  induction d with
  | zero => intro j out h; simp [print?] at h
  | succ n ih =>
    intro j out hp
    match j with
    | .null =>
      rw [print?_null] at hp; rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_null n)
    | .bool true =>
      rw [print?_true] at hp; rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_true n)
    | .bool false =>
      rw [print?_false] at hp; rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_false n)
    | .num m =>
      rw [print?_num] at hp; rw [← Option.some.inj hp]
      exact runsBefore_parseValue_number n m
    | .str s =>
      rw [print?_str] at hp; rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_str n s)
    | .arr items =>
      obtain ⟨parts, hm, hout⟩ := arr_parts_of_print? hp
      subst hout
      refine runsBefore_parseValue_of_arr (arrHead_size_pos parts)
        (arrHead_is_lbracket parts) (runsBefore_of_runs ?_)
      by_cases hnil : items = []
      · subst hnil
        have hp0 : parts = [] := by simpa using hm.symm
        subst hp0
        exact runs_congr (by rfl) (runs_parseArray_empty n)
      · exact runs_parseArray_of_ih n items parts hm ih hnil
    | .obj ms =>
      obtain ⟨parts, hm, hout⟩ := obj_parts_of_print? hp
      subst hout
      refine runsBefore_parseValue_of_obj (objHead_size_pos parts)
        (objHead_is_lbrace parts) (runsBefore_of_runs ?_)
      by_cases hnil : ms = []
      · subst hnil
        have hp0 : parts = [] := by simpa using hm.symm
        subst hp0
        exact runs_congr (by rfl) (runs_parseObject_empty n)
      · exact runs_parseObject_of_ih n ms parts hm ih hnil

/-! ## The top level -/

/-- From `RunsBefore` of any value parser to the complete-text parser: the
leading `ws` consumes nothing (the first byte is not whitespace), the greedy
side condition holds vacuously at end of input, and the trailing `ws` has
nothing left. `Integer.lean`'s `parse_of_runsBefore`, for any parser. -/
theorem parseComplete_of_runsBefore {α : Type} {p : Parser false α} {out : String} {j : α}
    {bad : UInt8 → Bool}
    (hrun : RunsBefore p out.toUTF8 j bad)
    (hpos : 0 < out.toUTF8.size)
    (hnw : isWs (out.toUTF8[0]'hpos) = false) :
    Parser.parseCompleteStr (ws *>> p <<* ws) out = .ok j := by
  have hsee : Sees (Cursor.ofByteArray out.toUTF8) out.toUTF8 := sees_self _
  have hle : (Cursor.ofByteArray out.toUTF8).pos + out.toUTF8.size
      ≤ (Cursor.ofByteArray out.toUTF8).input.size := by
    simp
  have hval := hrun (Cursor.ofByteArray out.toUTF8) hsee hle
    (fun x hx => by
      rw [Cursor.input_ofByteArray _,
          getElem?_past_end out.toUTF8] at hx
      simp at hx)
  exact parseCompleteStr_ws_of_run (satisfy_fails hsee hpos hle hnw) hval
    (by simp [advCur_pos, advCur_input]) (by simp [advCur_input])

/-- **The round trip at any depth**: what `print? d` writes, `parse · d` reads
back as the same value. -/
theorem parse_print? {d : Nat} {j : JsonValue} {out : String} (h : print? d j = some out) :
    parse out d = .ok j :=
  parseComplete_of_runsBefore (runsBefore_parseValue d j out h)
    (print?_size_pos h) (print?_head_not_ws h)

/-- **The round-trip law, propositionally** (FP-3zqf1b9n (b)): whatever `print`
writes, `parse` reads back as the *same* value — every value, objects in
objects and repeated names included. The only condition is `print`'s own:
nesting within `defaultMaxDepth`, the nesting `parse` accepts
(`print_isSome_of_depth_le`). -/
theorem parse_print {j : JsonValue} {out : String} (h : print j = some out) :
    parse out = .ok j :=
  parse_print? h

/-! ## Which values print: exactly those within the depth bound

`depth`, `depthItems`, `depthMembers` are `Value.lean`'s, beside the type
(since 2026-11-11, FP-rgaey7e4): the parser's bound
(`Rfc8259/Depth.lean`) and this file's printer bound share one definition. -/

theorem depthItems_le {items : List JsonValue} {d : Nat} (h : depthItems items ≤ d) :
    ∀ x ∈ items, depth x ≤ d := by
  induction items with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    simp only [depthItems, Nat.max_le] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

theorem depthMembers_le {ms : List (String × JsonValue)} {d : Nat} (h : depthMembers ms ≤ d) :
    ∀ kv ∈ ms, depth kv.2 ≤ d := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    intro kv hkv
    simp only [depthMembers, Nat.max_le] at h
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact h.1
    · exact ih h.2 kv hkv

/-- `mapM` succeeds when `f` succeeds on every element. -/
theorem mapM_isSome_of_forall {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨r, hr⟩ := mapM_isSome_of_forall f xs (fun z hz => h z (by simp [hz]))
    exact ⟨y :: r, by rw [List.mapM_cons, hy, hr]; rfl⟩

/-- **Every value within the depth bound prints.** -/
theorem print?_isSome_of_depth_le : ∀ (d : Nat) (j : JsonValue), depth j ≤ d →
    (print? d j).isSome := by
  intro d
  induction d with
  | zero => intro j h; cases j <;> simp [depth] at h
  | succ n ih =>
    intro j h
    match j with
    | .null | .bool true | .bool false | .num _ | .str _ => rfl
    | .arr items =>
      simp only [depth] at h
      obtain ⟨parts, hp⟩ := mapM_isSome_of_forall (print? n) items
        (fun x hx => ih x (depthItems_le (by omega) x hx))
      simp [print?, hp]
    | .obj ms =>
      simp only [depth] at h
      obtain ⟨parts, hp⟩ := mapM_isSome_of_forall
        (fun kv => do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v)) ms
        (fun kv hkv => by
          obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
            (ih kv.2 (depthMembers_le (by omega) kv hkv))
          simp [hs])
      rw [print?, hp]
      rfl

/-- At the default depth: every value nested at most `defaultMaxDepth` deep
prints, and so (`parse_print`) round-trips. -/
theorem print_isSome_of_depth_le {j : JsonValue} (h : depth j ≤ defaultMaxDepth) :
    (print j).isSome :=
  print?_isSome_of_depth_le _ j h

/-- **`printD` does not lie within the depth bound**: for a value nested at
most `defaultMaxDepth` deep, `print` succeeds with `printD`'s text — so an
emitter that writes `printD` (a token's claims, a stored column) has written
what `print`, and hence `parse_print`, speaks about. -/
theorem print_eq_some_printD {j : JsonValue} (h : depth j ≤ defaultMaxDepth) :
    print j = some (printD j) := by
  have hs := print_isSome_of_depth_le h
  rw [printD_eq]
  cases hp : print j with
  | none => rw [hp] at hs; cases hs
  | some s => rfl

/-- **The round trip, for every value within the depth bound**, with no
hypothesis about the printer: such a value prints, and its text parses back
to it. -/
theorem round_trip {j : JsonValue} (h : depth j ≤ defaultMaxDepth) :
    ∃ out, print j = some out ∧ parse out = .ok j := by
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (print_isSome_of_depth_le h)
  exact ⟨out, hout, parse_print hout⟩

end JsonValue
end Rfc8259
