-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.Integer
import Rfc8259.NumberRT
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
public import Lean.Data.Json.Basic
public import Parse.Core
public import Rfc8259.ContainerRT
public import Rfc8259.Equiv
public import Rfc8259.LeanJson
public import Rfc8259.Lexical
public import Rfc8259.Number
public import Parse.RoundTrip
public import Parse.RoundTrip.Greedy
import Parse.Laws
import Rfc8259.StringRT
import Rfc8259.RoundTrip
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Equiv
import all Rfc8259.Integer
import all Rfc8259.LeanJson
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.NumberRT
import all Rfc8259.RoundTrip
import all Rfc8259.ScalarRT
import all Rfc8259.StringRT

public section

/-!
# Arrays and objects (RFC 8259 §4, §5)

## The empty containers

`print? (d+1) (Json.arr #[])` is `"[]"` and `print? (d+1) (Json.obj ∅)` is
`"{}"`, and `parseArray`/`parseObject` each have an explicit fast path for the
closing delimiter immediately after the opening one. So the empty cases need no
recursion at all — they are the two container-shaped facts provable without the
induction the general case demands, and they are proved here in full.

Reaching them still needs the `orElse` chain: `parseValue` tries `literal`,
`jsonString` and `number` before either container parser, so all three must be
shown to fail at a cursor whose next byte is `[` or `{`. That is first-byte
discrimination again, and it is where `number_fails` below comes from —
`number` is `optional (satisfy '-') >>== intDigits >>== …`, and `optional`
*never* fails, so the refusal has to be pushed out of `intDigits` through the
bind.

## The non-empty case

`runs_parseArray_cons` proves it: the right `orElse` branch, the head element,
the `many` loop over comma-prefixed tail elements, the terminator obligation and
the closing bracket, **parameterised on element hypotheses**. Now that every
scalar leaf is closed — literals, strings and numbers, fractional ones included
— those hypotheses are dischargeable, and `parse_printD_arr_null_true`
instantiates the whole thing at a genuine two-element array.

Two things made this harder than the empty case, and both are recorded because
they are properties of the *combinator library*, not of JSON:

1. **`many`'s parts are suffix-sensitive.** `runs_many` in `RoundTrip.lean`
   requires every part to be a plain `Runs`. Array elements are not: an element
   may be a number, and `number` is greedy, so `arrayTail` on `",1"` cannot
   promise to stop after two bytes — over `",12"` it consumes three.
   `runsUpTo_many'` below is the generalisation where each part carries its own
   terminator, namely everything after it.

2. **`seqRight`'s left component can be suffix-sensitive too.**
   `runsUpTo_seqRight` requires a suffix-agnostic left component, and
   `arrayTail`'s is not: `(ws *>> bytes1 ",") *>> ws` ends in a `ws` whose
   terminator is the element, which lives in the *right* component.
   `runsUpTo_seqRight_upTo` is the law for that shape.

Throughout, the greedy side conditions are discharged by the delimiter that
follows — `,` or `]`, neither of which extends a number. **The grammar's own
unambiguity is what makes the round trip provable**, which is a pleasing place
for the proof to bottom out.

What remains is the step from `Array Json` to the pair list
`runs_parseArray_cons` consumes, and objects. Both are described precisely in
the "Stated, not proved" section at the foot of the file.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser
open Lean (Json JsonNumber)

/-! ## `ws` consumes nothing before a delimiter

`runs_ws_nil` needs the byte the cursor sees not to be whitespace. Inside a
printed container that byte is always a delimiter, so the obligation is
discharged by `decide` once the byte is named. -/

/-! ## The empty array and the empty object

`parseArray d` is

```
weaken (bytes1 "[" *>> ws *>> orElse
          (weaken (bytes1 "]") >>== fun _ => pure (Json.arr #[]))
          (parseValue d >>== …))
```

and on `"[]"` every piece takes its easy branch: `bytes1 "["` matches, `ws`
consumes nothing (the next byte is `]`, not whitespace), and the `orElse` takes
its **left** alternative because `bytes1 "]"` matches immediately.

No recursion, no `many`, no terminator obligation — which is exactly why the
empty case is provable here while the general one is not.

The one subtlety is `ws`. It is suffix-sensitive, so it only satisfies
`RunsUpTo ws empty () term` with `term` the delimiter that follows;
`runsUpTo_bind_terminator` is what discharges that against the parser which
actually consumes the delimiter. -/

/-- **`parseArray` runs `"[]"`.** -/
theorem runs_parseArray_empty (d : Nat) :
    Runs (parseArray d) "[]".toUTF8 (Json.arr #[]) := by
  refine runs_congr emptyArr_bytes.symm ?_
  rw [parseArray]
  refine runs_weaken ?_
  -- `(bytes1 "[" *>> ws) *>> orElse …`, with the `]` as the terminator that
  -- the inner `ws` needs and the left alternative goes on to consume.
  refine runsUpTo_bind_terminator
    (bs1 := ByteArray.mk #[0x5B]) (bs2 := ByteArray.mk #[0x5D])
    (runs_open_ws (close_ := 0x5D) (by decide) _ rfl (by decide)) ?_
  refine runs_orElse_left ?_
  refine runs_congr (ba_append_empty _) ?_
  exact runs_bind (v := ()) (bs2 := ByteArray.empty)
    (runs_weaken (runs_bytes1 _ (by decide))) (runs_pure _)

/-- **`parseObject` runs `"{}"`.** The same shape, one delimiter over. -/
theorem runs_parseObject_empty (d : Nat) :
    Runs (parseObject d) "{}".toUTF8 (Json.obj ∅) := by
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


/-! ## Reaching the container branches of `parseValue`

`parseValue (d+1)` is `label (literal <||> str <||> num <||> arr <||> obj)`.
A printed array is refused by the first three by first-byte discrimination —
`[` is not `t`, `f`, `n`, `"`, `-`, or a digit — and an object needs the fourth
refused too, which is `parseArray` failing on `{`.

Collecting the three scalar refusals once, since both containers need exactly
the same three. -/

/-- The three scalar alternatives of `parseValue` all fail when the cursor's
next byte starts neither a literal, nor a string, nor a number. -/
theorem scalars_fail {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size)
    (ht : bs[0] ≠ 0x74) (hf : bs[0] ≠ 0x66) (hn : bs[0] ≠ 0x6E)
    (hq : bs[0] ≠ 0x22) (hm : bs[0] ≠ 0x2D) (hd : isDigit bs[0] = false) :
    (∃ e, literal.run c = .err e)
      ∧ (∃ e, ((fun s => Json.str s) <$$> jsonString).run c = .err e)
      ∧ (∃ e, ((fun n => Json.num n.toLean) <$$> number).run c = .err e) :=
  ⟨literal_fails hs hb hle ht hf hn,
   map_fails _ (jsonString_fails hs hb hle hq),
   map_fails _ (number_fails hs hb hle hm hd)⟩

/-- **`parseValue` runs `"[]"`.** The three scalar alternatives are refused, so
the `parseArray` branch is reached. -/
theorem runs_parseValue_emptyArr (d : Nat) :
    Runs (parseValue (d + 1)) "[]".toUTF8 (Json.arr #[]) := by
  have hpos : 0 < "[]".toUTF8.size := by decide
  have h0 : "[]".toUTF8[0]'hpos = 0x5B :=
    ba_getElem_of_getElem? (by decide) hpos
  rw [parseValue]
  refine runs_label _ ?_
  refine runs_orElse_right ?_ ?_
  · refine runs_orElse_right ?_ ?_
    · refine runs_orElse_right ?_ ?_
      · exact runs_orElse_left (runs_parseArray_empty d)
      · intro c hs hle
        exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide)).2.2
    · intro c hs hle
      exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide)).2.1
  · intro c hs hle
    exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide)).1


/-- `parseArray` fails when the cursor's next byte is not `[`. Needed because
the object branch is the *last* alternative, so the array branch before it must
be refused too. -/
theorem parseArray_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hlb : bs[0] ≠ 0x5B) (d : Nat) :
    ∃ e, (parseArray d).run c = .err e := by
  rw [parseArray]
  refine weaken_fails (bind_fails_left _ (bind_fails_left _ ?_))
  refine bytes1_fails (lit := "[".toUTF8) hs hb hle ?_
  rw [show "[".toUTF8[0] = 0x5B from rfl]
  exact hlb

/-- **`parseValue` runs `"{}"`.** All four earlier alternatives are refused. -/
theorem runs_parseValue_emptyObj (d : Nat) :
    Runs (parseValue (d + 1)) "{}".toUTF8 (Json.obj ∅) := by
  have hpos : 0 < "{}".toUTF8.size := by decide
  have h0 : "{}".toUTF8[0]'hpos = 0x7B :=
    ba_getElem_of_getElem? (by decide) hpos
  rw [parseValue]
  refine runs_label _ ?_
  refine runs_orElse_right ?_ ?_
  · refine runs_orElse_right ?_ ?_
    · refine runs_orElse_right ?_ ?_
      · refine runs_orElse_right (runs_parseObject_empty d) ?_
        intro c hs hle
        exact parseArray_fails hs hpos hle (by rw [h0]; decide) d
      · intro c hs hle
        exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide)).2.2
    · intro c hs hle
      exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide)).2.1
  · intro c hs hle
    exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
      (by rw [h0]; decide)).1

/-! ## The empty containers, at the top level

`parse_of_runs` from `StringRT.lean` does the rest: `[` and `{` are not
whitespace, so the leading `ws` consumes nothing, and the value consumes the
whole two-byte document. -/

/-- **`parse` accepts `"[]"` and returns the empty array.** -/
theorem parse_print_emptyArr (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) "[]"
      = .ok (Json.arr #[]) := by
  have hpos : 0 < "[]".toUTF8.size := by decide
  refine parse_of_runs (runs_parseValue_emptyArr d) hpos ?_
  rw [show "[]".toUTF8[0]'hpos = 0x5B from ba_getElem_of_getElem? (by decide) hpos]
  decide

/-- **`parse` accepts `"{}"` and returns the empty object.** -/
theorem parse_print_emptyObj (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) "{}"
      = .ok (Json.obj ∅) := by
  have hpos : 0 < "{}".toUTF8.size := by decide
  refine parse_of_runs (runs_parseValue_emptyObj d) hpos ?_
  rw [show "{}".toUTF8[0]'hpos = 0x7B from ba_getElem_of_getElem? (by decide) hpos]
  decide

/-- The user-facing form: through the printer, at the default depth. The printer
emits `"[]"` for the empty array (`print? (d+1) (Json.arr #[]) = some "[]"` by
`rfl`), so nothing is transcribed by hand. -/
theorem parse_printD_emptyArr : parse (printD (Json.arr #[])) = .ok (Json.arr #[]) :=
  parse_print_emptyArr 511

theorem parse_printD_emptyObj : parse (printD (Json.obj ∅)) = .ok (Json.obj ∅) :=
  parse_print_emptyObj 511


/-! ## The terminator obligation

`runsUpTo_many` needs `Fails (arrayTail d) term` — the element loop must stop at
the closing delimiter. `arrayTail d = ws *>> bytes1 "," *>> ws *>> parseValue d`,
so the refusal is `bytes1 ","` on `]`, reached after a `ws` that consumed
nothing. -/

/-- **`arrayTail` fails at a byte that is neither whitespace nor a comma.**
In particular at `]`, which is the terminator `many` needs. -/
theorem arrayTail_fails (d : Nat) {bs : ByteArray} {c : Cursor} (hs : Sees c bs)
    (hb : 0 < bs.size) (hle : c.pos + bs.size ≤ c.input.size)
    (hnw : isWs bs[0] = false) (hcomma : bs[0] ≠ 0x2C) :
    ∃ e, (arrayTail d).run c = .err e := by
  rw [arrayTail]
  refine cast_fails _ ?_
  -- `((ws *>> bytes1 ",") *>> ws) *>> parseValue d` — the failure is in the
  -- innermost `bytes1 ","`, three `seqRight`s down.
  refine bind_fails_left _ (bind_fails_left _ ?_)
  refine bind_fails_right_of_pure (ws_run_id hs hb hle hnw) ?_
  refine bytes1_fails (lit := ",".toUTF8) hs hb hle ?_
  rw [show ",".toUTF8[0] = 0x2C from rfl]
  exact hcomma

/-- The same for object members. -/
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

/-- `Fails (arrayTail d)` at the closing bracket — the exact hypothesis
`runsUpTo_many` consumes. -/
theorem arrayTail_fails_at_rbracket (d : Nat) : Fails (arrayTail d) (ByteArray.mk #[0x5D]) := by
  intro c hs hle
  exact arrayTail_fails d hs Nat.zero_lt_one hle (by decide) (by decide)

/-- `Fails (memberTail d)` at the closing brace. -/
theorem memberTail_fails_at_rbrace (d : Nat) : Fails (memberTail d) (ByteArray.mk #[0x7D]) := by
  intro c hs hle
  exact memberTail_fails d hs Nat.zero_lt_one hle (by decide) (by decide)


/-! ## The non-empty array, parameterised on its elements

The general array case cannot be closed outright, and the obstacle is **not**
array machinery — it is a scalar base case. `Number.lean` proves
`runsBefore_number_exp_zero` only for `exponent = 0`; the fractional case is
open, blocked on core having no theory for `String.take`/`String.drop`. An
array may contain `Json.num ⟨15, 1⟩`, so no induction covering *every* `Json`
element can be established today.

What *can* be done, and is done here, is to prove the array reasoning
**parameterised on an element hypothesis**. `runs_parseArray_one` assumes only
that its element runs and that the element's first byte is neither whitespace
nor `]`, and derives that the whole array runs. The array layer is then
finished: when the number gap closes, these compose with no further array work.

The single-element case exercises every piece of the loop — the right `orElse`
branch, the head element, `many` returning empty, the terminator obligation and
the closing bracket — without the list induction the many-element case adds.

`HeadOk` below packages the two side conditions. They are not incidental: the
first is what makes `ws` consume nothing, the second is what makes the `]` fast
path *fail* so the element branch is reached. Every printed value satisfies
both, since the printer's output starts with `t`/`f`/`n`/`"`/`-`/digit/`[`/`{`. -/

/-- The printed form of a one-element array, as bytes: `[`, the element, `]`. -/
theorem printArr_one_bytes (part : String) :
    ("[" ++ String.intercalate "," [part] ++ "]").toUTF8
      = ByteArray.mk #[0x5B] ++ (part.toUTF8 ++ ByteArray.mk #[0x5D]) := by
  rw [String.intercalate_singleton]
  show ("[" ++ part ++ "]").toUTF8 = _
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append,
      ByteArray.append_assoc]
  rfl

/-- **A one-element array runs, given that its element does.**

The element hypothesis is a `RunsUpTo` with `]` as terminator, not a plain
`Runs`: an element may be a number, and `number` is greedy, so it has to know a
`]` follows rather than a digit. That threading is the whole reason
`RunsUpTo`/`RunsBefore` exist. -/
theorem runs_parseArray_one (d : Nat) (part : String) (j : Json)
    (helem : RunsUpTo (parseValue d) part.toUTF8 j (ByteArray.mk #[0x5D]))
    (hhead : HeadOk part.toUTF8 0x5D) :
    Runs (parseArray d) ("[" ++ String.intercalate "," [part] ++ "]").toUTF8
      (Json.arr #[j]) := by
  obtain ⟨hne, hnw, hnb⟩ := hhead
  have hbody : 0 < (part.toUTF8 ++ ByteArray.mk #[0x5D]).size := by
    rw [ByteArray.size_append]; omega
  have hbhead : (part.toUTF8 ++ ByteArray.mk #[0x5D])[0]'hbody = part.toUTF8[0]'hne :=
    head_of_append hne hbody
  refine runs_congr (printArr_one_bytes part).symm ?_
  rw [parseArray]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ())
    (bs1 := ByteArray.mk #[0x5B]) (bs2 := part.toUTF8 ++ ByteArray.mk #[0x5D]) ?_ ?_
  · -- `bytes1 "[" *>> ws`: the `ws` stops before the element's first byte.
    refine runsUpTo_congr (ba_append_empty _) ?_
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by decide)) ?_
    refine runs_ws_nil (bs := part.toUTF8 ++ ByteArray.mk #[0x5D]) hbody ?_
    rw [hbhead]; exact hnw
  · -- The `]` fast path fails (the element's first byte is not `]`), so the
    -- element branch runs.
    refine runs_orElse_right ?_ ?_
    · -- element, then `ws`, then `many` (empty), then `ws`, then `]`.
      refine runsUpTo_bind_terminator (bs1 := part.toUTF8)
        (bs2 := ByteArray.mk #[0x5D]) helem ?_
      -- `(ws *>> many (arrayTail d))` consumes nothing, then `ws`, then `]`.
      refine runs_congr (ba_empty_append _) ?_
      refine runsUpTo_bind_terminator (v := (#[] : Array Json)) (bs1 := ByteArray.empty)
        (bs2 := ByteArray.mk #[0x5D]) ?_ ?_
      · -- `ws *>> many (arrayTail d)` before `]`: both consume nothing.
        have hmany : RunsUpTo (Parser.many (arrayTail d)) ByteArray.empty
            (#[] : Array Json) (ByteArray.mk #[0x5D]) := by
          have h := runsUpTo_many (p := arrayTail d) [] (ByteArray.mk #[0x5D])
            (by simp) (by simp) (arrayTail_fails_at_rbracket d)
          simpa using h
        intro c hs hle
        have hws := runs_ws_nil (bs := ByteArray.mk #[0x5D]) Nat.zero_lt_one (by decide)
        have hsq : Sees c (ByteArray.empty ++ ByteArray.mk #[0x5D]) :=
          sees_congr (ba_empty_append _).symm (sees_congr (ba_empty_append _) hs)
        have hleq : c.pos + (ByteArray.empty ++ ByteArray.mk #[0x5D]).size
            ≤ c.input.size := by
          rw [ba_empty_append]; simpa [ba_empty_append] using hle
        rw [Parser.run_seqRight]
        rw [hws c hsq hleq]
        simp only []
        rw [show advCur c ByteArray.empty.size (by
              simp only [show ByteArray.empty.size = 0 from rfl]; omega) = c from
            cursor_ext rfl (by simp only [advCur_pos]; rfl)]
        rw [hmany c (sees_congr (by simp) hs) (by simpa using hle)]
        refine congrArg _ (cursor_ext rfl ?_)
        simp only [advCur_pos, show ByteArray.empty.size = 0 from rfl, Nat.add_zero]
      · -- `(ws *>> bytes1 "]") >>== pure`. The `ws` again only has a
        -- `RunsUpTo`, and the `]` it needs as terminator is the one the
        -- `bytes1` beside it consumes.
        have harr : (#[j] ++ #[] : Array Json) = #[j] := by simp
        rw [show (fun (_ : Unit) => Parser.pure (Json.arr (#[j] ++ #[])))
              = (fun (_ : Unit) => Parser.pure (Json.arr #[j])) from by rw [harr]]
        refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) (bs1 := ByteArray.mk #[0x5D])
          (bs2 := ByteArray.empty) ?_ (runs_pure _)
        -- `ws *>> bytes1 "]"` consumes just the `]`.
        refine runs_congr (ba_empty_append _) ?_
        refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
          (bs2 := ByteArray.mk #[0x5D])
          (runs_ws_nil (bs := ByteArray.mk #[0x5D]) Nat.zero_lt_one (by decide)) ?_
        exact runs_weaken (runs_bytes1 _ (by decide))
    · -- The fast path refuses: the element's first byte is not `]`.
      intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "]".toUTF8) hs hbody hle ?_
      rw [hbhead, show "]".toUTF8[0] = 0x5D from rfl]
      exact hnb



/-! ## Instantiating the one-element array

`runs_parseArray_one` takes an element hypothesis, so it is only worth as much
as the elements that can discharge it. These instantiate it at the literals,
showing the hypotheses are real rather than vacuous — and giving the first
round-trip theorems for a *container with contents*.

The `HeadOk` obligations are `decide`: `n`, `t` and `f` are neither whitespace
nor `]`. -/

/-- `HeadOk` for a literal's printed form. -/
theorem headOk_null : HeadOk "null".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide⟩

theorem headOk_true : HeadOk "true".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide⟩

theorem headOk_false : HeadOk "false".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide⟩

/-- **`parse` accepts `"[null]"` and returns the one-element array.** The first
round trip through a container that actually holds something. -/
theorem parse_print_arr_null (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1 + 1) <<* ws) "[null]"
      = .ok (Json.arr #[Json.null]) := by
  have hrun : Runs (parseValue (d + 1 + 1)) "[null]".toUTF8 (Json.arr #[Json.null]) := by
    have hpos : 0 < "[null]".toUTF8.size := by decide
    have h0 : "[null]".toUTF8[0]'hpos = 0x5B := ba_getElem_of_getElem? (by decide) hpos
    have harr : Runs (parseArray (d + 1)) "[null]".toUTF8 (Json.arr #[Json.null]) := by
      have := runs_parseArray_one (d + 1) "null" Json.null
        (runsUpTo_of_runs (runs_parseValue_null d) _) headOk_null
      exact runs_congr (by rfl) this
    rw [parseValue]
    refine runs_label _ ?_
    refine runs_orElse_right ?_ ?_
    · refine runs_orElse_right ?_ ?_
      · refine runs_orElse_right ?_ ?_
        · exact runs_orElse_left harr
        · intro c hs hle
          exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
            (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
            (by rw [h0]; decide)).2.2
      · intro c hs hle
        exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide)).2.1
    · intro c hs hle
      exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide)).1
  have hpos : 0 < "[null]".toUTF8.size := by decide
  refine parse_of_runs hrun hpos ?_
  rw [show "[null]".toUTF8[0]'hpos = 0x5B from ba_getElem_of_getElem? (by decide) hpos]
  decide

/-- The user-facing form, through the printer: `print? d (Json.arr #[Json.null])`
is `"[null]"`, so nothing is transcribed. -/
theorem parse_printD_arr_null :
    parse (printD (Json.arr #[Json.null])) = .ok (Json.arr #[Json.null]) :=
  parse_print_arr_null 510



/-! ## The bridge from `RunsBefore` to `RunsUpTo`

`runs_parseArray_one` wants its element as a `RunsUpTo … (ByteArray.mk #[0x5D])`;
the scalar cases supply `Runs` (literals, strings, empty containers) or
`RunsBefore … extendsNumber` (numbers). The first converts by
`runsUpTo_of_runs`. The second needs the observation that makes the whole array
case work:

> **inside an array an element is followed by `,` or `]`, and neither is in
> `extendsNumber`.**

So the greedy side condition is discharged *by the grammar itself* — the very
fact that makes JSON unambiguous is the fact that makes the round trip provable.
`runsUpTo_of_runsBefore` below is that step, stated once for any terminator
whose first byte the predicate rejects. -/

/-! ## The uniform value statement

The induction needs **one** statement covering every `Json` constructor, because
`parseValue` does not case-split on the value — it tries alternatives in order.
The five scalar cases supply two different shapes:

| case | what is proved | where |
|---|---|---|
| `null`, `bool` | `Runs` | `runs_parseValue_null/true/false` |
| `str` | `Runs` | `runs_parseValue_str` |
| `num` | `RunsBefore … extendsNumber` | `runsBefore_parseValue_number` |
| `arr #[]`, `obj ∅` | `Runs` | `runs_parseValue_emptyArr/emptyObj` |

`RunsBefore … extendsNumber` is the weaker of the two — `Runs` implies it by
`runsBefore_of_runs` — so it is the uniform form, and `ValueRuns` below names it.

The value recovered is related by `Equiv` rather than equality. For arrays of
scalars the two coincide, but an *object* is rebuilt by `foldl insert` into a
`TreeMap.Raw` whose internal shape depends on insertion order, so equality is
false there (606 counterexamples; see `Equiv.lean`). Stating the induction with
`Equiv` from the start is what lets the array and object cases share it.

**Reflexivity is not free.** `Equiv j j` for an arbitrary `Json` cannot be proved
by structural recursion — `Array.toList` and `TreeMap.Raw.toList` are not smaller
than the value holding them, which is the same wall that makes `print?` take a
fuel parameter. `Equiv.lean` proves it only in the form
`equiv_refl_of_print? : print? d j = some out → Equiv j j`, recursing on the
printer's budget instead. Every `ValueRuns` obligation arrives with exactly that
hypothesis in hand, so the two fit together. -/

/-- The uniform round-trip statement for one value: `parseValue d` consumes
exactly `out`, and returns something `Equiv` to `j`, provided the following byte
cannot extend a number.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ValueRuns (d : Nat) (j : Json) (out : String) : Prop :=
  ∃ j', RunsBefore (parseValue d) out.toUTF8 j' extendsNumber ∧ Equiv j' j

/-- A `Runs` gives a `ValueRuns`, with the value recovered on the nose.
Reflexivity comes from the printing witness, per the note above. -/
theorem valueRuns_of_runs {d e : Nat} {j : Json} {out s : String}
    (hp : print? e j = some s) (h : Runs (parseValue d) out.toUTF8 j) :
    ValueRuns d j out :=
  ⟨j, runsBefore_of_runs h, equiv_refl_of_print? e j s hp⟩

/-- And so does a `RunsBefore`. -/
theorem valueRuns_of_runsBefore {d e : Nat} {j : Json} {out s : String}
    (hp : print? e j = some s)
    (h : RunsBefore (parseValue d) out.toUTF8 j extendsNumber) : ValueRuns d j out :=
  ⟨j, h, equiv_refl_of_print? e j s hp⟩



/-! ## The scalar leaves

Each of the four non-recursive constructors, in `ValueRuns` form. These are the
base cases of the induction; the container cases will call back into it. -/

-- `print?` on a scalar is the printer applied directly: the equations
-- (`print?_null`, …, `print?_str`) are stated beside the printer, in
-- `Rfc8259/LeanJson.lean`.

/-- **Every scalar satisfies `ValueRuns`.** -/
theorem valueRuns_scalar (d : Nat) :
    (ValueRuns (d + 1) Json.null "null")
      ∧ (∀ b : Bool, ValueRuns (d + 1) (Json.bool b) (if b then "true" else "false"))
      ∧ (∀ n : JsonNumber, ValueRuns (d + 1) (Json.num n) (printNumber (.ofLean n)))
      ∧ (∀ s : String, ValueRuns (d + 1) (Json.str s) (printString s)) := by
  refine ⟨valueRuns_of_runs (print?_null d) (runs_parseValue_null d), ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact valueRuns_of_runs (print?_false d) (runs_parseValue_false d)
    · exact valueRuns_of_runs (print?_true d) (runs_parseValue_true d)
  · intro n
    exact valueRuns_of_runsBefore (print?_num d n) (runsBefore_parseValue_number d n)
  · intro s
    exact valueRuns_of_runs (print?_str d s) (runs_parseValue_str d s)



/-! ## `arrayTail` runs `","` followed by an element

The `many` loop's unit. `arrayTail d = ws *>> bytes1 "," *>> ws *>> parseValue d`,
so on `","++elem` the two `ws` consume nothing, the comma matches, and the
element runs. The element's `RunsBefore` side condition is discharged by the
terminator, exactly as in `runs_parseArray_one`. -/

/-- **`arrayTail` runs one comma-prefixed element.**

The parser is `((ws *>> bytes1 ",") *>> ws) *>> parseValue d`, left-associated.
Both `ws` consume nothing, but for *different* reasons and with different
terminators: the first stops at the `,`, the second at the element's first byte.
Threading those two terminators separately is the content of the proof, and the
second is why `runsUpTo_seqRight_upTo` above had to exist. -/
theorem runsUpTo_arrayTail (d : Nat) (part : String) (j : Json) (term : ByteArray)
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
  -- `(ws *>> bytes1 ",") *>> ws` consumes just the comma, carrying the element
  -- as the trailing `ws`'s terminator.
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C])
    (bs2 := ByteArray.empty) _ ?_ ?_
  · -- `ws *>> bytes1 ","`: the leading `ws` stops at the comma.
    refine runsUpTo_of_runs ?_ _
    refine runs_congr (ba_empty_append _) ?_
    refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
      (bs2 := ByteArray.mk #[0x2C])
      (runs_ws_nil (bs := ByteArray.mk #[0x2C]) Nat.zero_lt_one (by decide)) ?_
    exact runs_bytes1 _ (by decide)
  · -- The trailing `ws`, with the element (and whatever follows) as terminator.
    intro c hs hle
    refine runs_ws_nil (bs := part.toUTF8) hne hnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append, ba_empty_append] at hle ⊢
      omega


/-! ## `many` with suffix-sensitive parts

`runs_many` in `RoundTrip.lean` requires every part to be a plain `Runs`, i.e.
suffix-agnostic. **Array elements are not**, and the reason is the one that
recurs throughout this development: an element may be a number, and `number` is
greedy, so `arrayTail` on `",1"` cannot promise to stop after two bytes — over
the input `",12"` it consumes three and returns `12`. `Runs (arrayTail d)` is
false for exactly the reason `Runs number` is false.

But each part *is* followed by something known: the next part, or the
terminator. So each part needs its own terminator, and the natural statement
threads them: part `i`'s terminator is `concat (parts after i) ++ term`.

`runsUpTo_many'` below is that generalisation, proved by the same induction as
`runs_many` with the terminator recomputed at each step. It subsumes
`runsUpTo_many` (take every part suffix-agnostic), and it is what the general
array case actually needs. -/

/-- The bytes remaining after the first `n` parts, plus the terminator. -/
def restBytes (parts : List (ByteArray × Json)) (term : ByteArray) : ByteArray :=
  baConcat (parts.map (·.1)) ++ term

@[simp] theorem restBytes_nil (term : ByteArray) : restBytes [] term = term := by
  simp only [restBytes, List.map_nil, baConcat_nil]
  exact ba_empty_append term

@[simp] theorem restBytes_cons (q : ByteArray × Json) (parts : List (ByteArray × Json))
    (term : ByteArray) :
    restBytes (q :: parts) term = q.1 ++ restBytes parts term := by
  simp only [restBytes, List.map_cons, baConcat_cons, ByteArray.append_assoc]

/-- `many` with per-part terminators, in `RunsUpTo` form: `ContainerRT`'s
polymorphic `runsUpTo_many''` at `Json`. -/
theorem runsUpTo_many' {p : Parser true Json} (parts : List (ByteArray × Json))
    (term : ByteArray)
    (hruns : ∀ i : Nat, ∀ h : i < parts.length,
      RunsUpTo p (parts[i]'h).1 (parts[i]'h).2 (restBytes (parts.drop (i + 1)) term))
    (hpos : ∀ q ∈ parts, 0 < q.1.size) (hfail : Fails p term) :
    RunsUpTo (Parser.many p) (baConcat (parts.map (·.1)))
      (parts.map (·.2)).toArray term :=
  runsUpTo_many'' parts term hruns hpos hfail


/-! ## The element list, as `many`'s parts

`runsUpTo_many` wants a `List (ByteArray × α)` — one `(bytes, value)` pair per
iteration. For an array's tail those pairs are `((","++part).toUTF8, value)`,
per `intercalate_cons`. `tailUnits` builds them, and the three lemmas after it
supply `runsUpTo_many`'s three hypotheses.

Cut out as standalone lemmas taking the list as a parameter, because
`induction` inside the main proof would not generalise the `elems.toList`
occurrences in the hypotheses — the trap `equivList_refl_of_mapM` in
`Equiv.lean` documents. -/

/-- One `many` iteration per tail element: its bytes are `","` plus the printed
element, and its value is the element. -/
def tailUnits (l : List (String × Json)) : List (ByteArray × Json) :=
  l.map (fun p => (("," ++ p.1).toUTF8, p.2))

@[simp] theorem tailUnits_nil : tailUnits [] = [] := (rfl)

@[simp] theorem tailUnits_cons (p : String × Json) (l : List (String × Json)) :
    tailUnits (p :: l) = (("," ++ p.1).toUTF8, p.2) :: tailUnits l := (rfl)

/-- Every tail unit runs, given that every element does. -/
theorem runs_tailUnits (d : Nat) (term : ByteArray) (hterm : 0 < term.size)
    (hbad : extendsNumber (term[0]'hterm) = false) :
    ∀ (l : List (String × Json)),
      (∀ p ∈ l, RunsBefore (parseValue d) p.1.toUTF8 p.2 extendsNumber) →
      (∀ p ∈ l, HeadOk p.1.toUTF8 (term[0]'hterm)) →
      ∀ q ∈ tailUnits l, RunsUpTo (arrayTail d) q.1 q.2 term := by
  intro l hruns hheads q hq
  simp only [tailUnits, List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact runsUpTo_arrayTail d p.1 p.2 term hterm hbad (hruns p hp) (hheads p hp)

/-- The indexed form `runsUpTo_many'` wants: unit `i` runs with everything
after it as its terminator.

The terminator for unit `i` is `restBytes (drop (i+1)) term`, whose first byte
is `,` (if more units follow) or the loop terminator's first byte (if not).
Both are supplied by the caller as `hrest`, because which one it is depends on
the position — and that dependence is exactly what makes a *uniform* `Runs`
statement about `many` impossible for greedy parts. -/
theorem runsUpTo_tailUnits (d : Nat) (term : ByteArray)
    (l : List (String × Json))
    (hruns : ∀ p ∈ l, RunsBefore (parseValue d) p.1.toUTF8 p.2 extendsNumber)
    (hrest : ∀ i : Nat, ∀ h : i < (tailUnits l).length,
      ∃ hp : 0 < (restBytes ((tailUnits l).drop (i + 1)) term).size,
        extendsNumber ((restBytes ((tailUnits l).drop (i + 1)) term)[0]'hp) = false
        ∧ HeadOk (l[i]'(by simpa [tailUnits] using h)).1.toUTF8
            ((restBytes ((tailUnits l).drop (i + 1)) term)[0]'hp)) :
    ∀ i : Nat, ∀ h : i < (tailUnits l).length,
      RunsUpTo (arrayTail d) ((tailUnits l)[i]'h).1 ((tailUnits l)[i]'h).2
        (restBytes ((tailUnits l).drop (i + 1)) term) := by
  intro i h
  obtain ⟨hp, hbad, hok⟩ := hrest i h
  have hli : i < l.length := by simpa [tailUnits] using h
  have hidx : (tailUnits l)[i]'h = (("," ++ (l[i]'hli).1).toUTF8, (l[i]'hli).2) := by
    simp only [tailUnits, List.getElem_map]
  rw [hidx]
  exact runsUpTo_arrayTail d (l[i]'hli).1 (l[i]'hli).2 _ hp hbad
    (hruns _ (List.getElem_mem hli)) hok

/-- Every tail unit is nonempty: it starts with a comma. -/
theorem tailUnits_pos (l : List (String × Json)) :
    ∀ q ∈ tailUnits l, 0 < q.1.size := by
  intro q hq
  simp only [tailUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp only [comma_part_bytes, ByteArray.size_append,
    show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
  omega

/-- The bytes the tail units consume: `String.join` of the comma-prefixed
parts, which is exactly what `intercalate_cons` leaves after the head. -/
theorem baConcat_tailUnits (l : List (String × Json)) :
    baConcat ((tailUnits l).map (·.1))
      = (String.join (l.map (fun p => "," ++ p.1))).toUTF8 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [tailUnits_cons, List.map_cons, baConcat_cons, ih]
    rw [join_cons]
    exact String.toByteArray_append.symm

/-- And the values they return, in order. -/
theorem values_tailUnits (l : List (String × Json)) :
    (tailUnits l).map (·.2) = l.map (·.2) := by
  simp only [tailUnits, List.map_map]
  rfl




/-! ## The head byte of what follows a tail unit

`runsUpTo_many'` gives unit `i` the terminator `restBytes (drop (i+1)) term`.
Its first byte is the first byte of unit `i+1` when one exists, and the first
byte of `term` when it does not. Every tail unit begins with `,`, so the
disjunction is always "`,` or the terminator's head" — and both are needed to
be non-whitespace and non-number-extending, which `,` and `]` both are. -/

/-- The first byte of `restBytes parts term`: the first byte of the first part
when there is one (and it is nonempty), else the first byte of `term`.

The nonemptiness hypothesis is not a restriction — `runsUpTo_many'` already
demands every part be nonempty, for the same reason `manyAux` does: a zero-width
part would not make the loop progress. -/
theorem restBytes_head? (parts : List (ByteArray × Json)) (term : ByteArray)
    (hpos : ∀ q ∈ parts, 0 < q.1.size) :
    (restBytes parts term)[0]?
      = (match parts with
         | [] => term[0]?
         | q :: _ => q.1[0]?) := by
  cases parts with
  | nil => simp only [restBytes_nil]
  | cons q t =>
    simp only [restBytes_cons]
    exact ba_getElem?_append_left _ _ 0 (hpos q (by simp))

/-- Every tail unit begins with a comma. -/
theorem tailUnits_head? (l : List (String × Json)) :
    ∀ q ∈ tailUnits l, q.1[0]? = some 0x2C := by
  intro q hq
  simp only [tailUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  rw [comma_part_bytes]
  exact ba_getElem?_append_left _ _ 0 (by decide)

/-! ## The general non-empty array

Everything meets here. `parseArray d` on `"[" ++ intercalate "," (part::parts) ++ "]"`:

* `bytes1 "["` matches, and the following `ws` stops at the head element;
* the `]` fast path is refused (the head element's first byte is not `]`);
* `parseValue d` runs the head, its greedy side condition discharged by the byte
  that follows — `,` when the tail is non-empty, `]` when it is empty, and
  **neither is in `extendsNumber`**. That is the grammar's own unambiguity doing
  the work;
* `many (arrayTail d)` runs the tail units, stopping at `]` by
  `arrayTail_fails_at_rbracket`;
* `ws` then `bytes1 "]"` close it.

`runs_parseArray_one` is the special case with an empty tail. -/

/-- **The general non-empty array runs.**

Stated over a list of `(printedElement, value)` pairs rather than an
`Array Json`, so the list induction inside `runsUpTo_many` has something to
recurse on. The caller supplies the pairs from `elems.toList.mapM (print? d)`. -/
theorem runs_parseArray_cons (d : Nat) (part : String) (j : Json)
    (tail : List (String × Json))
    (hhead : RunsBefore (parseValue d) part.toUTF8 j extendsNumber)
    (hheadOk : ElemHead part.toUTF8 0x5D)
    (htails : ∀ p ∈ tail, RunsBefore (parseValue d) p.1.toUTF8 p.2 extendsNumber)
    (htailOks : ∀ p ∈ tail, ElemHead p.1.toUTF8 0x5D) :
    Runs (parseArray d)
      ("[" ++ String.intercalate "," (part :: tail.map (·.1)) ++ "]").toUTF8
      (Json.arr (#[j] ++ (tail.map (·.2)).toArray)) := by
  obtain ⟨hne, hnw, hnb, _⟩ := hheadOk
  have hrb : (ByteArray.mk #[0x5D] : ByteArray)[0] = 0x5D := rfl
  -- The bytes after the head, and their first byte.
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
  -- The tail's bytes, and the `many` step.
  have htbytes : baConcat ((tailUnits tail).map (·.1))
      = (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8 := by
    rw [baConcat_tailUnits tail]
    simp only [List.map_map]
    rfl
  -- Unit `i`'s terminator is everything after it: the next unit if there is one,
  -- else the `]`.  Its first byte is therefore `,` or `]` -- and neither is
  -- whitespace, neither extends a number, and neither can be an element's own
  -- first byte.  That triple is exactly what `runsUpTo_arrayTail` consumes, and
  -- it is the grammar's unambiguity doing the work.
  have hrest : ∀ i : Nat, ∀ h : i < (tailUnits tail).length,
      ∃ hp : 0 < (restBytes ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D])).size,
        extendsNumber ((restBytes ((tailUnits tail).drop (i + 1))
          (ByteArray.mk #[0x5D]))[0]'hp) = false
        ∧ HeadOk (tail[i]'(by simpa [tailUnits] using h)).1.toUTF8
            ((restBytes ((tailUnits tail).drop (i + 1))
              (ByteArray.mk #[0x5D]))[0]'hp) := by
    intro i h
    have hli : i < tail.length := by simpa [tailUnits] using h
    have hdrop_pos : ∀ q ∈ (tailUnits tail).drop (i + 1), 0 < q.1.size :=
      fun q hq => tailUnits_pos tail q (List.mem_of_mem_drop hq)
    have hhd : (restBytes ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D]))[0]?
        = some 0x2C
        ∨ (restBytes ((tailUnits tail).drop (i + 1)) (ByteArray.mk #[0x5D]))[0]?
        = some 0x5D := by
      rw [restBytes_head? _ _ hdrop_pos]
      cases hdl : (tailUnits tail).drop (i + 1) with
      | nil => exact Or.inr rfl
      | cons q t =>
        refine Or.inl (tailUnits_head? tail q ?_)
        have hmem : q ∈ (tailUnits tail).drop (i + 1) := by rw [hdl]; simp
        exact List.mem_of_mem_drop hmem
    have hp : 0 < (restBytes ((tailUnits tail).drop (i + 1))
        (ByteArray.mk #[0x5D])).size := by
      rcases Nat.lt_or_ge 0 (restBytes ((tailUnits tail).drop (i + 1))
        (ByteArray.mk #[0x5D])).size with hx | hx
      · exact hx
      · exfalso
        have hnone : (restBytes ((tailUnits tail).drop (i + 1))
            (ByteArray.mk #[0x5D]))[0]? = none := by
          have hsz : (restBytes ((tailUnits tail).drop (i + 1))
              (ByteArray.mk #[0x5D])).size = 0 := by omega
          simp [hsz]
        rcases hhd with hc | hc <;> rw [hnone] at hc <;> simp at hc
    have hb : (restBytes ((tailUnits tail).drop (i + 1))
          (ByteArray.mk #[0x5D]))[0]'hp = 0x2C
        ∨ (restBytes ((tailUnits tail).drop (i + 1))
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
    have h := runsUpTo_many' (p := arrayTail d) (tailUnits tail) (ByteArray.mk #[0x5D])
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
  · -- `bytes1 "[" *>> ws`: the `ws` stops at the head element.
    refine runsUpTo_congr (ba_append_empty _) ?_
    refine runsUpTo_seqRight _ (runs_bytes1 _ (by decide)) ?_
    intro c hs hle
    refine runs_ws_nil (bs := part.toUTF8) hne hnw c ?_ ?_
    · exact sees_prefix (sees_congr (ba_empty_append _) hs)
    · simp only [ByteArray.size_append,
        show (ByteArray.mk #[0x5D] : ByteArray).size = 1 from rfl,
        ba_empty_append] at hle
      simp only [ba_empty_append]
      omega
  · -- The `]` fast path is refused, so the element branch runs.
    refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator (bs1 := part.toUTF8)
        (bs2 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8
          ++ ByteArray.mk #[0x5D])
        (runsUpTo_of_runsBefore hafter hafterBad hhead) ?_
      refine runsUpTo_bind_terminator (v := (tail.map (·.2)).toArray)
        (bs1 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8)
        (bs2 := ByteArray.mk #[0x5D]) ?_ ?_
      · -- `ws` consumes nothing (next byte is `,` or `]`), then the loop runs.
        refine runsUpTo_congr (ba_empty_append _) ?_
        refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.empty)
          (bs2 := (String.join ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8)
          _ ?_ hmany
        -- The `ws`'s own terminator is the loop's bytes followed by `]`, whose
        -- first byte is `,` or `]` -- named once as `hafterNw`.
        intro c hs hle
        refine runs_ws_nil (bs := (String.join
          ((tail.map (·.1)).map (fun y => "," ++ y))).toUTF8 ++ ByteArray.mk #[0x5D])
          hafter hafterNw c ?_ ?_
        · exact sees_congr (ba_empty_append _) hs
        · simp only [ba_empty_append] at hle
          exact hle
      · -- `(ws *>> bytes1 "]") >>== pure`.
        refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) (bs1 := ByteArray.mk #[0x5D])
          (bs2 := ByteArray.empty) ?_ (runs_pure _)
        refine runs_congr (ba_empty_append _) ?_
        refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
          (bs2 := ByteArray.mk #[0x5D])
          (runs_ws_nil (bs := ByteArray.mk #[0x5D]) Nat.zero_lt_one (by decide)) ?_
        exact runs_weaken (runs_bytes1 _ (by decide))
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "]".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · rw [ByteArray.getElem_append_left hne, show "]".toUTF8[0] = 0x5D from rfl]
        exact hnb



/-! ## Instantiating the general case

`runs_parseArray_cons` takes element hypotheses, so it is worth exactly as much
as the elements that can discharge them. Now that every scalar leaf is closed —
literals, strings and **numbers, fractional ones included** — those hypotheses
are dischargeable for any array of scalars.

`ElemHead` for each is `decide` once the printed form's first byte is named. -/

/-- `ElemHead` for the literals. -/
theorem elemHead_null : ElemHead "null".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem elemHead_true : ElemHead "true".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem elemHead_false : ElemHead "false".toUTF8 0x5D :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **A two-element array of literals round-trips.** The first theorem in this
development about a container with more than one element — it exercises the
`many` loop with a genuine iteration, the per-part terminators, and
`intercalate_cons`'s non-uniform decomposition. -/
theorem runs_parseArray_null_true (d : Nat) :
    Runs (parseArray (d + 1)) "[null,true]".toUTF8
      (Json.arr #[Json.null, Json.bool true]) := by
  have h := runs_parseArray_cons (d + 1) "null" Json.null [("true", Json.bool true)]
    (runsBefore_of_runs (runs_parseValue_null d)) elemHead_null
    (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact runsBefore_of_runs (runs_parseValue_true d))
    (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact elemHead_true)
  exact runs_congr (by rfl) h

/-- **`parse` accepts `"[null,true]"`.** -/
theorem parse_print_arr_null_true (d : Nat) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1 + 1) <<* ws) "[null,true]"
      = .ok (Json.arr #[Json.null, Json.bool true]) := by
  have hpos : 0 < "[null,true]".toUTF8.size := by decide
  have h0 : "[null,true]".toUTF8[0]'hpos = 0x5B := ba_getElem_of_getElem? (by decide) hpos
  have hrun : Runs (parseValue (d + 1 + 1)) "[null,true]".toUTF8
      (Json.arr #[Json.null, Json.bool true]) := by
    rw [parseValue]
    refine runs_label _ ?_
    refine runs_orElse_right ?_ ?_
    · refine runs_orElse_right ?_ ?_
      · refine runs_orElse_right ?_ ?_
        · exact runs_orElse_left (runs_parseArray_null_true d)
        · intro c hs hle
          exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
            (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
            (by rw [h0]; decide)).2.2
      · intro c hs hle
        exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
          (by rw [h0]; decide)).2.1
    · intro c hs hle
      exact (scalars_fail hs hpos hle (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide) (by rw [h0]; decide) (by rw [h0]; decide)
        (by rw [h0]; decide)).1
  refine parse_of_runs hrun hpos ?_
  rw [h0]; decide

/-- The user-facing form, through the printer. -/
theorem parse_printD_arr_null_true :
    parse (printD (Json.arr #[Json.null, Json.bool true]))
      = .ok (Json.arr #[Json.null, Json.bool true]) :=
  parse_print_arr_null_true 510


/-! ## Stated, not proved

Following this package's standing rule, a theorem that is not proved is written
out as a **comment**, never asserted with `sorry`. Nothing above depends on
anything below.

### What changed

An earlier draft of this file recorded the general array case as blocked on a
*scalar base case* — `printNumber` with a non-zero exponent, which
`Number.lean` had left open. **That blocker is gone**: `runsBefore_number`
covers every `JsonNumber`, so every leaf is available and the array reasoning
composes as it was designed to. `runs_parseArray_cons` is the result, and
`parse_printD_arr_null_true` instantiates it at a genuine two-element array.

Worth recording, because it nearly cost this file its main theorem: the
"core has no `String.take`/`String.drop` theory" diagnosis that justified the
block was a **bad search**. The lemmas are in
`Init/Data/String/Lemmas/TakeDrop.lean`, not `Init/Data/String/TakeDrop.lean`.
Before concluding that core lacks something, check the `Lemmas/` sibling
directory.

### `Json.arr` to a part list — CLOSED

This section used to record the step from `runs_parseArray_cons`'s pair list to
`Array Json` as the remaining gap. It is closed:
`runsBefore_parseValue_noObj` proves the round trip for **every object-free
value**, by induction on the printer's budget, with `parse_printD_noObj` lifting
it to `parse`. `zipParts` and its four lemmas are the bridge, and
`elemHead_of_print?` discharges the per-element obligation from `print?` alone.

One thing was found to be false on the way and is worth recording, because it is
the kind of mistake that typechecks for a while before it does not. The first
attempt gave the induction hypothesis as

```lean
ih : ∀ (j : Json) (s : String), print? d j = some s → RunsBefore …
```

— unrestricted in `j`. That is *stronger* than what the induction can supply,
and using it means the array case never has to show its elements are elements of
the array. The repair is to restrict `ih` to `∀ j ∈ elems.toList`, which then
forces `zipParts_mem` to carry membership alongside the print witness. The
unrestricted form is not provable, and a proof that appeared to need
`x ∈ l` from `print? d x = some s` alone would have been proving a false lemma.

### Objects

`parseObject` mirrors `parseArray`, with `member` in place of `parseValue` and
`memberTail_fails_at_rbrace` (proved above) as the terminator. The extra work is
the `foldl insert` rebuild: the parser inserts left-to-right into a
`TreeMap.Raw`, and the resulting tree **shape** differs from the original's, so
the object case is `Equiv` rather than equality. That is the whole reason
`Equiv` exists — see `Equiv.lean` for the 606 counterexamples and the smallest
one at key-set size 4. `EquivPairs` is the relation the rebuild has to be shown
to respect, and `ValueRuns` is already stated with `Equiv` so that the object
case can share it.

Not attempted here. The empty object is proved (`parse_printD_emptyObj`), and
`member`/`memberTail` differ from `parseValue`/`arrayTail` only by the
`jsonString *>> ":" *>>` prefix, so `runsUpTo_arrayTail`'s proof is the
template.
-/

/-! ## Axioms

The axiom audit is done by a tool outside this package that computes each
declaration's axioms from the bodies. The `#print axioms` lines that stood here
went when this file became a `module`: inside a module they read Lean's
exported axiom summary, a cache that can under-report (Lean 4.33's
`exportedAxiomsExt` is inexact on cyclic dependencies, so an imported
theorem's `#print axioms` can say it uses none). -/

/-! ## `ElemHead` for every printed value

The general array case needs `ElemHead` per element, and the elements are not
literals — they are whatever the printer emitted. So the obligation has to be
discharged from `print?` alone, for every constructor.

The fact is simple and entirely about the printer: **every printed JSON value
begins with one of `t f n " - 0-9 [ {`**, and none of those is whitespace, `]`,
`}` or `,`. That is the grammar being prefix-unambiguous, which is exactly the
property that makes `parseValue`'s `orElse` chain deterministic — so it is
fitting that the same fact is what makes the round trip provable.

Proved by cases on the constructor, with `print?`'s equations naming the output
in each. The container cases need only that `[` and `{` are the first bytes,
which is `rfl`. -/

/-- The first byte of a printed value, as an `Option`. Stated with `getElem?`
so it survives the rewrites; `ba_getElem_of_getElem?` converts at the leaves. -/
theorem print?_head? : ∀ (d : Nat) (j : Json) (out : String), print? d j = some out →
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
      have hpos := printNumber_size_pos (.ofLean m)
      rcases printNumber_head (.ofLean m) hpos with hz | hd
      · exact ⟨0x2D, by rw [← Option.some.inj h, ← hz]; simp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · exact ⟨(printNumber (.ofLean m)).toUTF8[0]'hpos, by rw [← Option.some.inj h]; simp,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd)))))⟩
    | .arr elems =>
      rw [print?] at h
      cases hm : elems.toList.mapM (print? n) with
      | none => rw [hm] at h; simp at h
      | some parts =>
        rw [hm] at h
        refine ⟨0x5B, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
        have hout : out = "[" ++ String.intercalate "," parts ++ "]" :=
          (Option.some.inj (by simpa using h)).symm
        rw [hout]
        rw [show ("[" ++ String.intercalate "," parts ++ "]").toUTF8
              = ("[" ++ String.intercalate "," parts).toUTF8 ++ "]".toUTF8 from
            String.toByteArray_append]
        rw [ba_getElem?_append_left _ _ 0 (by
              rw [show ("[" ++ String.intercalate "," parts).toUTF8
                    = "[".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
                  String.toByteArray_append, ByteArray.size_append,
                  show "[".toUTF8.size = 1 from rfl]
              omega)]
        rw [show ("[" ++ String.intercalate "," parts).toUTF8
              = "[".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
            String.toByteArray_append]
        rw [ba_getElem?_append_left _ _ 0 (by decide)]
        rfl
    | .obj kvs =>
      rw [print?] at h
      cases hm : kvs.toList.mapM
          (fun kv => do let v ← print? n kv.2; some (printString kv.1 ++ ":" ++ v)) with
      | none => rw [hm] at h; simp at h
      | some parts =>
        rw [hm] at h
        refine ⟨0x7B, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩
        have hout : out = "{" ++ String.intercalate "," parts ++ "}" :=
          (Option.some.inj (by simpa using h)).symm
        rw [hout]
        rw [show ("{" ++ String.intercalate "," parts ++ "}").toUTF8
              = ("{" ++ String.intercalate "," parts).toUTF8 ++ "}".toUTF8 from
            String.toByteArray_append]
        rw [ba_getElem?_append_left _ _ 0 (by
              rw [show ("{" ++ String.intercalate "," parts).toUTF8
                    = "{".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
                  String.toByteArray_append, ByteArray.size_append,
                  show "{".toUTF8.size = 1 from rfl]
              omega)]
        rw [show ("{" ++ String.intercalate "," parts).toUTF8
              = "{".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
            String.toByteArray_append]
        rw [ba_getElem?_append_left _ _ 0 (by decide)]
        rfl


/-- A printed value's output is nonempty — it has a first byte. -/
theorem print?_size_pos {d : Nat} {j : Json} {out : String} (h : print? d j = some out) :
    0 < out.toUTF8.size := by
  obtain ⟨b, hb, _⟩ := print?_head? d j out h
  rcases Nat.lt_or_ge 0 out.toUTF8.size with hlt | hle
  · exact hlt
  · exfalso
    have hn : out.toUTF8[0]? = none :=
      (getElem?_eq_none_iff out.toUTF8 0).mpr (Nat.not_lt.mpr (by omega))
    rw [hn] at hb
    simp at hb

/-- **`ElemHead` for every printed value**, at either closing delimiter.

This is the obligation the general container case carries per element, and it
holds for every `Json` the printer accepts — which is the grammar's
prefix-unambiguity, the same property that makes `parseValue`'s `orElse` chain
deterministic. A fitting place for the round trip to bottom out. -/
theorem elemHead_of_print? {d : Nat} {j : Json} {out : String} (h : print? d j = some out)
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


/-! ## The outer induction: from `Array Json` to the pair list

`runs_parseArray_cons` consumes a `List (String × Json)` of
(printedElement, value) pairs, each carrying a `RunsBefore` and an `ElemHead`.
`print?` supplies `elems.toList.mapM (print? d) = some parts` — a list of
*strings*, with no round-trip facts attached. This section bridges the two.

The bridge is a list-level lemma, cut out as its own declaration rather than
done inline. That is not stylistic: `induction elems.toList` inside the main
proof cannot generalise the `elems.toList` occurrences in the hypothesis, which
is the same trap `equivList_refl_of_mapM` in `Equiv.lean` was cut out to avoid.

The lemma takes the per-element round-trip fact as a hypothesis — the induction
hypothesis of the outer recursion on the printer's budget — and returns the pair
list `runs_parseArray_cons` wants, plus the two facts about it that theorem
needs. -/

/-- The pair list built from a value list and its printed parts. -/
def zipParts : List Json → List String → List (String × Json)
  | _, [] => []
  | [], _ => []
  | j :: js, p :: ps => (p, j) :: zipParts js ps

@[simp] theorem zipParts_nil_right (l : List Json) : zipParts l [] = [] := by
  cases l <;> rfl

@[simp] theorem zipParts_cons (j : Json) (js : List Json) (p : String) (ps : List String) :
    zipParts (j :: js) (p :: ps) = (p, j) :: zipParts js ps := (rfl)

/-- The printed strings of the pair list are the parts, when the lists match up.
`mapM` guarantees they do — it fails unless every element printed. -/
theorem zipParts_fst : ∀ (l : List Json) (ps : List String),
    l.length = ps.length → (zipParts l ps).map (·.1) = ps
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | j :: js, p :: ps, h => by
    simp only [zipParts_cons, List.map_cons]
    rw [zipParts_fst js ps (by simpa using h)]

/-- And the values are the original list. -/
theorem zipParts_snd : ∀ (l : List Json) (ps : List String),
    l.length = ps.length → (zipParts l ps).map (·.2) = l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | j :: js, p :: ps, h => by
    simp only [zipParts_cons, List.map_cons]
    rw [zipParts_snd js ps (by simpa using h)]

/-- Every pair in the zip is an element **of the original list** paired with its
own printed form. The membership half matters: the outer induction's hypothesis
is about elements of the array, so it cannot be applied without it. -/
theorem zipParts_mem : ∀ (l : List Json) (ps : List String) (d : Nat),
    l.mapM (print? d) = some ps →
    ∀ q ∈ zipParts l ps, print? d q.2 = some q.1 ∧ q.2 ∈ l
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
        simp only [zipParts_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨hj, by simp⟩
        · obtain ⟨h1, h2⟩ := zipParts_mem js rest d hjs q hq
          exact ⟨h1, by simp [h2]⟩

/-! ## The array case of the outer induction

Everything meets here. Given `print? (d+1) (Json.arr elems) = some out`:

* `print_arr_parts` (`Theory.lean`) says `out = "[" ++ intercalate "," parts ++ "]"`
  with `parts` from `elems.toList.mapM (print? d)`;
* `zipParts` turns `elems.toList` and `parts` into the pair list
  `runs_parseArray_cons` consumes, with `zipParts_fst`/`zipParts_snd` saying its
  two projections are the parts and the values;
* `zipParts_mem` gives a per-element `print?` witness, which the induction
  hypothesis turns into a `RunsBefore`;
* `elemHead_of_print?` gives the `ElemHead` for each — the obligation that used
  to be the sticking point, now discharged from `print?` alone.

The result is stated with `Runs` rather than `ValueRuns` for arrays of values
whose round trip is on the nose. That is honest for arrays: `Equiv` is only
needed once an *object* is involved, and an array of scalars is recovered
exactly. The `Equiv` form follows immediately. -/

/-- Printing an array names its parts. `print_arr_parts` read backwards, which
is the direction the induction needs. -/
theorem arr_parts_of_print? {d : Nat} {elems : Array Json} {out : String}
    (h : print? (d + 1) (Json.arr elems) = some out) :
    ∃ parts, elems.toList.mapM (print? d) = some parts
      ∧ out = "[" ++ String.intercalate "," parts ++ "]" := by
  rw [print?] at h
  cases hm : elems.toList.mapM (print? d) with
  | none => rw [hm] at h; simp at h
  | some parts =>
    rw [hm] at h
    exact ⟨parts, rfl, (Option.some.inj (by simpa using h)).symm⟩

/-- **The array case, given the induction hypothesis.**

`ih` is the outer recursion's hypothesis: every value printable at budget `d`
round-trips. From it, every element of the array round-trips, and
`runs_parseArray_cons` assembles them. -/
theorem runs_parseArray_of_ih (d : Nat) (elems : Array Json) (parts : List String)
    (hm : elems.toList.mapM (print? d) = some parts)
    (ih : ∀ j ∈ elems.toList, ∀ (s : String), print? d j = some s →
            RunsBefore (parseValue d) s.toUTF8 j extendsNumber)
    (hne : elems.toList ≠ []) :
    Runs (parseArray d) ("[" ++ String.intercalate "," parts ++ "]").toUTF8
      (Json.arr elems) := by
  have hlen : elems.toList.length = parts.length := mapM_length (print? d) _ _ hm
  -- Split off the head; `mapM` guarantees `parts` is nonempty too.
  match hl : elems.toList, hp : parts with
  | [], _ => exact absurd hl hne
  | _ :: _, [] =>
    exfalso
    rw [hl] at hlen
    simp at hlen
  | j :: js, p :: ps =>
    have hz := zipParts_mem elems.toList (p :: ps) d hm
    rw [hl] at hz
    have hlen' : (j :: js).length = (p :: ps).length := by rw [← hl]; exact hlen
    have hfst : (zipParts (j :: js) (p :: ps)).map (·.1) = p :: ps :=
      zipParts_fst _ _ hlen'
    have hsnd : (zipParts (j :: js) (p :: ps)).map (·.2) = j :: js :=
      zipParts_snd _ _ hlen'
    -- The head pair is `(p, j)`; the tail is `zipParts js ps`.
    have hcons := runs_parseArray_cons d p j (zipParts js ps)
      (ih j (by rw [hl]; exact (hz (p, j) (by simp)).2) p (hz (p, j) (by simp)).1)
      (elemHead_of_print? (hz (p, j) (by simp)).1 0x5D (Or.inl rfl))
      (fun q hq => ih q.2 (by rw [hl]; exact (hz q (by simp [hq])).2) q.1
        (hz q (by simp [hq])).1)
      (fun q hq => elemHead_of_print? (hz q (by simp [hq])).1 0x5D (Or.inl rfl))
    -- Rewrite the parts and the value into the shapes the statement wants.
    have hparts : p :: (zipParts js ps).map (·.1) = p :: ps := by
      simpa using hfst
    have hvals : (#[j] ++ ((zipParts js ps).map (·.2)).toArray : Array Json) = elems := by
      have : ((zipParts js ps).map (·.2)) = js := by simpa using hsnd
      rw [this]
      refine Array.ext' ?_
      simp only [Array.toList_append, List.singleton_append]
      simp [hl]
    rw [hparts] at hcons
    rw [hvals] at hcons
    exact hcons


/-! ## The array law, closed

The induction on the printer's budget, with the array case supplied by
`runs_parseArray_of_ih` and the scalar cases by `valueRuns_scalar`'s components.

**Objects are the one case not covered**, and the statement says so rather than
hiding it: the hypothesis is `NoObj j`, a decidable predicate ruling them out.
That is deliberate. An object's recovered value is `Equiv` to the original but
not equal (606 counterexamples; `Equiv.lean`), so admitting objects would force
the whole induction into `Equiv` — which is correct, and is what the eventual
uniform statement must do, but it is a different theorem and it is not proved
here. Stating the array law with an honest exclusion is better than stating a
weaker `Equiv` version that hides which cases are actually done. -/

/-- No `Json.obj` anywhere in the value, to the depth the printer reaches.
Structural on the budget, mirroring `print?` and `fitsDepth`.
`@[expose]`d: a decidable specification — theorems are stated through it,
so its body is its meaning. -/
@[expose] def NoObj : Nat → Json → Bool
  | 0, _ => false
  | _ + 1, .null | _ + 1, .bool _ | _ + 1, .num _ | _ + 1, .str _ => true
  | d + 1, .arr elems => elems.toList.all (NoObj d)
  | _ + 1, .obj _ => false

/-- Every element of an object-free array is object-free. -/
theorem noObj_elem {d : Nat} {elems : Array Json} (h : NoObj (d + 1) (Json.arr elems) = true) :
    ∀ j ∈ elems.toList, NoObj d j = true := by
  simp only [NoObj, List.all_eq_true] at h
  exact h

/-- **The round-trip law for every object-free value.**

By induction on the printer's budget. The scalar cases are `valueRuns_scalar`'s
components; the array case is `runs_parseArray_of_ih` for a non-empty array and
`runs_parseValue_emptyArr` for an empty one; objects are excluded by hypothesis.

The recovered value is equal **on the nose** — no `Equiv` is needed, because
`Equiv` exists only for the `TreeMap.Raw` shape gap and there is no object
here. -/
theorem runsBefore_parseValue_noObj : ∀ (d : Nat) (j : Json) (out : String),
    NoObj d j = true → print? d j = some out →
    RunsBefore (parseValue d) out.toUTF8 j extendsNumber := by
  intro d
  induction d with
  | zero => intro j out h _; simp [NoObj] at h
  | succ n ih =>
    intro j out hno hp
    match j with
    | .null =>
      rw [print?_null] at hp
      rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_null n)
    | .bool true =>
      rw [print?_true] at hp
      rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_true n)
    | .bool false =>
      rw [print?_false] at hp
      rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_false n)
    | .num m =>
      rw [print?_num] at hp
      rw [← Option.some.inj hp]
      exact runsBefore_parseValue_number n m
    | .str s =>
      rw [print?_str] at hp
      rw [← Option.some.inj hp]
      exact runsBefore_of_runs (runs_parseValue_str n s)
    | .obj _ => simp [NoObj] at hno
    | .arr elems =>
      obtain ⟨parts, hm, hout⟩ := arr_parts_of_print? hp
      subst hout
      by_cases hnil : elems.toList = []
      · -- Empty array: `mapM` over the empty list gives `[]`.
        have hp0 : parts = [] := by
          rw [hnil] at hm
          simpa using hm.symm
        have helems : elems = #[] := Array.ext' (by rw [hnil])
        subst hp0
        subst helems
        exact runsBefore_of_runs
          (runs_congr (by rfl) (runs_parseValue_emptyArr n))
      · -- Non-empty: the array case of the induction.
        have harr := runs_parseArray_of_ih n elems parts hm
          (fun x hx s hs => ih x s (noObj_elem hno x hx) hs) hnil
        rw [parseValue]
        refine runsBefore_label _ ?_
        refine runsBefore_orElse_right ?_ ?_
        · refine runsBefore_orElse_right ?_ ?_
          · refine runsBefore_orElse_right ?_ ?_
            · exact runsBefore_orElse_left (runsBefore_of_runs harr)
            · intro c hs hle
              exact map_fails _ (number_fails hs (arrHead_size_pos parts) hle
                (by rw [arrHead_is_lbracket parts]; decide)
                (by rw [arrHead_is_lbracket parts]; decide))
          · intro c hs hle
            exact map_fails _ (jsonString_fails hs (arrHead_size_pos parts) hle
              (by rw [arrHead_is_lbracket parts]; decide))
        · intro c hs hle
          exact literal_fails hs (arrHead_size_pos parts) hle
            (by rw [arrHead_is_lbracket parts]; decide)
            (by rw [arrHead_is_lbracket parts]; decide)
            (by rw [arrHead_is_lbracket parts]; decide)


/-! ## The top level

`parse_of_runsBefore` (in `Integer.lean`) discharges the greedy side condition
against `parse`'s own end-of-input requirement, so the law reaches `parse` with
no residual hypothesis beyond `NoObj`. -/

/-- Every printed value's first byte is not whitespace — `parse`'s leading `ws`
therefore consumes nothing. A corollary of `print?_head?`. -/
theorem print?_head_not_ws {d : Nat} {j : Json} {out : String} (h : print? d j = some out) :
    isWs (out.toUTF8[0]'(print?_size_pos h)) = false := by
  obtain ⟨b, hb, hcases⟩ := print?_head? d j out h
  rw [ba_getElem_of_getElem? hb (print?_size_pos h)]
  exact (elemHead_of_head hcases).1

/-- **The round-trip law at the top level, for every object-free value.**

For every `Json` containing no object, `parse` accepts the printer's output and
returns the value **exactly** — propositional equality, not `Equiv`. -/
theorem parse_print_noObj (d : Nat) (j : Json) (out : String)
    (hno : NoObj (d + 1) j = true) (hp : print? (d + 1) j = some out) :
    Parser.parseCompleteStr (ws *>> parseValue (d + 1) <<* ws) out = .ok j :=
  parse_of_runsBefore (runsBefore_parseValue_noObj (d + 1) j out hno hp)
    (print?_size_pos hp) (print?_head_not_ws hp)

/-- The user-facing form, at the default depth. -/
theorem parse_printD_noObj (j : Json) (out : String)
    (hno : NoObj defaultMaxDepth j = true) (hp : print j = some out) :
    parse out = .ok j :=
  parse_print_noObj 511 j out hno hp

/-! ### Worked instances

Each is the general theorem at a concrete value. Both obligations are
mechanical: `NoObj` by `decide`, and `print (…) = some (printD …)` by `rfl`,
since `print?` reduces (it is structural on the budget; the parser, being
well-founded, reduces only under `decide +kernel` — `KernelChecked.lean`). They are here to show the
hypotheses are dischargeable in practice, not merely satisfiable in principle. -/

/-- An array of one of each scalar, including an escaped string and a
fractional number. -/
theorem parse_printD_arr_scalars :
    parse (printD (Json.arr #[Json.null, Json.bool true, Json.num ⟨15, 1⟩,
      Json.str "a\"b"])) = .ok (Json.arr #[Json.null, Json.bool true,
      Json.num ⟨15, 1⟩, Json.str "a\"b"]) :=
  parse_printD_noObj _ _ (by decide) rfl

/-- A nested array, including an empty one. -/
theorem parse_printD_arr_nested :
    parse (printD (Json.arr #[Json.arr #[Json.null], Json.arr #[]]))
      = .ok (Json.arr #[Json.arr #[Json.null], Json.arr #[]]) :=
  parse_printD_noObj _ _ (by decide) rfl

end Rfc8259
