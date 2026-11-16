-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.StringRT
import Rfc8259.RoundTrip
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
public import Parse.RoundTrip.Greedy
public import Parse.Core
public import Rfc8259.Lexical
public import Parse.RoundTrip
import Parse.Laws
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.RoundTrip
import all Rfc8259.StringRT

public section

/-!
# The round-trip calculus for containers — value-type-agnostic

The `Runs`/`RunsUpTo`/`RunsBefore` lemmas that delimited sequences need — `[`
and `{`, the `,`-prefixed tails a `many` loop reads, `:` between a member's name
and value, the terminator obligation a greedy element imposes on what follows —
**stated over parsers and bytes, not over a value type**. Moved here on
2026-11-11 out of `Array.lean`, `Object.lean` and `Integer.lean`,
where they sat beside the `Lean.Json` group's container lemmas, so that
`ValueRoundTrip.lean` (the `JsonValue` round trip) uses them without importing
the `Lean.Json` view. Each lemma is unchanged, under its old name; `Array`,
`Object` and `Integer` import this module.

Nothing here names `Lean.Json`, `JsonValue` or `ListJson`, and this module
imports no `Lean*` module.
-/

namespace Rfc8259
open Parse

open Parse Parse.Parser

/-- `label` preserves `RunsBefore` — it only rewrites the expectation of a
failure. Belongs next to `runsBefore_map` in `Number.lean`. -/
theorem runsBefore_label {α : Type} {b : Bool} {p : Parser b α} {bs v bad} (s : String)
    (h : RunsBefore p bs v bad) : RunsBefore (Parser.label p s) bs v bad := by
  intro c hs hle hb
  exact Parser.run_label_of_ok (h c hs hle hb)

/-- `jsonString` fails when the first byte is not `"`. Its opening delimiter is
wrapped in a `cast` and a `seqRight`, so the failure has to be pushed out
through both. -/
theorem jsonString_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hne : bs[0] ≠ 0x22) :
    ∃ e, jsonString.run c = .err e := by
  refine cast_fails _ (bind_seqRight_fails ?_)
  refine bytes1_fails (lit := "\"".toUTF8) hs hb hle ?_
  rw [show "\"".toUTF8[0] = 0x22 from rfl]
  exact hne

/-! ## `RunsUpTo` plumbing

Three small laws used throughout. `runsUpTo_seqRight_upTo` is the one that is
not in `RoundTrip.lean`: `runsUpTo_seqRight` there requires its LEFT component
to be suffix-agnostic, and several parsers here are not. `arrayTail` is the
example -- its left component `(ws *>> bytes1 ",") *>> ws` ends in a `ws` whose
terminator is the element, which lives in the right component. -/

theorem runsUpTo_congr {α : Type} {b : Bool} {p : Parser b α} {bs bs' : ByteArray} {v term}
    (h : bs = bs') (hp : RunsUpTo p bs v term) : RunsUpTo p bs' v term := by
  subst h; exact hp


/-- `cast` is the identity on `run`, so it preserves `RunsUpTo`. -/
theorem runsUpTo_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {bs v term}
    (h : b1 = b2) (hp : RunsUpTo p bs v term) : RunsUpTo (Parser.cast h p) bs v term := hp


/-- **`seqRight` with a suffix-sensitive left component.**

`runsUpTo_seqRight` requires its left component to be a plain `Runs`, i.e.
suffix-agnostic. `arrayTail` breaks that: its left component
`(ws *>> bytes1 ",") *>> ws` ends in a `ws` whose terminator is the *element*,
which lives in the right component. So the left component is only a `RunsUpTo`,
and the terminator has to be threaded one level further out.

This is the composition law for that shape: the left component may carry `bs2`
as its own terminator, and the right component supplies it. -/
theorem runsUpTo_seqRight_upTo {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {q : Parser b2 β} {bs1 bs2 : ByteArray} {v : α} {w : β} (term : ByteArray)
    (hp : RunsUpTo p bs1 v (bs2 ++ term)) (hq : RunsUpTo q bs2 w term) :
    RunsUpTo (Parser.seqRight p q) (bs1 ++ bs2) w term := by
  intro c hs hle
  rw [ByteArray.size_append, ByteArray.size_append] at hle
  have hlb : c.pos + bs1.size ≤ c.input.size := by omega
  have hassoc : Sees c (bs1 ++ (bs2 ++ term)) :=
    sees_congr (ByteArray.append_assoc (a := bs1) (b := bs2) (c := term)) hs
  have hle1 : c.pos + (bs1 ++ (bs2 ++ term)).size ≤ c.input.size := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  rw [Parser.run_seqRight]
  rw [hp c hassoc hle1]
  simp only []
  have hs2 : Sees (advCur c bs1.size hlb) (bs2 ++ term) :=
    sees_suffix (a := bs1) (b := bs2 ++ term) hassoc
      (by rw [ByteArray.size_append, ByteArray.size_append]; omega)
  have hle2 : (advCur c bs1.size hlb).pos + (bs2 ++ term).size
      ≤ (advCur c bs1.size hlb).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append]; omega
  rw [hq _ hs2 hle2]
  refine congrArg _ (cursor_ext rfl ?_)
  simp only [advCur_pos, ByteArray.size_append]
  omega


/-! ## `number` refuses a byte that cannot start a number

`number`'s first component is `optional (satisfy (· == 0x2D))`, which **never
fails** — `optional` turns a failure into `none` without consuming. So the
refusal comes entirely from `intDigits`, the second component, and has to be
pushed out through the `bind` that joins them.

`intDigits` is `orElse (satisfy (· == 0x30)) (cast (satisfy isDigit1to9 >>== …))`,
so both of *its* alternatives must fail: the byte is neither `0` nor a nonzero
digit. -/

/-- `intDigits` fails when the cursor's next byte is not a digit. -/
theorem intDigits_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hd : isDigit bs[0] = false) :
    ∃ e, intDigits.run c = .err e := by
  -- `isDigit` is `0x30 ≤ b && b ≤ 0x39`, so failing it rules out both branches.
  have h0 : (bs[0] == 0x30) = false := by
    refine beq_eq_false_iff_ne.mpr (fun hc => ?_)
    rw [hc] at hd
    exact absurd hd (by decide)
  have h9 : isDigit1to9 bs[0] = false := by
    simp only [isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
      UInt8.le_iff_toNat_le] at hd
    simp only [isDigit1to9, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
      UInt8.le_iff_toNat_le]
    rw [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl] at hd
    rw [show (0x31 : UInt8).toNat = 49 from rfl, show (0x39 : UInt8).toNat = 57 from rfl]
    omega
  refine orElse_fails (map_fails _ (satisfy_fails hs hb hle h0)) ?_
  exact cast_fails _ (bind_fails_left _ (satisfy_fails hs hb hle h9))

/-- `optional p` succeeds with `none`, consuming nothing, when `p` fails.
The run-level statement `number_fails` needs — `optional` never fails, so a
refusal inside a bind whose left component is an `optional` has to come from
the right component, and getting there means knowing the cursor is unmoved. -/
theorem optional_none_run {α : Type} {b : Bool} {p : Parser b α} {c : Cursor}
    (h : ∃ e, p.run c = .err e) : (Parser.optional p).run c = .ok none c := by
  obtain ⟨e, he⟩ := h
  rw [Parser.run_optional]
  rw [he]

/-- `bind` fails when its left component succeeds without moving and the
continuation fails there. The companion of `bind_fails_left` for the case where
the left component *cannot* fail. -/
theorem bind_fails_right_of_pure {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {f : α → Parser b2 β} {c : Cursor} {a : α}
    (hp : p.run c = .ok a c) (hf : ∃ e, (f a).run c = .err e) :
    ∃ e, (Parser.bind p f).run c = .err e := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_⟩
  rw [Parser.run_bind]
  rw [hp]
  exact he

/-- **`number` fails when the cursor's next byte is neither `-` nor a digit.**
The refusal is `intDigits`', pushed out through the `optional` that precedes
it — `optional` never fails, so it cannot be the source. -/
theorem number_fails {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hm : bs[0] ≠ 0x2D)
    (hd : isDigit bs[0] = false) : ∃ e, number.run c = .err e := by
  have hminus : (bs[0] == (0x2D : UInt8)) = false := beq_eq_false_iff_ne.mpr hm
  have hopt : (Parser.optional (Parser.satisfy (· == 0x2D) "'-'")).run c = .ok none c :=
    optional_none_run (satisfy_fails hs hb hle hminus)
  refine cast_fails _ (bind_fails_right_of_pure hopt ?_)
  exact bind_fails_left _ (intDigits_fails hs hb hle hd)

/-- The two-byte printed form of an empty array, as bytes. -/
theorem emptyArr_bytes : "[]".toUTF8 = ByteArray.mk #[0x5B] ++ ByteArray.mk #[0x5D] :=
  ByteArray.ext (by decide)

/-- The two-byte printed form of an empty object, as bytes. -/
theorem emptyObj_bytes : "{}".toUTF8 = ByteArray.mk #[0x7B] ++ ByteArray.mk #[0x7D] :=
  ByteArray.ext (by decide)


/-- `bytes1 "[" *>> ws` consumes just the `[`: `*>>` is left-associative, so
this pair is the left component of the outer `seqRight`, and the `ws` in it
needs the *following* byte as its terminator. -/
theorem runs_open_ws {open_ close_ : UInt8} (hnw : isWs close_ = false)
    (lit : ByteArray) (hlit : lit = ByteArray.mk #[open_]) (h0 : 0 < lit.size) :
    RunsUpTo (Parser.seqRight (Parser.bytes1 lit h0) ws) (ByteArray.mk #[open_]) ()
      (ByteArray.mk #[close_]) := by
  subst hlit
  refine runsUpTo_congr (ba_append_empty _) ?_
  refine runsUpTo_seqRight _ (runs_bytes1 _ h0) ?_
  refine runs_ws_nil (bs := ByteArray.mk #[close_]) Nat.zero_lt_one ?_
  rw [show (ByteArray.mk #[close_])[0] = close_ from rfl]
  exact hnw

/-! ## The shape of `String.intercalate`

The general array case turns on one structural fact, and getting it right is
most of the work of stating that case correctly.

`parseArray` does **not** treat the elements uniformly. It parses the *first*
element on its own, then loops `many (arrayTail d)` where
`arrayTail d = ws *>> bytes1 "," *>> ws *>> parseValue d` — so each later
element arrives with its **preceding comma attached**. Measured, not assumed:
running `arrayTail` on `",true]"` consumes 5 bytes (`,true`) and stops at `]`.

So the printed body `String.intercalate "," parts` must decompose as

```
head ++ (","  ++ e₁) ++ (","  ++ e₂) ++ …
```

and *not* as a uniform list of parts separated by commas. `intercalate_cons`
below is that decomposition. `String.intercalate` is defined with an
accumulator (`go`), so its cons equation is not `rfl` and has to be proved by
generalising the accumulator — the same shape as `join_cons` in `StringRT.lean`.
-/

/-- **The decomposition `parseArray` needs**: the first part stands alone, and
every later part arrives with its separator attached.

Proved from core's `intercalate_cons_cons` rather than by unfolding
`String.intercalate.go`, which is private and inaccessible from here. -/
theorem intercalate_cons (sep x : String) (xs : List String) :
    String.intercalate sep (x :: xs)
      = x ++ String.join (xs.map (fun y => sep ++ y)) := by
  induction xs generalizing x with
  | nil => simp
  | cons y t ih =>
    rw [String.intercalate_cons_cons, ih y]
    simp [String.append_assoc]


/-- `skipMany`'s worker leaves the cursor alone before a non-whitespace byte,
as a `run`-level fact. The `Fails` proofs need to know where `bytes1 ","` is
attempted, which `runs_ws_nil` (a `RunsUpTo`) does not directly say. -/
theorem ws_run_id {bs : ByteArray} {c : Cursor} (hs : Sees c bs) (hb : 0 < bs.size)
    (hle : c.pos + bs.size ≤ c.input.size) (hnw : isWs bs[0] = false) :
    ws.run c = .ok () c := by
  obtain ⟨_, he⟩ := satisfy_fails (e := "whitespace") hs hb hle hnw
  rw [ws, Parser.run_skipMany_of_err he]

/-- The element's first byte is neither whitespace (so `ws` stops) nor the
closing delimiter (so the empty-container fast path is refused).
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def HeadOk (bs : ByteArray) (close_ : UInt8) : Prop :=
  ∃ h : 0 < bs.size, isWs (bs[0]'h) = false ∧ (bs[0]'h) ≠ close_

/-- **The element-head condition the general case needs.**

`HeadOk bs close_` says the element's first byte is neither whitespace nor the
closing delimiter. Inside a *multi*-element array a third byte matters: the
element must not begin with `,` either, because a tail unit's terminator is the
next unit, and every tail unit begins with `,`. If an element could start with a
comma the `ws` before it would still stop correctly, but the element's own
greedy side condition would be about the wrong byte.

Every printed value satisfies this: the printer's output starts with
`t`/`f`/`n`/`"`/`-`/digit/`[`/`{`, and `,` is none of them.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ElemHead (bs : ByteArray) (close_ : UInt8) : Prop :=
  ∃ h : 0 < bs.size,
    isWs (bs[0]'h) = false ∧ (bs[0]'h) ≠ close_ ∧ (bs[0]'h) ≠ 0x2C

/-- An `ElemHead` is a `HeadOk`. -/
theorem headOk_of_elemHead {bs : ByteArray} {close_ : UInt8} (h : ElemHead bs close_) :
    HeadOk bs close_ := by
  obtain ⟨h1, h2, h3, _⟩ := h
  exact ⟨h1, h2, h3⟩

/-- `Sees` a nonempty prefix gives the first byte of the whole. -/
theorem head_of_append {a b : ByteArray} (h : 0 < a.size)
    (hab : 0 < (a ++ b).size) : (a ++ b)[0]'hab = a[0]'h :=
  ByteArray.getElem_append_left h

/-- **`RunsBefore` becomes `RunsUpTo` when the terminator's first byte is
rejected by the side condition.** The step that lets a greedy parser sit inside
a container: the container's own delimiter is the evidence the parser needs. -/
theorem runsUpTo_of_runsBefore {α : Type} {b : Bool} {p : Parser b α} {bs v}
    {bad : UInt8 → Bool} {term : ByteArray} (hterm : 0 < term.size)
    (hbad : bad (term[0]'hterm) = false) (h : RunsBefore p bs v bad) :
    RunsUpTo p bs v term := by
  intro c hs hle
  rw [ByteArray.size_append] at hle
  refine h c (sees_prefix hs) (by omega) ?_
  intro x hx
  -- The byte just past `bs` is `term[0]`, because the cursor sees `bs ++ term`.
  have hidx : c.input[c.pos + bs.size]? = term[0]? := by
    have hsee := hs bs.size (by rw [ByteArray.size_append]; omega)
    rw [hsee, show bs.size = bs.size + 0 from rfl,
        ba_getElem?_append_right bs term 0 hterm]
  rw [hidx, show term[0]? = some (term[0]'hterm) by simp [hterm]] at hx
  rw [← Option.some.inj hx]
  exact hbad



/-- The bytes of `"," ++ part`. -/
theorem comma_part_bytes (part : String) :
    ("," ++ part).toUTF8 = ByteArray.mk #[0x2C] ++ part.toUTF8 := by
  rw [String.toUTF8, String.toByteArray_append]
  rfl

/-- The printed form of a non-empty array, as bytes, split the way the parser
consumes it: `[`, head, the comma-prefixed tail, `]`. -/
theorem printArr_cons_bytes (part : String) (parts : List String) :
    ("[" ++ String.intercalate "," (part :: parts) ++ "]").toUTF8
      = ByteArray.mk #[0x5B]
        ++ (part.toUTF8
            ++ ((String.join (parts.map (fun y => "," ++ y))).toUTF8
                ++ ByteArray.mk #[0x5D])) := by
  rw [intercalate_cons]
  show ("[" ++ (part ++ String.join (parts.map (fun y => "," ++ y))) ++ "]").toUTF8 = _
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append,
      String.toByteArray_append, ByteArray.append_assoc, ByteArray.append_assoc]
  rfl

/-- The first byte after the head element: `,` if the tail is non-empty, `]` if
it is empty. Both are needed twice — once to discharge the head's greedy side
condition, once to stop the `ws` before the loop — so it is extracted.

Stated with `getElem?` rather than `getElem`: rewriting the byte array under a
proof-carrying index makes the motive ill-typed, which is the trap this whole
development uses `getElem?` to avoid. -/
theorem tail_head_byte? (parts : List String) :
    ((String.join (parts.map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x5D])[0]? = some 0x2C
    ∨ ((String.join (parts.map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x5D])[0]? = some 0x5D := by
  cases parts with
  | nil =>
    right
    simp only [List.map_nil]
    rfl
  | cons p t =>
    left
    have hcb : (String.join ((p :: t).map (fun y => "," ++ y))).toUTF8
        = ByteArray.mk #[0x2C]
          ++ (p.toUTF8 ++ (String.join (t.map (fun y => "," ++ y))).toUTF8) := by
      simp only [List.map_cons]
      rw [join_cons]
      show (("," ++ p) ++ String.join (t.map (fun y => "," ++ y))).toByteArray = _
      rw [String.toByteArray_append,
          show ("," ++ p).toByteArray = ByteArray.mk #[0x2C] ++ p.toUTF8 from
            comma_part_bytes p,
          ByteArray.append_assoc]
      rfl
    have hsz : 0 < (String.join ((p :: t).map (fun y => "," ++ y))).toUTF8.size := by
      rw [hcb, ByteArray.size_append,
          show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
      omega
    rw [ba_getElem?_append_left _ _ 0 hsz, hcb,
        ba_getElem?_append_left _ _ 0 (by decide)]
    rfl

/-- The eight possible first bytes are none of whitespace, `]`, `}` or `,`.
Finite, so `decide` settles it once the byte is bounded — except for the digit
case, which is a range and needs the `Nat` view. -/
theorem elemHead_of_head {b : UInt8}
    (h : b = 0x74 ∨ b = 0x66 ∨ b = 0x6E ∨ b = 0x22 ∨ b = 0x2D ∨ isDigit b = true
      ∨ b = 0x5B ∨ b = 0x7B) :
    isWs b = false ∧ b ≠ 0x5D ∧ b ≠ 0x7D ∧ b ≠ 0x2C := by
  rcases h with rfl | rfl | rfl | rfl | rfl | hd | rfl | rfl
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · -- The digit range, via `Nat`.
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
    rw [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl] at hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨fun hc => ?_, fun hc => ?_⟩, fun hc => ?_⟩, fun hc => ?_⟩
      · rw [hc, show (0x20 : UInt8).toNat = 32 from rfl] at hd; omega
      · rw [hc, show (0x09 : UInt8).toNat = 9 from rfl] at hd; omega
      · rw [hc, show (0x0A : UInt8).toNat = 10 from rfl] at hd; omega
      · rw [hc, show (0x0D : UInt8).toNat = 13 from rfl] at hd; omega
    · intro hc; rw [hc, show (0x5D : UInt8).toNat = 93 from rfl] at hd; omega
    · intro hc; rw [hc, show (0x7D : UInt8).toNat = 125 from rfl] at hd; omega
    · intro hc; rw [hc, show (0x2C : UInt8).toNat = 44 from rfl] at hd; omega
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-- `mapM` over `Option` preserves length. -/
theorem mapM_length : ∀ {α β : Type} (f : α → Option β) (l : List α) (r : List β),
    l.mapM f = some r → l.length = r.length
  | _, _, _, [], r, h => by
    simp at h
    subst h
    rfl
  | _, _, f, a :: t, r, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hft : t.mapM f with
      | none => rw [hft] at h; simp at h
      | some rs =>
        rw [hft] at h
        simp at h
        subst h
        simp only [List.length_cons]
        rw [mapM_length f t rs hft]


/-- The printed form of a non-empty array is nonempty. -/
theorem arrHead_size_pos (parts : List String) :
    0 < ("[" ++ String.intercalate "," parts ++ "]").toUTF8.size := by
  rw [show ("[" ++ String.intercalate "," parts ++ "]").toUTF8
        = ("[" ++ String.intercalate "," parts).toUTF8 ++ "]".toUTF8 from
      String.toByteArray_append,
      show ("[" ++ String.intercalate "," parts).toUTF8
        = "[".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
      String.toByteArray_append,
      ByteArray.size_append, ByteArray.size_append,
      show "[".toUTF8.size = 1 from rfl]
  omega

/-- And it begins with `[`. -/
theorem arrHead_is_lbracket (parts : List String) :
    ("[" ++ String.intercalate "," parts ++ "]").toUTF8[0]'(arrHead_size_pos parts) = 0x5B := by
  refine ba_getElem_of_getElem? ?_ (arrHead_size_pos parts)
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

/-! ## A missing composition law

`RoundTrip.lean` has `runsUpTo_bind_terminator` (a `RunsUpTo` left component
discharged against a `Runs` right one) and `Array.lean` has
`runsUpTo_seqRight_upTo` (a `seqRight` whose left component is suffix-sensitive).
Neither covers `member`'s shape: a **`bind`** whose left component is
suffix-agnostic (`jsonString`, which binds the key) and whose right component is
suffix-sensitive and carries the terminator outward.

`arrayTail` never needed this because its element parser is a `seqRight` — the
value is not bound to a name. `member` binds both the key and the value, so it
is the first parser here that needs a genuine dependent `bind` in `RunsUpTo`
form. -/

/-- **`bind` with a suffix-agnostic left component and a terminator-carrying
right one.** The `RunsUpTo` counterpart of `runs_bind`. -/
theorem runsUpTo_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {f : α → Parser b2 β} {bs1 bs2 : ByteArray} {v : α} {w : β} {term : ByteArray}
    (hp : Runs p bs1 v) (hf : RunsUpTo (f v) bs2 w term) :
    RunsUpTo (Parser.bind p f) (bs1 ++ bs2) w term := by
  intro c hs hle
  rw [ByteArray.size_append, ByteArray.size_append] at hle
  have hle1 : c.pos + bs1.size ≤ c.input.size := by omega
  have hassoc : Sees c (bs1 ++ (bs2 ++ term)) :=
    sees_congr (ByteArray.append_assoc (a := bs1) (b := bs2) (c := term)) hs
  rw [Parser.run_bind]
  rw [hp c (sees_prefix hassoc) hle1]
  simp only []
  have hs2 : Sees (advCur c bs1.size hle1) (bs2 ++ term) :=
    sees_suffix (a := bs1) (b := bs2 ++ term) hassoc
      (by rw [ByteArray.size_append, ByteArray.size_append]; omega)
  have hle2 : (advCur c bs1.size hle1).pos + (bs2 ++ term).size
      ≤ (advCur c bs1.size hle1).input.size := by
    simp only [advCur_pos, advCur_input, ByteArray.size_append]; omega
  rw [hf _ hs2 hle2]
  refine congrArg _ (cursor_ext rfl ?_)
  simp only [advCur_pos, ByteArray.size_append]
  omega

/-- **`bind` with a terminator-carrying left component and a non-consuming
right one.** The other half `member` needs.

`runsUpTo_bind_terminator` discharges the terminator against the right
component, producing a `Runs`. Here the right component is `pure (k, v)`, which
consumes nothing and so cannot discharge anything — the terminator has to pass
straight through, and the result stays a `RunsUpTo`. -/
theorem runsUpTo_bind_pure {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {f : α → Parser b2 β} {bs : ByteArray} {v : α} {w : β} {term : ByteArray}
    (hp : RunsUpTo p bs v term) (hf : ∀ c, (f v).run c = .ok w c) :
    RunsUpTo (Parser.bind p f) bs w term := by
  intro c hs hle
  rw [Parser.run_bind_of_ok (hp c hs hle), hf]

/-- The bytes of a printed member: the key's quoted form, a colon, the value. -/
theorem member_bytes (k : String) (v : String) :
    (printString k ++ ":" ++ v).toUTF8
      = (printString k).toUTF8 ++ (ByteArray.mk #[0x3A] ++ v.toUTF8) := by
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append,
      ByteArray.append_assoc]
  rfl

/-- A printed member is nonempty and starts with `"`. Both facts follow from the
key's printed form, since the member is `printString k ++ ":" ++ v`. -/
theorem printedMember_head (k v : String) :
    (printString k ++ ":" ++ v).toUTF8[0]? = some 0x22 := by
  rw [member_bytes k v]
  exact (ba_getElem?_append_left _ _ 0 (printString_size_pos k)).trans (printString_head k)

theorem printedMember_size_pos (k v : String) :
    0 < (printString k ++ ":" ++ v).toUTF8.size := by
  rw [member_bytes k v, ByteArray.size_append]
  have := printString_size_pos k
  omega

/-- `HeadOk` for a printed member, at either closing delimiter. `"` is neither
whitespace nor a delimiter nor a comma. -/
theorem headOk_printedMember (k v : String) (close_ : UInt8)
    (hne : (0x22 : UInt8) ≠ close_) :
    HeadOk (printString k ++ ":" ++ v).toUTF8 close_ := by
  refine ⟨printedMember_size_pos k v, ?_, ?_⟩ <;>
    rw [ba_getElem_of_getElem? (printedMember_head k v) (printedMember_size_pos k v)]
  · decide
  · exact hne

/-! ## `many'`, polymorphically

`runsUpTo_many'` and `restBytes` in `Array.lean` are specialised to
`Parser true Json`. That specialisation is incidental — nothing in either proof
uses anything about `Json` — but object members are `String × Json`, so the
specialised versions do not apply.

Rather than duplicate the proof, the polymorphic statements are proved here by
the same induction. When these files are next tidied, `Array.lean`'s versions
should be **replaced** by these and its `restBytes` by `restBytes'`; the `Json`
instances then follow by instantiation. Recorded rather than done, because
`Array.lean` is off-limits to this file.

`baConcat` is already polymorphic-enough (it only touches `.1`), so only the
`many` laws need restating. -/

/-- `restBytes`, polymorphic in the value type. -/
def restBytes' {α : Type} (parts : List (ByteArray × α)) (term : ByteArray) : ByteArray :=
  baConcat (parts.map (·.1)) ++ term

@[simp] theorem restBytes'_nil {α : Type} (term : ByteArray) :
    restBytes' ([] : List (ByteArray × α)) term = term := by
  simp only [restBytes', List.map_nil, baConcat_nil]
  exact ba_empty_append term

@[simp] theorem restBytes'_cons {α : Type} (q : ByteArray × α)
    (parts : List (ByteArray × α)) (term : ByteArray) :
    restBytes' (q :: parts) term = q.1 ++ restBytes' parts term := by
  simp only [restBytes', List.map_cons, baConcat_cons, ByteArray.append_assoc]

/-- The first byte of `restBytes' parts term`, as in `restBytes_head?`. -/
theorem restBytes'_head? {α : Type} (parts : List (ByteArray × α)) (term : ByteArray)
    (hpos : ∀ q ∈ parts, 0 < q.1.size) :
    (restBytes' parts term)[0]?
      = (match parts with
         | [] => term[0]?
         | q :: _ => q.1[0]?) := by
  cases parts with
  | nil => simp only [restBytes'_nil]
  | cons q t =>
    simp only [restBytes'_cons]
    exact ba_getElem?_append_left _ _ 0 (hpos q (by simp))

/-- **`many` with per-part terminators**, polymorphic. Each part is a
`RunsUpTo` whose terminator is everything that follows it — the remaining parts
and then the loop's own terminator, which `p` refuses. Proved through
`Parse.Laws` (`run_many_of_ok`, `run_many_of_err`), by induction on the parts. -/
theorem runsUpTo_many'' {α : Type} {p : Parser true α} :
    ∀ (parts : List (ByteArray × α)) (term : ByteArray),
      (∀ i : Nat, ∀ h : i < parts.length,
        RunsUpTo p (parts[i]'h).1 (parts[i]'h).2 (restBytes' (parts.drop (i + 1)) term)) →
      (∀ q ∈ parts, 0 < q.1.size) → Fails p term →
      RunsUpTo (Parser.many p) (baConcat (parts.map (·.1))) (parts.map (·.2)).toArray term := by
  intro parts
  induction parts with
  | nil =>
    intro term _ _ hfail c hs hle
    have hs' : Sees c (restBytes' ([] : List (ByteArray × α)) term) := hs
    have hle' : c.pos + (restBytes' ([] : List (ByteArray × α)) term).size ≤ c.input.size := hle
    rw [restBytes'_nil] at hs' hle'
    obtain ⟨e, he⟩ := hfail c hs' hle'
    rw [Parser.run_many_of_err he]
    exact congrArg _ (cursor_ext rfl (by simp [advCur_pos]))
  | cons q rest ih =>
    intro term hruns hpos hfail c hs hle
    have hq : RunsUpTo p q.1 q.2 (restBytes' rest term) := by
      have := hruns 0 (by simp)
      simpa using this
    have hs' : Sees c (restBytes' (q :: rest) term) := hs
    have hle' : c.pos + (restBytes' (q :: rest) term).size ≤ c.input.size := hle
    rw [restBytes'_cons] at hs' hle'
    have hqpos : 0 < q.1.size := hpos q (by simp)
    have hleq : c.pos + q.1.size ≤ c.input.size := by
      rw [ByteArray.size_append] at hle'; omega
    have hlt : (advCur c q.1.size hleq).remaining < c.remaining := by
      simp only [Cursor.remaining, advCur_pos, advCur_input]
      have := c.hle
      omega
    have hs2 : Sees (advCur c q.1.size hleq) (restBytes' rest term) :=
      sees_suffix hs' (by rw [ByteArray.size_append] at hle' ⊢; omega)
    have hle2 : (advCur c q.1.size hleq).pos + (restBytes' rest term).size
        ≤ (advCur c q.1.size hleq).input.size := by
      simp only [advCur_pos, advCur_input]
      rw [ByteArray.size_append] at hle'
      omega
    have ih' := ih term (fun i hi => by
          have := hruns (i + 1) (by simp only [List.length_cons]; omega)
          simpa using this)
        (fun x hx => hpos x (by simp [hx])) hfail (advCur c q.1.size hleq) hs2 hle2
    rw [Parser.run_many_of_ok (hq c hs' hle') hlt ih']
    congr 1
    · simp
    · refine cursor_ext rfl ?_
      simp only [advCur_pos, List.map_cons, baConcat_cons, ByteArray.size_append]
      omega


/-- The printed form of a non-empty object, as bytes, split the way the parser
consumes it. -/
theorem printObj_cons_bytes (part : String) (parts : List String) :
    ("{" ++ String.intercalate "," (part :: parts) ++ "}").toUTF8
      = ByteArray.mk #[0x7B]
        ++ (part.toUTF8
            ++ ((String.join (parts.map (fun y => "," ++ y))).toUTF8
                ++ ByteArray.mk #[0x7D])) := by
  rw [intercalate_cons]
  show ("{" ++ (part ++ String.join (parts.map (fun y => "," ++ y))) ++ "}").toUTF8 = _
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append,
      String.toByteArray_append, ByteArray.append_assoc, ByteArray.append_assoc]
  rfl

/-- The first byte after the head member: `,` if the tail is non-empty, `}` if
it is empty. The object counterpart of `tail_head_byte?`. -/
theorem objTail_head_byte? (parts : List String) :
    ((String.join (parts.map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]? = some 0x2C
    ∨ ((String.join (parts.map (fun y => "," ++ y))).toUTF8
      ++ ByteArray.mk #[0x7D])[0]? = some 0x7D := by
  cases parts with
  | nil =>
    right
    simp only [List.map_nil]
    rfl
  | cons p t =>
    left
    have hcb : (String.join ((p :: t).map (fun y => "," ++ y))).toUTF8
        = ByteArray.mk #[0x2C]
          ++ (p.toUTF8 ++ (String.join (t.map (fun y => "," ++ y))).toUTF8) := by
      simp only [List.map_cons]
      rw [join_cons]
      show (("," ++ p) ++ String.join (t.map (fun y => "," ++ y))).toByteArray = _
      rw [String.toByteArray_append,
          show ("," ++ p).toByteArray = ByteArray.mk #[0x2C] ++ p.toUTF8 from
            comma_part_bytes p,
          ByteArray.append_assoc]
      rfl
    have hsz : 0 < (String.join ((p :: t).map (fun y => "," ++ y))).toUTF8.size := by
      rw [hcb, ByteArray.size_append,
          show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
      omega
    rw [ba_getElem?_append_left _ _ 0 hsz, hcb,
        ba_getElem?_append_left _ _ 0 (by decide)]
    rfl

/-- The printed form of an object is nonempty. -/
theorem objHead_size_pos (parts : List String) :
    0 < ("{" ++ String.intercalate "," parts ++ "}").toUTF8.size := by
  rw [show ("{" ++ String.intercalate "," parts ++ "}").toUTF8
        = ("{" ++ String.intercalate "," parts).toUTF8 ++ "}".toUTF8 from
      String.toByteArray_append,
      show ("{" ++ String.intercalate "," parts).toUTF8
        = "{".toUTF8 ++ (String.intercalate "," parts).toUTF8 from
      String.toByteArray_append,
      ByteArray.size_append, ByteArray.size_append,
      show "{".toUTF8.size = 1 from rfl]
  omega

/-- And it begins with `{`. -/
theorem objHead_is_lbrace (parts : List String) :
    ("{" ++ String.intercalate "," parts ++ "}").toUTF8[0]'(objHead_size_pos parts)
      = 0x7B := by
  refine ba_getElem_of_getElem? ?_ (objHead_size_pos parts)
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

/-- Past the end of a cursor over exactly `bs`, there is no byte. -/
theorem getElem?_past_end (bs : ByteArray) :
    bs[(Cursor.ofByteArray bs).pos + bs.size]? = none := by
  simp

end Rfc8259
