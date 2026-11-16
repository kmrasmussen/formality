-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.ValueRoundTrip
public import Rfc8259.Pretty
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
import Rfc8259.ValueFastEq
import Rfc8259.StringRT
public import Rfc8259.Number
public import Rfc8259.ContainerRT
public import Parse.RoundTrip
import Parse.Laws
public import Parse.RoundTrip.Greedy
import Rfc8259.RoundTrip
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.Pretty
import all Rfc8259.RoundTrip
import all Rfc8259.StringRT
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq
import all Rfc8259.ValueRoundTrip

public section

/-!
# The read-back law for the pretty printer

```
theorem JsonValue.parse_pretty {v : JsonValue} {d : Nat} (h : depth v ≤ d) :
    parse (pretty v) d = .ok v
```

for **every** value within the depth bound, with `=`: what a person reads in a
served `/openapi.json` or a committed snapshot is the value the program wrote.
The pretty printer's first home, a web framework, left it unstated (an honest
wall there); it is stated here, beside the compact printer's `parse_print`.

**How.** `pretty`'s text is the compact printer's text with whitespace where
RFC 8259 §2 allows it: after `[`, `{` and `,`, after `:`, and before `]` and
`}`. The compact round trip (`ValueRoundTrip.lean`) runs `ws` over nothing at
each of those places (`runs_ws_nil`). Here `ws` runs over a whitespace run
(`runsUpTo_ws`, through the fast scanner's `skipWs`, which `ws_run` already
relates to it), and the container lemmas are restated with a run at each
place — one array lemma (`runs_parseArray_ws`) and one object lemma
(`runs_parseObject_ws`) that both layouts instantiate: the flat one
(`[1, 2]`: nothing after `[`, a space after each `,`) and the broken one
(a newline and the indentation after `[` and each `,`, and before `]`).
The induction is then over `flatText` and `prettyAt` (`reads_flatText`,
`reads_prettyAt`) rather than over `print?`. Nothing about the layout
*decision* (does it fit in 80 columns?) enters: either branch reads back, so
the law holds of any width.

What this does not say: that the layout is the one the specification states
(the bytes). That is `pretty`'s definition, and its kernel-checked examples
(`PrettyGrammar.lean`).
-/

namespace Rfc8259
open Parse
namespace JsonValue

open Parse Parse.Parser

/-! ## Whitespace runs -/

/-- Every byte of `bs` is JSON whitespace (RFC 8259 §2).
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def AllWs (bs : ByteArray) : Prop := ∀ i (h : i < bs.size), isWs bs[i] = true

theorem allWs_append {a b : ByteArray} (ha : AllWs a) (hb : AllWs b) : AllWs (a ++ b) := by
  intro i h
  by_cases hi : i < a.size
  · rw [ByteArray.getElem_append_left hi]; exact ha i hi
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hb _ (by rw [ByteArray.size_append] at h; omega)

theorem allWs_str_append {a b : String} (ha : AllWs a.toUTF8) (hb : AllWs b.toUTF8) :
    AllWs (a ++ b).toUTF8 := by
  rw [String.toUTF8, String.toByteArray_append]; exact allWs_append ha hb

/-- A literal run of whitespace bytes. -/
theorem allWs_mk (l : List UInt8) (h : ∀ x ∈ l, isWs x = true) : AllWs (ByteArray.mk l.toArray) := by
  intro i hi
  exact h _ (List.getElem_mem (l := l) (n := i) hi)

theorem allWs_nil : AllWs "".toUTF8 := by
  rw [show "".toUTF8 = ByteArray.mk [].toArray by decide]; exact allWs_mk [] (by simp)
theorem allWs_space : AllWs " ".toUTF8 := by
  rw [show " ".toUTF8 = ByteArray.mk [0x20].toArray by decide]; exact allWs_mk _ (by decide)
theorem allWs_two : AllWs "  ".toUTF8 := by
  rw [show "  ".toUTF8 = ByteArray.mk [0x20, 0x20].toArray by decide]; exact allWs_mk _ (by decide)
theorem allWs_nl : AllWs "\n".toUTF8 := by
  rw [show "\n".toUTF8 = ByteArray.mk [0x0A].toArray by decide]; exact allWs_mk _ (by decide)

/-- `skipWs` steps over a run of `n` whitespace bytes and stops at the first
byte that is not one. -/
theorem skipWs_run (b : ByteArray) : ∀ (n i : Nat),
    (∀ k, k < n → ∃ h : i + k < b.size, isWs b[i + k] = true) →
    (∀ h : i + n < b.size, isWs b[i + n] = false) → Fast.skipWs b i = i + n
  | 0, i, _, hs => by
    rw [Fast.skipWs_stop (i := i) (fun h => by simpa using hs (by simpa using h))]; rfl
  | n + 1, i, hw, hs => by
    obtain ⟨h0, hw0⟩ := hw 0 (by omega)
    have h0' : i < b.size := by simpa using h0
    rw [Fast.skipWs_succ h0' (by simpa using hw0)]
    rw [skipWs_run b n (i + 1)
      (fun k hk => by
        obtain ⟨h, hh⟩ := hw (k + 1) (by omega)
        exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hh⟩)
      (fun h => by
        have := hs (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using this)]
    omega

/-- **`ws` consumes exactly a whitespace run**, given that the byte after it is
not whitespace. `runs_ws_nil` is the empty run. -/
theorem runsUpTo_ws {w term : ByteArray} (hw : AllWs w) (ht : 0 < term.size)
    (hnw : isWs (term[0]'ht) = false) : RunsUpTo ws w () term := by
  intro c hs hle
  rw [Fast.ws_run]
  refine congrArg _ (cursor_ext rfl ?_)
  simp only [advCur_pos]
  have hsz : (w ++ term).size = w.size + term.size := ByteArray.size_append
  apply skipWs_run
  · intro k hk
    have hk' : k < (w ++ term).size := by omega
    have hsee := hs k hk'
    rw [ba_getElem?_append_left _ _ k hk] at hsee
    have hin : c.pos + k < c.input.size := by omega
    refine ⟨hin, ?_⟩
    have : c.input[c.pos + k] = w[k] := by
      have h1 : c.input[c.pos + k]? = some c.input[c.pos + k] := by simp [hin]
      rw [h1, show w[k]? = some w[k] by simp [hk]] at hsee
      exact Option.some.inj hsee
    rw [this]; exact hw k hk
  · intro hin
    have hsee := hs w.size (by omega)
    rw [show w.size = w.size + 0 from rfl, ba_getElem?_append_right w term 0 ht] at hsee
    have : c.input[c.pos + w.size] = term[0] := by
      have h1 : c.input[c.pos + (w.size + 0)]? = some c.input[c.pos + w.size] := by simp [hin]
      rw [h1, show term[0]? = some term[0] by simp [ht]] at hsee
      exact Option.some.inj hsee
    rw [this]; exact hnw

/-! ## What may follow a value inside a container, and what a value starts with -/

/-- The bytes a value is followed by inside a container: `,`, a closing
delimiter, or whitespace before one of them.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Follow (x : UInt8) : Prop := x = 0x2C ∨ x = 0x5D ∨ x = 0x7D ∨ isWs x = true

theorem extendsNumber_of_follow {x : UInt8} (h : Follow x) : extendsNumber x = false := by
  rcases h with rfl | rfl | rfl | h
  · decide
  · decide
  · decide
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

/-- A value text starts with a byte that is none of whitespace, `,`, `]`, `}`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def GoodHead (bs : ByteArray) : Prop :=
  ∃ h : 0 < bs.size, isWs (bs[0]'h) = false ∧ (bs[0]'h) ≠ 0x2C ∧ (bs[0]'h) ≠ 0x5D ∧ (bs[0]'h) ≠ 0x7D

theorem goodHead_ne_of_follow {bs : ByteArray} (h : GoodHead bs) {x : UInt8} (hx : Follow x) :
    ∃ hp : 0 < bs.size, isWs (bs[0]'hp) = false ∧ (bs[0]'hp) ≠ x := by
  obtain ⟨hp, hw, h1, h2, h3⟩ := h
  refine ⟨hp, hw, ?_⟩
  rcases hx with rfl | rfl | rfl | hx
  · exact h1
  · exact h2
  · exact h3
  · intro he; rw [he] at hw; rw [hw] at hx; cases hx

/-- **`s` reads back as `v`** at nesting budget `d`, inside any container: the
value parser consumes exactly `s` (whatever follows, if it cannot extend a
number), and `s` starts where a value may. -/
structure Reads (d : Nat) (s : String) (v : JsonValue) : Prop where
  runs : RunsBefore (parseValue d) s.toUTF8 v extendsNumber
  head : GoodHead s.toUTF8

/-- A byte array's first byte, through a prefix. -/
theorem head_append {a b : ByteArray} (ha : 0 < a.size) :
    ∃ h : 0 < (a ++ b).size, (a ++ b)[0]'h = a[0]'ha :=
  ⟨by rw [ByteArray.size_append]; omega, ByteArray.getElem_append_left ha⟩

/-! ## One unit of each container loop, with whitespace -/

/-- The comma that opens a tail unit, then the whitespace before its element. -/
theorem runsUpTo_comma_ws (w : ByteArray) (rest : ByteArray) (hw : AllWs w)
    (hr : 0 < rest.size) (hrw : isWs (rest[0]'hr) = false) :
    RunsUpTo (Parser.seqRight (Parser.seqRight ws (Parser.bytes1 ",".toUTF8 (by decide))) ws)
      (ByteArray.mk #[0x2C] ++ w) () rest := by
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x2C]) (bs2 := w) _ ?_
    (runsUpTo_ws hw hr hrw)
  refine runsUpTo_of_runs ?_ _
  refine runs_congr (ba_empty_append _) ?_
  refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
    (bs2 := ByteArray.mk #[0x2C])
    (runs_ws_nil (bs := ByteArray.mk #[0x2C]) Nat.zero_lt_one (by decide)) ?_
  exact runs_bytes1 _ (by decide)

/-- **One array tail unit**: `,`, whitespace, an element. -/
theorem runsUpTo_arrayTail_ws (d : Nat) (w part : String) (j : JsonValue) (term : ByteArray)
    (hterm : 0 < term.size) (hf : Follow (term[0]'hterm)) (hw : AllWs w.toUTF8)
    (he : Reads d part j) :
    RunsUpTo (arrayTail d) ("," ++ w ++ part).toUTF8 j term := by
  have hbytes : ("," ++ w ++ part).toUTF8 = (ByteArray.mk #[0x2C] ++ w.toUTF8) ++ part.toUTF8 := by
    rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append]; rfl
  obtain ⟨hp, hpw, -⟩ := he.head
  obtain ⟨hpt, hpt0⟩ := head_append (b := term) hp
  refine runsUpTo_congr hbytes.symm ?_
  rw [arrayTail]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_seqRight_upTo (v := ()) _ ?_
    (runsUpTo_of_runsBefore hterm (extendsNumber_of_follow hf) he.runs)
  exact runsUpTo_comma_ws _ _ hw hpt (by rw [hpt0]; exact hpw)

/-- The bytes of a member with whitespace after its colon. -/
theorem member_ws_bytes (k u vs : String) :
    (printString k ++ ":" ++ u ++ vs).toUTF8
      = (printString k).toUTF8 ++ ((ByteArray.mk #[0x3A] ++ u.toUTF8) ++ vs.toUTF8) := by
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append,
    String.toByteArray_append, ByteArray.append_assoc, ByteArray.append_assoc]
  rfl

/-- **One member**: its name, `:`, whitespace, its value. -/
theorem runsUpTo_member_ws (d : Nat) (k u vs : String) (v : JsonValue) (term : ByteArray)
    (hterm : 0 < term.size) (hf : Follow (term[0]'hterm)) (hu : AllWs u.toUTF8)
    (he : Reads d vs v) :
    RunsUpTo (member d) (printString k ++ ":" ++ u ++ vs).toUTF8 (k, v) term := by
  obtain ⟨hp, hpw, -⟩ := he.head
  obtain ⟨hpt, hpt0⟩ := head_append (b := term) hp
  refine runsUpTo_congr (member_ws_bytes k u vs).symm ?_
  rw [member]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_bind (bs1 := (printString k).toUTF8)
    (bs2 := (ByteArray.mk #[0x3A] ++ u.toUTF8) ++ vs.toUTF8) (v := k)
    (runs_jsonString k) ?_
  refine runsUpTo_bind_pure (v := v) ?_ (Parser.run_pure _)
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A] ++ u.toUTF8)
    (bs2 := vs.toUTF8) _ ?_ (runsUpTo_of_runsBefore hterm (extendsNumber_of_follow hf) he.runs)
  refine runsUpTo_seqRight_upTo (v := ()) (bs1 := ByteArray.mk #[0x3A]) (bs2 := u.toUTF8) _ ?_
    (runsUpTo_ws hu hpt (by rw [hpt0]; exact hpw))
  refine runsUpTo_of_runs ?_ _
  refine runs_congr (ba_empty_append _) ?_
  refine runsUpTo_bind_terminator (v := ()) (bs1 := ByteArray.empty)
    (bs2 := ByteArray.mk #[0x3A])
    (runs_ws_nil (bs := ByteArray.mk #[0x3A]) Nat.zero_lt_one (by decide)) ?_
  exact runs_bytes1 _ (by decide)

/-- A member's text starts with `"`. -/
theorem member_ws_head (k u vs : String) :
    ∃ h : 0 < (printString k ++ ":" ++ u ++ vs).toUTF8.size,
      (printString k ++ ":" ++ u ++ vs).toUTF8[0]'h = 0x22 := by
  rw [member_ws_bytes]
  obtain ⟨h, h0⟩ := head_append (b := (ByteArray.mk #[0x3A] ++ u.toUTF8) ++ vs.toUTF8)
    (printString_size_pos k)
  exact ⟨h, by rw [h0]; exact ba_getElem_of_getElem? (printString_head k) _⟩

/-- **One object tail unit**: `,`, whitespace, a member. -/
theorem runsUpTo_memberTail_ws (d : Nat) (w k u vs : String) (v : JsonValue) (term : ByteArray)
    (hterm : 0 < term.size) (hf : Follow (term[0]'hterm)) (hw : AllWs w.toUTF8)
    (hu : AllWs u.toUTF8) (he : Reads d vs v) :
    RunsUpTo (memberTail d) ("," ++ w ++ (printString k ++ ":" ++ u ++ vs)).toUTF8 (k, v) term := by
  have hbytes : ("," ++ w ++ (printString k ++ ":" ++ u ++ vs)).toUTF8
      = (ByteArray.mk #[0x2C] ++ w.toUTF8) ++ (printString k ++ ":" ++ u ++ vs).toUTF8 := by
    rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append]; rfl
  obtain ⟨hm, hm0⟩ := member_ws_head k u vs
  obtain ⟨hmt, hmt0⟩ := head_append (b := term) hm
  refine runsUpTo_congr hbytes.symm ?_
  rw [memberTail]
  refine runsUpTo_cast _ ?_
  refine runsUpTo_seqRight_upTo (v := ()) _ ?_ (runsUpTo_member_ws d k u vs v term hterm hf hu he)
  exact runsUpTo_comma_ws _ _ hw hmt (by rw [hmt0, hm0]; decide)

/-- `bind` fails when its left side succeeds and its right side fails where the
left one stopped. -/
theorem bind_fails_right {α β : Type} {b1 b2 : Bool} {p : Parser b1 α}
    {f : α → Parser b2 β} {c c' : Cursor} {a : α}
    (hp : p.run c = .ok a c') (hf : ∃ e, (f a).run c' = .err e) :
    ∃ e, (Parser.bind p f).run c = .err e := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e, ?_⟩
  rw [Parser.run_bind]
  rw [hp]; exact he

/-- **A tail unit refuses whitespace and a closing delimiter**: its `ws`
consumes the run, and its `,` is refused at the delimiter. What stops the
container's `many`. -/
theorem tail_fails_ws {β : Type} {k : Bool} (q : Parser k β) (close_ : UInt8)
    (hc : close_ ≠ 0x2C) (hcw : isWs close_ = false) (wc : ByteArray) (hwc : AllWs wc) :
    Fails (Parser.seqRight (Parser.seqRight (Parser.seqRight ws
      (Parser.bytes1 ",".toUTF8 (by decide))) ws) q) (wc ++ ByteArray.mk #[close_]) := by
  intro c hs hle
  have hle1 : c.pos + wc.size ≤ c.input.size := by
    rw [ByteArray.size_append] at hle; omega
  have hws := runsUpTo_ws hwc (term := ByteArray.mk #[close_]) Nat.zero_lt_one hcw c hs hle
  have hs2 := sees_suffix hs hle
  have hle2 : (advCur c wc.size hle1).pos + (ByteArray.mk #[close_]).size
      ≤ (advCur c wc.size hle1).input.size := by
    simp only [advCur_pos, advCur_input]; rw [ByteArray.size_append] at hle; omega
  refine bind_fails_left _ (bind_fails_left _ ?_)
  refine bind_fails_right hws ?_
  exact bytes1_fails (lit := ",".toUTF8) hs2 Nat.zero_lt_one hle2 (by
    rw [show ",".toUTF8[0] = 0x2C from rfl]; exact hc)

theorem arrayTail_fails_ws (d : Nat) (wc : ByteArray) (hwc : AllWs wc) :
    Fails (arrayTail d) (wc ++ ByteArray.mk #[0x5D]) := by
  rw [arrayTail]
  exact tail_fails_ws (parseValue d) 0x5D (by decide) (by decide) wc hwc

theorem memberTail_fails_ws (d : Nat) (wc : ByteArray) (hwc : AllWs wc) :
    Fails (memberTail d) (wc ++ ByteArray.mk #[0x7D]) := by
  rw [memberTail]
  exact tail_fails_ws (member d) 0x7D (by decide) (by decide) wc hwc

/-! ## The containers, with whitespace -/

/-- One `many` iteration per later element: `,`, the separator's whitespace,
the element's text. -/
def wsUnits {α : Type} (wsep : String) (l : List (String × α)) : List (ByteArray × α) :=
  l.map fun p => (("," ++ wsep ++ p.1).toUTF8, p.2)

theorem comma_ws_bytes (wsep x : String) :
    ("," ++ wsep ++ x).toUTF8 = ByteArray.mk #[0x2C] ++ (wsep.toUTF8 ++ x.toUTF8) := by
  rw [String.toUTF8, String.toByteArray_append, String.toByteArray_append, ByteArray.append_assoc]
  rfl

theorem wsUnits_pos {α : Type} (wsep : String) (l : List (String × α)) :
    ∀ q ∈ wsUnits wsep l, 0 < q.1.size := by
  intro q hq
  simp only [wsUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  simp only [comma_ws_bytes, ByteArray.size_append,
    show (ByteArray.mk #[0x2C] : ByteArray).size = 1 from rfl]
  omega

theorem wsUnits_head? {α : Type} (wsep : String) (l : List (String × α)) :
    ∀ q ∈ wsUnits wsep l, q.1[0]? = some 0x2C := by
  intro q hq
  simp only [wsUnits, List.mem_map] at hq
  obtain ⟨p, _, rfl⟩ := hq
  rw [comma_ws_bytes]
  exact ba_getElem?_append_left _ _ 0 (by decide)

theorem baConcat_wsUnits {α : Type} (wsep : String) (l : List (String × α)) :
    baConcat ((wsUnits wsep l).map (·.1)) = (String.join (l.map fun p => "," ++ wsep ++ p.1)).toUTF8 := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simp only [wsUnits, List.map_cons, baConcat_cons] at ih ⊢
    rw [ih, join_cons]
    exact String.toByteArray_append.symm

theorem values_wsUnits {α : Type} (wsep : String) (l : List (String × α)) :
    (wsUnits wsep l).map (·.2) = l.map (·.2) := by
  simp only [wsUnits, List.map_map]; rfl

/-- What follows a container's units: the next unit's `,`, or the terminator. -/
theorem follow_restBytes' {α : Type} (units : List (ByteArray × α)) (term : ByteArray)
    (hpos : ∀ q ∈ units, 0 < q.1.size) (hhead : ∀ q ∈ units, q.1[0]? = some 0x2C)
    (ht : 0 < term.size) (hft : Follow (term[0]'ht)) :
    ∃ hp : 0 < (restBytes' units term).size, Follow ((restBytes' units term)[0]'hp) := by
  have hhd := restBytes'_head? units term hpos
  cases units with
  | nil =>
    simp only [restBytes'_nil]
    exact ⟨ht, hft⟩
  | cons q t =>
    have hq := hhead q (by simp)
    simp only at hhd
    rw [hq] at hhd
    have hp : 0 < (restBytes' (q :: t) term).size := by
      rcases Nat.lt_or_ge 0 (restBytes' (q :: t) term).size with hx | hx
      · exact hx
      · exfalso
        have hnone : (restBytes' (q :: t) term)[0]? = none :=
          (getElem?_eq_none_iff _ 0).mpr (Nat.not_lt.mpr (by omega))
        rw [hnone] at hhd; cases hhd
    exact ⟨hp, Or.inl (ba_getElem_of_getElem? hhd hp)⟩

/-- What follows the last unit: whitespace before the closing delimiter, or the
delimiter. -/
theorem follow_close (b : ByteArray) (hb : AllWs b) (close_ : UInt8)
    (hc : close_ = 0x5D ∨ close_ = 0x7D) :
    ∃ h : 0 < (b ++ ByteArray.mk #[close_]).size, Follow ((b ++ ByteArray.mk #[close_])[0]'h) := by
  have h : 0 < (b ++ ByteArray.mk #[close_]).size := by
    rw [ByteArray.size_append]; exact Nat.lt_add_left _ Nat.zero_lt_one
  refine ⟨h, ?_⟩
  by_cases hb0 : 0 < b.size
  · rw [ByteArray.getElem_append_left hb0]
    exact Or.inr (Or.inr (Or.inr (hb 0 hb0)))
  · have hz : b.size = 0 := by omega
    rw [ByteArray.getElem_append_right (by omega)]
    simp only [hz, Nat.sub_self]
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- Whitespace in front of a `Follow` byte keeps it a `Follow` byte. -/
theorem follow_ws_append {a r : ByteArray} (ha : AllWs a) (hr : 0 < r.size)
    (hf : Follow (r[0]'hr)) :
    ∃ h : 0 < (a ++ r).size, Follow ((a ++ r)[0]'h) := by
  have h : 0 < (a ++ r).size := by rw [ByteArray.size_append]; omega
  refine ⟨h, ?_⟩
  by_cases ha0 : 0 < a.size
  · rw [ByteArray.getElem_append_left ha0]; exact Or.inr (Or.inr (Or.inr (ha 0 ha0)))
  · rw [ByteArray.getElem_append_right (by omega)]
    simp only [show a.size = 0 by omega, Nat.sub_self]
    exact hf

/-- Every unit runs at the terminator after it. -/
theorem runsUpTo_wsUnits_array (d : Nat) (wsep : String) (hwsep : AllWs wsep.toUTF8)
    (term : ByteArray) (ht : 0 < term.size) (hft : Follow (term[0]'ht))
    (l : List (String × JsonValue)) (hl : ∀ p ∈ l, Reads d p.1 p.2) :
    ∀ i : Nat, ∀ h : i < (wsUnits wsep l).length,
      RunsUpTo (arrayTail d) ((wsUnits wsep l)[i]'h).1 ((wsUnits wsep l)[i]'h).2
        (restBytes' ((wsUnits wsep l).drop (i + 1)) term) := by
  intro i h
  have hli : i < l.length := by simpa [wsUnits] using h
  obtain ⟨hp, hf⟩ := follow_restBytes' ((wsUnits wsep l).drop (i + 1)) term
    (fun q hq => wsUnits_pos wsep l q (List.mem_of_mem_drop hq))
    (fun q hq => wsUnits_head? wsep l q (List.mem_of_mem_drop hq)) ht hft
  have hidx : (wsUnits wsep l)[i]'h = (("," ++ wsep ++ (l[i]'hli).1).toUTF8, (l[i]'hli).2) := by
    simp only [wsUnits, List.getElem_map]
  rw [hidx]
  exact runsUpTo_arrayTail_ws d wsep _ _ _ hp hf hwsep (hl _ (List.getElem_mem hli))

/-- The text of an array with whitespace at every place §2 allows it, as the
parser consumes it. -/
theorem arr_ws_bytes (wo part a T b : String) :
    ("[" ++ wo ++ part ++ a ++ T ++ b ++ "]").toUTF8
      = (ByteArray.mk #[0x5B] ++ wo.toUTF8)
        ++ (part.toUTF8 ++ ((a.toUTF8 ++ T.toUTF8) ++ (b.toUTF8 ++ ByteArray.mk #[0x5D]))) := by
  simp only [String.toUTF8, String.toByteArray_append, ByteArray.append_assoc]
  rfl

/-- **A non-empty array reads back, whatever whitespace it is laid out with**:
`wo` after `[`, `wsep` after each `,`, and before `]` a run that is `a` when
the array has one element and `b` otherwise (`ws` meets it before the loop in
the first case, after it in the second). The compact form is all four empty;
`pretty`'s flat form has `wsep = " "`; its broken form a newline and the
indentation. -/
theorem runs_parseArray_ws (d : Nat) (wo wsep a b part : String) (j : JsonValue)
    (tail : List (String × JsonValue))
    (hwo : AllWs wo.toUTF8) (hwsep : AllWs wsep.toUTF8) (ha : AllWs a.toUTF8)
    (hb : AllWs b.toUTF8) (hb0 : tail = [] → b = "")
    (hhead : Reads d part j) (htails : ∀ p ∈ tail, Reads d p.1 p.2) :
    Runs (parseArray d)
      ("[" ++ wo ++ part ++ a ++ String.join (tail.map fun p => "," ++ wsep ++ p.1) ++ b
        ++ "]").toUTF8
      (JsonValue.arr (j :: tail.map (·.2))) := by
  -- The loop, at the closing run and delimiter.
  have hT := baConcat_wsUnits wsep tail
  obtain ⟨hC, hCf⟩ := follow_close b.toUTF8 hb 0x5D (Or.inl rfl)
  have hmany : RunsUpTo (Parser.many (arrayTail d))
      (String.join (tail.map fun p => "," ++ wsep ++ p.1)).toUTF8
      (tail.map (·.2)).toArray (b.toUTF8 ++ ByteArray.mk #[0x5D]) := by
    have h := runsUpTo_many'' (p := arrayTail d) (wsUnits wsep tail)
      (b.toUTF8 ++ ByteArray.mk #[0x5D])
      (runsUpTo_wsUnits_array d wsep hwsep _ hC hCf tail htails)
      (wsUnits_pos wsep tail) (arrayTail_fails_ws d b.toUTF8 hb)
    rw [hT, values_wsUnits] at h
    exact h
  -- What follows the first element: the loop's units, then the closing run.
  have hTC := follow_restBytes' (wsUnits wsep tail) (b.toUTF8 ++ ByteArray.mk #[0x5D])
    (wsUnits_pos wsep tail) (wsUnits_head? wsep tail) hC hCf
  simp only [restBytes', hT] at hTC
  obtain ⟨hTCp, hTCf⟩ := hTC
  -- `ws` before the loop stops at a `,` or, with no later element, at `]`.
  have hTCw : isWs (((String.join (tail.map fun p => "," ++ wsep ++ p.1)).toUTF8
      ++ (b.toUTF8 ++ ByteArray.mk #[0x5D]))[0]'hTCp) = false := by
    have h0 : ((String.join (tail.map fun p => "," ++ wsep ++ p.1)).toUTF8
          ++ (b.toUTF8 ++ ByteArray.mk #[0x5D]))[0]? = some 0x2C
        ∨ ((String.join (tail.map fun p => "," ++ wsep ++ p.1)).toUTF8
          ++ (b.toUTF8 ++ ByteArray.mk #[0x5D]))[0]? = some 0x5D := by
      cases tail with
      | nil => right; rw [hb0 rfl]; simp only [List.map_nil]; decide
      | cons q t =>
        left
        have e : String.join ((q :: t).map fun p => "," ++ wsep ++ p.1)
            = "," ++ (wsep ++ q.1 ++ String.join (t.map fun p => "," ++ wsep ++ p.1)) := by
          rw [List.map_cons, join_cons]; simp only [String.append_assoc]
        rw [e, comma_part_bytes, ByteArray.append_assoc]
        exact ba_getElem?_append_left _ _ 0 (by decide)
    rcases h0 with h | h <;> rw [ba_getElem_of_getElem? h hTCp] <;> decide
  obtain ⟨hR, hRf⟩ := follow_ws_append ha hTCp hTCf
  obtain ⟨hp, hpw, -, hpb, -⟩ := hhead.head
  obtain ⟨hpt, hpt0⟩ := head_append
    (b := a.toUTF8 ++ ((String.join (tail.map fun p => "," ++ wsep ++ p.1)).toUTF8
      ++ (b.toUTF8 ++ ByteArray.mk #[0x5D]))) hp
  refine runs_congr (arr_ws_bytes wo part a _ b).symm ?_
  rw [parseArray]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ()) ?_ ?_
  · exact runsUpTo_seqRight _ (runs_bytes1 _ (by decide))
      (runsUpTo_ws hwo (by simpa [ByteArray.append_assoc] using hpt)
        (by simp only [ByteArray.append_assoc] at hpt0 ⊢; rw [hpt0]; exact hpw))
  · refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator
        (runsUpTo_of_runsBefore (by simpa [ByteArray.append_assoc] using hR)
          (by simp only [ByteArray.append_assoc] at hRf ⊢; exact extendsNumber_of_follow hRf)
          hhead.runs) ?_
      refine runsUpTo_bind_terminator (v := (tail.map (·.2)).toArray) ?_ ?_
      · exact runsUpTo_seqRight_upTo (v := ()) _ (runsUpTo_ws ha hTCp hTCw) hmany
      · refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) ?_ ?_
        · exact runsUpTo_bind_terminator (v := ()) (runsUpTo_ws hb Nat.zero_lt_one (by decide))
            (runs_weaken (runs_bytes1 _ (by decide)))
        · rw [show (j :: tail.map (·.2)) = (tail.map (·.2)).toArray.toList.cons j by simp]
          exact runs_pure _
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "]".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · rw [ByteArray.getElem_append_left hp, show "]".toUTF8[0] = 0x5D from rfl]
        exact hpb

/-- The closing brace's byte. Stated outside any proof: elaborating the index
bound of `"}".toUTF8[0]` inside one tries every size hypothesis in scope by
unification, and that ran out of heartbeats. -/
theorem rbrace_byte : "}".toUTF8[0] = 0x7D := by decide

/-- A member's text with the whitespace `u` after its colon, from its name, its
value's text and its value. -/
def memText (u : String) (p : String × String × JsonValue) : String :=
  printString p.1 ++ ":" ++ u ++ p.2.1

/-- A member, as `many`'s unit sees it: its text and the pair it reads as. -/
def memUnit (u : String) (p : String × String × JsonValue) : String × (String × JsonValue) :=
  (memText u p, (p.1, p.2.2))

/-- Every member unit runs at the terminator after it. -/
theorem runsUpTo_wsUnits_object (d : Nat) (wsep u : String) (hwsep : AllWs wsep.toUTF8)
    (hu : AllWs u.toUTF8) (term : ByteArray) (ht : 0 < term.size) (hft : Follow (term[0]'ht))
    (l : List (String × String × JsonValue)) (hl : ∀ p ∈ l, Reads d p.2.1 p.2.2) :
    ∀ i : Nat, ∀ h : i < (wsUnits wsep (l.map (memUnit u))).length,
      RunsUpTo (memberTail d) ((wsUnits wsep (l.map (memUnit u)))[i]'h).1
        ((wsUnits wsep (l.map (memUnit u)))[i]'h).2
        (restBytes' ((wsUnits wsep (l.map (memUnit u))).drop (i + 1)) term) := by
  intro i h
  have hli : i < l.length := by simpa [wsUnits] using h
  obtain ⟨hp, hf⟩ := follow_restBytes' ((wsUnits wsep (l.map (memUnit u))).drop (i + 1)) term
    (fun q hq => wsUnits_pos wsep _ q (List.mem_of_mem_drop hq))
    (fun q hq => wsUnits_head? wsep _ q (List.mem_of_mem_drop hq)) ht hft
  have hidx : (wsUnits wsep (l.map (memUnit u)))[i]'h
      = (("," ++ wsep ++ memText u (l[i]'hli)).toUTF8, ((l[i]'hli).1, (l[i]'hli).2.2)) := by
    simp only [wsUnits, memUnit, List.getElem_map]
  rw [hidx]
  exact runsUpTo_memberTail_ws d wsep _ u _ _ _ hp hf hwsep hu (hl _ (List.getElem_mem hli))

theorem obj_ws_bytes (wo m a T b : String) :
    ("{" ++ wo ++ m ++ a ++ T ++ b ++ "}").toUTF8
      = (ByteArray.mk #[0x7B] ++ wo.toUTF8)
        ++ (m.toUTF8 ++ ((a.toUTF8 ++ T.toUTF8) ++ (b.toUTF8 ++ ByteArray.mk #[0x7D]))) := by
  simp only [String.toUTF8, String.toByteArray_append, ByteArray.append_assoc]
  rfl

/-- **A non-empty object reads back, whatever whitespace it is laid out
with** — `runs_parseArray_ws` one delimiter over, with `u` after each `:`. The
members come back in the order they were written, repeats included. -/
theorem runs_parseObject_ws (d : Nat) (wo wsep u a b : String)
    (hd : String × String × JsonValue) (tail : List (String × String × JsonValue))
    (hwo : AllWs wo.toUTF8) (hwsep : AllWs wsep.toUTF8) (hu : AllWs u.toUTF8)
    (ha : AllWs a.toUTF8) (hb : AllWs b.toUTF8) (hb0 : tail = [] → b = "")
    (hhead : Reads d hd.2.1 hd.2.2) (htails : ∀ p ∈ tail, Reads d p.2.1 p.2.2) :
    Runs (parseObject d)
      ("{" ++ wo ++ memText u hd ++ a
        ++ String.join (tail.map fun p => "," ++ wsep ++ memText u p) ++ b ++ "}").toUTF8
      (JsonValue.obj ((hd.1, hd.2.2) :: tail.map fun p => (p.1, p.2.2))) := by
  have hT : baConcat ((wsUnits wsep (tail.map (memUnit u))).map (·.1))
      = (String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8 := by
    rw [baConcat_wsUnits, List.map_map]; rfl
  have hV : (wsUnits wsep (tail.map (memUnit u))).map (·.2) = tail.map fun p => (p.1, p.2.2) := by
    rw [values_wsUnits, List.map_map]; rfl
  obtain ⟨hC, hCf⟩ := follow_close b.toUTF8 hb 0x7D (Or.inr rfl)
  have hmany : RunsUpTo (Parser.many (memberTail d))
      (String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8
      (tail.map fun p => (p.1, p.2.2)).toArray (b.toUTF8 ++ ByteArray.mk #[0x7D]) := by
    have h := runsUpTo_many'' (p := memberTail d) (wsUnits wsep (tail.map (memUnit u)))
      (b.toUTF8 ++ ByteArray.mk #[0x7D])
      (runsUpTo_wsUnits_object d wsep u hwsep hu _ hC hCf tail htails)
      (wsUnits_pos wsep _) (memberTail_fails_ws d b.toUTF8 hb)
    rw [hT, hV] at h
    exact h
  have hTC := follow_restBytes' (wsUnits wsep (tail.map (memUnit u)))
    (b.toUTF8 ++ ByteArray.mk #[0x7D]) (wsUnits_pos wsep _) (wsUnits_head? wsep _) hC hCf
  simp only [restBytes', hT] at hTC
  obtain ⟨hTCp, hTCf⟩ := hTC
  have hTCw : isWs (((String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8
      ++ (b.toUTF8 ++ ByteArray.mk #[0x7D]))[0]'hTCp) = false := by
    have h0 : ((String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8
          ++ (b.toUTF8 ++ ByteArray.mk #[0x7D]))[0]? = some 0x2C
        ∨ ((String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8
          ++ (b.toUTF8 ++ ByteArray.mk #[0x7D]))[0]? = some 0x7D := by
      cases tail with
      | nil => right; rw [hb0 rfl]; simp only [List.map_nil]; decide
      | cons q t =>
        left
        have e : String.join ((q :: t).map fun p => "," ++ wsep ++ memText u p)
            = "," ++ (wsep ++ memText u q
                ++ String.join (t.map fun p => "," ++ wsep ++ memText u p)) := by
          rw [List.map_cons, join_cons]; simp only [String.append_assoc]
        rw [e, comma_part_bytes, ByteArray.append_assoc]
        exact ba_getElem?_append_left _ _ 0 (by decide)
    rcases h0 with h | h <;> rw [ba_getElem_of_getElem? h hTCp] <;> decide
  obtain ⟨hR, hRf⟩ := follow_ws_append ha hTCp hTCf
  obtain ⟨hm, hm0⟩ : ∃ h : 0 < (memText u hd).toUTF8.size, (memText u hd).toUTF8[0]'h = 0x22 :=
    member_ws_head hd.1 u hd.2.1
  obtain ⟨hmt, hmt0⟩ := head_append
    (b := a.toUTF8 ++ ((String.join (tail.map fun p => "," ++ wsep ++ memText u p)).toUTF8
      ++ (b.toUTF8 ++ ByteArray.mk #[0x7D]))) hm
  refine runs_congr (obj_ws_bytes wo (memText u hd) a _ b).symm ?_
  rw [parseObject]
  refine runs_weaken ?_
  refine runsUpTo_bind_terminator (v := ()) ?_ ?_
  · exact runsUpTo_seqRight _ (runs_bytes1 _ (by decide))
      (runsUpTo_ws hwo (by simpa [ByteArray.append_assoc] using hmt)
        (by simp only [ByteArray.append_assoc] at hmt0 ⊢; rw [hmt0, hm0]; decide))
  · refine runs_orElse_right ?_ ?_
    · refine runsUpTo_bind_terminator
        (runsUpTo_member_ws d hd.1 u hd.2.1 hd.2.2 _
          (by simpa [ByteArray.append_assoc] using hR)
          (by simp only [ByteArray.append_assoc] at hRf ⊢; exact hRf) hu hhead) ?_
      refine runsUpTo_bind_terminator (v := (tail.map fun p => (p.1, p.2.2)).toArray) ?_ ?_
      · exact runsUpTo_seqRight_upTo (v := ()) _ (runsUpTo_ws ha hTCp hTCw) hmany
      · refine runs_congr (ba_append_empty _) ?_
        refine runs_bind (v := ()) ?_ ?_
        · exact runsUpTo_bind_terminator (v := ()) (runsUpTo_ws hb Nat.zero_lt_one (by decide))
            (runs_weaken (runs_bytes1 _ (by decide)))
        · rw [show ((hd.1, hd.2.2) :: tail.map fun p => (p.1, p.2.2))
              = (tail.map fun p => (p.1, p.2.2)).toArray.toList.cons (hd.1, hd.2.2) by simp]
          exact runs_pure _
    · intro c hs hle
      refine bind_fails_left _ (weaken_fails ?_)
      refine bytes1_fails (lit := "}".toUTF8) hs ?_ hle ?_
      · rw [ByteArray.size_append]; omega
      · rw [rbrace_byte, ByteArray.getElem_append_left hm, hm0]
        decide

/-! ## The texts `flatText` and `prettyAt` write, in the containers' form -/

theorem join_nil' : String.join [] = "" := by decide
theorem str_comma_space : ", " = "," ++ " " := by decide
theorem str_colon_space : ": " = ":" ++ " " := by decide
theorem str_comma_nl : ",\n" = "," ++ "\n" := by decide
theorem str_lbracket_nl : "[\n" = "[" ++ "\n" := by decide
theorem str_lbrace_nl : "{\n" = "{" ++ "\n" := by decide

theorem flatItems_cons (x : JsonValue) (xs : List JsonValue) :
    flatItems (x :: xs) = flatText x ++ String.join (xs.map fun y => "," ++ " " ++ flatText y) := by
  induction xs generalizing x with
  | nil => rw [flatItems]; simp
  | cons y ys ih =>
    rw [flatItems, ih y, List.map_cons, join_cons, str_comma_space]
    · simp only [String.append_assoc]
    · simp

/-- A member as the flat layout writes it. -/
def flatMem (kv : String × JsonValue) : String × String × JsonValue := (kv.1, flatText kv.2, kv.2)

theorem flatMembers_cons (m : String × JsonValue) (ms : List (String × JsonValue)) :
    flatMembers (m :: ms)
      = memText " " (flatMem m) ++ String.join (ms.map fun kv => "," ++ " " ++ memText " " (flatMem kv)) := by
  induction ms generalizing m with
  | nil =>
    obtain ⟨k, v⟩ := m
    rw [flatMembers, str_colon_space]
    simp only [memText, flatMem, List.map_nil, join_nil', String.append_empty, String.append_assoc]
  | cons m' ms ih =>
    obtain ⟨k, v⟩ := m
    rw [flatMembers, ih m', List.map_cons, join_cons, str_comma_space, str_colon_space]
    · simp only [memText, flatMem, String.append_assoc]
    · simp

theorem prettyItems_cons (ind : String) (x : JsonValue) (xs : List JsonValue) :
    prettyItems ind (x :: xs)
      = ind ++ prettyAt ind 0 x
        ++ String.join (xs.map fun y => "," ++ ("\n" ++ ind) ++ prettyAt ind 0 y) := by
  induction xs generalizing x with
  | nil => rw [prettyItems]; simp
  | cons y ys ih =>
    rw [prettyItems, ih y, List.map_cons, join_cons, str_comma_nl]
    · simp only [String.append_assoc]
    · simp

/-- A member as the broken layout writes it, at indentation `ind`. -/
def prettyMem (ind : String) (kv : String × JsonValue) : String × String × JsonValue :=
  (kv.1, prettyAt ind ((printString kv.1).length + 2) kv.2, kv.2)

theorem prettyMembers_cons (ind : String) (m : String × JsonValue) (ms : List (String × JsonValue)) :
    prettyMembers ind (m :: ms)
      = ind ++ memText " " (prettyMem ind m)
        ++ String.join (ms.map fun kv => "," ++ ("\n" ++ ind) ++ memText " " (prettyMem ind kv)) := by
  induction ms generalizing m with
  | nil =>
    obtain ⟨k, v⟩ := m
    rw [prettyMembers, str_colon_space]
    simp only [memText, prettyMem, List.map_nil, join_nil', String.append_empty, String.append_assoc]
  | cons m' ms ih =>
    obtain ⟨k, v⟩ := m
    rw [prettyMembers, ih m', List.map_cons, join_cons, str_comma_nl, str_colon_space]
    · simp only [memText, prettyMem, String.append_assoc]
    · simp

/-! ## What each value text starts with -/

theorem goodHead_of_byte {bs : ByteArray} {x : UInt8} (h : bs[0]? = some x)
    (hx : isWs x = false ∧ x ≠ 0x2C ∧ x ≠ 0x5D ∧ x ≠ 0x7D) : GoodHead bs := by
  have hp : 0 < bs.size := by
    rcases Nat.lt_or_ge 0 bs.size with h' | h'
    · exact h'
    · have : bs[0]? = none := (getElem?_eq_none_iff _ 0).mpr (Nat.not_lt.mpr h')
      rw [this] at h; cases h
  exact ⟨hp, by rw [ba_getElem_of_getElem? h hp]; exact hx⟩

theorem head_lbracket (t : String) : ("[" ++ t).toUTF8[0]? = some 0x5B := by
  rw [String.toUTF8, String.toByteArray_append]
  exact (ba_getElem?_append_left _ _ 0 (by decide)).trans (by decide)

theorem head_lbrace (t : String) : ("{" ++ t).toUTF8[0]? = some 0x7B := by
  rw [String.toUTF8, String.toByteArray_append]
  exact (ba_getElem?_append_left _ _ 0 (by decide)).trans (by decide)

theorem depth_pos (v : JsonValue) : 1 ≤ depth v := by
  cases v <;> simp [depth]

/-! ## The induction -/

/-- A non-empty array text that the array parser runs is a value text. -/
theorem reads_of_arr {n : Nat} {t : String} {v : JsonValue}
    (h : Runs (parseArray n) ("[" ++ t).toUTF8 v) : Reads (n + 1) ("[" ++ t) v := by
  obtain ⟨hp, -⟩ := goodHead_of_byte (head_lbracket t) (by decide)
  exact ⟨runsBefore_parseValue_of_arr hp (ba_getElem_of_getElem? (head_lbracket t) hp)
      (runsBefore_of_runs h),
    goodHead_of_byte (head_lbracket t) (by decide)⟩

theorem reads_of_obj {n : Nat} {t : String} {v : JsonValue}
    (h : Runs (parseObject n) ("{" ++ t).toUTF8 v) : Reads (n + 1) ("{" ++ t) v := by
  obtain ⟨hp, -⟩ := goodHead_of_byte (head_lbrace t) (by decide)
  exact ⟨runsBefore_parseValue_of_obj hp (ba_getElem_of_getElem? (head_lbrace t) hp)
      (runsBefore_of_runs h),
    goodHead_of_byte (head_lbrace t) (by decide)⟩

/-- The scalars read back, at any budget above zero. -/
theorem reads_null (n : Nat) : Reads (n + 1) "null" .null :=
  ⟨runsBefore_of_runs (runs_parseValue_null n), goodHead_of_byte (x := 0x6E) (by decide) (by decide)⟩
theorem reads_true (n : Nat) : Reads (n + 1) "true" (.bool true) :=
  ⟨runsBefore_of_runs (runs_parseValue_true n), goodHead_of_byte (x := 0x74) (by decide) (by decide)⟩
theorem reads_false (n : Nat) : Reads (n + 1) "false" (.bool false) :=
  ⟨runsBefore_of_runs (runs_parseValue_false n), goodHead_of_byte (x := 0x66) (by decide) (by decide)⟩
theorem reads_str (n : Nat) (s : String) : Reads (n + 1) (printString s) (.str s) :=
  ⟨runsBefore_of_runs (runs_parseValue_str n s), goodHead_of_byte (printString_head s) (by decide)⟩
theorem reads_num (n : Nat) (m : Decimal) : Reads (n + 1) (printNumber m) (.num m) := by
  refine ⟨runsBefore_parseValue_number n m, ?_⟩
  have hp := printNumber_size_pos m
  refine ⟨hp, printNumber_head_not_ws m hp, ?_⟩
  rcases printNumber_head m hp with h | h
  · rw [h]; decide
  · have hd : ∀ x : UInt8, isDigit x = true → x ≠ 0x2C ∧ x ≠ 0x5D ∧ x ≠ 0x7D := by
      intro x hx
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hx
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;> simp at hx
    exact hd _ h

/-- The empty containers. -/
theorem reads_arr_nil (n : Nat) : Reads (n + 1) "[]" (.arr []) := by
  have h := reads_of_arr (n := n) (t := "]") (v := .arr [])
    (runs_congr (by decide) (runs_parseArray_empty n))
  exact h
theorem reads_obj_nil (n : Nat) : Reads (n + 1) "{}" (.obj []) := by
  have h := reads_of_obj (n := n) (t := "}") (v := .obj [])
    (runs_congr (by decide) (runs_parseObject_empty n))
  exact h

/-- **The flat text reads back** — every value within the budget. -/
theorem reads_flatText : ∀ (d : Nat) (v : JsonValue), depth v ≤ d → Reads d (flatText v) v
  | 0, v, h => absurd h (by have := depth_pos v; omega)
  | n + 1, .null, _ => reads_null n
  | n + 1, .bool true, _ => reads_true n
  | n + 1, .bool false, _ => reads_false n
  | n + 1, .num m, _ => reads_num n m
  | n + 1, .str s, _ => reads_str n s
  | n + 1, .arr [], _ => by rw [flatText, flatItems]; exact reads_arr_nil n
  | n + 1, .obj [], _ => by rw [flatText, flatMembers]; exact reads_obj_nil n
  | n + 1, .arr (x :: xs), h => by
    have hd := depthItems_le (items := x :: xs) (d := n) (by simp only [depth] at h; omega)
    have ih : ∀ y ∈ x :: xs, Reads n (flatText y) y := fun y hy => reads_flatText n y (hd y hy)
    rw [flatText, flatItems_cons]
    have hr := runs_parseArray_ws n "" " " "" "" (flatText x) x (xs.map fun y => (flatText y, y))
      allWs_nil allWs_space allWs_nil allWs_nil (fun _ => rfl) (ih x (by simp))
      (fun p hp => by
        simp only [List.mem_map] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        exact ih y (by simp [hy]))
    simp only [List.map_map, String.append_empty] at hr
    have e : (fun p : String × JsonValue => p.2) ∘ (fun y => (flatText y, y)) = id := rfl
    rw [e, List.map_id] at hr
    rw [String.append_assoc]
    refine reads_of_arr ?_
    simpa [String.append_assoc, Function.comp_def] using hr
  | n + 1, .obj (m :: ms), h => by
    have hd := depthMembers_le (ms := m :: ms) (d := n) (by simp only [depth] at h; omega)
    have ih : ∀ kv ∈ m :: ms, Reads n (flatText kv.2) kv.2 :=
      fun kv hkv => reads_flatText n kv.2 (hd kv hkv)
    rw [flatText, flatMembers_cons]
    have hr := runs_parseObject_ws n "" " " " " "" "" (flatMem m) (ms.map flatMem)
      allWs_nil allWs_space allWs_space allWs_nil allWs_nil (fun _ => rfl) (ih m (by simp))
      (fun p hp => by
        simp only [List.mem_map] at hp
        obtain ⟨kv, hkv, rfl⟩ := hp
        exact ih kv (by simp [hkv]))
    simp only [List.map_map, String.append_empty] at hr
    rw [String.append_assoc]
    refine reads_of_obj ?_
    simpa [String.append_assoc, Function.comp_def, flatMem] using hr

theorem prettyAt_arr_cons (ind : String) (lead : Nat) (x : JsonValue) (xs : List JsonValue) :
    prettyAt ind lead (.arr (x :: xs)) =
      if ind.length + lead + (flatText (.arr (x :: xs))).length ≤ prettyWidth then
        flatText (.arr (x :: xs))
      else "[\n" ++ prettyItems (ind ++ "  ") (x :: xs) ++ "\n" ++ ind ++ "]" := by
  rw [prettyAt]
  all_goals simp

theorem prettyAt_obj_cons (ind : String) (lead : Nat) (m : String × JsonValue)
    (ms : List (String × JsonValue)) :
    prettyAt ind lead (.obj (m :: ms)) =
      if ind.length + lead + (flatText (.obj (m :: ms))).length ≤ prettyWidth then
        flatText (.obj (m :: ms))
      else "{\n" ++ prettyMembers (ind ++ "  ") (m :: ms) ++ "\n" ++ ind ++ "}" := by
  rw [prettyAt]
  all_goals simp

/-- A scalar is written flat. -/
theorem prettyAt_scalar (ind : String) (lead : Nat) (v : JsonValue)
    (h : ∀ items, v ≠ .arr items) (h' : ∀ ms, v ≠ .obj ms) :
    prettyAt ind lead v = flatText v := by
  cases v with
  | arr items => exact absurd rfl (h items)
  | obj ms => exact absurd rfl (h' ms)
  | _ => rw [prettyAt] <;> simp

/-- **The pretty text reads back** — every value within the budget, at every
indentation and lead, in either layout. -/
theorem reads_prettyAt : ∀ (d : Nat) (ind : String) (lead : Nat) (v : JsonValue),
    AllWs ind.toUTF8 → depth v ≤ d → Reads d (prettyAt ind lead v) v
  | 0, _, _, v, _, h => absurd h (by have := depth_pos v; omega)
  | n + 1, ind, lead, .arr [], _, _ => by rw [prettyAt]; exact reads_arr_nil n
  | n + 1, ind, lead, .obj [], _, _ => by rw [prettyAt]; exact reads_obj_nil n
  | n + 1, ind, lead, .arr (x :: xs), hind, h => by
    rw [prettyAt_arr_cons]
    split
    · exact reads_flatText (n + 1) _ h
    · have hd := depthItems_le (items := x :: xs) (d := n) (by simp only [depth] at h; omega)
      have hind' : AllWs (ind ++ "  ").toUTF8 := allWs_str_append hind allWs_two
      have hnl : AllWs ("\n" ++ (ind ++ "  ")).toUTF8 := allWs_str_append allWs_nl hind'
      have hnl0 : AllWs ("\n" ++ ind).toUTF8 := allWs_str_append allWs_nl hind
      have ih : ∀ y ∈ x :: xs, Reads n (prettyAt (ind ++ "  ") 0 y) y :=
        fun y hy => reads_prettyAt n (ind ++ "  ") 0 y hind' (hd y hy)
      have htl : ∀ p ∈ xs.map (fun y => (prettyAt (ind ++ "  ") 0 y, y)), Reads n p.1 p.2 := by
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        exact ih y (by simp [hy])
      rw [prettyItems_cons, str_lbracket_nl]
      cases xs with
      | nil =>
        have hr := runs_parseArray_ws n ("\n" ++ (ind ++ "  ")) ("\n" ++ (ind ++ "  "))
          ("\n" ++ ind) "" (prettyAt (ind ++ "  ") 0 x) x []
          hnl hnl hnl0 allWs_nil (fun _ => rfl) (ih x (by simp)) (by simp)
        simp only [List.map_nil, join_nil', String.append_empty] at hr ⊢
        simp only [String.append_assoc] at hr ⊢
        refine reads_of_arr ?_
        simpa using hr
      | cons y ys =>
        have hr := runs_parseArray_ws n ("\n" ++ (ind ++ "  ")) ("\n" ++ (ind ++ "  "))
          "" ("\n" ++ ind) (prettyAt (ind ++ "  ") 0 x) x
          ((y :: ys).map (fun y => (prettyAt (ind ++ "  ") 0 y, y)))
          hnl hnl allWs_nil hnl0 (fun h => by simp at h) (ih x (by simp)) htl
        simp only [List.map_map, String.append_empty] at hr
        have e : (fun p : String × JsonValue => p.2) ∘ (fun y => (prettyAt (ind ++ "  ") 0 y, y)) = id :=
          rfl
        rw [e, List.map_id] at hr
        simp only [String.append_assoc] at hr ⊢
        refine reads_of_arr ?_
        simpa [Function.comp_def, String.append_assoc] using hr
  | n + 1, ind, lead, .obj (m :: ms), hind, h => by
    rw [prettyAt_obj_cons]
    split
    · exact reads_flatText (n + 1) _ h
    · have hd := depthMembers_le (ms := m :: ms) (d := n) (by simp only [depth] at h; omega)
      have hind' : AllWs (ind ++ "  ").toUTF8 := allWs_str_append hind allWs_two
      have hnl : AllWs ("\n" ++ (ind ++ "  ")).toUTF8 := allWs_str_append allWs_nl hind'
      have hnl0 : AllWs ("\n" ++ ind).toUTF8 := allWs_str_append allWs_nl hind
      have ih : ∀ kv ∈ m :: ms, Reads n (prettyMem (ind ++ "  ") kv).2.1 kv.2 :=
        fun kv hkv => reads_prettyAt n (ind ++ "  ") _ kv.2 hind' (hd kv hkv)
      have htl : ∀ p ∈ ms.map (prettyMem (ind ++ "  ")), Reads n p.2.1 p.2.2 := by
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨kv, hkv, rfl⟩ := hp
        exact ih kv (by simp [hkv])
      rw [prettyMembers_cons, str_lbrace_nl]
      cases ms with
      | nil =>
        have hr := runs_parseObject_ws n ("\n" ++ (ind ++ "  ")) ("\n" ++ (ind ++ "  ")) " "
          ("\n" ++ ind) "" (prettyMem (ind ++ "  ") m) []
          hnl hnl allWs_space hnl0 allWs_nil (fun _ => rfl) (ih m (by simp)) (by simp)
        simp only [List.map_nil, join_nil', String.append_empty] at hr ⊢
        simp only [String.append_assoc] at hr ⊢
        refine reads_of_obj ?_
        simpa [prettyMem] using hr
      | cons m' ms =>
        have hr := runs_parseObject_ws n ("\n" ++ (ind ++ "  ")) ("\n" ++ (ind ++ "  ")) " "
          "" ("\n" ++ ind) (prettyMem (ind ++ "  ") m) ((m' :: ms).map (prettyMem (ind ++ "  ")))
          hnl hnl allWs_space allWs_nil hnl0 (fun h => by simp at h) (ih m (by simp)) htl
        simp only [List.map_map, String.append_empty] at hr
        simp only [String.append_assoc] at hr ⊢
        refine reads_of_obj ?_
        simpa [Function.comp_def, String.append_assoc, prettyMem] using hr
  | n + 1, ind, lead, .null, _, h => by
    rw [prettyAt_scalar _ _ _ (by simp) (by simp)]; exact reads_flatText _ _ h
  | n + 1, ind, lead, .bool b, _, h => by
    rw [prettyAt_scalar _ _ _ (by simp) (by simp)]; exact reads_flatText _ _ h
  | n + 1, ind, lead, .num m, _, h => by
    rw [prettyAt_scalar _ _ _ (by simp) (by simp)]; exact reads_flatText _ _ h
  | n + 1, ind, lead, .str s, _, h => by
    rw [prettyAt_scalar _ _ _ (by simp) (by simp)]; exact reads_flatText _ _ h

/-! ## The law -/

/-- **What `pretty` writes, `parse` reads back as the same value** — every
value whose nesting is within the budget, in whichever layout the 80-column
decision chose for each container. -/
theorem parse_pretty {v : JsonValue} {d : Nat} (h : depth v ≤ d) : parse (pretty v) d = .ok v := by
  have r := reads_prettyAt d "" 0 v allWs_nil h
  obtain ⟨hp, hw, -⟩ := r.head
  exact parseComplete_of_runsBefore r.runs hp hw

/-- **The read-back law at the parser's default bound**: `pretty` is total, and
for every value `parse` would accept (`depth v ≤ defaultMaxDepth`), its text
reads back as the value. -/
theorem pretty_round_trip {v : JsonValue} (h : depth v ≤ defaultMaxDepth) :
    parse (pretty v) = .ok v :=
  parse_pretty h

end JsonValue
end Rfc8259
