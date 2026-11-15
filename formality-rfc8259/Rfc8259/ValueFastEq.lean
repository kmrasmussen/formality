-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.ValueFast
public import Parse.Theory
public import Parse.Laws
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
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.Value
import all Rfc8259.ValueFast

public section

namespace Rfc8259.JsonValue.Fast
open Parse

open Parse Parse.Parser

/-! ## `Forward`: what every parser of the group does to a cursor

A success returns a cursor into the same input, not behind the start; a
failure is reported at or after the start and carries no context frame (the
JSON parsers push none). The fast parser relies on all three: it continues on
its own byte array at the offset a specification parser returned, and it
reports the furthest failure of a backtracking choice as the specification's
`orElse` does. `Parse.Theory.Preserves` names the first of these and notes
that the `Parser` type does not enforce it; here it is proved for each parser
used. -/

/-- The three facts, for one result of a parser run at `c`.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Fwd {α : Type} (c : Cursor) : Result α → Prop
  | .ok _ r => r.input = c.input ∧ c.pos ≤ r.pos
  | .err e => c.pos ≤ e.pos ∧ e.context = []

/-- `p` is forward at every cursor. A structure rather than a `∀`, so that
`intro` does not see through it. -/
structure Forward {k : Bool} {α : Type} (p : Parser k α) : Prop where
  fwd : ∀ c, Fwd c (p.run c)

section Forward
variable {α β : Type} {k k₁ k₂ : Bool}

theorem Fwd.trans {c r : Cursor} {x : Result α} (h : Fwd r x) (hi : r.input = c.input)
    (hp : c.pos ≤ r.pos) : Fwd c x := by
  cases x with
  | ok a r' => exact ⟨h.1.trans hi, Nat.le_trans hp h.2⟩
  | err e => exact ⟨Nat.le_trans hp h.1, h.2⟩

theorem forward_satisfy (pred : UInt8 → Bool) (e : String) : Forward (satisfy pred e) := by
  refine ⟨fun c => ?_⟩
  rw [run_satisfy]
  split
  · exact ⟨Nat.le_refl _, rfl⟩
  · split
    · exact ⟨rfl, by rw [Cursor.pos_drop]; have := c.hle; omega⟩
    · exact ⟨Nat.le_refl _, rfl⟩

theorem forward_pure (a : α) : Forward (Parser.pure a) :=
  ⟨fun c => by rw [run_pure]; exact ⟨rfl, Nat.le_refl _⟩⟩

theorem forward_fail (e : String) : Forward (Parser.fail e : Parser k α) :=
  ⟨fun c => by rw [run_fail]; exact ⟨Nat.le_refl _, rfl⟩⟩

theorem forward_bind {p : Parser k₁ α} {f : α → Parser k₂ β} (hp : Forward p)
    (hf : ∀ a, Forward (f a)) : Forward (Parser.bind p f) := by
  refine ⟨fun c => ?_⟩
  rw [run_bind]
  have h := hp.fwd c
  revert h
  cases p.run c with
  | ok a r => intro h; exact ((hf a).fwd r).trans h.1 h.2
  | err e => intro h; exact h

theorem forward_map {p : Parser k α} (f : α → β) (hp : Forward p) : Forward (Parser.map f p) := by
  refine ⟨fun c => ?_⟩
  rw [run_map]
  have h := hp.fwd c
  revert h
  cases p.run c with
  | ok a r => intro h; exact h
  | err e => intro h; exact h

theorem forward_seqRight {p : Parser k₁ α} {q : Parser k₂ β} (hp : Forward p) (hq : Forward q) :
    Forward (Parser.seqRight p q) := seqRight_eq p q ▸ forward_bind hp (fun _ => hq)

theorem forward_seqLeft {p : Parser k₁ α} {q : Parser k₂ β} (hp : Forward p) (hq : Forward q) :
    Forward (Parser.seqLeft p q) := seqLeft_eq p q ▸ forward_bind hp (fun _ => forward_map _ hq)

theorem forward_cast {p : Parser k₁ α} (h : k₁ = k₂) (hp : Forward p) :
    Forward (Parser.cast h p) := ⟨fun c => by rw [run_cast]; exact hp.fwd c⟩

theorem forward_weaken {p : Parser true α} (hp : Forward p) : Forward (Parser.weaken p) :=
  ⟨fun c => by rw [run_weaken]; exact hp.fwd c⟩

theorem forward_label {p : Parser k α} (s : String) (hp : Forward p) :
    Forward (Parser.label p s) := by
  refine ⟨fun c => ?_⟩
  rw [run_label]
  have h := hp.fwd c
  revert h
  cases p.run c with
  | ok a r => intro h; exact h
  | err e => intro h; exact h

theorem forward_orElse {p : Parser k₁ α} {q : Parser k₂ α} (hp : Forward p) (hq : Forward q) :
    Forward (Parser.orElse p q) := by
  refine ⟨fun c => ?_⟩
  rw [run_orElse]
  have h₁ := hp.fwd c
  have h₂ := hq.fwd c
  revert h₁ h₂
  cases p.run c with
  | ok a r => intro h _; exact h
  | err e₁ =>
    cases q.run c with
    | ok a r => intro _ h; exact h
    | err e₂ =>
      intro h₁ h₂
      by_cases hc : e₂.pos ≥ e₁.pos
      · simp only [hc, ite_true]; exact h₂
      · simp only [hc, ite_false]; exact h₁

theorem forward_optional {p : Parser k α} (hp : Forward p) : Forward (Parser.optional p) := by
  refine ⟨fun c => ?_⟩
  rw [run_optional]
  have h := hp.fwd c
  revert h
  cases p.run c with
  | ok a r => intro h; exact h
  | err e => intro _; exact ⟨rfl, Nat.le_refl _⟩

/-- A cursor `n` bytes on is forward of where it started. -/
theorem fwd_drop {α : Type} (c : Cursor) (a : α) (n : Nat) : Fwd c (.ok a (c.drop n)) :=
  ⟨rfl, by rw [Cursor.pos_drop]; have := c.hle; omega⟩

theorem forward_bytes1 (lit : ByteArray) (h : 0 < lit.size) : Forward (Parser.bytes1 lit h) := by
  refine ⟨fun c => ?_⟩
  rw [run_bytes1]
  cases hr : (bytes lit).run c with
  | ok u r => rw [(run_bytes_eq_ok_iff.mp hr).2]; exact fwd_drop c u _
  | err e => exact run_bytes_err hr

theorem forward_takeWhile (pred : UInt8 → Bool) : Forward (Parser.takeWhile pred) :=
  ⟨fun c => by rw [run_takeWhile]; exact fwd_drop c _ _⟩

theorem forward_takeWhile1 (pred : UInt8 → Bool) (e : String) :
    Forward (Parser.takeWhile1 pred e) := by
  refine ⟨fun c => ?_⟩
  cases hr : (takeWhile1 pred e).run c with
  | err er => have := run_takeWhile1_err hr; exact ⟨Nat.le_of_eq this.1.symm, this.2⟩
  | ok b r =>
    have hne : c.rest.takeWhile pred ≠ [] := fun h0 => by
      obtain ⟨_, he⟩ := run_takeWhile1_eq_err_iff.mpr h0
      rw [hr] at he; cases he
    rw [run_takeWhile1_of_ne_nil hne, run_takeWhile] at hr
    cases hr; exact fwd_drop c _ _

theorem forward_many {p : Parser true α} (hp : Forward p) : Forward (Parser.many p) := by
  refine ⟨fun c => ?_⟩
  cases hr : (many p).run c with
  | err e =>
    obtain ⟨xs, r, h⟩ := run_many_exists p c
    rw [hr] at h; cases h
  | ok xs r =>
    have hrun := run_many_eq_ok_iff.mp hr
    clear hr
    generalize xs.toList = l at hrun
    induction hrun with
    | stop _ => exact ⟨rfl, Nat.le_refl _⟩
    | @step c' _ _ _ _ h1 _ _ ih =>
      have h := hp.fwd c'; rw [h1] at h
      exact ⟨ih.1.trans h.1, Nat.le_trans h.2 ih.2⟩
    | @stall c' _ _ h1 _ =>
      have h := hp.fwd c'; rw [h1] at h
      exact h


/-- Discharge `Forward p` for a `p` built from the combinators above. -/
macro "forward" : tactic => `(tactic| repeat' first
  | with_reducible exact forward_satisfy _ _ | with_reducible exact forward_pure _
  | with_reducible exact forward_fail _ | with_reducible exact forward_bytes1 _ _
  | with_reducible exact forward_takeWhile _ | with_reducible exact forward_takeWhile1 _ _
  | with_reducible apply forward_cast | with_reducible apply forward_weaken
  | with_reducible apply forward_label | with_reducible apply forward_map
  | with_reducible apply forward_seqRight | with_reducible apply forward_seqLeft
  | with_reducible apply forward_orElse | with_reducible apply forward_optional
  | with_reducible apply forward_many | with_reducible apply forward_bind
  | intro _ | split | dsimp only)

theorem forward_hex4 : Forward hex4 := by unfold hex4; forward
theorem forward_unicodeEscape : Forward unicodeEscape := by
  unfold unicodeEscape; forward; all_goals exact forward_hex4
theorem forward_stringChar : Forward stringChar := by
  unfold stringChar; forward; exact forward_unicodeEscape
theorem forward_literal : Forward literal := by unfold literal; forward
theorem forward_intDigits : Forward intDigits := by unfold intDigits; forward
theorem forward_number : Forward number := by
  unfold number; forward; exact forward_intDigits

end Forward

/-! ## Cursors, whitespace, single bytes -/

theorem cursorAt_self (c : Cursor) : cursorAt c.input c.pos = c := by
  unfold cursorAt; rw [dite_eq_left c.hle]

theorem byteIs_lt {b : ByteArray} {i : Nat} {x : UInt8} (h : byteIs b i x = true) : i < b.size := by
  unfold byteIs at h; split at h
  · assumption
  · exact absurd h (by decide)

theorem byteIs_get {b : ByteArray} {i : Nat} {x : UInt8} (h : byteIs b i x = true) :
    b[i]'(byteIs_lt h) = x := by
  unfold byteIs at h; rw [dite_eq_left (byteIs_lt h)] at h; exact beq_iff_eq.mp h

theorem byteIs_of_get {b : ByteArray} {i : Nat} {x : UInt8} (h : i < b.size) (hx : b[i] = x) :
    byteIs b i x = true := by
  unfold byteIs; rw [dite_eq_left h]; exact beq_iff_eq.mpr hx

theorem byteIs_false {b : ByteArray} {i : Nat} {x : UInt8} (h : ∀ h : i < b.size, b[i] ≠ x) :
    byteIs b i x = false := by
  unfold byteIs; split
  · exact (beq_eq_false_iff_ne).mpr (h ‹_›)
  · rfl

theorem byteIs_false_ne {b : ByteArray} {i : Nat} {x : UInt8} (hb : byteIs b i x = false) :
    ∀ h : i < b.size, b[i] ≠ x := by
  intro h hx; rw [byteIs_of_get h hx] at hb; exact absurd hb (by decide)

/-- A failure at exactly `p`, with no context frame.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Fails {α : Type} (r : Result α) (p : Nat) : Prop := ∃ e, r = .err e ∧ e.pos = p ∧ e.context = []

theorem skipWs_succ {b : ByteArray} {i : Nat} (h : i < b.size) (hw : isWs b[i] = true) :
    skipWs b i = skipWs b (i + 1) := by
  rw [skipWs, dite_eq_left h, ite_eq_left hw]

theorem skipWs_stop {b : ByteArray} {i : Nat} (h : ∀ h : i < b.size, isWs b[i] = false) :
    skipWs b i = i := by
  rw [skipWs]
  split
  · next hl => rw [ite_eq_right (by rw [h hl]; decide)]
  · rfl

theorem le_skipWs (b : ByteArray) (i : Nat) : i ≤ skipWs b i := by
  induction i using skipWs.induct b with
  | case1 i h hw ih => rw [skipWs_succ h hw]; omega
  | case2 i h hw => rw [skipWs_stop (fun _ => by simpa using hw)]; exact Nat.le_refl _
  | case3 i h => rw [skipWs_stop (fun h' => absurd h' h)]; exact Nat.le_refl _

theorem skipWs_le (b : ByteArray) (i : Nat) (hi : i ≤ b.size) : skipWs b i ≤ b.size := by
  induction i using skipWs.induct b with
  | case1 i h hw ih => rw [skipWs_succ h hw]; exact ih h
  | case2 i h hw => rw [skipWs_stop (fun _ => by simpa using hw)]; exact hi
  | case3 i h => rw [skipWs_stop (fun h' => absurd h' h)]; exact hi

theorem satisfy_run_ok {pred : UInt8 → Bool} {e : String} {c : Cursor}
    (h : c.pos < c.input.size) (hp : pred c.input[c.pos] = true) :
    (satisfy pred e).run c = .ok c.input[c.pos] ⟨c.input, c.pos + 1, h⟩ := by
  rw [run_satisfy_of_cons (Cursor.rest_eq_cons_of_lt c h) hp, Cursor.drop_one_of_lt c h]

theorem fails_satisfy {pred : UInt8 → Bool} {e : String} {c : Cursor}
    (h : ∀ h : c.pos < c.input.size, pred c.input[c.pos] = false) :
    Fails ((satisfy pred e).run c) c.pos := by
  rw [run_satisfy]
  rcases Nat.lt_or_ge c.pos c.input.size with hl | hl
  · rw [Cursor.rest_eq_cons_of_lt c hl]
    simp only [h hl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl⟩
  · rw [(Cursor.rest_eq_nil_iff_pos c).mpr (Nat.le_antisymm c.hle hl)]
    exact ⟨_, rfl, rfl, rfl⟩

/-- `ws` stops where `skipWs` does. -/
theorem ws_run (c : Cursor) :
    ws.run c = .ok () ⟨c.input, skipWs c.input c.pos, skipWs_le _ _ c.hle⟩ := by
  obtain ⟨b, i, hi⟩ := c
  induction i using skipWs.induct b with
  | case1 i h hw ih =>
    have ih := ih h
    rw [ws] at ih ⊢
    rw [run_skipMany_of_ok (satisfy_run_ok (c := ⟨b, i, hi⟩) h hw)
      (by simp only [Cursor.remaining]; omega), ih]
    simp only [skipWs_succ h hw]
  | case2 i h hw =>
    have hw' : isWs b[i] = false := by simpa using hw
    obtain ⟨e, he, -, -⟩ := fails_satisfy (pred := isWs) (e := "whitespace") (c := ⟨b, i, hi⟩)
      (fun _ => hw')
    rw [ws, run_skipMany_of_err he]
    simp only [skipWs_stop (fun _ => hw')]
  | case3 i h =>
    obtain ⟨e, he, -, -⟩ := fails_satisfy (pred := isWs) (e := "whitespace") (c := ⟨b, i, hi⟩)
      (fun h' => absurd h' h)
    rw [ws, run_skipMany_of_err he]
    simp only [skipWs_stop (fun h' => absurd h' h)]


theorem bytes1_one_ok {lit : ByteArray} (h1 : lit.size = 1) (h0 : 0 < lit.size) (c : Cursor)
    (hb : byteIs c.input c.pos (lit[0]'h0) = true) :
    (Parser.bytes1 lit h0).run c = .ok () ⟨c.input, c.pos + 1, byteIs_lt hb⟩ := by
  have hlt := byteIs_lt hb
  have hl : lit.data.toList = [lit[0]'h0] := by
    apply List.ext_getElem (by simp [h1])
    intro n hn _
    have : n = 0 := by simp [h1] at hn; omega
    subst this; simp [ByteArray.getElem_eq_getElem_data]
  rw [run_bytes1, run_bytes_of_prefix ⟨(c.drop 1).rest, ?_⟩, h1, Cursor.drop_one_of_lt c hlt]
  rw [hl, Cursor.rest_eq_cons_of_lt c hlt, byteIs_get hb]; rfl

theorem bytes1_fails {lit : ByteArray} (h0 : 0 < lit.size) (c : Cursor)
    (hb : byteIs c.input c.pos (lit[0]'h0) = false) : Fails ((Parser.bytes1 lit h0).run c) c.pos := by
  have hx : c.rest.head? ≠ some (lit[0]'h0) := by
    rw [Cursor.head?_rest]
    intro heq
    rcases Nat.lt_or_ge c.pos c.input.size with hl | hl
    · rw [getElem?_pos c.input c.pos hl] at heq
      exact byteIs_false_ne hb hl (Option.some.inj heq)
    · rw [getElem?_neg c.input c.pos (Nat.not_lt.mpr hl)] at heq; cases heq
  obtain ⟨s, hs⟩ := run_bytes_eq_err_of_head h0 hx
  rw [run_bytes1]
  exact ⟨_, hs, rfl, rfl⟩

/-! ## `Agrees`: a specification result and a fast step say the same thing -/

/-- The specification's result at `c` and the fast parser's step agree: the
same value at the same offset, on the same input; or a failure at the same
offset, carrying no context frame. Both also say the result is not behind
`c`, which is what lets a backtracking choice be decided by offset alone.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def Agrees {α : Type} (c : Cursor) : Result α → Step α → Prop
  | .ok a r, s => r.input = c.input ∧ c.pos ≤ r.pos ∧ s = .ok a r.pos
  | .err e, s => c.pos ≤ e.pos ∧ e.context = [] ∧ s = .err e.pos

theorem Agrees.trans {α : Type} {c r : Cursor} {x : Result α} {s : Step α} (h : Agrees r x s)
    (hi : r.input = c.input) (hp : c.pos ≤ r.pos) : Agrees c x s := by
  cases x with
  | ok a r' => exact ⟨h.1.trans hi, Nat.le_trans hp h.2.1, h.2.2⟩
  | err e => exact ⟨Nat.le_trans hp h.1, h.2.1, h.2.2⟩

theorem Fails.agrees {α : Type} {c : Cursor} {x : Result α} (h : Fails x c.pos) :
    Agrees c x (.err c.pos) := by
  obtain ⟨e, rfl, hp, hc⟩ := h
  exact ⟨Nat.le_of_eq hp.symm, hc, by rw [hp]⟩

theorem Agrees.ofResult {α : Type} {c : Cursor} {x : Result α} (h : Fwd c x) :
    Agrees c x (Step.ofResult x) := by
  cases x with
  | ok a r => exact ⟨h.1, h.2, rfl⟩
  | err e => exact ⟨h.1, h.2, rfl⟩

/-- A choice whose first branch fails at the start agrees with its second. -/
theorem agrees_orElse_left {α : Type} {k₁ k₂ : Bool} {p : Parser k₁ α} {q : Parser k₂ α}
    {c : Cursor} {s : Step α} (hp : Fails (p.run c) c.pos) (hq : Agrees c (q.run c) s) :
    Agrees c ((Parser.orElse p q).run c) s := by
  obtain ⟨e₁, he₁, hp₁, _⟩ := hp
  rw [run_orElse]
  rw [he₁]
  revert hq
  cases q.run c with
  | ok a r => intro h; exact h
  | err e₂ =>
    intro h
    simp only
    rw [ite_eq_left (by rw [hp₁]; exact h.1)]
    exact h

/-- A choice whose second branch fails at the start agrees with its first. -/
theorem agrees_orElse_right {α : Type} {k₁ k₂ : Bool} {p : Parser k₁ α} {q : Parser k₂ α}
    {c : Cursor} {s : Step α} (hp : Agrees c (p.run c) s) (hq : Fails (q.run c) c.pos) :
    Agrees c ((Parser.orElse p q).run c) s := by
  obtain ⟨e₂, he₂, hp₂, hc₂⟩ := hq
  rw [run_orElse]
  revert hp
  cases p.run c with
  | ok a r => intro h; exact h
  | err e₁ =>
    intro h
    simp only
    rw [he₂]
    simp only
    by_cases hc : e₂.pos ≥ e₁.pos
    · rw [ite_eq_left hc]
      have : e₁.pos = e₂.pos := by have := h.1; omega
      exact ⟨by rw [hp₂]; exact Nat.le_refl _, hc₂, by rw [h.2.2, this]⟩
    · rw [ite_eq_right hc]; exact h

theorem fails_orElse {α : Type} {k₁ k₂ : Bool} {p : Parser k₁ α} {q : Parser k₂ α} {c : Cursor}
    (hp : Fails (p.run c) c.pos) (hq : Fails (q.run c) c.pos) :
    Fails ((Parser.orElse p q).run c) c.pos := by
  obtain ⟨e₁, he₁, hp₁, _⟩ := hp
  obtain ⟨e₂, he₂, hp₂, hc₂⟩ := hq
  rw [run_orElse]
  rw [he₁, he₂]
  simp only
  rw [ite_eq_left (by omega)]
  exact ⟨e₂, rfl, hp₂, hc₂⟩

theorem fails_bind {α β : Type} {k₁ k₂ : Bool} {p : Parser k₁ α} {f : α → Parser k₂ β}
    {c : Cursor} {n : Nat} (hp : Fails (p.run c) n) : Fails ((Parser.bind p f).run c) n := by
  obtain ⟨e, he, h1, h2⟩ := hp
  rw [run_bind]
  rw [he]; exact ⟨e, rfl, h1, h2⟩

theorem fails_map {α β : Type} {k : Bool} {p : Parser k α} (f : α → β) {c : Cursor} {n : Nat}
    (hp : Fails (p.run c) n) : Fails ((Parser.map f p).run c) n := by
  obtain ⟨e, he, h1, h2⟩ := hp
  rw [run_map]
  rw [he]; exact ⟨e, rfl, h1, h2⟩

/-! ## Running combinators: the success equations -/

section Runs
variable {α β : Type} {k₁ k₂ : Bool}

theorem bind_run_ok {p : Parser k₁ α} {f : α → Parser k₂ β} {c r : Cursor} {a : α}
    (h : p.run c = Result.ok a r) : (Parser.bind p f).run c = (f a).run r :=
  run_bind_of_ok h

theorem seqRight_run_ok {p : Parser k₁ α} {q : Parser k₂ β} {c r : Cursor} {a : α}
    (h : p.run c = Result.ok a r) : (Parser.seqRight p q).run c = q.run r := by
  rw [seqRight_eq]; exact run_bind_of_ok h

theorem seqRight_run_err {p : Parser k₁ α} {q : Parser k₂ β} {c : Cursor} {e : Error}
    (h : p.run c = Result.err e) : (Parser.seqRight p q).run c = Result.err e :=
  run_seqRight_of_err h

theorem seqLeft_run_err {p : Parser k₁ α} {q : Parser k₂ β} {c : Cursor} {e : Error}
    (h : p.run c = Result.err e) : (Parser.seqLeft p q).run c = Result.err e :=
  run_seqLeft_of_err h

theorem seqLeft_run_ok {p : Parser k₁ α} {q : Parser k₂ β} {c r : Cursor} {a : α}
    (h : p.run c = Result.ok a r) :
    (Parser.seqLeft p q).run c = (Parser.map (fun _ => a) q).run r := by
  rw [seqLeft_eq]; exact run_bind_of_ok h

theorem map_run_ok {p : Parser k₁ α} (f : α → β) {c r : Cursor} {a : α}
    (h : p.run c = Result.ok a r) : (Parser.map f p).run c = Result.ok (f a) r :=
  run_map_of_ok h

theorem map_run_err {p : Parser k₁ α} (f : α → β) {c : Cursor} {e : Error}
    (h : p.run c = Result.err e) : (Parser.map f p).run c = Result.err e :=
  run_map_of_err h

theorem bind_run_err {p : Parser k₁ α} {f : α → Parser k₂ β} {c : Cursor} {e : Error}
    (h : p.run c = Result.err e) : (Parser.bind p f).run c = Result.err e :=
  run_bind_of_err h

theorem orElse_run_ok {p : Parser k₁ α} {q : Parser k₂ α} {c r : Cursor} {a : α}
    (h : p.run c = Result.ok a r) : (Parser.orElse p q).run c = Result.ok a r :=
  run_orElse_of_ok h

theorem orElse_run_right {p : Parser k₁ α} {q : Parser k₂ α} {c r : Cursor} {a : α} {e : Error}
    (hp : p.run c = Result.err e) (h : (Parser.orElse p q).run c = Result.ok a r) : q.run c = Result.ok a r := by
  rw [run_orElse, hp] at h
  revert h
  cases q.run c with
  | ok a' r' => intro h; exact h
  | err e₂ => intro h; cases h

/-- The cursor one byte on. -/
abbrev Cursor.succ (c : Cursor) (h : c.pos < c.input.size) : Cursor := ⟨c.input, c.pos + 1, h⟩

end Runs

/-! ## Strings -/

/-- The bytes `jsonString` decodes: its parts, concatenated. -/
def flat (parts : Array (Array UInt8)) : Array UInt8 := parts.foldl (fun acc a => acc ++ a) #[]

theorem flat_push (parts : Array (Array UInt8)) (a : Array UInt8) :
    flat (parts.push a) = flat parts ++ a := by
  simp [flat]

/-- What `jsonString` does after its parts: the closing quote, then one
decode. Text identical to `jsonString`'s, so that `jsonString_eq` is `rfl`. -/
def strTail (parts : Array (Array UInt8)) : Parser (true || false) String :=
  Parser.bytes1 "\"".toUTF8 *>>
    (let bytes := parts.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
     match String.fromUTF8? (ByteArray.mk bytes) with
     | some str => Parser.pure str
     | none => Parser.fail "well-formed UTF-8 in string")

theorem jsonString_eq :
    jsonString = Parser.cast rfl (Parser.bytes1 "\"".toUTF8 *>> Parser.many stringChar >>== strTail) :=
  (rfl)

theorem extract_succ_data (b : ByteArray) {run i : Nat} (hr : run ≤ i) (h : i < b.size) :
    (b.extract run (i + 1)).data = (b.extract run i).data.push b[i] := by
  rw [ByteArray.data_extract, ByteArray.data_extract, Array.extract_succ_right (by omega) h]
  rfl

theorem stringChar_unescaped (c : Cursor) (h : c.pos < c.input.size)
    (hu : isUnescaped c.input[c.pos] = true) :
    stringChar.run c = .ok #[c.input[c.pos]] (Cursor.succ c h) := by
  unfold stringChar
  exact orElse_run_ok (map_run_ok _ (satisfy_run_ok h hu))

theorem quote_lit : "\"".toUTF8.size = 1 ∧ "\"".toUTF8[0]'(by decide) = 0x22 := ⟨rfl, rfl⟩
theorem bslash_lit : "\\".toUTF8.size = 1 ∧ "\\".toUTF8[0]'(by decide) = 0x5C := ⟨rfl, rfl⟩

theorem stringChar_fails (c : Cursor) (hb : byteIs c.input c.pos 0x5C = false)
    (hu : ∀ h : c.pos < c.input.size, isUnescaped c.input[c.pos] = false) :
    Fails (stringChar.run c) c.pos := by
  unfold stringChar
  refine fails_orElse (fails_map _ (fails_satisfy hu)) ?_
  exact fails_bind (fails_bind (bytes1_fails (by decide) c (by rw [bslash_lit.2]; exact hb)))

theorem Forward.monotone {k : Bool} {α : Type} {p : Parser k α} (h : Forward p) :
    Theory.Monotone p := by
  intro c a r hr
  have := h.fwd c
  rw [hr] at this
  exact this.2

theorem stringChar_consumes (c : Cursor) (hb : byteIs c.input c.pos 0x5C = true) {v : Array UInt8}
    {r : Cursor} (h : stringChar.run c = .ok v r) : c.pos < r.pos := by
  have hl := byteIs_lt hb
  have hu : isUnescaped c.input[c.pos] = false := by rw [byteIs_get hb]; decide
  obtain ⟨e, he, -, -⟩ := fails_map (fun b => (#[b] : Array UInt8))
    (fails_satisfy (pred := isUnescaped) (e := "unescaped character") (c := c) (fun _ => hu))
  unfold stringChar at h
  have h2 := orElse_run_right he h
  refine Theory.bind_consuming_left
    (Theory.seqRight_consuming_left (bytes1_consuming _ (by decide))
      (forward_satisfy _ _).monotone)
    (fun e => Forward.monotone (by forward; exact forward_unicodeEscape)) c v r h2

theorem cursorAt_mk (b : ByteArray) (i : Nat) (hi : i ≤ b.size) : cursorAt b i = ⟨b, i, hi⟩ :=
  cursorAt_self ⟨b, i, hi⟩

/-- The closing quote is not at `c`: `strTail` fails there. -/
theorem strTail_fails (parts : Array (Array UInt8)) (c : Cursor)
    (hq : byteIs c.input c.pos 0x22 = false) : Fails ((strTail parts).run c) c.pos :=
  fails_bind (bytes1_fails (by decide) c (by rw [quote_lit.2]; exact hq))

/-- **The string scanner is `many stringChar` followed by `strTail`.** The
invariant: the parts the specification has read so far, concatenated, are the
fast scanner's closed bytes `acc` followed by its open run `run .. i`. -/
theorem strBody_agrees : ∀ (n : Nat) (b : ByteArray) (i : Nat) (hi : i ≤ b.size), b.size - i = n →
    ∀ (parts : Array (Array UInt8)) (acc : ByteArray) (run : Nat), run ≤ i →
    flat parts = acc.data ++ (b.extract run i).data →
    ∀ (xs : Array (Array UInt8)) (r : Cursor), (Parser.many stringChar).run ⟨b, i, hi⟩ = .ok xs r →
    Agrees ⟨b, i, hi⟩ ((strTail (parts ++ xs)).run r) (strBody b acc run i) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro b i hi hn parts acc run hrun hinv xs r hm
  by_cases hlt : i < b.size
  · by_cases hq : b[i] = 0x22
    · -- the closing quote: decode what was read
      obtain ⟨e, he, -, -⟩ := stringChar_fails ⟨b, i, hi⟩
        (byteIs_false (fun _ => by simp only [hq]; decide)) (fun _ => by simp only [hq]; decide)
      rw [run_many_of_err he] at hm
      cases hm
      rw [Array.append_empty]
      have hq' : byteIs b i 0x22 = true := byteIs_of_get hlt hq
      unfold strTail
      rw [seqRight_run_ok (bytes1_one_ok quote_lit.1 _ ⟨b, i, hi⟩ (by rw [quote_lit.2]; exact hq'))]
      have hbytes : ByteArray.mk (parts.foldl (fun acc a => acc ++ a) #[]) =
          acc ++ b.extract run i := by
        show ByteArray.mk (flat parts) = _
        rw [hinv, ← ByteArray.data_append]
      rw [strBody, dite_eq_left hlt]
      simp only [hq, BEq.rfl, ite_true]
      rw [hbytes]
      cases String.fromUTF8? (acc ++ b.extract run i) with
      | some str => dsimp only; rw [run_pure]; exact ⟨rfl, Nat.le_succ _, rfl⟩
      | none => dsimp only; rw [run_fail]; exact ⟨Nat.le_succ _, rfl, rfl⟩
    · by_cases hbs : b[i] = 0x5C
      · -- an escape: the specification's own `stringChar` reads it
        have hbs' : byteIs b i 0x5C = true := byteIs_of_get hlt hbs
        have hne : (b[i] == 0x22) = false := by rw [hbs]; decide
        cases hR : stringChar.run ⟨b, i, hi⟩ with
        | ok bytes rest =>
          have hfw := forward_stringChar.fwd ⟨b, i, hi⟩
          rw [hR] at hfw
          have hcons := stringChar_consumes _ hbs' hR
          obtain ⟨rb, rp, rh⟩ := rest
          obtain ⟨hrb, -⟩ := hfw
          simp only at hrb hcons
          subst rb
          have hdec : b.size - rp < b.size - i := by omega
          obtain ⟨xs', r', hm'⟩ := run_many_exists stringChar ⟨b, rp, rh⟩
          rw [run_many_of_ok hR (by simp only [Cursor.remaining]; omega) hm'] at hm

          injection hm with hx hr; subst hx hr
          rw [show parts ++ (#[bytes] ++ xs') = parts.push bytes ++ xs' by simp]
          rw [strBody, dite_eq_left hlt]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simp only [hbs, BEq.rfl, ↓reduceIte]
          rw [cursorAt_mk b i hi, hR]
          simp only
          rw [ite_eq_left hdec]
          refine @Agrees.trans _ ⟨b, i, hi⟩ ⟨b, rp, rh⟩ _ _ (ih (b.size - rp) (by omega) b rp rh rfl
            (parts.push bytes) (acc ++ b.extract run i ++ ⟨bytes⟩) rp (Nat.le_refl _) ?_ xs' r' hm')
            rfl (Nat.le_of_lt hcons)
          rw [flat_push, hinv, ByteArray.extract_same, ByteArray.data_append,
            ByteArray.data_append]
          simp
        | err e =>
          rw [run_many_of_err hR] at hm
          cases hm
          rw [Array.append_empty]
          have := (strTail_fails parts ⟨b, i, hi⟩
            (byteIs_false (fun _ => by simp only [hbs]; decide))).agrees
          rw [strBody, dite_eq_left hlt]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simp only [hbs, BEq.rfl, ↓reduceIte]
          rw [cursorAt_mk b i hi, hR]
          exact this
      · have hne : (b[i] == 0x22) = false := beq_eq_false_iff_ne.mpr hq
        have hne' : (b[i] == 0x5C) = false := beq_eq_false_iff_ne.mpr hbs
        by_cases hu : isUnescaped b[i] = true
        · -- an unescaped byte: the open run grows
          obtain ⟨xs', r', hm'⟩ := run_many_exists stringChar ⟨b, i + 1, hlt⟩
          rw [run_many_of_ok (stringChar_unescaped ⟨b, i, hi⟩ hlt hu)
            (by simp only [Cursor.remaining]; omega) hm'] at hm

          injection hm with hx hr; subst hx hr
          rw [show parts ++ (#[#[b[i]]] ++ xs') = parts.push #[b[i]] ++ xs' by simp]
          rw [strBody, dite_eq_left hlt]
          simp only [hne, hne', hu, Bool.false_eq_true, ite_false, ite_true]
          refine @Agrees.trans _ ⟨b, i, hi⟩ ⟨b, i + 1, hlt⟩ _ _ (ih (b.size - (i + 1)) (by omega) b (i + 1) hlt
            rfl _ acc run (by omega) ?_ xs' r' hm') rfl (Nat.le_succ _)
          rw [flat_push, hinv, extract_succ_data b hrun hlt]
          simp
        · -- a raw control byte: neither a character nor the end
          have hu' : isUnescaped b[i] = false := by simpa using hu
          obtain ⟨e, he, -, -⟩ := stringChar_fails ⟨b, i, hi⟩
            (byteIs_false (fun _ => hbs)) (fun _ => hu')
          rw [run_many_of_err he] at hm
          cases hm
          rw [Array.append_empty]
          have := (strTail_fails parts ⟨b, i, hi⟩ (byteIs_false (fun _ => hq))).agrees
          rw [strBody, dite_eq_left hlt]
          simp only [hne, hne', hu', Bool.false_eq_true, ite_false]
          exact this
  · -- the end of the input, with the string still open
    obtain ⟨e, he, -, -⟩ := stringChar_fails ⟨b, i, hi⟩
      (byteIs_false (fun h => absurd h hlt)) (fun h => absurd h hlt)
    rw [run_many_of_err he] at hm
    cases hm
    rw [Array.append_empty]
    have := (strTail_fails parts ⟨b, i, hi⟩ (byteIs_false (fun h => absurd h hlt))).agrees
    rw [strBody, dite_eq_right hlt]
    exact this

/-- `jsonString` at a cursor whose byte is `"`. -/
theorem jsonString_agrees (c : Cursor) :
    Agrees c (jsonString.run c) (str c.input c.pos) := by
  unfold str
  cases hq : byteIs c.input c.pos 0x22
  · simp only [Bool.false_eq_true, ite_false]
    rw [jsonString_eq]
    exact (fails_bind (fails_bind (bytes1_fails (by decide) c
      (by rw [quote_lit.2]; exact hq)))).agrees
  · simp only [ite_true]
    have hl := byteIs_lt hq
    rw [jsonString_eq]
    show Agrees c ((Parser.bind (Parser.seqRight (Parser.bytes1 _ _) (Parser.many stringChar))
      strTail).run c) _
    obtain ⟨xs, r, hm⟩ := run_many_exists stringChar (Cursor.succ c hl)
    rw [bind_run_ok ((seqRight_run_ok (bytes1_one_ok quote_lit.1 _ c
      (by rw [quote_lit.2]; exact hq))).trans hm)]
    obtain ⟨b, i, hi⟩ := c
    have := strBody_agrees _ b (i + 1) hl rfl #[] ByteArray.empty (i + 1) (Nat.le_refl _)
      (by simp [flat, ByteArray.extract_same]) xs r hm
    rw [Array.empty_append] at this
    exact @Agrees.trans _ ⟨b, i, hi⟩ ⟨b, i + 1, hl⟩ _ _ this rfl (Nat.le_succ _)

/-! ## The scalar branches, and what each branch refuses -/

theorem Agrees.fails {α : Type} {c : Cursor} {x : Result α} {p : Nat} (h : Agrees c x (.err p)) :
    Fails x p := by
  cases x with
  | ok a r => cases h.2.2
  | err e => exact ⟨e, rfl, by cases h.2.2; rfl, h.2.1⟩

theorem jsonString_fails (c : Cursor) (hq : byteIs c.input c.pos 0x22 = false) :
    Fails (jsonString.run c) c.pos := by
  have h := jsonString_agrees c
  unfold str at h
  rw [hq] at h
  exact Agrees.fails h

private theorem true_lit : "true".toUTF8[0]'(by decide) = 0x74 := rfl
private theorem false_lit : "false".toUTF8[0]'(by decide) = 0x66 := rfl
private theorem null_lit : "null".toUTF8[0]'(by decide) = 0x6E := rfl
theorem lbrack_lit : "[".toUTF8.size = 1 ∧ "[".toUTF8[0]'(by decide) = 0x5B := ⟨rfl, rfl⟩
theorem rbrack_lit : "]".toUTF8.size = 1 ∧ "]".toUTF8[0]'(by decide) = 0x5D := ⟨rfl, rfl⟩
theorem lbrace_lit : "{".toUTF8.size = 1 ∧ "{".toUTF8[0]'(by decide) = 0x7B := ⟨rfl, rfl⟩
theorem rbrace_lit : "}".toUTF8.size = 1 ∧ "}".toUTF8[0]'(by decide) = 0x7D := ⟨rfl, rfl⟩
theorem comma_lit : ",".toUTF8.size = 1 ∧ ",".toUTF8[0]'(by decide) = 0x2C := ⟨rfl, rfl⟩
theorem colon_lit : ":".toUTF8.size = 1 ∧ ":".toUTF8[0]'(by decide) = 0x3A := ⟨rfl, rfl⟩

theorem literal_fails (c : Cursor) (ht : byteIs c.input c.pos 0x74 = false)
    (hf : byteIs c.input c.pos 0x66 = false) (hn : byteIs c.input c.pos 0x6E = false) :
    Fails (literal.run c) c.pos := by
  unfold literal
  exact fails_orElse (fails_map _ (bytes1_fails _ c (by rw [true_lit]; exact ht)))
    (fails_orElse (fails_map _ (bytes1_fails _ c (by rw [false_lit]; exact hf)))
      (fails_map _ (bytes1_fails _ c (by rw [null_lit]; exact hn))))

theorem optional_run_none {α : Type} {k : Bool} {p : Parser k α} {c : Cursor} {e : Error}
    (h : p.run c = Result.err e) : (Parser.optional p).run c = Result.ok none c := by
  rw [run_optional]
  rw [h]

theorem digit1to9_of_not_digit : ∀ x : UInt8, isDigit x = false → isDigit1to9 x = false := by
  intro x h
  simp only [isDigit, isDigit1to9, UInt8.le_iff_toNat_le, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h ⊢
  simp only [UInt8.toNat_ofNat] at h ⊢
  omega

theorem number_fails (c : Cursor) (hm : byteIs c.input c.pos 0x2D = false)
    (hd : ∀ h : c.pos < c.input.size, isDigit c.input[c.pos] = false) :
    Fails (number.run c) c.pos := by
  have hne : ∀ h : c.pos < c.input.size, (c.input[c.pos] == 0x2D) = false :=
    fun h => beq_eq_false_iff_ne.mpr (byteIs_false_ne hm h)
  obtain ⟨e, he, -, -⟩ := fails_satisfy (pred := (· == 0x2D)) (e := "'-'") hne
  unfold number
  show Fails ((Parser.bind (Parser.optional _) _).run c) c.pos
  rw [bind_run_ok (optional_run_none he)]
  refine fails_bind ?_
  unfold intDigits
  have h0 : ∀ h : c.pos < c.input.size, (c.input[c.pos] == 0x30) = false := by
    intro h; have := hd h; apply beq_eq_false_iff_ne.mpr; intro h'; rw [h'] at this; cases this
  have h19 : ∀ h : c.pos < c.input.size, isDigit1to9 c.input[c.pos] = false :=
    fun h => digit1to9_of_not_digit _ (hd h)
  exact fails_orElse (fails_map _ (fails_satisfy h0)) (fails_bind (fails_satisfy h19))

theorem parseArray_fails (d : Nat) (c : Cursor) (h : byteIs c.input c.pos 0x5B = false) :
    Fails ((parseArray d).run c) c.pos := by
  rw [parseArray]
  exact fails_bind (fails_bind (bytes1_fails _ c (by rw [lbrack_lit.2]; exact h)))

theorem parseObject_fails (d : Nat) (c : Cursor) (h : byteIs c.input c.pos 0x7B = false) :
    Fails ((parseObject d).run c) c.pos := by
  rw [parseObject]
  exact fails_bind (fails_bind (bytes1_fails _ c (by rw [lbrace_lit.2]; exact h)))

/-! ## Containers, once for arrays and objects

`parseArray` and `parseObject` are one shape with a different element parser
(`parseValue d`, `member d`), delimiters and constructor; so are `arrayRest`
and `objectRest`. The shape is proved once, over an element parser `P` and a
fast element function `E` that agree, and instantiated twice. -/

/-- `, P` — `arrayTail` and `memberTail`'s shape. -/
def tailP {k : Bool} {β : Type} (P : Parser k β) : Parser true β :=
  Parser.cast rfl (ws *>> Parser.bytes1 ",".toUTF8 *>> ws *>> P)

/-- `parseArray` and `parseObject`'s shape. -/
def containerSpec {k : Bool} {β : Type} (P : Parser k β) (openLit close : ByteArray)
    (ho : 0 < openLit.size) (hc : 0 < close.size) (mk : List β → JsonValue) :
    Parser false JsonValue :=
  Parser.weaken <|
    Parser.bytes1 openLit ho *>> ws *>>
    Parser.orElse
      (Parser.weaken (Parser.bytes1 close hc) >>== fun _ => Parser.pure (mk []))
      (P >>== fun first =>
       ws *>> Parser.many (tailP P) >>== fun rest =>
       ws *>> Parser.weaken (Parser.bytes1 close hc) >>== fun _ =>
       Parser.pure (mk (first :: rest.toList)))

theorem parseArray_eq (d : Nat) :
    parseArray d = containerSpec (parseValue d) "[".toUTF8 "]".toUTF8 (by decide) (by decide)
      JsonValue.arr := by
  rw [parseArray, arrayTail]; rfl

theorem parseObject_eq (d : Nat) :
    parseObject d = containerSpec (JsonValue.member d) "{".toUTF8 "}".toUTF8 (by decide)
      (by decide) JsonValue.obj := by
  rw [parseObject, memberTail]; rfl

/-- The cursor `skipWs` reaches from `c`. -/
abbrev Cursor.ws (c : Cursor) : Cursor := ⟨c.input, skipWs c.input c.pos, skipWs_le _ _ c.hle⟩

section Container
variable {k : Bool} {β : Type}

/-- `, P` at `c`, when the next byte past whitespace is a comma. -/
theorem tailP_run_comma (P : Parser k β) (c : Cursor) (hb : byteIs c.input (skipWs c.input c.pos) 0x2C = true) :
    (tailP P).run c = P.run (Cursor.ws ⟨c.input, skipWs c.input c.pos + 1, byteIs_lt hb⟩) := by
  have h1 : (Parser.seqRight ws (Parser.bytes1 ",".toUTF8 (by decide))).run c =
      .ok () ⟨c.input, skipWs c.input c.pos + 1, byteIs_lt hb⟩ := by
    rw [seqRight_run_ok (ws_run c)]
    exact bytes1_one_ok comma_lit.1 _ (Cursor.ws c) (by rw [comma_lit.2]; exact hb)
  have h2 := seqRight_run_ok (q := ws) h1
  rw [ws_run] at h2
  exact seqRight_run_ok (q := P) h2

/-- `, P` at `c`, when the next byte past whitespace is not a comma. -/
theorem tailP_run_none (P : Parser k β) (c : Cursor) (hb : byteIs c.input (skipWs c.input c.pos) 0x2C = false) :
    ∃ e, (tailP P).run c = Result.err e := by
  obtain ⟨e, he, -, -⟩ := bytes1_fails (lit := ",".toUTF8) (by decide) (Cursor.ws c)
    (by rw [comma_lit.2]; exact hb)
  have h1 : (Parser.seqRight ws (Parser.bytes1 ",".toUTF8 (by decide))).run c = .err e := by
    rw [seqRight_run_ok (ws_run c)]; exact he
  exact ⟨e, bind_run_err (bind_run_err h1)⟩

/-- The specification after the elements: whitespace, the close, the value. -/
def closeAfter (close : ByteArray) (hc : 0 < close.size) (mk : List β → JsonValue)
    (first : β) (rest : Array β) : Parser false JsonValue :=
  ws *>> Parser.weaken (Parser.bytes1 close hc) >>== fun _ => Parser.pure (mk (first :: rest.toList))

theorem closeAfter_agrees (close : ByteArray) (h1 : close.size = 1) (hc : 0 < close.size)
    (mk : List β → JsonValue) (first : β) (rest : Array β) (c : Cursor) :
    Agrees c ((closeAfter close hc mk first rest).run c)
      (if byteIs c.input (skipWs c.input c.pos) (close[0]'hc) then
        .ok (mk (first :: rest.toList)) (skipWs c.input c.pos + 1)
       else .err (skipWs c.input c.pos)) := by
  unfold closeAfter
  cases hb : byteIs c.input (skipWs c.input c.pos) (close[0]'hc)
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨e, he, hp, hx⟩ := bytes1_fails hc (Cursor.ws c) hb
    have h : (Parser.seqRight ws (Parser.weaken (Parser.bytes1 close hc))).run c = .err e := by
      rw [seqRight_run_ok (ws_run c)]; exact he
    rw [bind_run_err h]
    exact ⟨by rw [hp]; exact le_skipWs _ _, hx, by rw [hp]⟩
  · simp only [ite_true]
    have h : (Parser.seqRight ws (Parser.weaken (Parser.bytes1 close hc))).run c =
        .ok () ⟨c.input, skipWs c.input c.pos + 1, byteIs_lt hb⟩ := by
      rw [seqRight_run_ok (ws_run c)]; exact bytes1_one_ok h1 hc (Cursor.ws c) hb
    rw [bind_run_ok h, run_pure]
    exact ⟨rfl, Nat.le_trans (le_skipWs _ _) (Nat.le_succ _), rfl⟩

/-- **The elements after the first.** `R` is the fast loop (`arrayRest`,
`objectRest`), given by its unfolding `hR`; `E` agrees with the element parser
`P`. The specification runs `many (tailP P)` then `closeAfter`; the fast loop
does both in one pass. The loop's no-progress branch is unreachable, because a
tail starts with a comma; the proof shows it rather than assuming it. -/
theorem rest_agrees (b : ByteArray) (P : Parser k β) (E : Nat → Step β)
    (hE : ∀ c : Cursor, c.input = b → Agrees c (P.run c) (E c.pos))
    (close : ByteArray) (h1 : close.size = 1) (hc : 0 < close.size) (cx : UInt8)
    (hcx : close[0]'hc = cx) (hcomma : cx ≠ 0x2C)
    (mk : List β → JsonValue) (first : β) (R : Array β → Nat → Step JsonValue)
    (hR : ∀ acc k, R acc k =
      if byteIs b (skipWs b k) 0x2C then
        match E (skipWs b (skipWs b k + 1)) with
        | .ok v m => if b.size - m < b.size - k then R (acc.push v) m else .err (skipWs b k)
        | .err _ => .err (skipWs b k)
      else if byteIs b (skipWs b k) cx then
        .ok (mk (first :: acc.toList)) (skipWs b k + 1)
      else .err (skipWs b k)) :
    ∀ n acc (c : Cursor), c.input = b → b.size - c.pos = n →
      ∀ xs r, (Parser.many (tailP P)).run c = .ok xs r →
      Agrees c ((closeAfter close hc mk first (acc ++ xs)).run r) (R acc c.pos) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro acc c hcb hn xs r hm
  subst hcb hcx
  rw [hR]
  cases hb : byteIs c.input (skipWs c.input c.pos) 0x2C
  · -- no comma: the elements are done
    obtain ⟨e, he⟩ := tailP_run_none P c hb
    rw [run_many_of_err he] at hm
    cases hm
    rw [Array.append_empty]
    simp only [Bool.false_eq_true, ite_false]
    exact closeAfter_agrees close h1 hc mk first acc c
  · have hlt := byteIs_lt hb
    have htail := tailP_run_comma P c hb
    let c₃ : Cursor := Cursor.ws ⟨c.input, skipWs c.input c.pos + 1, hlt⟩
    have hP := hE c₃ rfl
    simp only [ite_true]
    revert hP
    cases hrun : P.run c₃ with
    | ok v r =>
      intro hP
      obtain ⟨hri, hrp, hEv⟩ := hP
      have hc3 : skipWs c.input c.pos + 1 ≤ c₃.pos := le_skipWs _ _
      have hcp := le_skipWs c.input c.pos
      have hrs := r.hle
      rw [hri] at hrs
      have hdec : c.input.size - r.pos < c.input.size - c.pos := by
        show c.input.size - r.pos < c.input.size - c.pos; omega
      have hrem : r.remaining < c.remaining := by
        simp only [Cursor.remaining]; rw [hri]; exact hdec
      obtain ⟨xs', r', hm'⟩ := run_many_exists (tailP P) r
      rw [run_many_of_ok (htail.trans hrun) hrem hm'] at hm

      injection hm with hx hr; subst hx hr
      rw [show acc ++ (#[v] ++ xs') = acc.push v ++ xs' by simp]
      change E (skipWs c.input (skipWs c.input c.pos + 1)) = _ at hEv
      rw [hEv]
      simp only
      rw [ite_eq_left hdec]
      exact (ih _ (by omega) (acc.push v) r hri rfl xs' r' hm').trans hri (by omega)
    | err e =>
      intro hP
      rw [run_many_of_err (htail.trans hrun)] at hm
      cases hm
      rw [Array.append_empty]
      obtain ⟨-, -, hEv⟩ := hP
      change E (skipWs c.input (skipWs c.input c.pos + 1)) = _ at hEv
      rw [hEv]
      simp only
      have := closeAfter_agrees close h1 hc mk first acc c
      rw [byteIs_false (fun h => by rw [byteIs_get hb]; exact Ne.symm hcomma)] at this
      exact this

/-- **An array or an object**, at a cursor on its opening byte. -/
theorem container_agrees (b : ByteArray) (P : Parser k β) (E : Nat → Step β)
    (hE : ∀ c : Cursor, c.input = b → Agrees c (P.run c) (E c.pos))
    (openLit : ByteArray) (hl1 : openLit.size = 1) (ho : 0 < openLit.size)
    (close : ByteArray) (h1 : close.size = 1) (hc : 0 < close.size) (cx : UInt8)
    (hcx : close[0]'hc = cx) (hcomma : cx ≠ 0x2C)
    (mk : List β → JsonValue) (R : β → Array β → Nat → Step JsonValue)
    (hR : ∀ first acc k, R first acc k =
      if byteIs b (skipWs b k) 0x2C then
        match E (skipWs b (skipWs b k + 1)) with
        | .ok v m => if b.size - m < b.size - k then R first (acc.push v) m else .err (skipWs b k)
        | .err _ => .err (skipWs b k)
      else if byteIs b (skipWs b k) cx then
        .ok (mk (first :: acc.toList)) (skipWs b k + 1)
      else .err (skipWs b k))
    (c : Cursor) (hcb : c.input = b) (hopen : byteIs b c.pos (openLit[0]'ho) = true)
    (F : Step JsonValue)
    (hF : F = if byteIs b (skipWs b (c.pos + 1)) cx then .ok (mk []) (skipWs b (c.pos + 1) + 1)
       else match E (skipWs b (c.pos + 1)) with
        | .ok first k => R first #[] (skipWs b k)
        | .err p => .err p) :
    Agrees c ((containerSpec P openLit close ho hc mk).run c) F := by
  subst hcb hcx hF
  have hlt := byteIs_lt hopen
  let c₁ : Cursor := Cursor.ws ⟨c.input, c.pos + 1, hlt⟩
  have hc1 : c.pos + 1 ≤ c₁.pos := le_skipWs _ _
  have h0 : (Parser.seqRight (Parser.bytes1 openLit ho) ws).run c = .ok () c₁ := by
    rw [seqRight_run_ok (bytes1_one_ok hl1 ho c hopen)]; exact ws_run _
  unfold containerSpec
  show Agrees c ((Parser.seqRight (Parser.seqRight (Parser.bytes1 openLit ho) ws) _).run c) _
  rw [seqRight_run_ok h0]
  refine Agrees.trans (r := c₁) ?_ rfl (by omega)
  cases hb : byteIs c.input (skipWs c.input (c.pos + 1)) (close[0]'hc)
  · simp only [Bool.false_eq_true, ite_false]
    refine agrees_orElse_left (fails_bind (bytes1_fails hc c₁ hb)) ?_
    have hP := hE c₁ rfl
    revert hP
    cases hrun : P.run c₁ with
    | err e =>
      intro hP
      rw [bind_run_err hrun]
      obtain ⟨h₁, h₂, h₃⟩ := hP
      show Agrees c₁ (.err e) (match E c₁.pos with
        | .ok first k => R first #[] (skipWs c.input k) | .err p => .err p)
      rw [h₃]
      exact ⟨h₁, h₂, rfl⟩
    | ok first r =>
      intro hP
      obtain ⟨hri, hrp, h₃⟩ := hP
      obtain ⟨rb, rp, rh⟩ := r
      change rb = c.input at hri
      subst rb
      change E (skipWs c.input (c.pos + 1)) = _ at h₃
      rw [bind_run_ok hrun, h₃]
      simp only
      obtain ⟨xs, r', hmany⟩ := run_many_exists (tailP P) (Cursor.ws ⟨c.input, rp, rh⟩)
      have hm : (Parser.seqRight ws (Parser.many (tailP P))).run ⟨c.input, rp, rh⟩ =
          .ok xs r' := by
        rw [seqRight_run_ok (ws_run _)]; exact hmany
      show Agrees c₁ ((Parser.bind (Parser.seqRight ws (Parser.many (tailP P)))
        (fun rest => closeAfter close hc mk first rest)).run ⟨c.input, rp, rh⟩) _
      rw [bind_run_ok hm]
      have := rest_agrees c.input P E hE close h1 hc _ rfl hcomma mk first (R first) (hR first) _ #[]
        (Cursor.ws ⟨c.input, rp, rh⟩) rfl rfl xs r' hmany
      rw [Array.empty_append] at this
      exact @Agrees.trans _ c₁ ⟨c.input, rp, rh⟩ _ _
        (@Agrees.trans _ ⟨c.input, rp, rh⟩ (Cursor.ws ⟨c.input, rp, rh⟩) _ _ this rfl
          (le_skipWs _ _)) rfl hrp
  · simp only [ite_true]
    have hA : (Parser.bind (Parser.weaken (Parser.bytes1 close hc))
        (fun _ => Parser.pure (mk []))).run c₁ =
        .ok (mk []) ⟨c.input, skipWs c.input (c.pos + 1) + 1, byteIs_lt hb⟩ := by
      have hw : (Parser.weaken (Parser.bytes1 close hc)).run c₁ =
          .ok () ⟨c.input, skipWs c.input (c.pos + 1) + 1, byteIs_lt hb⟩ :=
        bytes1_one_ok h1 hc c₁ hb
      rw [bind_run_ok hw]; exact run_pure _ _
    rw [orElse_run_ok hA]
    exact ⟨rfl, Nat.le_succ _, rfl⟩

end Container

/-! ## The group, by induction on the nesting budget -/

/-- What the induction carries: `parseValue d` and `value _ d` agree everywhere.
`@[expose]`d: a Prop specification — its body is its meaning. -/
@[expose] def ValueAgrees (d : Nat) : Prop :=
  ∀ c : Cursor, Agrees c ((parseValue d).run c) (value c.input d c.pos)

theorem member_agrees (d : Nat) (hv : ValueAgrees d) (c : Cursor) :
    Agrees c ((JsonValue.member d).run c) (member c.input d c.pos) := by
  rw [JsonValue.member, Fast.member]
  have hs := jsonString_agrees c
  show Agrees c ((Parser.bind jsonString _).run c) _
  revert hs
  cases hj : jsonString.run c with
  | err e =>
    intro hs
    obtain ⟨h₁, h₂, h₃⟩ := hs
    rw [bind_run_err hj, h₃]
    exact ⟨h₁, h₂, rfl⟩
  | ok key r =>
    intro hs
    obtain ⟨hri, hrp, h₃⟩ := hs
    rw [bind_run_ok hj, h₃]
    obtain ⟨rb, rp, rh⟩ := r
    change rb = c.input at hri
    subst rb
    simp only
    refine Agrees.trans (r := ⟨c.input, rp, rh⟩) ?_ rfl hrp
    have hcp := le_skipWs c.input rp
    cases hb : byteIs c.input (skipWs c.input rp) 0x3A
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨e, he, hp, hx⟩ := bytes1_fails (lit := ":".toUTF8) (by decide)
        (Cursor.ws ⟨c.input, rp, rh⟩) (by rw [colon_lit.2]; exact hb)
      have h1 : (Parser.seqRight ws (Parser.bytes1 ":".toUTF8 (by decide))).run ⟨c.input, rp, rh⟩ =
          .err e := by
        rw [seqRight_run_ok (ws_run _)]; exact he
      show Agrees _ ((Parser.bind (Parser.seqRight (Parser.seqRight (Parser.seqRight ws _) ws) _)
        _).run _) _
      rw [bind_run_err (seqRight_run_err (seqRight_run_err h1))]
      exact ⟨by rw [hp]; exact hcp, hx, by rw [hp]⟩
    · simp only [ite_true]
      have hl := byteIs_lt hb
      have h1 : (Parser.seqRight ws (Parser.bytes1 ":".toUTF8 (by decide))).run ⟨c.input, rp, rh⟩ =
          .ok () ⟨c.input, skipWs c.input rp + 1, hl⟩ := by
        rw [seqRight_run_ok (ws_run _)]
        exact bytes1_one_ok colon_lit.1 _ (Cursor.ws ⟨c.input, rp, rh⟩)
          (by rw [colon_lit.2]; exact hb)
      have h2 := seqRight_run_ok (q := ws) h1
      rw [ws_run] at h2
      let c₃ : Cursor := Cursor.ws ⟨c.input, skipWs c.input rp + 1, hl⟩
      have h3 : (Parser.seqRight (Parser.seqRight (Parser.seqRight ws
          (Parser.bytes1 ":".toUTF8 (by decide))) ws) (parseValue d)).run ⟨c.input, rp, rh⟩ =
          (parseValue d).run c₃ := seqRight_run_ok h2
      show Agrees _ ((Parser.bind (Parser.seqRight (Parser.seqRight (Parser.seqRight ws _) ws) _)
        _).run _) _
      have hv3 := hv c₃
      have hc3 : rp ≤ c₃.pos := Nat.le_trans hcp (Nat.le_trans (Nat.le_succ _) (le_skipWs _ _))
      revert hv3
      cases hpv : (parseValue d).run c₃ with
      | err e =>
        intro hv3
        obtain ⟨h₁, h₂, h₄⟩ := hv3
        rw [bind_run_err (h3.trans hpv)]
        change value c.input d (skipWs c.input (skipWs c.input rp + 1)) = _ at h₄
        rw [h₄]
        exact ⟨Nat.le_trans hc3 h₁, h₂, rfl⟩
      | ok v m =>
        intro hv3
        obtain ⟨h₁, h₂, h₄⟩ := hv3
        rw [bind_run_ok (h3.trans hpv), run_pure]
        change value c.input d (skipWs c.input (skipWs c.input rp + 1)) = _ at h₄
        rw [h₄]
        exact ⟨h₁, Nat.le_trans hc3 h₂, rfl⟩

theorem array_agrees (d : Nat) (hv : ValueAgrees d) (c : Cursor)
    (hx : byteIs c.input c.pos 0x5B = true) :
    Agrees c ((parseArray d).run c) (array c.input d c.pos) := by
  rw [parseArray_eq, array]
  exact container_agrees c.input (parseValue d) (value c.input d)
    (fun c' h => by rw [← h]; exact hv c') "[".toUTF8 lbrack_lit.1 _ "]".toUTF8 rbrack_lit.1 _
    0x5D rbrack_lit.2 (by decide) JsonValue.arr (arrayRest c.input d)
    (fun first acc k => by
      rw [arrayRest]; cases value c.input d (skipWs c.input (skipWs c.input k + 1)) <;> rfl)
    c rfl (by rw [lbrack_lit.2]; exact hx) _ (by cases value c.input d (skipWs c.input (c.pos + 1)) <;> rfl)

theorem object_agrees (d : Nat) (hv : ValueAgrees d) (c : Cursor)
    (hx : byteIs c.input c.pos 0x7B = true) :
    Agrees c ((parseObject d).run c) (object c.input d c.pos) := by
  rw [parseObject_eq, object]
  exact container_agrees c.input (JsonValue.member d) (member c.input d)
    (fun c' h => by rw [← h]; exact member_agrees d hv c') "{".toUTF8 lbrace_lit.1 _ "}".toUTF8
    rbrace_lit.1 _ 0x7D rbrace_lit.2 (by decide) JsonValue.obj (objectRest c.input d)
    (fun first acc k => by
      rw [objectRest]; cases member c.input d (skipWs c.input (skipWs c.input k + 1)) <;> rfl)
    c rfl (by rw [lbrace_lit.2]; exact hx) _ (by cases member c.input d (skipWs c.input (c.pos + 1)) <;> rfl)

theorem agrees_label {α : Type} {k : Bool} {p : Parser k α} (l : String) {c : Cursor} {s : Step α}
    (h : Agrees c (p.run c) s) : Agrees c ((Parser.label p l).run c) s := by
  rw [run_label]
  revert h
  cases p.run c with
  | ok a r => intro h; exact h
  | err e => intro h; exact h

theorem value_zero_agrees : ValueAgrees 0 := by
  intro c
  rw [parseValue, Fast.value, run_fail]
  exact ⟨Nat.le_refl _, rfl, rfl⟩

/-- **One level of `parseValue`**: the five-way `orElse` is the first byte's
branch, every other branch failing at the start. -/
theorem value_succ_agrees (d : Nat) (hv : ValueAgrees d) : ValueAgrees (d + 1) := by
  intro c
  rw [parseValue, Fast.value]
  refine agrees_label _ ?_
  -- the five branches, named
  have rejA := fun h => parseArray_fails d c h
  have rejO := fun h => parseObject_fails d c h
  by_cases hlt : c.pos < c.input.size
  · rw [dite_eq_left hlt]
    have nb : ∀ y : UInt8, c.input[c.pos] ≠ y → byteIs c.input c.pos y = false :=
      fun y hy => byteIs_false (fun _ => hy)
    have yb : ∀ y : UInt8, c.input[c.pos] = y → byteIs c.input c.pos y = true :=
      fun y hy => byteIs_of_get hlt hy
    generalize hx : c.input[c.pos] = x
    dsimp only
    have ne : ∀ y : UInt8, x ≠ y → byteIs c.input c.pos y = false :=
      fun y hy => nb y (by rw [hx]; exact hy)
    have notDigit : ∀ y : UInt8, x = y → isDigit y = false →
        ∀ h : c.pos < c.input.size, isDigit c.input[c.pos] = false :=
      fun y hy hd _ => by rw [hx, hy]; exact hd
    have bne : ∀ y : UInt8, x ≠ y → ¬ (x == y) = true := fun y hy h => hy (beq_iff_eq.mp h)
    by_cases hO : x = 0x7B
    · subst hO
      rw [ite_eq_left (by decide)]
      exact agrees_orElse_left (literal_fails c (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)))
        (agrees_orElse_left (fails_map _ (jsonString_fails c (ne _ (by decide))))
        (agrees_orElse_left (fails_map _ (number_fails c (ne _ (by decide))
          (notDigit _ rfl (by decide))))
        (agrees_orElse_left (rejA (ne _ (by decide))) (object_agrees d hv c (yb _ hx)))))
    rw [ite_eq_right (bne _ hO)]
    by_cases hA : x = 0x5B
    · subst hA
      rw [ite_eq_left (by decide)]
      exact agrees_orElse_left (literal_fails c (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)))
        (agrees_orElse_left (fails_map _ (jsonString_fails c (ne _ (by decide))))
        (agrees_orElse_left (fails_map _ (number_fails c (ne _ (by decide))
          (notDigit _ rfl (by decide))))
        (agrees_orElse_right (array_agrees d hv c (yb _ hx)) (rejO (ne _ (by decide))))))
    rw [ite_eq_right (bne _ hA)]
    by_cases hS : x = 0x22
    · subst hS
      rw [ite_eq_left (by decide)]
      refine agrees_orElse_left
        (literal_fails c (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)))
        (agrees_orElse_right ?_ (fails_orElse (fails_map _ (number_fails c (ne _ (by decide))
          (notDigit _ rfl (by decide)))) (fails_orElse (rejA (ne _ (by decide)))
          (rejO (ne _ (by decide))))))
      have hs := jsonString_agrees c
      show Agrees c ((Parser.map _ jsonString).run c) _
      revert hs
      cases hj : jsonString.run c with
      | ok a r => intro hs; rw [map_run_ok _ hj, hs.2.2]; exact ⟨hs.1, hs.2.1, rfl⟩
      | err e => intro hs; rw [map_run_err _ hj, hs.2.2]; exact ⟨hs.1, hs.2.1, rfl⟩
    rw [ite_eq_right (bne _ hS)]
    have hnotL : x ≠ 0x2D ∧ isDigit x = false → ¬(x == 0x74 || x == 0x66 || x == 0x6E) = true →
        Fails ((literal).run c) c.pos := by
      intro _ hL
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hL
      exact literal_fails c (ne _ hL.1.1) (ne _ hL.1.2) (ne _ hL.2)
    by_cases hN : (x == 0x2D || isDigit x) = true
    · rw [ite_eq_left hN]
      have hL : x ≠ 0x74 ∧ x ≠ 0x66 ∧ x ≠ 0x6E := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hN
        rcases hN with h | h
        · subst h; decide
        · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> (subst e; exact absurd h (by decide))
      refine agrees_orElse_left (literal_fails c (ne _ hL.1) (ne _ hL.2.1) (ne _ hL.2.2))
        (agrees_orElse_left (fails_map _ (jsonString_fails c (ne _ hS)))
        (agrees_orElse_right ?_ (fails_orElse (rejA (ne _ hA)) (rejO (ne _ hO)))))
      rw [cursorAt_self]
      have hf := forward_number.fwd c
      show Agrees c ((Parser.map _ number).run c) _
      revert hf
      cases hn : number.run c with
      | ok a r => intro hf; rw [map_run_ok _ hn]; exact ⟨hf.1, hf.2, rfl⟩
      | err e => intro hf; rw [map_run_err _ hn]; exact ⟨hf.1, hf.2, rfl⟩
    rw [ite_eq_right hN]
    have hN' : x ≠ 0x2D ∧ isDigit x = false := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hN
      exact ⟨hN.1, by simpa using hN.2⟩
    have rejN : Fails (number.run c) c.pos :=
      number_fails c (ne _ hN'.1) (notDigit _ rfl hN'.2)
    by_cases hL : (x == 0x74 || x == 0x66 || x == 0x6E) = true
    · rw [ite_eq_left hL, cursorAt_self]
      exact agrees_orElse_right (Agrees.ofResult (forward_literal.fwd c))
        (fails_orElse (fails_map _ (jsonString_fails c (ne _ hS)))
          (fails_orElse (fails_map _ rejN) (fails_orElse (rejA (ne _ hA)) (rejO (ne _ hO)))))
    · rw [ite_eq_right hL]
      exact Fails.agrees (fails_orElse (hnotL hN' hL) (fails_orElse
        (fails_map _ (jsonString_fails c (ne _ hS))) (fails_orElse (fails_map _ rejN)
          (fails_orElse (rejA (ne _ hA)) (rejO (ne _ hO))))))
  · rw [dite_eq_right hlt]
    have nb : ∀ y : UInt8, byteIs c.input c.pos y = false := fun y => byteIs_false (fun h => absurd h hlt)
    refine Fails.agrees (fails_orElse (literal_fails c (nb _) (nb _) (nb _)) (fails_orElse
      (fails_map _ (jsonString_fails c (nb _))) (fails_orElse
        (fails_map _ (number_fails c (nb _) (fun h => absurd h hlt)))
        (fails_orElse (rejA (nb _)) (rejO (nb _))))))

end Rfc8259.JsonValue.Fast

namespace Rfc8259.JsonValue.Fast
open Parse
open Parse Parse.Parser

theorem value_agrees : ∀ d, ValueAgrees d
  | 0 => value_zero_agrees
  | d + 1 => value_succ_agrees d (value_agrees d)

theorem label_err_expected {α : Type} {k : Bool} {p : Parser k α} {l : String} {c : Cursor}
    {e : Error} (h : (Parser.label p l).run c = .err e) : e.expected = l := by
  revert h
  rw [run_label]
  cases p.run c with
  | ok a r => intro h; cases h
  | err e' => intro h; cases h; rfl

/-- **The fast parser is the specification**, value and error alike, on every
input and at every nesting budget. -/
theorem parse_eq (s : String) (d : Nat) : JsonValue.parse s d = Fast.parse s d := by
  unfold JsonValue.parse Fast.parse
  rw [parseCompleteStr_eq]
  generalize s.toUTF8 = b
  dsimp only
  have hc : Cursor.ofByteArray b = ⟨b, 0, Nat.zero_le _⟩ :=
    Cursor.ext (Cursor.input_ofByteArray b) (Cursor.pos_ofByteArray b)
  have h1 : (Parser.seqRight ws (parseValue d)).run (Cursor.ofByteArray b) =
      (parseValue d).run (Cursor.ws ⟨b, 0, Nat.zero_le _⟩) := by
    rw [hc]; exact seqRight_run_ok (ws_run _)
  cases d with
  | zero =>
    have h0 : (Parser.seqRight ws (parseValue 0)).run (Cursor.ofByteArray b) =
        Result.err ⟨skipWs b 0, "nesting depth within the configured limit", []⟩ := by
      rw [h1, parseValue, run_fail]
    rw [parseComplete_of_run_err (seqLeft_run_err h0)]
  | succ d =>
    have hv := value_agrees (d + 1) (Cursor.ws ⟨b, 0, Nat.zero_le _⟩)
    revert hv
    cases hr : (parseValue (d + 1)).run (Cursor.ws ⟨b, 0, Nat.zero_le _⟩) with
    | err e =>
      intro hv
      obtain ⟨-, hctx, hfast⟩ := hv
      have hexp : e.expected = "a JSON value" := by
        rw [parseValue] at hr; exact label_err_expected hr
      rw [parseComplete_of_run_err (seqLeft_run_err (h1.trans hr))]
      change value b (d + 1) (skipWs b 0) = _ at hfast
      dsimp only
      rw [hfast]
      cases e
      simp only at hctx hexp
      subst hctx hexp
      rfl
    | ok v r =>
      intro hv
      obtain ⟨hri, -, hfast⟩ := hv
      have h2 : (Parser.seqLeft (Parser.seqRight ws (parseValue (d + 1))) ws).run
          (Cursor.ofByteArray b) = .ok v (Cursor.ws r) := by
        rw [seqLeft_run_ok (h1.trans hr), map_run_ok _ (ws_run r)]
      rw [parseComplete_of_run_ok h2]
      change value b (d + 1) (skipWs b 0) = _ at hfast
      dsimp only
      rw [hfast]
      change r.input = b at hri
      simp only [hri]

/-- **The empty text is not a JSON text** (RFC 8259 §2: `JSON-text = ws value
ws`, and no `value` is empty), at every nesting budget. Stated so that a client
need not evaluate the reader to know it (formality-jose's
`toUTF8_size_pos_of_parse` did, with `import all` of this package's bodies). -/
theorem parse_empty (d : Nat) : ∃ e, JsonValue.parse "" d = .error e := by
  rw [parse_eq]
  have hb : "".toUTF8 = ByteArray.empty := rfl
  have h0 : skipWs ByteArray.empty 0 = 0 := skipWs_stop (fun h => absurd h (by decide))
  cases d with
  | zero => exact ⟨_, rfl⟩
  | succ d =>
    refine ⟨{ pos := 0, expected := "a JSON value" }, ?_⟩
    simp only [Fast.parse, hb, h0, value, show ¬ 0 < ByteArray.empty.size by decide, dite_false]

/-- **A JSON text is not empty**: what `parse` accepts has at least one byte. -/
theorem toUTF8_size_pos_of_parse_ok {s : String} {d : Nat} {v : JsonValue}
    (h : JsonValue.parse s d = .ok v) : 0 < s.toUTF8.size := by
  rcases Nat.eq_zero_or_pos s.toUTF8.size with h0 | h0
  · have hs : s = "" :=
      String.utf8ByteSize_eq_zero_iff.mp (by simpa [String.size_toByteArray] using h0)
    subst hs
    obtain ⟨e, he⟩ := parse_empty d
    rw [he] at h; cases h
  · exact h0

/-- The specification and the implementation are one function, so the
compiler may run the second wherever the first is called. -/
@[csimp] theorem parse_eq_fast : @JsonValue.parse = @Fast.parse := by
  funext s d
  exact parse_eq s d

end Rfc8259.JsonValue.Fast

/-! ## The printer: `emit` is `print?`, appended -/

namespace Rfc8259.JsonValue.Fast
open Parse

theorem escapeChar_of_not_needsEscape {c : Char} (h : needsEscape c = false) :
    escapeChar c = String.singleton c := by
  simp only [needsEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
    Nat.not_lt] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold escapeChar
  rw [ite_eq_right (by simpa using h1), ite_eq_right (by simpa using h2)]
  have hn : c ≠ '\n' := fun e => by subst e; simp at h3
  have hr : c ≠ '\r' := fun e => by subst e; simp at h3
  have ht : c ≠ '\t' := fun e => by subst e; simp at h3
  rw [ite_eq_right (by simpa using hn), ite_eq_right (by simpa using hr), ite_eq_right (by simpa using ht),
    ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]

theorem escapeInto_eq (acc s : String) :
    escapeInto acc s = acc ++ String.join (s.toList.map escapeChar) := by
  unfold escapeInto
  rw [String.foldl_eq_foldl_toList]
  generalize s.toList = l
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.map_cons, String.join_cons]
    rw [ih]
    cases h : needsEscape c
    · simp only [Bool.false_eq_true, ite_false]
      rw [String.push_eq_append, escapeChar_of_not_needsEscape h, String.append_assoc]
    · simp only [ite_true, String.append_assoc]

theorem emitString_eq (acc s : String) : emitString acc s = acc ++ printString s := by
  unfold emitString printString
  rw [String.push_eq_append, escapeInto_eq, String.push_eq_append]
  simp only [String.append_assoc]
  rfl

theorem intercalate_cons' (t : String) (l : List String) :
    String.intercalate "," (t :: l) = t ++ String.join (l.map ("," ++ ·)) := by
  induction l generalizing t with
  | nil => simp
  | cons u l ih =>
    rw [String.intercalate_cons_cons, ih u]
    simp [String.append_assoc]

mutual

theorem emit_eq : ∀ (d : Nat) (j : JsonValue) (acc : String),
    emit d j acc = (JsonValue.print? d j).map (acc ++ ·)
  | 0, _, _ => by rw [emit, JsonValue.print?]; rfl
  | _ + 1, .null, _ => rfl
  | _ + 1, .bool true, _ => rfl
  | _ + 1, .bool false, _ => rfl
  | _ + 1, .num _, _ => rfl
  | _ + 1, .str s, acc => by rw [emit, JsonValue.print?, emitString_eq]; rfl
  | _ + 1, .arr [], acc => by rw [emit, JsonValue.print?]; rfl
  | d + 1, .arr (x :: xs), acc => by
    rw [emit, JsonValue.print?, emit_eq d x]
    simp only [List.mapM_cons]
    cases JsonValue.print? d x with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [emitItems_eq d xs]
      cases xs.mapM (JsonValue.print? d) with
      | none => rfl
      | some ps =>
        simp only [Option.map_some, intercalate_cons',
          String.push_eq_append, String.append_assoc, bind, Option.bind, pure]
        rfl
  | _ + 1, .obj [], acc => by rw [emit, JsonValue.print?]; rfl
  | d + 1, .obj ((k, v) :: ms), acc => by
    rw [emit, JsonValue.print?, emit_eq d v]
    simp only [List.mapM_cons]
    cases JsonValue.print? d v with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [emitMembers_eq d ms]
      cases ms.mapM (fun kv => (JsonValue.print? d kv.2).bind fun v => some (printString kv.1 ++ ":" ++ v)) with
      | none => rfl
      | some ps =>
        simp only [Option.map_some, intercalate_cons',
          emitString_eq, String.push_eq_append, String.append_assoc, bind, Option.bind, pure]
        rfl

theorem emitItems_eq : ∀ (d : Nat) (xs : List JsonValue) (acc : String),
    emitItems d xs acc =
      (xs.mapM (JsonValue.print? d)).map (fun ps => acc ++ (String.join (ps.map ("," ++ ·)) ++ "]"))
  | _, [], acc => by rw [emitItems, String.push_eq_append]; rfl
  | d, x :: xs, acc => by
    rw [emitItems, emit_eq d x]
    simp only [List.mapM_cons]
    cases JsonValue.print? d x with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [emitItems_eq d xs]
      cases xs.mapM (JsonValue.print? d) with
      | none => rfl
      | some ps =>
        simp only [Option.map_some, List.map_cons,
          String.join_cons, String.push_eq_append, String.append_assoc, bind, Option.bind, pure]
        rfl

theorem emitMembers_eq : ∀ (d : Nat) (ms : List (String × JsonValue)) (acc : String),
    emitMembers d ms acc =
      (ms.mapM (fun kv => (JsonValue.print? d kv.2).bind fun v => some (printString kv.1 ++ ":" ++ v))).map
        (fun ps => acc ++ (String.join (ps.map ("," ++ ·)) ++ "}"))
  | _, [], acc => by rw [emitMembers, String.push_eq_append]; rfl
  | d, (k, v) :: ms, acc => by
    rw [emitMembers, emit_eq d v]
    simp only [List.mapM_cons]
    cases JsonValue.print? d v with
    | none => rfl
    | some p =>
      simp only [Option.map_some]
      rw [emitMembers_eq d ms]
      cases ms.mapM (fun kv => (JsonValue.print? d kv.2).bind fun v => some (printString kv.1 ++ ":" ++ v)) with
      | none => rfl
      | some ps =>
        simp only [Option.map_some, List.map_cons,
          String.join_cons, emitString_eq, String.push_eq_append, String.append_assoc, bind,
          Option.bind, pure]
        rfl

end

/-- **The fast printer is the specification**, on every value and budget. -/
@[csimp] theorem print?_eq_fast : @JsonValue.print? = @Fast.print? := by
  funext d j
  show _ = emit d j ""
  rw [emit_eq]
  cases JsonValue.print? d j <;> simp

/-- `JsonValue.print` is compiled in `Value.lean`, where `print?_eq_fast` is not
in scope, so it needs its own replacement. -/
@[csimp] theorem print_eq_fast : @JsonValue.print = @Fast.print := by
  funext j
  show JsonValue.print? defaultMaxDepth j = emit defaultMaxDepth j ""
  rw [emit_eq]
  cases JsonValue.print? defaultMaxDepth j <;> simp

end Rfc8259.JsonValue.Fast
