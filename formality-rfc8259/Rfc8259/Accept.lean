-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Lexical
import Parse.Laws

/-!
# Acceptance with a follow condition — the calculus `Complete.lean` is proved in

RFC 8259 §9's MUST — accept every text of the grammar — is a statement about
arbitrary texts, not the printer's: whitespace anywhere `ws` is allowed, `\/`
and `é` escapes, `1E+05`. The round-trip predicates of `RoundTrip.lean`
(`Runs`, `RunsUpTo`, `RunsBefore`) were shaped around printed output; this file
is their common generalisation, sized for the grammar.

`Acc p u F Q`: from every cursor whose remaining input is `u ++ r` with `F r`,
`p` succeeds, consumes exactly `u`, keeps the input, and returns a value
satisfying `Q`. The follow condition `F` is a predicate on *everything* after
`u`, so one shape covers the three of `RoundTrip.lean`: `F = True` is `Runs`, a
head-byte condition is `RunsBefore` (greedy scanners: `ws`, digits), and
"`r` begins with these bytes" is `RunsUpTo`.

`Rej p F`: `p` fails at every cursor whose remaining input satisfies `F` —
what `orElse` needs of a branch it must get past, and what `many` needs to stop.

The remaining input is a `List UInt8` (`Cursor.rest`, `Parse.Laws`'
vocabulary), so splitting it is list algebra, not `ByteArray` index
arithmetic. Every combinator fact below is cited from `Parse.Laws`: nothing in
this file unfolds a `Parse.Core` body.
-/

namespace Rfc8259.Accept
open Parse

open Parse Parse.Parser

/-- **Acceptance.** `p` consumes exactly `u` from any cursor seeing `u ++ r`
with `F r`, and returns a value satisfying `Q`. -/
def Acc {α : Type} {b : Bool} (p : Parser b α) (u : List UInt8) (F : List UInt8 → Prop)
    (Q : α → Prop) : Prop :=
  ∀ (c : Cursor) (r : List UInt8), c.rest = u ++ r → F r →
    ∃ v c', p.run c = .ok v c' ∧ Q v ∧ c'.input = c.input ∧ Cursor.rest c' = r

/-- **Rejection.** `p` fails at every cursor whose remaining input satisfies `F`. -/
def Rej {α : Type} {b : Bool} (p : Parser b α) (F : List UInt8 → Prop) : Prop :=
  ∀ c : Cursor, F (c.rest) → ∃ e, p.run c = .err e

/-- The follow condition of a left component: what is after `u` is `u2` then
something satisfying `F`. -/
def Then (u2 : List UInt8) (F : List UInt8 → Prop) (r : List UInt8) : Prop :=
  ∃ r', r = u2 ++ r' ∧ F r'

/-! ## Weakening -/

theorem acc_mono {α : Type} {b : Bool} {p : Parser b α} {u : List UInt8}
    {F G : List UInt8 → Prop} {Q R : α → Prop}
    (h : Acc p u F Q) (hF : ∀ r, G r → F r) (hQ : ∀ v, Q v → R v) : Acc p u G R := by
  intro c r hr hg
  obtain ⟨v, c', h1, h2, h3, h4⟩ := h c r hr (hF r hg)
  exact ⟨v, c', h1, hQ v h2, h3, h4⟩

theorem rej_mono {α : Type} {b : Bool} {p : Parser b α} {F G : List UInt8 → Prop}
    (h : Rej p F) (hF : ∀ r, G r → F r) : Rej p G :=
  fun c hc => h c (hF _ hc)

theorem acc_congr {α : Type} {b : Bool} {p : Parser b α} {u u' : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (he : u = u') (h : Acc p u F Q) : Acc p u' F Q :=
  he ▸ h

/-! ## Primitives -/

theorem acc_pure {α : Type} {v : α} {F : List UInt8 → Prop} {Q : α → Prop} (hq : Q v) :
    Acc (Parser.pure v) [] F Q := by
  intro c r hr _
  exact ⟨v, c, Parser.run_pure v c, hq, rfl, by simpa using hr⟩

theorem acc_satisfy {pred : UInt8 → Bool} {e : String} {x : UInt8}
    {F : List UInt8 → Prop} {Q : UInt8 → Prop} (hp : pred x = true) (hq : Q x) :
    Acc (Parser.satisfy pred e) [x] F Q := by
  intro c r hr _
  have hr' : c.rest = x :: r := by simpa using hr
  refine ⟨x, c.drop 1, Parser.run_satisfy_of_cons hr' hp, hq, rfl, ?_⟩
  rw [Cursor.rest_drop, hr']; rfl

theorem rej_satisfy {pred : UInt8 → Bool} {e : String} {F : List UInt8 → Prop}
    (h : ∀ r, F r → ∀ x ∈ r.head?, pred x = false) : Rej (Parser.satisfy pred e) F := by
  intro c hc
  exact Parser.run_satisfy_eq_err_iff.mpr (fun x hx => h _ hc x hx)

theorem acc_bytes1 (lit : ByteArray) (h0 : 0 < lit.size) {F : List UInt8 → Prop} :
    Acc (Parser.bytes1 lit h0) lit.data.toList F (fun _ => True) := by
  intro c r hr _
  refine ⟨(), c.drop lit.size, ?_, trivial, rfl, ?_⟩
  · rw [Parser.run_bytes1]; exact Parser.run_bytes_of_prefix ⟨r, hr.symm⟩
  · rw [Cursor.rest_drop, hr]; simp

theorem rej_bytes1 (lit : ByteArray) (h0 : 0 < lit.size) {F : List UInt8 → Prop}
    (h : ∀ r, F r → ∀ x ∈ r.head?, x ≠ lit[0]) : Rej (Parser.bytes1 lit h0) F := by
  intro c hc
  obtain ⟨s, hs⟩ := Parser.run_bytes_eq_err_of_head h0
    (fun heq => h _ hc _ (Option.mem_def.mpr heq) rfl)
  exact ⟨_, by rw [Parser.run_bytes1]; exact hs⟩

/-! ## Sequencing -/

theorem acc_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {u1 u2 : List UInt8} {F : List UInt8 → Prop} {Qp : α → Prop} {Q : β → Prop}
    (hp : Acc p u1 (Then u2 F) Qp) (hf : ∀ v, Qp v → Acc (f v) u2 F Q) :
    Acc (Parser.bind p f) (u1 ++ u2) F Q := by
  intro c r hr hF
  obtain ⟨v, c1, h1, hq, hi1, hr1⟩ := hp c (u2 ++ r) (by simpa using hr) ⟨r, rfl, hF⟩
  obtain ⟨w, c2, h2, hq2, hi2, hr2⟩ := hf v hq c1 r hr1 hF
  exact ⟨w, c2, (Parser.run_bind_of_ok h1).trans h2, hq2, hi2.trans hi1, hr2⟩

theorem rej_bind_left {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {F : List UInt8 → Prop} (hp : Rej p F) : Rej (Parser.bind p f) F := by
  intro c hc
  obtain ⟨e, he⟩ := hp c hc
  exact ⟨e, Parser.run_bind_of_err he⟩

/-- A bind fails when its first component succeeds and the continuation fails
where it lands. `G` describes the bytes left by the first component. -/
theorem rej_bind_right {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {F : List UInt8 → Prop} {Qp : α → Prop} {G : List UInt8 → Prop}
    (hp : ∀ c : Cursor, F (c.rest) → ∃ v c', p.run c = .ok v c' ∧ Qp v ∧ G (Cursor.rest c'))
    (hf : ∀ v, Qp v → Rej (f v) G) : Rej (Parser.bind p f) F := by
  intro c hc
  obtain ⟨v, c', h1, hq, hg⟩ := hp c hc
  obtain ⟨e, he⟩ := hf v hq c' hg
  exact ⟨e, (Parser.run_bind_of_ok h1).trans he⟩

/-- The bridge from `Acc` to `rej_bind_right`'s first premise. -/
theorem acc_run {α : Type} {b : Bool} {p : Parser b α} {u : List UInt8} {F : List UInt8 → Prop}
    {Q : α → Prop} (h : Acc p u F Q) {c : Cursor} {r : List UInt8} (hr : c.rest = u ++ r)
    (hF : F r) : ∃ v c', p.run c = .ok v c' ∧ Q v ∧ Cursor.rest c' = r := by
  obtain ⟨v, c', h1, h2, _, h4⟩ := h c r hr hF
  exact ⟨v, c', h1, h2, h4⟩

theorem acc_seqRight {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {u1 u2 : List UInt8} {F : List UInt8 → Prop} {Qp : α → Prop} {Q : β → Prop}
    (hp : Acc p u1 (Then u2 F) Qp) (hq : Acc q u2 F Q) :
    Acc (Parser.seqRight p q) (u1 ++ u2) F Q :=
  acc_bind hp (fun _ _ => hq)

theorem acc_map {α β : Type} {b : Bool} {p : Parser b α} {f : α → β} {u : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) :
    Acc (Parser.map f p) u F (fun w => ∃ v, Q v ∧ w = f v) := by
  intro c r hr hF
  obtain ⟨v, c', h1, h2, h3, h4⟩ := hp c r hr hF
  exact ⟨f v, c', Parser.run_map_of_ok h1, ⟨v, h2, rfl⟩, h3, h4⟩

theorem acc_map' {α β : Type} {b : Bool} {p : Parser b α} {f : α → β} {u : List UInt8}
    {F : List UInt8 → Prop} (hp : Acc p u F (fun _ => True)) :
    Acc (Parser.map f p) u F (fun _ => True) :=
  acc_mono (acc_map hp) (fun _ h => h) (fun _ _ => trivial)

theorem acc_seqLeft {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {u1 u2 : List UInt8} {F : List UInt8 → Prop} {Qp : α → Prop}
    (hp : Acc p u1 (Then u2 F) Qp) (hq : Acc q u2 F (fun _ => True)) :
    Acc (Parser.seqLeft p q) (u1 ++ u2) F Qp := by
  refine acc_bind hp (fun v hv => acc_mono (acc_map hq) (fun _ h => h) ?_)
  rintro _ ⟨_, _, rfl⟩; exact hv

theorem rej_map {α β : Type} {b : Bool} {p : Parser b α} {f : α → β} {F : List UInt8 → Prop}
    (hp : Rej p F) : Rej (Parser.map f p) F := by
  intro c hc
  obtain ⟨e, he⟩ := hp c hc
  exact ⟨e, Parser.run_map_of_err he⟩

theorem acc_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} (h : b1 = b2) {u : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) : Acc (Parser.cast h p) u F Q := hp

theorem rej_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} (h : b1 = b2)
    {F : List UInt8 → Prop} (hp : Rej p F) : Rej (Parser.cast h p) F := hp

theorem acc_weaken {α : Type} {p : Parser true α} {u : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) : Acc (Parser.weaken p) u F Q := hp

theorem rej_weaken {α : Type} {p : Parser true α} {F : List UInt8 → Prop} (hp : Rej p F) :
    Rej (Parser.weaken p) F := hp

theorem acc_label {α : Type} {b : Bool} {p : Parser b α} (s : String) {u : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) : Acc (Parser.label p s) u F Q := by
  intro c r hr hF
  obtain ⟨v, c', h1, h2, h3, h4⟩ := hp c r hr hF
  exact ⟨v, c', Parser.run_label_of_ok h1, h2, h3, h4⟩

theorem rej_label {α : Type} {b : Bool} {p : Parser b α} (s : String) {F : List UInt8 → Prop}
    (hp : Rej p F) : Rej (Parser.label p s) F := by
  intro c hc
  obtain ⟨e, he⟩ := hp c hc
  exact ⟨_, Parser.run_label_of_err he⟩

/-! ## Choice -/

theorem acc_orElse_left {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {u : List UInt8} {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) :
    Acc (Parser.orElse p q) u F Q := by
  intro c r hr hF
  obtain ⟨v, c', h1, h2, h3, h4⟩ := hp c r hr hF
  exact ⟨v, c', Parser.run_orElse_of_ok h1, h2, h3, h4⟩

theorem acc_orElse_right {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {u : List UInt8} {F : List UInt8 → Prop} {Q : α → Prop}
    (hp : Rej p (fun r => ∃ r', r = u ++ r' ∧ F r')) (hq : Acc q u F Q) :
    Acc (Parser.orElse p q) u F Q := by
  intro c r hr hF
  obtain ⟨e, he⟩ := hp c ⟨r, hr, hF⟩
  obtain ⟨v, c', h1, h2, h3, h4⟩ := hq c r hr hF
  exact ⟨v, c', Parser.run_orElse_of_err he h1, h2, h3, h4⟩

theorem rej_orElse {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {F : List UInt8 → Prop} (hp : Rej p F) (hq : Rej q F) : Rej (Parser.orElse p q) F := by
  intro c hc
  obtain ⟨e1, h1⟩ := hp c hc
  obtain ⟨e2, h2⟩ := hq c hc
  exact ⟨_, Parser.run_orElse_of_err_err h1 h2⟩

theorem acc_optional_some {α : Type} {b : Bool} {p : Parser b α} {u : List UInt8}
    {F : List UInt8 → Prop} {Q : α → Prop} (hp : Acc p u F Q) :
    Acc (Parser.optional p) u F (fun o => ∃ v, o = some v ∧ Q v) := by
  intro c r hr hF
  obtain ⟨v, c', h1, h2, h3, h4⟩ := hp c r hr hF
  exact ⟨some v, c', Parser.run_optional_of_ok h1, ⟨v, rfl, h2⟩, h3, h4⟩

theorem acc_optional_none {α : Type} {b : Bool} {p : Parser b α} {F : List UInt8 → Prop}
    (hp : Rej p F) : Acc (Parser.optional p) [] F (fun o => o = none) := by
  intro c r hr hF
  simp only [List.nil_append] at hr
  obtain ⟨e, he⟩ := hp c (hr ▸ hF)
  exact ⟨none, c, Parser.run_optional_of_err he, rfl, rfl, hr⟩

/-! ## Repetition -/

/-- The units a `many` loop consumes, each accepted with the rest of the units
(and then something satisfying `F`) after it. -/
def Chain {α : Type} (p : Parser true α) (F : List UInt8 → Prop) :
    List (List UInt8 × α) → Prop
  | [] => True
  | (u, v) :: us => u ≠ [] ∧ Acc p u (Then (us.flatMap (·.1)) F) (· = v) ∧ Chain p F us

/-- Along a `Chain`, `many` runs one unit per item and stops at `F`: induction
on the chain, through `Parse.Laws`' step laws (`run_many_of_ok`,
`run_many_of_err`). -/
theorem many_acc {α : Type} {p : Parser true α} {F : List UInt8 → Prop} (hstop : Rej p F) :
    ∀ (us : List (List UInt8 × α)), Chain p F us → ∀ (c : Cursor) (r : List UInt8),
      c.rest = us.flatMap (·.1) ++ r → F r →
      ∃ c', (Parser.many p).run c = .ok (us.map (·.2)).toArray c' ∧ c'.input = c.input ∧
        c'.rest = r
  | [], _, c, r, hr, hF => by
    simp only [List.flatMap_nil, List.nil_append] at hr
    obtain ⟨e, he⟩ := hstop c (hr ▸ hF)
    exact ⟨c, by simpa using Parser.run_many_of_err he, rfl, hr⟩
  | (u, v) :: us, ⟨hne, hu, hch⟩, c, r, hr, hF => by
    simp only [List.flatMap_cons, List.append_assoc] at hr
    obtain ⟨w, c1, h1, hw, hi1, hr1⟩ := hu c _ hr ⟨r, rfl, hF⟩
    subst hw
    obtain ⟨c2, h2, hi2, hr2⟩ := many_acc hstop us hch c1 r hr1 hF
    have hlt : c1.remaining < c.remaining := by
      rw [← Cursor.length_rest, ← Cursor.length_rest, hr1, hr]
      simp only [List.length_append]
      have : u.length ≠ 0 := by simpa using hne
      omega
    exact ⟨c2, by simpa using Parser.run_many_of_ok h1 hlt h2, hi2.trans hi1, hr2⟩

theorem acc_many {α : Type} {p : Parser true α} {F : List UInt8 → Prop} (hstop : Rej p F)
    (us : List (List UInt8 × α)) (hch : Chain p F us) :
    Acc (Parser.many p) (us.flatMap (·.1)) F (fun arr => arr.toList = us.map (·.2)) := by
  intro c r hr hF
  obtain ⟨c', h1, h2, h3⟩ := many_acc hstop us hch c r hr hF
  exact ⟨_, c', h1, by simp, h2, h3⟩

/-- `Chain` without values: the units, each accepted with the rest after it. -/
def ChainT {α : Type} (p : Parser true α) (F : List UInt8 → Prop) : List (List UInt8) → Prop
  | [] => True
  | u :: us => u ≠ [] ∧ Acc p u (Then us.flatten F) (fun _ => True) ∧ ChainT p F us

theorem many_accT {α : Type} {p : Parser true α} {F : List UInt8 → Prop} (hstop : Rej p F) :
    ∀ (us : List (List UInt8)), ChainT p F us → ∀ (c : Cursor) (r : List UInt8),
      c.rest = us.flatten ++ r → F r →
      ∃ arr c', (Parser.many p).run c = .ok arr c' ∧ c'.input = c.input ∧ c'.rest = r
  | [], _, c, r, hr, hF => by
    simp only [List.flatten_nil, List.nil_append] at hr
    obtain ⟨e, he⟩ := hstop c (hr ▸ hF)
    exact ⟨#[], c, Parser.run_many_of_err he, rfl, hr⟩
  | u :: us, ⟨hne, hu, hch⟩, c, r, hr, hF => by
    simp only [List.flatten_cons, List.append_assoc] at hr
    obtain ⟨w, c1, h1, _, hi1, hr1⟩ := hu c _ hr ⟨r, rfl, hF⟩
    obtain ⟨arr, c2, h2, hi2, hr2⟩ := many_accT hstop us hch c1 r hr1 hF
    have hlt : c1.remaining < c.remaining := by
      rw [← Cursor.length_rest, ← Cursor.length_rest, hr1, hr]
      simp only [List.length_append]
      have : u.length ≠ 0 := by simpa using hne
      omega
    exact ⟨_, c2, Parser.run_many_of_ok h1 hlt h2, hi2.trans hi1, hr2⟩

theorem acc_manyT {α : Type} {p : Parser true α} {F : List UInt8 → Prop} (hstop : Rej p F)
    (us : List (List UInt8)) (hch : ChainT p F us) :
    Acc (Parser.many p) us.flatten F (fun _ => True) := by
  intro c r hr hF
  obtain ⟨arr, c', h1, h2, h3⟩ := many_accT hstop us hch c r hr hF
  exact ⟨arr, c', h1, trivial, h2, h3⟩

/-! ## Whitespace and `takeWhile` -/

/-- No byte of `w` is whitespace-rejected, and the byte after it (if any) is
not whitespace. -/
def WsFollow (r : List UInt8) : Prop := ∀ x ∈ r.head?, isWs x = false

theorem chain_ws (w : List UInt8) (hw : ∀ x ∈ w, isWs x = true) :
    Chain (Parser.satisfy isWs "whitespace") WsFollow (w.map (fun x => ([x], x))) := by
  induction w with
  | nil => trivial
  | cons x t ih =>
    refine ⟨by simp, ?_, ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))⟩
    exact acc_satisfy (hw x List.mem_cons_self) rfl

theorem flatMap_singletons (w : List UInt8) : (w.map (fun x => ([x], x))).flatMap (·.1) = w := by
  induction w with
  | nil => rfl
  | cons x t ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

theorem rej_ws_byte : Rej (Parser.satisfy isWs "whitespace") WsFollow :=
  rej_satisfy (fun _ h x hx => h x hx)

/-- **`ws` consumes exactly a run of whitespace**, up to a byte that is not one. -/
theorem acc_ws (w : List UInt8) (hw : ∀ x ∈ w, isWs x = true) :
    Acc ws w WsFollow (fun _ => True) := by
  intro c r hr hF
  obtain ⟨c', h1, h2, h3⟩ := many_acc rej_ws_byte _ (chain_ws w hw) c r
    (by rw [flatMap_singletons]; exact hr) hF
  refine ⟨(), c', ?_, trivial, h2, h3⟩
  rw [ws, Parser.skipMany_eq, Parser.run_map_of_ok h1]

/-- `takeWhile` over a run `w` of accepted bytes, before a refused one, is `w`:
`run_takeWhile` and the list fact `(w ++ r).takeWhile pred = w`. -/
theorem takeWhile_rest (pred : UInt8 → Bool) (w r : List UInt8) (hw : ∀ x ∈ w, pred x = true)
    (hF : ∀ x ∈ r.head?, pred x = false) : (w ++ r).takeWhile pred = w := by
  induction w with
  | nil => cases r with
    | nil => rfl
    | cons y t => simp [hF y (by simp)]
  | cons x t ih => simp [hw x (by simp), ih (fun y hy => hw y (by simp [hy]))]

theorem acc_takeWhile (pred : UInt8 → Bool) (w : List UInt8) (hw : ∀ x ∈ w, pred x = true) :
    Acc (Parser.takeWhile pred) w (fun r => ∀ x ∈ r.head?, pred x = false)
      (fun ba => ba.data.toList = w) := by
  intro c r hr hF
  have htw : c.rest.takeWhile pred = w := by rw [hr]; exact takeWhile_rest pred w r hw hF
  refine ⟨_, _, Parser.run_takeWhile pred c, by simp [htw], rfl, ?_⟩
  rw [Cursor.rest_drop, htw, hr]; simp

theorem acc_takeWhile1 (pred : UInt8 → Bool) (e : String) (x : UInt8) (w : List UInt8)
    (hw : ∀ y ∈ x :: w, pred y = true) :
    Acc (Parser.takeWhile1 pred e) (x :: w) (fun r => ∀ y ∈ r.head?, pred y = false)
      (fun ba => ba.data.toList = x :: w) := by
  intro c r hr hF
  have htw : c.rest.takeWhile pred = x :: w := by
    rw [hr]; exact takeWhile_rest pred (x :: w) r hw hF
  refine ⟨_, _, (Parser.run_takeWhile1_of_ne_nil (by rw [htw]; simp)).trans
    (Parser.run_takeWhile pred c), by simp [htw], rfl, ?_⟩
  rw [Cursor.rest_drop, htw, hr]; simp

theorem rej_takeWhile1 (pred : UInt8 → Bool) (e : String) {F : List UInt8 → Prop}
    (h : ∀ r, F r → ∀ x ∈ r.head?, pred x = false) : Rej (Parser.takeWhile1 pred e) F := by
  intro c hc
  apply Parser.run_takeWhile1_eq_err_iff.mpr
  cases hr : c.rest with
  | nil => rfl
  | cons x r =>
    have hx := h _ hc x (by simp [hr])
    simp [hx]

end Rfc8259.Accept
