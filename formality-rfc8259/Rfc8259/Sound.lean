-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Complete
import Rfc8259.Number

/-!
# RFC 8259 §9 — the parser accepts nothing but JSON (soundness)

"A JSON parser MAY accept non-JSON forms or extensions." This parser declines,
and `parse_sound` is the declining stated universally: whenever `parse s d`
succeeds, the characters of `s` form a `JSON-text` of the grammar
(`Grammar.lean`) — in fact of the limited grammar `within` at nesting `d`, so
with `Complete.lean`'s `parse_complete` the parser's language is *exactly*
`JsonText within d` (`parse_ok_iff`).

## How

**Stated over `JsonValue`'s group, importing no `Lean*` module** (since
2026-11-11; `Complete.lean`'s header has the layout). `JsonValue.parse_sound`
and `JsonValue.parse_ok_iff` are the theorems; the names the RFC 8259 matrix
cites here (`parse_sound`, `parse_grammatical`, `parse_ok_iff`) are deprecated
aliases of them, and the `Lean.Json` view's statements are `LeanJson.*`
(`LeanGrammar.lean`).

`Snd p L`: from every cursor whose remaining input is the UTF-8 encoding of
some text `T`, a success of `p` consumed the encoding of a prefix of `T` in the
language `L` (with the value), keeping the input. The invariant "the rest is
the encoding of a text" survives every step that consumes ASCII bytes
(`ascii_split`), which is every step but one: `stringChar` reads a multi-byte
character a byte at a time. String bodies are therefore read at the byte level
(`StarSU`) and lifted to characters once the closing quote — an ASCII byte —
is reached (`enc_boundary`: a split of a UTF-8 encoding before an ASCII byte is
a split between characters).
-/

namespace Rfc8259
open Parse

open Grammar Accept Parse.Parser
open JsonValue (literal parseValue parseArray parseObject arrayTail member memberTail)

/-! ## UTF-8 facts -/

theorem utf8_cases (c : Char) :
    (c.toNat < 0x80 ∧ String.utf8EncodeChar c = [UInt8.ofNat c.toNat]) ∨
    (0x80 ≤ c.toNat ∧ String.utf8EncodeChar c ≠ [] ∧ ∀ b ∈ String.utf8EncodeChar c, 0x80 ≤ b.toNat) := by
  have hval : c.toNat = c.val.toNat := rfl
  by_cases h : c.toNat < 0x80
  · exact Or.inl ⟨h, enc_ascii h⟩
  · right
    refine ⟨by omega, ?_, ?_⟩
    · rw [String.utf8EncodeChar]; split; · omega
      repeat' split
      all_goals simp
    · intro b hb
      rw [String.utf8EncodeChar] at hb
      have hv := char_toNat_le c
      split at hb
      · omega
      · split at hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> rw [toNat_ofNat_lt _ (by omega)] <;> omega
        · split at hb
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> rw [toNat_ofNat_lt _ (by omega)] <;> omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> rw [toNat_ofNat_lt _ (by omega)] <;> omega

theorem enc_eq_nil {T : Text} (h : enc T = []) : T = [] := by
  cases T with
  | nil => rfl
  | cons c T' =>
    rcases utf8_cases c with ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> simp_all

/-- An ASCII byte at the front of an encoding is a character. -/
theorem ascii_split {T : Text} {x : UInt8} {r : List UInt8} (h : enc T = x :: r)
    (hx : x.toNat < 0x80) : ∃ ch T', T = ch :: T' ∧ ch.toNat = x.toNat ∧ enc T' = r := by
  cases T with
  | nil => simp at h
  | cons c T' =>
    rcases utf8_cases c with ⟨ha, h1⟩ | ⟨_, h1, h2⟩
    · rw [enc_cons, h1] at h
      simp only [List.singleton_append, List.cons.injEq] at h
      refine ⟨c, T', rfl, ?_, h.2⟩
      rw [← h.1, toNat_ofNat_lt _ (by omega)]
    · exfalso
      rw [enc_cons] at h
      obtain ⟨b, bs, hb⟩ := List.exists_cons_of_ne_nil h1
      rw [hb, List.cons_append, List.cons.injEq] at h
      have := h2 b (by rw [hb]; simp)
      rw [h.1] at this; omega

/-- The encoding of an all-ASCII text at the front of an encoding. -/
theorem ascii_prefix : ∀ {E T : Text} {r : List UInt8}, (∀ c ∈ E, c.toNat < 0x80) →
    enc T = enc E ++ r → ∃ T2, T = E ++ T2 ∧ enc T2 = r
  | [], T, r, _, h => ⟨T, rfl, by simpa using h⟩
  | e :: E, T, r, ha, h => by
    have he := ha e List.mem_cons_self
    rw [enc_cons, enc_ascii he, List.singleton_append, List.cons_append] at h
    obtain ⟨ch, T', rfl, hch, h'⟩ := ascii_split h (by rw [toNat_ofNat_lt _ (by omega)]; exact he)
    have hce : ch = e := Char.ext (UInt32.toNat_inj.mp (by
      show ch.toNat = e.toNat; rw [hch, toNat_ofNat_lt _ (by omega)]))
    subst hce
    obtain ⟨T2, rfl, h2⟩ := ascii_prefix (fun c hc => ha c (List.mem_cons_of_mem _ hc)) h'
    exact ⟨T2, rfl, h2⟩

/-- **A split of an encoding before an ASCII byte (or at the end) is a split
between characters.** -/
theorem enc_boundary : ∀ {T : Text} {bs r : List UInt8}, enc T = bs ++ r →
    (∀ x ∈ r.head?, x.toNat < 0x80) → ∃ T1 T2, T = T1 ++ T2 ∧ enc T1 = bs ∧ enc T2 = r
  | [], bs, r, h, _ => by
    have := congrArg List.length h
    simp at this
    obtain ⟨rfl, rfl⟩ : bs = [] ∧ r = [] := by
      constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    exact ⟨[], [], rfl, rfl, rfl⟩
  | c :: T', bs, r, h, hr => by
    rw [enc_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h2⟩ | ⟨c', h1, rfl⟩
    · obtain ⟨T1, T2, rfl, h3, h4⟩ := enc_boundary h2 hr
      exact ⟨c :: T1, T2, rfl, by rw [enc_cons, h3], h4⟩
    · cases c' with
      | nil =>
        simp only [List.append_nil] at h1
        exact ⟨[c], T', rfl, by simp [h1], by simp⟩
      | cons y ys =>
        by_cases hbs : bs = []
        · subst hbs
          refine ⟨[], c :: T', rfl, rfl, ?_⟩
          simp only [List.nil_append] at h1
          rw [enc_cons, h1]
        exfalso
        have hy := hr y (by simp)
        rcases utf8_cases c with ⟨_, h5⟩ | ⟨_, _, h6⟩
        · rw [h5] at h1
          obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hbs
          simp at h1
        · have := h6 y (by rw [h1]; simp)
          omega

/-! ## The calculus -/

/-- **Soundness of a parser against a language.** From any cursor whose rest is
the encoding of a text `T`, a success consumed the encoding of a prefix `T1`
of `T` with `L v T1`, left the encoding of the remainder, and kept the input. -/
def Snd {α : Type} {b : Bool} (p : Parser b α) (L : α → Text → Prop) : Prop :=
  ∀ (c : Cursor) (v : α) (c' : Cursor) (T : Text), c.rest = enc T → p.run c = .ok v c' →
    c'.input = c.input ∧ ∃ T1 T2, T = T1 ++ T2 ∧ Cursor.rest c' = enc T2 ∧ L v T1

theorem snd_mono {α : Type} {b : Bool} {p : Parser b α} {L M : α → Text → Prop}
    (h : Snd p L) (hm : ∀ v T, L v T → M v T) : Snd p M := by
  intro c v c' T hT hr
  obtain ⟨hi, T1, T2, h1, h2, h3⟩ := h c v c' T hT hr
  exact ⟨hi, T1, T2, h1, h2, hm _ _ h3⟩

theorem snd_pure {α : Type} {a : α} : Snd (Parser.pure a) (fun v T => v = a ∧ T = []) := by
  intro c v c' T hT hr
  simp only [Parser.pure, Result.ok.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, [], T, rfl, hT, rfl, rfl⟩

theorem snd_fail {α : Type} {b : Bool} {e : String} {L : α → Text → Prop} :
    Snd (Parser.fail (c₁ := b) e) L := by
  intro c v c' T _ hr; cases hr

theorem snd_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {L1 : α → Text → Prop} {L2 : α → β → Text → Prop}
    (hp : Snd p L1) (hf : ∀ v, Snd (f v) (L2 v)) :
    Snd (Parser.bind p f) (fun w T => ∃ v A B, T = A ++ B ∧ L1 v A ∧ L2 v w B) := by
  intro c w c' T hT hr
  simp only [Parser.bind] at hr
  split at hr
  · rename_i v c1 h1
    obtain ⟨hi1, A, T2, rfl, h2, hA⟩ := hp c v c1 T hT h1
    obtain ⟨hi2, B, T3, rfl, h3, hB⟩ := hf v c1 w c' T2 h2 hr
    exact ⟨hi2.trans hi1, A ++ B, T3, by simp, h3, v, A, B, rfl, hA, hB⟩
  · cases hr

theorem snd_seqRight {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {L1 : α → Text → Prop} {L2 : β → Text → Prop} (hp : Snd p L1) (hq : Snd q L2) :
    Snd (Parser.seqRight p q) (fun w T => ∃ v A B, T = A ++ B ∧ L1 v A ∧ L2 w B) :=
  snd_bind hp (fun _ => hq)

theorem snd_map {α β : Type} {b : Bool} {p : Parser b α} {f : α → β} {L : α → Text → Prop}
    (hp : Snd p L) : Snd (Parser.map f p) (fun w T => ∃ v, w = f v ∧ L v T) := by
  intro c w c' T hT hr
  simp only [Parser.map] at hr
  split at hr
  · rename_i v c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hi, T1, T2, h2, h3, h4⟩ := hp c v c1 T hT h1
    exact ⟨hi, T1, T2, h2, h3, v, rfl, h4⟩
  · cases hr

theorem snd_seqLeft {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 β}
    {L1 : α → Text → Prop} {L2 : β → Text → Prop} (hp : Snd p L1) (hq : Snd q L2) :
    Snd (Parser.seqLeft p q) (fun w T => ∃ A B, T = A ++ B ∧ L1 w A ∧ ∃ u, L2 u B) := by
  refine snd_mono (snd_bind hp (fun _ => snd_map hq)) ?_
  rintro w T ⟨v, A, B, rfl, hA, u, rfl, hB⟩
  exact ⟨A, B, rfl, hA, u, hB⟩

theorem snd_cast {α : Type} {b1 b2 : Bool} {p : Parser b1 α} (h : b1 = b2) {L : α → Text → Prop}
    (hp : Snd p L) : Snd (Parser.cast h p) L := hp

theorem snd_weaken {α : Type} {p : Parser true α} {L : α → Text → Prop} (hp : Snd p L) :
    Snd (Parser.weaken p) L := hp

theorem snd_label {α : Type} {b : Bool} {p : Parser b α} (s : String) {L : α → Text → Prop}
    (hp : Snd p L) : Snd (Parser.label p s) L := by
  intro c v c' T hT hr
  simp only [Parser.label] at hr
  split at hr
  · rename_i v1 c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hp c _ _ T hT h1
  · cases hr

theorem snd_orElse {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {L1 L2 : α → Text → Prop} (hp : Snd p L1) (hq : Snd q L2) :
    Snd (Parser.orElse p q) (fun v T => L1 v T ∨ L2 v T) := by
  intro c v c' T hT hr
  simp only [Parser.orElse] at hr
  split at hr
  · rename_i v1 c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact snd_mono hp (fun _ _ h => Or.inl h) c _ _ T hT h1
  · split at hr
    · rename_i v1 c1 h1
      simp only [Result.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact snd_mono hq (fun _ _ h => Or.inr h) c _ _ T hT h1
    · cases hr

theorem snd_optional {α : Type} {b : Bool} {p : Parser b α} {L : α → Text → Prop}
    (hp : Snd p L) :
    Snd (Parser.optional p) (fun o T => (o = none ∧ T = []) ∨ ∃ v, o = some v ∧ L v T) := by
  intro c o c' T hT hr
  simp only [Parser.optional] at hr
  split at hr
  · rename_i v c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hi, T1, T2, h2, h3, h4⟩ := hp c v c1 T hT h1
    exact ⟨hi, T1, T2, h2, h3, Or.inr ⟨v, rfl, h4⟩⟩
  · simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, [], T, rfl, hT, Or.inl ⟨rfl, rfl⟩⟩

/-- An ASCII-only byte test consumes one character. -/
theorem snd_satisfy {pred : UInt8 → Bool} {e : String}
    (hascii : ∀ x, pred x = true → x.toNat < 0x80) :
    Snd (Parser.satisfy pred e) (fun x T => ∃ ch, T = [ch] ∧ ch.toNat = x.toNat ∧ pred x = true) := by
  intro c v c' T hT hr
  simp only [Parser.satisfy] at hr
  split at hr
  · rename_i hn
    split at hr
    · rename_i hp
      simp only [Result.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [rest_of_hasNext c hn] at hT
      obtain ⟨ch, T', rfl, h1, h2⟩ := ascii_split hT.symm (hascii _ hp)
      exact ⟨rfl, [ch], T', rfl, h2.symm, ch, rfl, h1, hp⟩
    · cases hr
  · cases hr

theorem bytesAux_input (lit : ByteArray) : ∀ (i : Nat) (c c' : Cursor) {u : Unit},
    bytesAux lit i c = .ok u c' → c'.input = c.input := by
  intro i c c' u h
  induction hd : lit.size - i generalizing i c with
  | zero =>
    rw [bytesAux, dite_eq_right (by omega)] at h; cases h; rfl
  | succ n ih =>
    rw [bytesAux, dite_eq_left (by omega)] at h
    by_cases hn : c.hasNext = true
    · rw [dite_eq_left hn] at h
      by_cases hc : c.curr hn = lit[i]'(by omega)
      · rw [ite_eq_left hc] at h; exact ih (i + 1) (c.next hn) h (by omega)
      · rw [ite_eq_right hc] at h; cases h
    · rw [dite_eq_right hn] at h; cases h

/-- An all-ASCII literal consumes its characters. -/
theorem snd_bytes1 {lit : ByteArray} {h0 : 0 < lit.size} {E : Text}
    (hE : lit.data.toList = enc E) (ha : ∀ c ∈ E, c.toNat < 0x80) :
    Snd (Parser.bytes1 lit h0) (fun _ T => T = E) := by
  intro c v c' T hT hr
  have h1 := bytes1_sound hr
  rw [hT, hE] at h1
  obtain ⟨T2, rfl, h2⟩ := ascii_prefix ha h1
  refine ⟨?_, E, T2, rfl, h2.symm, rfl⟩
  exact bytesAux_input lit 0 c c' hr

/-- `many` is sound for the star of its item's language: induction on the run
(`Parse.Laws`' `ManyRun`), not strong induction on the measure. -/
theorem snd_many {α : Type} {p : Parser true α} {L : α → Text → Prop} (hp : Snd p L) :
    Snd (Parser.many p) (fun _ T => Star (fun A => ∃ v, L v A) T) := by
  intro c arr c' T hT h
  have hrun := Parser.run_many_eq_ok_iff.mp h
  clear h
  generalize arr.toList = xs at hrun
  induction hrun generalizing T with
  | stop _ => exact ⟨rfl, [], T, rfl, hT, .nil⟩
  | step h1 _ _ ih =>
    obtain ⟨hi1, A, T2, rfl, h2, hA⟩ := hp _ _ _ T hT h1
    obtain ⟨hi2, B, T3, rfl, h3, hB⟩ := ih T2 h2
    exact ⟨hi2.trans hi1, A ++ B, T3, by simp, h3, .cons ⟨_, hA⟩ hB⟩
  | stall h1 _ =>
    obtain ⟨hi1, A, T2, rfl, h2, hA⟩ := hp _ _ _ T hT h1
    exact ⟨hi1, A, T2, rfl, h2, by simpa using Star.cons (P := fun A => ∃ v, L v A) ⟨_, hA⟩ .nil⟩

theorem snd_skipManyAux {α : Type} {p : Parser true α} {L : α → Text → Prop} (hp : Snd p L) :
    ∀ (n : Nat) (c : Cursor) (T : Text), c.remaining = n → c.rest = enc T →
      (skipManyAux p c).input = c.input ∧ ∃ T1 T2, T = T1 ++ T2 ∧ Cursor.rest (skipManyAux p c) = enc T2 ∧
        Star (fun A => ∃ v, L v A) T1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c T hn hT
    rw [skipManyAux]
    split
    · exact ⟨rfl, [], T, rfl, hT, .nil⟩
    · rename_i v c1 h1
      obtain ⟨hi1, A, T2, rfl, h2, hA⟩ := hp c v c1 T hT h1
      split
      · rename_i hlt
        obtain ⟨hi2, B, T3, rfl, h3, hB⟩ := ih _ (hn ▸ hlt) c1 T2 rfl h2
        exact ⟨hi2.trans hi1, A ++ B, T3, by simp, h3, .cons ⟨v, hA⟩ hB⟩
      · exact ⟨hi1, A, T2, rfl, h2, by simpa using Star.cons (P := fun A => ∃ v, L v A) ⟨v, hA⟩ .nil⟩

/-- `ws` consumes whitespace. -/
theorem snd_ws : Snd ws (fun _ T => Ws T) := by
  have hs := snd_satisfy (pred := isWs) (e := "whitespace") (fun x hx => by
    rcases isWs_cases hx with rfl | rfl | rfl | rfl <;> decide)
  intro c v c' T hT h
  simp only [ws, Parser.skipMany, Result.ok.injEq] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨hi, T1, T2, h1, h2, h3⟩ := snd_skipManyAux hs _ c T rfl hT
  refine ⟨hi, T1, T2, h1, h2, ?_⟩
  clear h1
  induction h3 with
  | nil => exact ws_nil
  | cons ha _ ih =>
    obtain ⟨x, ch, rfl, hch, hx⟩ := ha
    refine ws_append ?_ ih
    intro d hd; simp at hd; subst hd
    unfold WsChar; rw [hch]
    rcases isWs_cases hx with rfl | rfl | rfl | rfl <;> decide

theorem snd_takeWhileAux {pred : UInt8 → Bool} (hascii : ∀ x, pred x = true → x.toNat < 0x80) :
    ∀ (n : Nat) (acc : ByteArray) (c : Cursor) (T : Text), c.remaining = n → c.rest = enc T →
      ∃ T1 T2, T = T1 ++ T2 ∧ Cursor.rest (takeWhileAux pred acc c).2 = enc T2 ∧
        (takeWhileAux pred acc c).2.input = c.input ∧
        (takeWhileAux pred acc c).1.data.toList = acc.data.toList ++ enc T1 ∧
        ∀ ch ∈ T1, ch.toNat < 0x80 ∧ pred (UInt8.ofNat ch.toNat) = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro acc c T hn hT
    rw [takeWhileAux]
    split
    · rename_i hnx
      split
      · rename_i hp
        rw [rest_of_hasNext c hnx] at hT
        obtain ⟨ch, T', rfl, h1, h2⟩ := ascii_split hT.symm (hascii _ hp)
        have hlt := Cursor.next_remaining_lt c hnx
        obtain ⟨T1, T2, rfl, h3, h4, h5, h6⟩ := ih _ (hn ▸ hlt) (acc.push (c.curr hnx)) (c.next hnx) T' rfl h2.symm
        have hb : UInt8.ofNat ch.toNat = c.curr hnx := by
          apply UInt8.toNat_inj.mp; rw [toNat_ofNat_lt _ (by have := hascii _ hp; omega), h1]
        refine ⟨ch :: T1, T2, rfl, h3, h4, ?_, ?_⟩
        · rw [h5]; simp [ByteArray.push, enc_ascii (show ch.toNat < 0x80 by have := hascii _ hp; omega), hb]
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨by have := hascii _ hp; omega, by rw [hb]; exact hp⟩
          · exact h6 d hd
      · exact ⟨[], T, rfl, hT, rfl, by simp, by simp⟩
    · exact ⟨[], T, rfl, hT, rfl, by simp, by simp⟩

theorem snd_takeWhile {pred : UInt8 → Bool} (hascii : ∀ x, pred x = true → x.toNat < 0x80) :
    Snd (Parser.takeWhile pred) (fun ba T => ba.data.toList = enc T ∧
      ∀ ch ∈ T, ch.toNat < 0x80 ∧ pred (UInt8.ofNat ch.toNat) = true) := by
  intro c v c' T hT h
  simp only [Parser.takeWhile, Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨T1, T2, h1, h2, h3, h4, h5⟩ := snd_takeWhileAux hascii _ ByteArray.empty c T rfl hT
  refine ⟨h3, T1, T2, h1, h2, ?_, h5⟩
  rw [h4]; rfl

theorem snd_takeWhile1 {pred : UInt8 → Bool} {e : String} (hascii : ∀ x, pred x = true → x.toNat < 0x80) :
    Snd (Parser.takeWhile1 pred e) (fun ba T => T ≠ [] ∧ ba.data.toList = enc T ∧
      ∀ ch ∈ T, ch.toNat < 0x80 ∧ pred (UInt8.ofNat ch.toNat) = true) := by
  intro c v c' T hT h
  simp only [Parser.takeWhile1] at h
  split at h
  · rename_i hnx
    split at h
    · rename_i hp
      simp only [Result.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [rest_of_hasNext c hnx] at hT
      obtain ⟨ch, T', rfl, h1, h2⟩ := ascii_split hT.symm (hascii _ hp)
      have hb : UInt8.ofNat ch.toNat = c.curr hnx := by
        apply UInt8.toNat_inj.mp; rw [toNat_ofNat_lt _ (by have := hascii _ hp; omega), h1]
      obtain ⟨T1, T2, rfl, h3, h4, h5, h6⟩ :=
        snd_takeWhileAux hascii _ (ByteArray.empty.push (c.curr hnx)) (c.next hnx) T' rfl h2.symm
      refine ⟨h4, ch :: T1, T2, rfl, h3, by simp, ?_, ?_⟩
      · rw [h5]
        show (#[c.curr hnx]).toList ++ enc T1 = _
        simp [enc_ascii (show ch.toNat < 0x80 by have := hascii _ hp; omega), hb]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨by have := hascii _ hp; omega, by rw [hb]; exact hp⟩
        · exact h6 d hd
    · cases h
  · cases h

/-! ## Numbers -/

set_option maxRecDepth 20000 in
theorem byte_facts_nat : ∀ n, n < 256 → (fun x : UInt8 =>
    (isDigit x = true → 0x30 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∧
    (isDigit1to9 x = true → 0x31 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∧
    (isHexDigit x = true → (0x30 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∨ (0x41 ≤ x.toNat ∧ x.toNat ≤ 0x46) ∨
      (0x61 ≤ x.toNat ∧ x.toNat ≤ 0x66)) ∧
    (isUnescaped x = true → 0x20 ≤ x.toNat ∧ x.toNat ≠ 0x22 ∧ x.toNat ≠ 0x5C)) (UInt8.ofNat n) := by
  decide

theorem byte_facts (x : UInt8) :
    (isDigit x = true → 0x30 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∧
    (isDigit1to9 x = true → 0x31 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∧
    (isHexDigit x = true → (0x30 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∨ (0x41 ≤ x.toNat ∧ x.toNat ≤ 0x46) ∨
      (0x61 ≤ x.toNat ∧ x.toNat ≤ 0x66)) ∧
    (isUnescaped x = true → 0x20 ≤ x.toNat ∧ x.toNat ≠ 0x22 ∧ x.toNat ≠ 0x5C) := by
  have := byte_facts_nat x.toNat x.toNat_lt
  simpa using this

theorem char_of_toNat {ch d : Char} (h : ch.toNat = d.toNat) : ch = d :=
  Char.ext (UInt32.toNat_inj.mp h)

theorem snd_minus :
    Snd (Parser.optional (Parser.satisfy (· == 0x2D) "'-'")) (fun _ T => T = [] ∨ T = ['-']) := by
  refine snd_mono (snd_optional (snd_satisfy ?_)) ?_
  · intro x hx; simp at hx; subst hx; decide
  · rintro o T (⟨-, rfl⟩ | ⟨x, -, ch, rfl, hch, hx⟩)
    · exact Or.inl rfl
    · simp at hx; subst hx
      exact Or.inr (by rw [char_of_toNat (ch := ch) (d := '-') (by rw [hch]; rfl)])

theorem digits_of {T : Text} (h : ∀ ch ∈ T, ch.toNat < 0x80 ∧ isDigit (UInt8.ofNat ch.toNat) = true) :
    Digits T := by
  intro ch hch
  obtain ⟨ha, hd⟩ := h ch hch
  have := (byte_facts _).1 hd
  rw [toNat_ofNat_lt _ (by omega)] at this
  exact this

theorem snd_intDigits : Snd intDigits (fun _ T => IntPart T) := by
  unfold intDigits
  refine snd_mono (snd_orElse (snd_map (snd_satisfy ?_))
    (snd_cast _ (snd_bind (snd_satisfy ?_) (fun _ => snd_map (snd_takeWhile ?_))))) ?_
  · intro x hx; simp at hx; subst hx; decide
  · intro x hx; have := (byte_facts x).2.1 hx; omega
  · intro x hx; have := (byte_facts x).1 hx; omega
  · rintro _ T (⟨x, -, ch, rfl, hch, hx⟩ | ⟨d, A, B, rfl, ⟨ch, rfl, hch, hx⟩, w, -, -, hB⟩)
    · simp at hx; subst hx
      exact Or.inl (by rw [char_of_toNat (ch := ch) (d := '0') (by rw [hch]; rfl)])
    · have := (byte_facts d).2.1 hx
      right
      exact ⟨ch, B, ⟨by omega, by omega⟩, digits_of hB, rfl⟩

theorem snd_frac :
    Snd (Parser.optional (Parser.cast (c₂ := true) rfl
      (Parser.satisfy (· == 0x2E) "'.'" *>> Parser.takeWhile1 isDigit "digit after '.'")))
      (fun _ T => Opt Frac T) := by
  refine snd_mono (snd_optional (snd_cast _ (snd_seqRight (snd_satisfy ?_) (snd_takeWhile1 ?_)))) ?_
  · intro x hx; simp at hx; subst hx; decide
  · intro x hx; have := (byte_facts x).1 hx; omega
  · rintro o T (⟨-, rfl⟩ | ⟨_, -, x, A, B, rfl, ⟨ch, rfl, hch, hx⟩, hne, -, hB⟩)
    · exact Or.inl rfl
    · simp at hx; subst hx
      right
      refine ⟨B, ⟨hne, digits_of hB⟩, ?_⟩
      rw [char_of_toNat (ch := ch) (d := '.') (by rw [hch]; rfl)]; rfl

/-- What the exponent parser consumed: an `exp`, its digits the returned bytes. -/
def ExpRel (sd : Option UInt8 × ByteArray) (T : Text) : Prop :=
  ∃ e sign ds, ExpParts e sign ds ∧ T = e :: (sign ++ ds) ∧ sd.2.data.toList = enc ds

theorem snd_exp :
    Snd (Parser.cast (c₂ := true) rfl
      (Parser.satisfy (fun b => b == 0x65 || b == 0x45) "'e'" *>>
        Parser.optional (Parser.satisfy (fun b => b == 0x2B || b == 0x2D) "sign") >>== fun sign =>
        ((fun ds => (sign, ds)) <$$> Parser.takeWhile1 isDigit "digit in exponent"))) ExpRel := by
  refine snd_cast _ (snd_mono (snd_bind (snd_seqRight (snd_satisfy ?_) (snd_optional (snd_satisfy ?_)))
    (fun _ => snd_map (snd_takeWhile1 ?_))) ?_)
  · intro x hx; simp only [Bool.or_eq_true, beq_iff_eq] at hx; rcases hx with rfl | rfl <;> decide
  · intro x hx; simp only [Bool.or_eq_true, beq_iff_eq] at hx; rcases hx with rfl | rfl <;> decide
  · intro x hx; have := (byte_facts x).1 hx; omega
  · rintro sd T ⟨sv, A, B, rfl, ⟨x, A1, A2, rfl, ⟨ch, rfl, hch, hx⟩, hA2⟩, ds, rfl, hne, hds, hB⟩
    refine ⟨ch, A2, B, ⟨?_, ?_, hne, digits_of hB⟩, rfl, hds⟩
    · simp only [Bool.or_eq_true, beq_iff_eq] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (char_of_toNat (by rw [hch]; rfl))
      · exact Or.inr (char_of_toNat (by rw [hch]; rfl))
    · rcases hA2 with ⟨-, rfl⟩ | ⟨y, -, ch', rfl, hch', hy⟩
      · exact Or.inl rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hy
        rcases hy with rfl | rfl
        · exact Or.inr (Or.inr (by rw [char_of_toNat (ch := ch') (d := '+') (by rw [hch']; rfl)]))
        · exact Or.inr (Or.inl (by rw [char_of_toNat (ch := ch') (d := '-') (by rw [hch']; rfl)]))

theorem enc_digits_length {ds : Text} (h : Digits ds) : (enc ds).length = ds.length := by
  rw [(enc_digits h).1]; simp

/-- **`number` reads only `number`s** — of the limited grammar: the exponent
checks it makes are exactly `ExpWithin`'s. -/
theorem snd_number : Snd number (fun _ T => NumberWithin T) := by
  unfold number
  refine snd_cast _ (snd_mono (snd_bind snd_minus fun neg => snd_bind snd_intDigits fun ip =>
    snd_bind snd_frac fun fr => snd_bind (snd_optional snd_exp)
      (L2 := fun ex _ T => T = [] ∧ (ex = none ∨ ∃ s ds, ex = some (s, ds) ∧ ds.size ≤ 4 ∧
        digitsToNat ds.data < maxExponent)) fun ex => ?_) ?_)
  · -- the assembly: `pure` exactly when the exponent is within the limit
    intro c v c' T hT hr
    have hpure : ∀ {a : Decimal}, (Parser.pure a).run c = .ok v c' → c'.input = c.input ∧
        ∃ T1 T2, T = T1 ++ T2 ∧ Cursor.rest c' = enc T2 ∧ T1 = [] := by
      intro a h
      simp only [Parser.pure, Result.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], T, rfl, hT, rfl⟩
    cases ex with
    | none =>
      obtain ⟨hi, T1, T2, h1, h2, rfl⟩ := hpure hr
      exact ⟨hi, [], T2, h1, h2, rfl, Or.inl rfl⟩
    | some sd =>
      obtain ⟨s', ds⟩ := sd
      simp only [] at hr
      split at hr
      · cases hr
      · rename_i h4
        split at hr
        · cases hr
        · rename_i hlt
          have key : c'.input = c.input ∧ ∃ T1 T2, T = T1 ++ T2 ∧ Cursor.rest c' = enc T2 ∧ T1 = [] := by
            repeat' split at hr
            all_goals exact hpure hr
          obtain ⟨hi, T1, T2, h1, h2, rfl⟩ := key
          exact ⟨hi, [], T2, h1, h2, rfl, Or.inr ⟨s', ds, rfl, by omega, by omega⟩⟩
  · rintro _ T ⟨neg, M, R1, rfl, hM, ip, I, R2, rfl, hI, fr, F, R3, rfl, hF, ex, X, R4, rfl, hX, rfl, hlim⟩
    refine ⟨M, I, F, X, hM, hI, hF, ?_, by simp [List.append_assoc]⟩
    rcases hX with ⟨rfl, rfl⟩ | ⟨sd, rfl, e, sign, ds, hp, rfl, hds⟩
    · exact Or.inl rfl
    · right
      rcases hlim with h | ⟨s', bs, heq, h4, hlt⟩
      · cases h
      · simp only [Option.some.injEq] at heq
        subst heq
        have hd := hp.2.2.2
        refine ⟨e, sign, ds, hp, ?_, ?_, rfl⟩
        · have := congrArg List.length hds
          simp only [Array.length_toList, ByteArray.size_data] at this
          rw [enc_digits_length hd] at this
          omega
        · rw [← digitsToNat_enc hd hds]; exact hlt

/-! ## Strings, read a byte at a time

`stringChar` may consume one byte of a multi-byte character, so the string
body is reasoned about on bytes (`SndB`) and lifted to characters at the
closing quote. -/

/-- Byte-level soundness: a success consumed bytes in `L`, keeping the input. -/
def SndB {α : Type} {b : Bool} (p : Parser b α) (L : α → List UInt8 → Prop) : Prop :=
  ∀ (c : Cursor) (v : α) (c' : Cursor), p.run c = .ok v c' →
    c'.input = c.input ∧ ∃ u, c.rest = u ++ Cursor.rest c' ∧ L v u

theorem sndB_mono {α : Type} {b : Bool} {p : Parser b α} {L M : α → List UInt8 → Prop}
    (h : SndB p L) (hm : ∀ v u, L v u → M v u) : SndB p M := by
  intro c v c' hr
  obtain ⟨hi, u, h1, h2⟩ := h c v c' hr
  exact ⟨hi, u, h1, hm _ _ h2⟩

theorem sndB_pure {α : Type} {a : α} : SndB (Parser.pure a) (fun v u => v = a ∧ u = []) := by
  intro c v c' hr
  simp only [Parser.pure, Result.ok.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨rfl, [], rfl, rfl, rfl⟩

theorem sndB_fail {α : Type} {b : Bool} {e : String} {L : α → List UInt8 → Prop} :
    SndB (Parser.fail (c₁ := b) e) L := by
  intro c v c' hr; cases hr

theorem sndB_bind {α β : Type} {b1 b2 : Bool} {p : Parser b1 α} {f : α → Parser b2 β}
    {L1 : α → List UInt8 → Prop} {L2 : α → β → List UInt8 → Prop}
    (hp : SndB p L1) (hf : ∀ v, SndB (f v) (L2 v)) :
    SndB (Parser.bind p f) (fun w u => ∃ v a b, u = a ++ b ∧ L1 v a ∧ L2 v w b) := by
  intro c w c' hr
  simp only [Parser.bind] at hr
  split at hr
  · rename_i v c1 h1
    obtain ⟨hi1, a, h2, ha⟩ := hp c v c1 h1
    obtain ⟨hi2, b, h3, hb⟩ := hf v c1 w c' hr
    exact ⟨hi2.trans hi1, a ++ b, by rw [h2, h3, List.append_assoc], v, a, b, rfl, ha, hb⟩
  · cases hr

theorem sndB_map {α β : Type} {b : Bool} {p : Parser b α} {f : α → β} {L : α → List UInt8 → Prop}
    (hp : SndB p L) : SndB (Parser.map f p) (fun w u => ∃ v, w = f v ∧ L v u) := by
  intro c w c' hr
  simp only [Parser.map] at hr
  split at hr
  · rename_i v c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨hi, u, h2, h3⟩ := hp c v c1 h1
    exact ⟨hi, u, h2, v, rfl, h3⟩
  · cases hr

theorem sndB_orElse {α : Type} {b1 b2 : Bool} {p : Parser b1 α} {q : Parser b2 α}
    {L1 L2 : α → List UInt8 → Prop} (hp : SndB p L1) (hq : SndB q L2) :
    SndB (Parser.orElse p q) (fun v u => L1 v u ∨ L2 v u) := by
  intro c v c' hr
  simp only [Parser.orElse] at hr
  split at hr
  · rename_i v1 c1 h1
    simp only [Result.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact sndB_mono hp (fun _ _ h => Or.inl h) c _ _ h1
  · split at hr
    · rename_i v1 c1 h1
      simp only [Result.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact sndB_mono hq (fun _ _ h => Or.inr h) c _ _ h1
    · cases hr

theorem sndB_satisfy {pred : UInt8 → Bool} {e : String} :
    SndB (Parser.satisfy pred e) (fun x u => u = [x] ∧ pred x = true) := by
  intro c v c' hr
  simp only [Parser.satisfy] at hr
  split at hr
  · rename_i hn
    split at hr
    · rename_i hp
      simp only [Result.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨rfl, [c.curr hn], rest_of_hasNext c hn, rfl, hp⟩
    · cases hr
  · cases hr

theorem sndB_bytes1 {lit : ByteArray} {h0 : 0 < lit.size} :
    SndB (Parser.bytes1 lit h0) (fun _ u => u = lit.data.toList) := by
  intro c v c' hr
  exact ⟨bytesAux_input lit 0 c c' hr, _, bytes1_sound hr, rfl⟩

theorem toNat_charOfNat {n : Nat} (h : n < 0xD800) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left (by unfold Nat.isValidChar; omega)]
  simp [Char.ofNatAux, Char.toNat]

/-- A hex digit byte is a `HexDig` character, with the same value. -/
theorem hex_byte_char {x : UInt8} (hx : isHexDigit x = true) :
    ∃ ch, HexDig ch ∧ enc [ch] = [x] ∧ hexVal x = hexDigValue ch := by
  have hr := (byte_facts x).2.2.1 hx
  have hlt : x.toNat < 0x80 := by omega
  refine ⟨Char.ofNat x.toNat, ?_, ?_, ?_⟩
  · unfold HexDig Digit Range; rw [toNat_charOfNat (by omega)]; omega
  · rw [enc_cons, enc_ascii (by rw [toNat_charOfNat (by omega)]; exact hlt), toNat_charOfNat (by omega)]
    simp
  · have hd : HexDig (Char.ofNat x.toNat) := by
      unfold HexDig Digit Range; rw [toNat_charOfNat (by omega)]; omega
    have := (hexDig_byte hd).2
    rw [toNat_charOfNat (by omega)] at this
    simpa using this

theorem sndB_hex4 : SndB hex4 (fun n u => ∃ a b c d, u = enc [a, b, c, d] ∧ HexDig a ∧ HexDig b ∧
    HexDig c ∧ HexDig d ∧ n = hex4Value a b c d) := by
  unfold hex4
  refine sndB_mono (sndB_bind sndB_satisfy fun _ => sndB_bind sndB_satisfy fun _ =>
    sndB_bind sndB_satisfy fun _ => sndB_bind sndB_satisfy fun _ => sndB_pure) ?_
  rintro n u ⟨x1, _, _, rfl, ⟨rfl, h1⟩, x2, _, _, rfl, ⟨rfl, h2⟩, x3, _, _, rfl, ⟨rfl, h3⟩,
    x4, _, _, rfl, ⟨rfl, h4⟩, rfl, rfl⟩
  obtain ⟨a, ha, ea, va⟩ := hex_byte_char h1
  obtain ⟨b, hb, eb, vb⟩ := hex_byte_char h2
  obtain ⟨c, hc, ec, vc⟩ := hex_byte_char h3
  obtain ⟨d, hd, ed, vd⟩ := hex_byte_char h4
  refine ⟨a, b, c, d, ?_, ha, hb, hc, hd, ?_⟩
  · show _ = enc ([a] ++ [b] ++ [c] ++ [d])
    simp only [enc_append, ea, eb, ec, ed]; simp
  · rw [va, vb, vc, vd]; rfl

theorem sndB_unicodeEscape :
    SndB unicodeEscape (fun _ u => ∃ E, u = enc E ∧ ScalarChar ('\\' :: 'u' :: E)) := by
  unfold unicodeEscape
  refine sndB_mono (sndB_bind sndB_hex4 (L2 := fun n _ u =>
    (isHighSurrogate n = true ∧ ∃ e f g h, u = enc ['\\', 'u', e, f, g, h] ∧ HexDig e ∧ HexDig f ∧
      HexDig g ∧ HexDig h ∧ isLowSurrogate (hex4Value e f g h) = true) ∨
    (isHighSurrogate n = false ∧ isLowSurrogate n = false ∧ u = [])) fun n => ?_) ?_
  · by_cases hh : isHighSurrogate n = true
    · rw [ite_eq_left hh]
      refine sndB_mono (L := fun _ u => ∃ a b, u = a ++ b ∧ a = "\\u".toUTF8.data.toList ∧
        ∃ e f g h, b = enc [e, f, g, h] ∧ HexDig e ∧ HexDig f ∧ HexDig g ∧ HexDig h ∧
          isLowSurrogate (hex4Value e f g h) = true) ?_ ?_
      · refine sndB_mono (sndB_bind (sndB_bind sndB_bytes1 fun _ => sndB_hex4) (L2 := fun lo _ u =>
          isLowSurrogate lo = true ∧ u = []) fun lo => ?_) ?_
        · by_cases hl : isLowSurrogate lo = true
          · rw [ite_eq_left hl]; exact sndB_mono sndB_pure (fun _ _ h => ⟨hl, h.2⟩)
          · rw [ite_eq_right hl]; exact sndB_fail
        · rintro _ u ⟨lo, ab, c', rfl, ⟨_, a, b, rfl, rfl, e, f, g, h, rfl, he, hf, hg, hh', rfl⟩, hl, rfl⟩
          exact ⟨_, _, by simp, rfl, e, f, g, h, rfl, he, hf, hg, hh', hl⟩
      · rintro _ u ⟨a, b, rfl, rfl, e, f, g, h, rfl, he, hf, hg, hh', hl⟩
        refine Or.inl ⟨hh, e, f, g, h, ?_, he, hf, hg, hh', hl⟩
        show _ = enc (['\\', 'u'] ++ [e, f, g, h])
        rw [enc_append, enc_bs_u]; rfl
    · simp only [Bool.not_eq_true] at hh
      rw [ite_eq_right (by simp [hh])]
      by_cases hl : isLowSurrogate n = true
      · rw [ite_eq_left hl]; exact sndB_fail
      · simp only [Bool.not_eq_true] at hl
        rw [ite_eq_right (by simp [hl])]
        exact sndB_mono sndB_pure (fun _ _ h => Or.inr ⟨hh, hl, h.2⟩)
  · rintro _ u ⟨n, a, b, rfl, ⟨a1, b1, c1, d1, rfl, h1, h2, h3, h4, rfl⟩, hcase⟩
    rcases hcase with ⟨hh, e, f, g, h, rfl, he, hf, hg, hh', hl⟩ | ⟨hh, hl, rfl⟩
    · refine ⟨[a1, b1, c1, d1, '\\', 'u', e, f, g, h], ?_, ?_⟩
      · show _ = enc ([a1, b1, c1, d1] ++ ['\\', 'u', e, f, g, h]); rw [enc_append]
      · simp only [isHighSurrogate, isLowSurrogate, Bool.and_eq_true, decide_eq_true_eq] at hh hl
        exact ScalarChar.pair h1 h2 h3 h4 he hf hg hh' hh.1 hh.2 hl.1 hl.2
    · refine ⟨[a1, b1, c1, d1], by simp, ScalarChar.u h1 h2 h3 h4 ?_⟩
      simp only [isHighSurrogate, isLowSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Nat.not_le] at hh hl
      omega

set_option maxRecDepth 20000 in
theorem simpleEscape_nat : ∀ n, n < 256 → (simpleEscape (UInt8.ofNat n)).isSome = true →
    n = 0x22 ∨ n = 0x5C ∨ n = 0x2F ∨ n = 0x62 ∨ n = 0x66 ∨ n = 0x6E ∨ n = 0x72 ∨ n = 0x74 := by
  decide

theorem simpleEscape_char {e : UInt8} (h : (simpleEscape e).isSome = true) :
    ∃ x, SimpleEscape x ∧ enc [x] = [e] := by
  have := simpleEscape_nat e.toNat e.toNat_lt (by simpa using h)
  have he : e = UInt8.ofNat e.toNat := by simp
  rcases this with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [he, h1]
  · exact ⟨'"', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'\\', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'/', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'b', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'f', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'n', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'r', by unfold SimpleEscape; simp, by decide⟩
  · exact ⟨'t', by unfold SimpleEscape; simp, by decide⟩

/-- One `stringChar` unit: an unescaped byte, or an escape — a `ScalarChar`
beginning with `\`. -/
def SU (u : List UInt8) : Prop :=
  (∃ b, u = [b] ∧ isUnescaped b = true) ∨ (∃ E, u = enc ('\\' :: E) ∧ ScalarChar ('\\' :: E))

theorem sndB_stringChar : SndB stringChar (fun _ u => SU u) := by
  unfold stringChar
  refine sndB_mono (sndB_orElse (sndB_map sndB_satisfy) (sndB_bind (sndB_bind sndB_bytes1
    fun _ => sndB_satisfy) (L2 := fun e _ u => (e = 0x75 ∧ ∃ E, u = enc E ∧ ScalarChar ('\\' :: 'u' :: E)) ∨
      ((simpleEscape e).isSome = true ∧ u = [])) fun e => ?_)) ?_
  · by_cases hu : e = 0x75
    · subst hu
      simp only [beq_self_eq_true, ite_true]
      exact sndB_mono (sndB_map sndB_unicodeEscape) (fun _ _ ⟨_, _, h⟩ => Or.inl ⟨by trivial, h⟩)
    · rw [ite_eq_right (by simpa using hu)]
      split
      · rename_i ch hs
        exact sndB_mono sndB_pure (fun _ _ h => Or.inr ⟨by rw [hs]; rfl, h.2⟩)
      · exact sndB_fail
  · rintro _ u (⟨b, -, rfl, hb⟩ | ⟨e, a, b, rfl, ⟨_, a1, b1, rfl, rfl, rfl, he⟩, hcase⟩)
    · exact Or.inl ⟨b, rfl, hb⟩
    · rcases hcase with ⟨rfl, E, rfl, hE⟩ | ⟨hs, rfl⟩
      · right
        refine ⟨'u' :: E, ?_, hE⟩
        rw [show "\\".toUTF8.data.toList = [0x5C] by decide]
        simp [enc, show String.utf8EncodeChar '\\' = [0x5C] by decide,
          show String.utf8EncodeChar 'u' = [0x75] by decide]
      · obtain ⟨x, hx, hxe⟩ := simpleEscape_char hs
        right
        refine ⟨[x], ?_, ScalarChar.escape hx⟩
        rw [show "\\".toUTF8.data.toList = [0x5C] by decide]
        rw [enc_cons, hxe]; simp [show String.utf8EncodeChar '\\' = [0x5C] by decide]

/-- `*a` over bytes. -/
inductive StarB (P : List UInt8 → Prop) : List UInt8 → Prop
  | nil : StarB P []
  | cons {a b : List UInt8} : P a → StarB P b → StarB P (a ++ b)

theorem sndB_manyAux {α : Type} {p : Parser true α} {L : α → List UInt8 → Prop} (hp : SndB p L) :
    ∀ (n : Nat) (c : Cursor) (acc arr : Array α) (c' : Cursor), c.remaining = n →
      manyAux p acc c = (arr, c') →
      c'.input = c.input ∧ ∃ u, c.rest = u ++ Cursor.rest c' ∧ StarB (fun a => ∃ v, L v a) u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c acc arr c' hn h
    rw [manyAux] at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, [], rfl, .nil⟩
    · rename_i v c1 h1
      obtain ⟨hi1, a, h2, ha⟩ := hp c v c1 h1
      split at h
      · rename_i hlt
        obtain ⟨hi2, b, h3, hb⟩ := ih _ (hn ▸ hlt) c1 _ arr c' rfl h
        exact ⟨hi2.trans hi1, a ++ b, by rw [h2, h3, List.append_assoc], .cons ⟨v, ha⟩ hb⟩
      · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        exact ⟨hi1, a, h2, by simpa using StarB.cons (P := fun a => ∃ v, L v a) ⟨v, ha⟩ .nil⟩

theorem su_ne_nil {u : List UInt8} (h : SU u) : u ≠ [] := by
  rcases h with ⟨b, rfl, _⟩ | ⟨E, rfl, _⟩ <;> simp [enc, String.utf8EncodeChar]

theorem su_head {u : List UInt8} (h : SU u) {x : UInt8} {r : List UInt8} (hu : u = x :: r) :
    (r = [] ∧ isUnescaped x = true) ∨ x = 0x5C := by
  rcases h with ⟨b, rfl, hb⟩ | ⟨E, rfl, _⟩
  · simp at hu; obtain ⟨rfl, rfl⟩ := hu; exact Or.inl ⟨rfl, hb⟩
  · rw [enc_cons, show String.utf8EncodeChar '\\' = [0x5C] by decide] at hu
    simp at hu; exact Or.inr hu.1.symm

theorem starB_drop_high : ∀ {a r : List UInt8}, (∀ x ∈ a, 0x80 ≤ x.toNat) →
    StarB SU (a ++ r) → StarB SU r
  | [], r, _, h => h
  | x :: a, r, ha, h => by
    have hx := ha x List.mem_cons_self
    generalize hw : x :: a ++ r = w at h
    cases h with
    | nil => simp at hw
    | @cons u b hu hb =>
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (su_ne_nil hu)
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      rcases su_head hu rfl with ⟨rfl, _⟩ | h5c
      · simp only [List.nil_append] at hw
        exact starB_drop_high (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (hw ▸ hb)
      · subst h5c; exact absurd hx (by decide)

theorem scalarChar_ascii {T : Text} (h : ScalarChar T) (hd : T.head? = some '\\') :
    ∀ ch ∈ T, ch.toNat < 0x80 := by
  have hx : ∀ {x}, SimpleEscape x → x.toNat < 0x80 := by
    intro x hx; unfold SimpleEscape at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases h with
  | unescaped _ =>
    intro ch hch; simp at hd hch; subst hch; subst hd; decide
  | escape hs =>
    intro ch hch; simp at hch
    rcases hch with rfl | rfl
    · decide
    · exact hx hs
  | u ha hb hc hd' _ =>
    intro ch hch; simp at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact hexDig_ascii ‹_›
  | pair ha hb hc hd' he hf hg hh _ _ _ _ =>
    intro ch hch; simp at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact hexDig_ascii ‹_›

/-- **The string body lifts**: bytes that are a sequence of `stringChar` units
and the encoding of a text make that text a sequence of `ScalarChar`s. -/
theorem lift_body : ∀ (n : Nat) (T : Text), T.length ≤ n → ∀ bs, StarB SU bs → enc T = bs →
    Star ScalarChar T := by
  intro n
  induction n with
  | zero => intro T hT _ _ _; rw [List.eq_nil_of_length_eq_zero (l := T) (by omega)]; exact .nil
  | succ n ih =>
    intro T hT bs hbs he
    cases T with
    | nil => exact .nil
    | cons c T' =>
      rcases utf8_cases c with ⟨ha, hu⟩ | ⟨hh, hne, hall⟩
      · -- an ASCII character: one unescaped byte, or the start of an escape
        rw [enc_cons, hu] at he
        cases hbs with
        | nil => simp at he
        | @cons u b hsu hb =>
          obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (su_ne_nil hsu)
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, he⟩ := he
          rcases hsu with ⟨b', hb', hun⟩ | ⟨E, hE, hsc⟩
          · simp at hb'; obtain ⟨rfl, rfl⟩ := hb'
            simp only [List.nil_append] at he
            have hf := (byte_facts _).2.2.2 hun
            rw [toNat_ofNat_lt _ (by omega)] at hf
            have hc : ScalarChar [c] := ScalarChar.unescaped (by unfold Unescaped Range; omega)
            have := Star.cons hc (ih T' (by simp at hT; omega) b hb he)
            simpa using this
          · -- an escape: its characters are ASCII, and are the next characters of the text
            have hasc := scalarChar_ascii hsc rfl
            have hfull : enc (c :: T') = enc ('\\' :: E) ++ b := by
              rw [enc_cons, hu, ← hE]; simp [he]
            obtain ⟨T2, hT2, h2⟩ := ascii_prefix hasc hfull
            rw [hT2]
            refine Star.cons hsc (ih T2 ?_ b hb h2)
            have := congrArg List.length hT2
            simp at this hT; omega
      · -- a non-ASCII character: its bytes are unescaped units, and it is `unescaped`
        have hc : ScalarChar [c] := ScalarChar.unescaped (by
          unfold Unescaped Range; have := char_toNat_le c; omega)
        rw [enc_cons] at he
        subst he
        have := Star.cons hc (ih T' (by simp at hT; omega) _ (starB_drop_high hall hbs) rfl)
        simpa using this

theorem sndB_many {α : Type} {p : Parser true α} {L : α → List UInt8 → Prop} (hp : SndB p L) :
    SndB (Parser.many p) (fun _ u => StarB (fun a => ∃ v, L v a) u) := by
  intro c arr c' h
  simp only [Parser.many, Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact sndB_manyAux hp _ c #[] _ _ rfl rfl

theorem sndB_jsonString :
    SndB jsonString (fun _ u => ∃ bs, u = [0x22] ++ bs ++ [0x22] ∧ StarB SU bs) := by
  unfold jsonString
  refine sndB_mono (sndB_bind (sndB_bind sndB_bytes1 fun _ => sndB_many sndB_stringChar)
    (L2 := fun _ _ u => u = [0x22]) fun parts => ?_) ?_
  · refine sndB_mono (sndB_bind sndB_bytes1 (L2 := fun _ _ u => u = []) fun _ => ?_) ?_
    · simp only []
      split
      · exact sndB_mono sndB_pure (fun _ _ h => h.2)
      · exact sndB_fail
    · rintro _ u ⟨_, a, b, rfl, rfl, rfl⟩; decide
  · rintro _ u ⟨parts, a, b, rfl, ⟨_, a1, b1, rfl, rfl, hb1⟩, rfl⟩
    refine ⟨b1, by rw [show "\"".toUTF8.data.toList = [0x22] by decide], ?_⟩
    induction hb1 with
    | nil => exact .nil
    | cons ha _ ih => obtain ⟨_, ha⟩ := ha; exact .cons ha ih

/-- **`jsonString` reads only `string`s** of the limited grammar. -/
theorem snd_jsonString : Snd jsonString (fun _ T => JStringWithin T) := by
  intro c v c' T hT hr
  obtain ⟨hi, u, h1, bs, rfl, hbs⟩ := sndB_jsonString c v c' hr
  refine ⟨hi, ?_⟩
  rw [hT] at h1
  have h2 : enc T = ([0x22] ++ bs) ++ (0x22 :: Cursor.rest c') := by rw [h1]; simp
  obtain ⟨T1, T2, rfl, hT1, hT2⟩ := enc_boundary h2 (by intro x hx; simp at hx; subst hx; decide)
  obtain ⟨q2, T3, rfl, hq2, hT3⟩ := ascii_split hT2 (by decide)
  obtain ⟨q1, T1', rfl, hq1, hT1'⟩ := ascii_split (show enc T1 = 0x22 :: bs by rw [hT1]; rfl) (by decide)
  have e1 : q1 = '"' := char_of_toNat (by rw [hq1]; rfl)
  have e2 : q2 = '"' := char_of_toNat (by rw [hq2]; rfl)
  subst e1 e2
  refine ⟨'"' :: (T1' ++ ['"']), T3, by simp, hT3.symm, T1', lift_body _ T1' (Nat.le_refl _) bs hbs hT1', rfl⟩

/-! ## Literals, containers, values -/

theorem snd_literal : Snd literal (fun _ T => T = falseLit ∨ T = nullLit ∨ T = trueLit) := by
  unfold literal
  refine snd_mono (snd_orElse (snd_map (snd_bytes1 (E := trueLit) (by decide) (by decide)))
    (snd_orElse (snd_map (snd_bytes1 (E := falseLit) (by decide) (by decide)))
      (snd_map (snd_bytes1 (E := nullLit) (by decide) (by decide))))) ?_
  rintro _ T (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- `begin [ element *( value-separator element ) ] end`, over `E`. -/
def ContainerOf (opc clc : Char) (E : Text → Prop) (t : Text) : Prop :=
  ∃ b es e, Structural opc b ∧ Structural clc e ∧
    Opt (fun x => ∃ v r, E v ∧
      Star (fun y => ∃ s w, ValueSeparator s ∧ E w ∧ y = s ++ w) r ∧ x = v ++ r) es ∧
    t = b ++ es ++ e

/-- One `, element` unit, as the parser reads it. -/
def TailOf (E : Text → Prop) (t : Text) : Prop :=
  ∃ wa wb v, Ws wa ∧ Ws wb ∧ E v ∧ t = wa ++ ',' :: (wb ++ v)

theorem tail_sep {E : Text → Prop} {t : Text} (h : TailOf E t) :
    ∃ s w, ValueSeparator s ∧ E w ∧ t = s ++ w := by
  obtain ⟨wa, wb, v, ha, hb, hv, rfl⟩ := h
  exact ⟨wa ++ ',' :: wb, v, ⟨wa, wb, ha, hb, rfl⟩, hv, by simp⟩

theorem snd_container {α β : Type} {b : Bool} (P : Parser b α) (h1 : 0 < ",".toUTF8.size)
    {op cl : ByteArray} (hop : 0 < op.size) (hcl0 : 0 < cl.size) {opc clc : Char}
    (hopb : op.data.toList = enc [opc]) (hclb : cl.data.toList = enc [clc])
    (hopa : opc.toNat < 0x80) (hcla : clc.toNat < 0x80) (empty : β) (g : α → Array α → β)
    {E : Text → Prop} (hP : Snd P (fun _ T => E T)) :
    Snd (Parser.weaken
      (((Parser.bytes1 op hop).seqRight ws).seqRight
        ((((Parser.bytes1 cl hcl0).weaken).bind fun _ => Parser.pure empty).orElse
          (P.bind fun first =>
            (ws.seqRight (Parser.cast (c₂ := true) rfl
              (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)).many).bind
            fun rest =>
              (ws.seqRight (Parser.bytes1 cl hcl0).weaken).bind fun _ =>
                Parser.pure (g first rest)))))
      (fun _ T => ContainerOf opc clc E T) := by
  have hop' := snd_bytes1 (h0 := hop) hopb (by simpa using hopa)
  have hcl' := snd_bytes1 (h0 := hcl0) hclb (by simpa using hcla)
  have hcomma := snd_bytes1 (h0 := h1) (E := [',']) (by decide) (by decide)
  have htail : Snd (Parser.cast (c₂ := true) rfl
      (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)) (fun _ T => TailOf E T) := by
    refine snd_cast _ (snd_mono (snd_seqRight (snd_seqRight (snd_seqRight snd_ws hcomma) snd_ws) hP) ?_)
    rintro _ T ⟨_, A, B, rfl, ⟨_, A1, B1, rfl, ⟨_, A2, B2, rfl, hA2, rfl⟩, hB1⟩, hB⟩
    exact ⟨A2, B1, B, hA2, hB1, hB, by simp⟩
  refine snd_weaken (snd_mono (snd_seqRight (snd_seqRight hop' snd_ws) (snd_orElse
    (snd_bind (snd_weaken hcl') fun _ => snd_pure)
    (snd_bind hP fun _ => snd_bind (snd_seqRight snd_ws (snd_many htail)) fun _ =>
      snd_bind (snd_seqRight snd_ws (snd_weaken hcl')) fun _ => snd_pure))) ?_)
  rintro _ T ⟨_, A, B, rfl, ⟨_, A1, W0, rfl, rfl, hW0⟩, hB⟩
  rcases hB with ⟨_, C, D, rfl, rfl, -, rfl⟩ |
    ⟨v0, V0, R, rfl, hV0, rs, M, R2, rfl, ⟨_, W1, Ts, rfl, hW1, hTs⟩, _, F, G, rfl,
      ⟨_, W2, C2, rfl, hW2, rfl⟩, -, rfl⟩
  · exact ⟨opc :: W0, [], [clc], ⟨[], W0, ws_nil, hW0, rfl⟩, ⟨[], [], ws_nil, ws_nil, rfl⟩,
      Or.inl rfl, by simp⟩
  · -- the tails: the first absorbs `W1`; with none, `W1` joins the end
    have hTs' : Star (fun A => ∃ v, (fun _ T => TailOf E T) v A) Ts := hTs
    cases hTs' with
    | nil =>
      refine ⟨opc :: W0, V0, W1 ++ W2 ++ [clc], ⟨[], W0, ws_nil, hW0, rfl⟩,
        ⟨W1 ++ W2, [], ws_append hW1 hW2, ws_nil, by simp⟩,
        Or.inr ⟨V0, [], hV0, .nil, by simp⟩, by simp⟩
    | @cons t1 rest' ht1 hrest =>
      obtain ⟨_, wa, wb, v, ha, hb, hv, rfl⟩ := ht1
      refine ⟨opc :: W0, V0 ++ ((W1 ++ wa ++ ',' :: (wb ++ v)) ++ rest'), W2 ++ [clc],
        ⟨[], W0, ws_nil, hW0, rfl⟩, ⟨W2, [], hW2, ws_nil, rfl⟩,
        Or.inr ⟨V0, _, hV0, .cons ⟨W1 ++ wa ++ ',' :: wb, v, ⟨W1 ++ wa, wb, ws_append hW1 ha, hb, by simp⟩,
          hv, by simp⟩ (star_mono (fun _ ⟨_, h⟩ => tail_sep h) hrest), rfl⟩, by simp⟩

theorem snd_member (d : Nat) (ih : Snd (parseValue d) (fun _ T => Value within d T)) :
    Snd (member d) (fun _ T => MemberOf JStringWithin (Value within d) T) := by
  rw [member]
  have hcolon := snd_bytes1 (h0 := by decide) (lit := ":".toUTF8) (E := [':']) (by decide) (by decide)
  refine snd_cast _ (snd_mono (snd_bind snd_jsonString fun _ =>
    snd_bind (snd_seqRight (snd_seqRight (snd_seqRight snd_ws hcolon) snd_ws) ih) fun _ => snd_pure) ?_)
  rintro _ T ⟨_, K, R, rfl, hK, _, A, B, rfl, ⟨_, A1, V, rfl, ⟨_, A2, W2, rfl, ⟨_, W1, C, rfl, hW1, rfl⟩, hW2⟩, hV⟩,
    -, rfl⟩
  exact ⟨K, W1 ++ ':' :: W2, V, hK, ⟨W1, W2, hW1, hW2, rfl⟩, hV, by simp⟩

/-- **`parseValue d` reads only values of the limited grammar at nesting `d`.** -/
theorem snd_parseValue : ∀ d, Snd (parseValue d) (fun _ T => Value within d T)
  | 0 => by rw [parseValue]; exact snd_fail
  | d + 1 => by
    have ih := snd_parseValue d
    have harr : Snd (parseArray d) (fun _ T => ContainerOf '[' ']' (Value within d) T) := by
      rw [parseArray, arrayTail]
      exact snd_container (parseValue d) _ _ _ (by decide) (by decide) (by decide) (by decide) _ _ ih
    have hobj : Snd (parseObject d)
        (fun _ T => ContainerOf '{' '}' (MemberOf JStringWithin (Value within d)) T) := by
      rw [parseObject, memberTail]
      exact snd_container (member d) _ _ _ (by decide) (by decide) (by decide) (by decide) _ _
        (snd_member d ih)
    rw [parseValue]
    refine snd_label _ (snd_mono (snd_orElse (snd_weaken snd_literal) (snd_orElse
      (snd_weaken (snd_map snd_jsonString)) (snd_orElse (snd_weaken (snd_map snd_number))
        (snd_orElse harr hobj)))) ?_)
    rintro _ T (h | ⟨_, -, h⟩ | ⟨_, -, h⟩ | h | h)
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- **RFC 8259 §9 — "A JSON parser MAY accept non-JSON forms or extensions":
declined, universally.** Whenever `parse s maxDepth` succeeds, the characters
of `s` form a `JSON-text` of the limited grammar at nesting `maxDepth` — and so
of RFC 8259's grammar (`parse_grammatical`). -/
theorem JsonValue.parse_sound {s : String} {maxDepth : Nat} {j : JsonValue}
    (h : JsonValue.parse s maxDepth = .ok j) :
    JsonText within maxDepth s.toList := by
  have hP : Snd (ws *>> parseValue maxDepth <<* ws)
      (fun _ T => ∃ A1 B1 B, T = A1 ++ B1 ++ B ∧ Ws A1 ∧ Value within maxDepth B1 ∧ Ws B) := by
    refine snd_mono (snd_seqLeft (snd_seqRight snd_ws (snd_parseValue maxDepth)) snd_ws) ?_
    rintro _ T ⟨A, B, rfl, ⟨_, A1, B1, rfl, h1, h2⟩, u, hB⟩
    exact ⟨A1, B1, B, rfl, h1, h2, hB⟩
  unfold JsonValue.parse Parser.parseCompleteStr Parser.parseComplete Parser.runOn at h
  split at h
  · rename_i v c' hrun
    split at h
    · rename_i hpos
      obtain ⟨hi, T1, T2, hT, h2, A1, B1, B, rfl, hA1, hB1, hB⟩ :=
        hP (Cursor.ofByteArray s.toUTF8) v c' s.toList
          (by rw [Cursor.rest_ofByteArray]; exact toUTF8_enc s) hrun
      have hnil : Cursor.rest c' = [] := by
        rw [Cursor.rest_eq_nil_iff_pos, hi]; exact hpos
      rw [hnil] at h2
      have := enc_eq_nil h2.symm
      subst this
      exact ⟨A1, B1, B, hA1, hB1, hB, by simpa using hT⟩
    · cases h
  · cases h

/-- … hence RFC 8259's grammar: the parser accepts nothing that is not JSON. -/
theorem JsonValue.parse_grammatical {s : String} {maxDepth : Nat} {j : JsonValue}
    (h : JsonValue.parse s maxDepth = .ok j) : Grammatical s.toList :=
  within_sub_rfc (JsonValue.parse_sound h)

/-- **The parser's language, exactly.** `parse s d` succeeds if and only if `s`
is a `JSON-text` of the grammar under the limits §9 permits. -/
theorem JsonValue.parse_ok_iff (s : String) (d : Nat) :
    (∃ j, JsonValue.parse s d = .ok j) ↔ JsonText within d s.toList :=
  ⟨fun ⟨_, h⟩ => JsonValue.parse_sound h, JsonValue.parse_complete s d⟩

/-! ### The names the RFC 8259 matrix cites at this file

Kept as deprecated aliases of the `JsonValue` theorems until the matrix is
re-pointed (`Complete.lean`, the same section, says why). -/

@[deprecated JsonValue.parse_sound (since := "2026-11-11")]
theorem parse_sound {s : String} {maxDepth : Nat} {j : JsonValue}
    (h : JsonValue.parse s maxDepth = .ok j) : JsonText within maxDepth s.toList :=
  JsonValue.parse_sound h

@[deprecated JsonValue.parse_grammatical (since := "2026-11-11")]
theorem parse_grammatical {s : String} {maxDepth : Nat} {j : JsonValue}
    (h : JsonValue.parse s maxDepth = .ok j) : Grammatical s.toList :=
  JsonValue.parse_grammatical h

@[deprecated JsonValue.parse_ok_iff (since := "2026-11-11")]
theorem parse_ok_iff (s : String) (d : Nat) :
    (∃ j, JsonValue.parse s d = .ok j) ↔ JsonText within d s.toList :=
  JsonValue.parse_ok_iff s d

end Rfc8259
