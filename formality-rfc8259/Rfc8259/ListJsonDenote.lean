-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.ListJsonGrammar
import KernelDecide
import Spec

/-!
# What a parsed document denotes — the member-list view, value by value

`ListJsonGrammar.lean` says which texts `ListJson.parse` accepts
(`parse_ok_iff`) and what one string token stands for
(`acc_jsonString_denotes`). Neither says what a whole *parsed value* is: that
the name of a member three objects deep is the denotation of the token it was
read from, that members and items come back in document order, that a number's
spelling is its own token. This file says it, for every text:

```
ListJson.parse s d = .ok v  →  JsonTextDen d s.toList v          -- parse_denotes
```

`Den d t v` is the relation between a value text of `Grammar.lean`'s grammar
and the `ListJson` it stands for, written beside the grammar without reference
to the parser: §3's literal names; §4's members as a list in the order the text
writes them, each name the characters `StringDenotes` (§7, RFC 2781 §2.2) gives
its token; §5's items in order; §6's numbers with their spelling the token
itself; §7's strings. `den_value` forgets the values and lands in
`Grammar.Value within d`: the relation is *of* the grammar.

## How: soundness, carrying the value

`Sound.lean`'s `Snd p L` already relates what a parser returns to the text it
consumed — `parse_sound` instantiates it with a relation that ignores the
value. Here the relation keeps it. Two leaves are new:

* **strings** (`snd_jsonString_denotes`): `snd_jsonString` says the consumed
  text is a `string`; every such text denotes some characters
  (`within_stringDenotes`); `acc_jsonString_denotes` says `jsonString` returns
  exactly them from that cursor — and a parser run is a function of its
  cursor, so the value already returned is that one;
* **numbers** (`snd_capture_number`): `Parser.capture` returns the bytes
  `number` consumed, which `snd_number` says are a `number` token's, all ASCII
  (`numberWithin_ascii`), so `spellingOf` gives back the token's characters.

The containers are `Sound.lean`'s `snd_container` again, with the element
values threaded through `many` (`snd_many_den`).

## What this does not say (stated, not proved)

The converse — *every* `Den` text parses to *its* value — is value-level
completeness, and with it two laws this file does **not** prove: that
whitespace inserted where §2 allows it leaves the parsed value unchanged, and
the round trip `parse (render v) = .ok v`. Soundness gives "the value returned
is *a* denotation of the text"; those laws need "*the*" — either value-level
completeness (`Complete.lean`'s `acc_container` and `value_nf` carrying the
element values instead of `True`), or functionality of `Den` (the grammar's
unambiguity). NOTES.md, "The member-list view", has the estimate.

The value of a number is `Rfc8259.number`'s reading of its token, whose
own theorems (`Number.lean`) say what it computes; `Den` relates the token to
the spelling, not again to the value.
-/


namespace Rfc8259
open Parse

open Grammar Accept Parse.Parser

namespace ListJson

/-! ## The denotation of a value text -/

/-- `*( value-separator element )`, each element `t` standing for an `x`
(`E t x`), the `x`s in the order the text writes them. -/
inductive SepStarDen {α : Type} (E : Text → α → Prop) : Text → List α → Prop
  | nil : SepStarDen E [] []
  | cons {s w r : Text} {x : α} {xs : List α} :
      ValueSeparator s → E w x → SepStarDen E r xs → SepStarDen E (s ++ w ++ r) (x :: xs)

/-- `[ element *( value-separator element ) ]` and the elements' values. -/
def ElemsDen {α : Type} (E : Text → α → Prop) (es : Text) (xs : List α) : Prop :=
  (es = [] ∧ xs = []) ∨ ∃ v x r xr, E v x ∧ SepStarDen E r xr ∧ es = v ++ r ∧ xs = x :: xr

/-- `begin [ element *( value-separator element ) ] end`, standing for the
list of its elements' values, in document order. -/
def ContainerDen {α : Type} (opc clc : Char) (E : Text → α → Prop) (t : Text) (xs : List α) : Prop :=
  ∃ b es e, Structural opc b ∧ Structural clc e ∧ ElemsDen E es xs ∧ t = b ++ es ++ e

/-- `member = string name-separator value`: the name is what its string
token denotes (§7), the value what `V` says its text stands for. -/
def MemberDen {α : Type} (V : Text → α → Prop) (t : Text) (m : String × α) : Prop :=
  ∃ k s v, StringDenotes k m.1.toList ∧ NameSeparator s ∧ V v m.2 ∧ t = k ++ s ++ v

/-- **What a value text of nesting at most `d` stands for**, as a `ListJson`
(RFC 8259 §3–§7). Beside `Grammar.Value within`, alternative for alternative;
an object stands for its member list as written (repeats and order kept), a
number for its value with its own token as spelling, a string for the
characters its token denotes. -/
def Den : Nat → Text → ListJson → Prop
  | 0, _, _ => False
  | d + 1, t, j =>
      (t = falseLit ∧ j = .bool false) ∨ (t = nullLit ∧ j = .null) ∨ (t = trueLit ∧ j = .bool true) ∨
      (∃ ms, j = .obj ms ∧ ContainerDen '{' '}' (MemberDen (Den d)) t ms) ∨
      (∃ items, j = .arr items ∧ ContainerDen '[' ']' (Den d) t items) ∨
      (∃ n, j = .num n (String.ofList t) ∧ NumberWithin t) ∨
      (∃ s, j = .str s ∧ StringDenotes t s.toList)

/-- `JSON-text = ws value ws`, and what it stands for. -/
def JsonTextDen (d : Nat) (t : Text) (j : ListJson) : Prop :=
  ∃ w₁ v w₂, Ws w₁ ∧ Den d v j ∧ Ws w₂ ∧ t = w₁ ++ v ++ w₂

/-! ### The denotation is of the grammar -/

theorem sepStarDen_star {α : Type} {E : Text → α → Prop} {V : Text → Prop}
    (h : ∀ t x, E t x → V t) {r : Text} {xs : List α} (hr : SepStarDen E r xs) :
    Star (fun y => ∃ s w, ValueSeparator s ∧ V w ∧ y = s ++ w) r := by
  induction hr with
  | nil => exact .nil
  | cons hs hw _ ih => exact .cons ⟨_, _, hs, h _ _ hw, rfl⟩ ih

theorem elemsDen_opt {α : Type} {E : Text → α → Prop} {V : Text → Prop}
    (h : ∀ t x, E t x → V t) {es : Text} {xs : List α} (he : ElemsDen E es xs) :
    Opt (fun x => ∃ v r, V v ∧
      Star (fun y => ∃ s w, ValueSeparator s ∧ V w ∧ y = s ++ w) r ∧ x = v ++ r) es := by
  rcases he with ⟨rfl, -⟩ | ⟨v, x, r, xr, hv, hr, rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, r, h _ _ hv, sepStarDen_star h hr, rfl⟩

/-- **`Den` refines the grammar**: a text that stands for a value is a value
text of `Grammar.lean`, at the same nesting, under the same limits. -/
theorem den_value : ∀ (d : Nat) (t : Text) (j : ListJson), Den d t j → Value within d t
  | 0, _, _, h => h.elim
  | d + 1, t, j, h => by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨ms, -, b, es, e, hb, he, hes, rfl⟩ |
      ⟨items, -, b, es, e, hb, he, hes, rfl⟩ | ⟨n, -, hn⟩ | ⟨s, -, hs⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, es, e, hb, he, ?_, rfl⟩)))
      have hm : ∀ t (m : String × ListJson), MemberDen (Den d) t m → MemberOf JStringWithin (Value within d) t := by
        rintro t m ⟨k, s, v, hk, hs, hv, rfl⟩
        exact ⟨k, s, v, stringDenotes_within hk, hs, den_value d v _ hv, rfl⟩
      rcases hes with ⟨rfl, -⟩ | ⟨v, x, r, xr, hv, hr, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v, r, hm _ _ hv, sepStarDen_star hm hr, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨b, es, e, hb, he, elemsDen_opt (fun t x hx => den_value d t x hx) hes, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (stringDenotes_within hs))))))

theorem jsonTextDen_jsonText {d : Nat} {t : Text} {j : ListJson} (h : JsonTextDen d t j) :
    JsonText within d t := by
  obtain ⟨w₁, v, w₂, h₁, hv, h₂, rfl⟩ := h
  exact ⟨w₁, v, w₂, h₁, den_value d v j hv, h₂, rfl⟩

/-! ## The leaves -/

/-- A parser run is a function of its cursor: two successes from one cursor
are one. -/
theorem run_ok_unique {α : Type} {b : Bool} {p : Parser b α} {c c₁ c₂ : Cursor} {v₁ v₂ : α}
    (h₁ : p.run c = .ok v₁ c₁) (h₂ : p.run c = .ok v₂ c₂) : v₁ = v₂ ∧ c₁ = c₂ := by
  rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩

/-- **`jsonString` returns the characters the text it consumed denotes** —
soundness with the value, from `snd_jsonString` (what it consumed is a string
token), `within_stringDenotes` (every string token denotes something) and
`acc_jsonString_denotes` (from that cursor it returns exactly that). -/
theorem snd_jsonString_denotes : Snd jsonString (fun s T => StringDenotes T s.toList) := by
  intro c v c' T hT hr
  obtain ⟨hi, T1, T2, rfl, h2, hs⟩ := snd_jsonString c v c' T hT hr
  refine ⟨hi, T1, T2, rfl, h2, ?_⟩
  obtain ⟨cs, hcs⟩ := within_stringDenotes hs
  obtain ⟨v', c'', hrun, hv', -, -⟩ :=
    acc_jsonString_denotes hcs (· = enc T2) c (enc T2) (by rw [hT, enc_append]) rfl
  obtain ⟨rfl, -⟩ := run_ok_unique hr hrun
  rw [hv', String.toList_ofList]
  exact hcs

/-- Every character of a `number` token is ASCII (`-+.0-9eE`). -/
theorem numberWithin_ascii {t : Text} (h : NumberWithin t) : ∀ c ∈ t, c.toNat < 0x80 := by
  obtain ⟨m, i, f, x, hm, hi, hf, hx, rfl⟩ := h
  have hdig : ∀ {ds : Text}, Digits ds → ∀ c ∈ ds, c.toNat < 0x80 := by
    intro ds hds c hc; have := (hds c hc).2; omega
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · rcases hm with rfl | rfl
    · simp at hc
    · simp at hc; subst hc; decide
  · rcases hi with rfl | ⟨d, ds, hd, hds, rfl⟩
    · simp at hc; subst hc; decide
    · rcases List.mem_cons.mp hc with rfl | hc
      · have := hd.2; omega
      · exact hdig hds c hc
  · rcases hf with rfl | ⟨ds, ⟨-, hds⟩, rfl⟩
    · simp at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hdig hds c hc
  · rcases hx with rfl | ⟨e, sign, ds, ⟨he, hsign, -, hds⟩, -, -, rfl⟩
    · simp at hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · rcases he with rfl | rfl <;> decide
      · rcases List.mem_append.mp hc with hc | hc
        · rcases hsign with rfl | rfl | rfl <;> simp at hc <;> (subst hc; decide)
        · exact hdig hds c hc

/-- An ASCII text's bytes, read back one character per byte, are the text. -/
theorem map_enc_ascii : ∀ {t : Text}, (∀ c ∈ t, c.toNat < 0x80) →
    (enc t).map (fun b => Char.ofNat b.toNat) = t
  | [], _ => rfl
  | c :: t, h => by
    have hc := h c List.mem_cons_self
    rw [enc_cons, enc_ascii hc, List.singleton_append, List.map_cons,
      map_enc_ascii (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    congr 1
    rw [toNat_ofNat_lt _ (by omega)]
    exact Char.ofNat_toNat c

/-- The bytes between two cursors on one input, `c` seeing `u ++ r` and `c'`
seeing `r`, are `u`. -/
theorem extract_of_rest {c c' : Cursor} {u r : List UInt8} (hi : c'.input = c.input)
    (h : c.rest = u ++ r) (h' : Cursor.rest c' = r) :
    (c.input.extract c.pos c'.pos).data.toList = u := by
  have hl := congrArg List.length h
  have hl' := congrArg List.length h'
  rw [Cursor.length_rest] at hl hl'
  simp only [List.length_append] at hl
  have hle := c.hle
  have hle' := c'.hle
  simp only [Cursor.remaining] at hl hl'
  rw [hi] at hl' hle'
  have hpos : c'.pos = c.pos + u.length := by omega
  rw [ByteArray.data_extract, Array.toList_extract, hpos, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]
  have : c.input.data.toList.drop c.pos = u ++ r := h
  rw [this, List.take_left]

/-- **A number's spelling is its token** (RFC 8259 §6): whenever the
member-list view's number leaf succeeds, the bytes it captured are a `number`
token of the limited grammar, and `spellingOf` reads them back as exactly that
token's characters. -/
theorem snd_capture_number :
    Snd (Parser.capture number) (fun nb T => NumberWithin T ∧ spellingOf nb.2 = String.ofList T) := by
  intro c v c' T hT hr
  have hr' : number.run c = .ok v.1 c' ∧ v.2 = c.input.extract c.pos c'.pos := by
    simp only [Parser.capture] at hr
    split at hr
    · rename_i a c1 h1
      simp only [Result.ok.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨h1, rfl⟩
    · cases hr
  obtain ⟨hi, T1, T2, rfl, h2, hn⟩ := snd_number c v.1 c' _ hT hr'.1
  refine ⟨hi, T1, T2, rfl, h2, hn, ?_⟩
  have hx := extract_of_rest hi (by rw [hT, enc_append]) h2
  unfold spellingOf
  rw [hr'.2, hx, map_enc_ascii (numberWithin_ascii hn)]

/-! ## `many`, keeping the values -/

/-- `*element`, each element text `a` standing for an `x` (`L x a`), in order. -/
inductive StarDen {α : Type} (L : α → Text → Prop) : Text → List α → Prop
  | nil : StarDen L [] []
  | cons {a b : Text} {x : α} {xs : List α} : L x a → StarDen L b xs → StarDen L (a ++ b) (x :: xs)

theorem snd_manyAux_den {α : Type} {p : Parser true α} {L : α → Text → Prop} (hp : Snd p L) :
    ∀ (n : Nat) (c : Cursor) (acc arr : Array α) (c' : Cursor) (T : Text), c.remaining = n →
      c.rest = enc T → manyAux p acc c = (arr, c') →
      c'.input = c.input ∧ ∃ T1 T2 xs, T = T1 ++ T2 ∧ Cursor.rest c' = enc T2 ∧ StarDen L T1 xs ∧
        arr.toList = acc.toList ++ xs := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c acc arr c' T hn hT h
    rw [manyAux] at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, [], T, [], rfl, hT, .nil, by simp⟩
    · rename_i v c1 h1
      obtain ⟨hi1, A, T2, rfl, h2, hA⟩ := hp c v c1 T hT h1
      split at h
      · rename_i hlt
        obtain ⟨hi2, B, T3, xs, rfl, h3, hB, hxs⟩ := ih _ (hn ▸ hlt) c1 _ arr c' T2 rfl h2 h
        exact ⟨hi2.trans hi1, A ++ B, T3, v :: xs, by simp, h3, .cons hA hB, by simp [hxs]⟩
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi1, A, T2, [v], rfl, h2, by simpa using StarDen.cons (L := L) hA .nil, by simp⟩

/-- **`many p`'s values are its elements' values, in the order the text writes
them.** -/
theorem snd_many_den {α : Type} {p : Parser true α} {L : α → Text → Prop} (hp : Snd p L) :
    Snd (Parser.many p) (fun arr T => StarDen L T arr.toList) := by
  intro c arr c' T hT h
  simp only [Parser.many, Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hi, T1, T2, xs, h1, h2, h3, h4⟩ :=
    snd_manyAux_den hp _ c #[] (manyAux p #[] c).1 (manyAux p #[] c).2 T rfl hT rfl
  exact ⟨hi, T1, T2, h1, h2, by simpa using h4 ▸ h3⟩

/-! ## Containers, keeping the elements -/

/-- One `, element` unit as the parser reads it, and its element's value. -/
def TailDen {α : Type} (E : Text → α → Prop) (x : α) (t : Text) : Prop :=
  ∃ wa wb v, Ws wa ∧ Ws wb ∧ E v x ∧ t = wa ++ ',' :: (wb ++ v)

/-- `ws`, then units, regrouped as `*( value-separator element )`: the leading
whitespace joins the first unit's separator (and there must be a first unit
for it to join). -/
theorem sepStarDen_of_units {α : Type} {E : Text → α → Prop} :
    ∀ {W Ts : Text} {xs : List α}, Ws W → StarDen (fun x t => TailDen E x t) Ts xs →
      (xs = [] → W = []) → SepStarDen E (W ++ Ts) xs
  | W, _, _, _, .nil, hW0 => by rw [hW0 rfl]; exact .nil
  | W, _, _, hW, .cons ⟨wa, wb, v, ha, hb, hv, rfl⟩ hrest, _ => by
    have hr := sepStarDen_of_units (W := []) (fun _ h => absurd h (by simp)) hrest (fun _ => rfl)
    have hsep : ValueSeparator (W ++ wa ++ ',' :: wb) := ⟨W ++ wa, wb, ws_append hW ha, hb, by simp⟩
    have := SepStarDen.cons hsep hv (by simpa using hr)
    simpa [List.append_assoc] using this

theorem starDen_nil {α : Type} {L : α → Text → Prop} {T : Text} (h : StarDen L T []) : T = [] := by
  cases h; rfl

/-- **The container lemma, keeping the elements**: `snd_container` again, with
the value the parser builds (`mk` of the element values) tied to the
elements' texts in order. -/
theorem snd_container_den {α β : Type} {b : Bool} (P : Parser b α) (h1 : 0 < ",".toUTF8.size)
    {op cl : ByteArray} (hop : 0 < op.size) (hcl0 : 0 < cl.size) {opc clc : Char}
    (hopb : op.data.toList = enc [opc]) (hclb : cl.data.toList = enc [clc])
    (hopa : opc.toNat < 0x80) (hcla : clc.toNat < 0x80) (mk : List α → β)
    {E : Text → α → Prop} (hP : Snd P (fun x T => E T x)) :
    Snd (Parser.weaken
      (((Parser.bytes1 op hop).seqRight ws).seqRight
        ((((Parser.bytes1 cl hcl0).weaken).bind fun _ => Parser.pure (mk [])).orElse
          (P.bind fun first =>
            (ws.seqRight (Parser.cast (c₂ := true) rfl
              (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)).many).bind
            fun rest =>
              (ws.seqRight (Parser.bytes1 cl hcl0).weaken).bind fun _ =>
                Parser.pure (mk (first :: rest.toList))))))
      (fun v T => ∃ xs, v = mk xs ∧ ContainerDen opc clc E T xs) := by
  have hop' := snd_bytes1 (h0 := hop) hopb (by simpa using hopa)
  have hcl' := snd_bytes1 (h0 := hcl0) hclb (by simpa using hcla)
  have hcomma := snd_bytes1 (h0 := h1) (E := [',']) (by decide) (by decide)
  have htail : Snd (Parser.cast (c₂ := true) rfl
      (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P))
      (fun x T => TailDen E x T) := by
    refine snd_cast _ (snd_mono (snd_seqRight (snd_seqRight (snd_seqRight snd_ws hcomma) snd_ws) hP) ?_)
    rintro x T ⟨_, A, B, rfl, ⟨_, A1, B1, rfl, ⟨_, A2, B2, rfl, hA2, rfl⟩, hB1⟩, hB⟩
    exact ⟨A2, B1, B, hA2, hB1, hB, by simp⟩
  refine snd_weaken (snd_mono (snd_seqRight (snd_seqRight hop' snd_ws) (snd_orElse
    (snd_bind (snd_weaken hcl') fun _ => snd_pure)
    (snd_bind hP fun _ => snd_bind (snd_seqRight snd_ws (snd_many_den htail)) fun _ =>
      snd_bind (snd_seqRight snd_ws (snd_weaken hcl')) fun _ => snd_pure))) ?_)
  rintro w T ⟨_, A, B, rfl, ⟨_, A1, W0, rfl, rfl, hW0⟩, hB⟩
  rcases hB with ⟨_, C, D, rfl, rfl, hw, rfl⟩ |
    ⟨v0, V0, R, rfl, hV0, rs, M, R2, rfl, ⟨_, W1, Ts, rfl, hW1, hTs⟩, _, F, G, rfl,
      ⟨_, W2, C2, rfl, hW2, rfl⟩, hw, rfl⟩
  · exact ⟨[], hw, opc :: W0, [], [clc], ⟨[], W0, ws_nil, hW0, rfl⟩, ⟨[], [], ws_nil, ws_nil, rfl⟩,
      Or.inl ⟨rfl, rfl⟩, by simp⟩
  · refine ⟨v0 :: rs.toList, hw, ?_⟩
    by_cases hrs : rs.toList = []
    · rw [hrs] at hTs ⊢
      have := starDen_nil hTs; subst this
      exact ⟨opc :: W0, V0, W1 ++ W2 ++ [clc], ⟨[], W0, ws_nil, hW0, rfl⟩,
        ⟨W1 ++ W2, [], ws_append hW1 hW2, ws_nil, by simp⟩,
        Or.inr ⟨V0, v0, [], [], hV0, .nil, by simp, rfl⟩, by simp⟩
    · exact ⟨opc :: W0, V0 ++ (W1 ++ Ts), W2 ++ [clc], ⟨[], W0, ws_nil, hW0, rfl⟩,
        ⟨W2, [], hW2, ws_nil, rfl⟩,
        Or.inr ⟨V0, v0, W1 ++ Ts, rs.toList, hV0,
          sepStarDen_of_units hW1 hTs (fun h => absurd h hrs), rfl, rfl⟩, by simp⟩

/-! ## Members and values -/

theorem snd_member_den (d : Nat) (ih : Snd (parseValue d) (fun v T => Den d T v)) :
    Snd (member d) (fun m T => MemberDen (Den d) T m) := by
  rw [member]
  have hcolon := snd_bytes1 (h0 := (by decide : 0 < ":".toUTF8.size)) (E := [':']) (by decide) (by decide)
  refine snd_cast _ (snd_mono (snd_bind snd_jsonString_denotes fun _ =>
    snd_bind (snd_seqRight (snd_seqRight (snd_seqRight snd_ws hcolon) snd_ws) ih) fun _ => snd_pure) ?_)
  rintro _ T ⟨k, K, R, rfl, hK, _, A, B, rfl, ⟨v, A1, V, rfl, ⟨_, A2, W2, rfl, ⟨_, W1, C, rfl, hW1, rfl⟩, hW2⟩, hV⟩,
    rfl, rfl⟩
  exact ⟨K, W1 ++ ':' :: W2, V, hK, ⟨W1, W2, hW1, hW2, rfl⟩, hV, by simp⟩

/-- **`parseValue d` returns what the text it consumed denotes.** By induction
on `d`, as `snd_parseValue`, with each leaf's and container's value kept. -/
theorem snd_parseValue_den : ∀ d, Snd (parseValue d) (fun v T => Den d T v)
  | 0 => by rw [parseValue]; exact snd_fail
  | d + 1 => by
    have ih := snd_parseValue_den d
    have harr : Snd (parseArray d)
        (fun v T => ∃ xs, v = ListJson.arr xs ∧ ContainerDen '[' ']' (Den d) T xs) := by
      rw [parseArray, arrayTail]
      exact snd_container_den (parseValue d) _ _ _ (by decide) (by decide) (by decide) (by decide)
        ListJson.arr ih
    have hobj : Snd (parseObject d)
        (fun v T => ∃ ms, v = ListJson.obj ms ∧ ContainerDen '{' '}' (MemberDen (Den d)) T ms) := by
      rw [parseObject, memberTail]
      exact snd_container_den (member d) _ _ _ (by decide) (by decide) (by decide) (by decide)
        ListJson.obj (snd_member_den d ih)
    have hlit : Snd literal (fun v T => (T = falseLit ∧ v = .bool false) ∨ (T = nullLit ∧ v = .null) ∨
        (T = trueLit ∧ v = .bool true)) := by
      unfold literal
      refine snd_mono (snd_orElse (snd_map (snd_bytes1 (E := trueLit) (by decide) (by decide)))
        (snd_orElse (snd_map (snd_bytes1 (E := falseLit) (by decide) (by decide)))
          (snd_map (snd_bytes1 (E := nullLit) (by decide) (by decide))))) ?_
      rintro v T (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [parseValue]
    refine snd_label _ (snd_mono (snd_orElse (snd_weaken hlit) (snd_orElse
      (snd_weaken (snd_map snd_jsonString_denotes))
      (snd_orElse (snd_weaken (snd_map snd_capture_number)) (snd_orElse harr hobj)))) ?_)
    rintro v T (h | ⟨s, rfl, h⟩ | ⟨nb, rfl, hn, hsp⟩ | ⟨xs, rfl, h⟩ | ⟨ms, rfl, h⟩)
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl, h⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨nb.1, by rw [hsp], hn⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, rfl, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ms, rfl, h⟩)))

/-- **What `ListJson.parse` returns is what the text denotes.** Whenever it
succeeds, the characters of `s` are whitespace, a value text, whitespace, and
the value returned is what that value text stands for (`Den`): every member
name, at every depth, the characters its string token denotes; members and
items in document order, repeats kept; every number's spelling its own token;
every string its token's denotation. -/
theorem parse_denotes {s : String} {d : Nat} {v : ListJson} (h : parse s d = .ok v) :
    JsonTextDen d s.toList v := by
  have hP : Snd (ws *>> parseValue d <<* ws)
      (fun v T => ∃ A1 B1 B, T = A1 ++ B1 ++ B ∧ Ws A1 ∧ Den d B1 v ∧ Ws B) := by
    refine snd_mono (snd_seqLeft (snd_seqRight snd_ws (snd_parseValue_den d)) snd_ws) ?_
    rintro _ T ⟨A, B, rfl, ⟨_, A1, B1, rfl, h1, h2⟩, u, hB⟩
    exact ⟨A1, B1, B, rfl, h1, h2, hB⟩
  unfold parse Parser.parseCompleteStr Parser.parseComplete Parser.runOn at h
  split at h
  · rename_i w c' hrun
    split at h
    · rename_i hpos
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨hi, T1, T2, hT, h2, A1, B1, B, rfl, hA1, hB1, hB⟩ :=
        hP (Cursor.ofByteArray s.toUTF8) w c' s.toList
          (by rw [Cursor.rest_ofByteArray]; exact toUTF8_enc s) hrun
      have hnil : Cursor.rest c' = [] := by
        rw [Cursor.rest_eq_nil_iff_pos, hi]; exact hpos
      rw [hnil] at h2
      have := enc_eq_nil h2.symm
      subst this
      exact ⟨A1, B1, B, hA1, hB1, hB, by simpa using hT⟩
    · cases h
  · cases h

/-! ## Corollary: every spelling, at every depth, is a number token (§6) -/

/-- Every number in the value, at every depth, has a `number` token of the
limited grammar as its spelling. -/
inductive Spelled : ListJson → Prop
  | null : Spelled .null
  | bool (b : Bool) : Spelled (.bool b)
  | str (s : String) : Spelled (.str s)
  | num {n : Decimal} {sp : String} : NumberWithin sp.toList → Spelled (.num n sp)
  | arr {items : List ListJson} : (∀ x ∈ items, Spelled x) → Spelled (.arr items)
  | obj {ms : List (String × ListJson)} : (∀ m ∈ ms, Spelled m.2) → Spelled (.obj ms)

theorem sepStarDen_forall {α : Type} {E : Text → α → Prop} {P : α → Prop}
    (h : ∀ t x, E t x → P x) {r : Text} {xs : List α} (hr : SepStarDen E r xs) : ∀ x ∈ xs, P x := by
  induction hr with
  | nil => intro x hx; simp at hx
  | cons _ hw _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h _ _ hw
    · exact ih x hx

theorem elemsDen_forall {α : Type} {E : Text → α → Prop} {P : α → Prop}
    (h : ∀ t x, E t x → P x) {es : Text} {xs : List α} (he : ElemsDen E es xs) : ∀ x ∈ xs, P x := by
  rcases he with ⟨-, rfl⟩ | ⟨v, x, r, xr, hv, hr, -, rfl⟩
  · intro x hx; simp at hx
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h _ _ hv
    · exact sepStarDen_forall h hr y hy

theorem den_spelled : ∀ (d : Nat) (t : Text) (v : ListJson), Den d t v → Spelled v
  | 0, _, _, h => h.elim
  | d + 1, t, v, h => by
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨ms, rfl, _, _, _, _, _, hes, _⟩ |
      ⟨items, rfl, _, _, _, _, _, hes, _⟩ | ⟨n, rfl, hn⟩ | ⟨s, rfl, -⟩
    · exact .bool false
    · exact .null
    · exact .bool true
    · exact .obj (elemsDen_forall (P := fun m : String × ListJson => Spelled m.2)
        (fun _ _ ⟨_, _, _, _, _, hv, _⟩ => den_spelled d _ _ hv) hes)
    · exact .arr (elemsDen_forall (fun _ _ hx => den_spelled d _ _ hx) hes)
    · exact .num (by rw [String.toList_ofList]; exact hn)
    · exact .str s

/-- **A number's spelling is a grammatical number text, at every depth** —
the third "stated, not proved" item of NOTES.md's member-list view, now a
corollary of `parse_denotes`: whenever `ListJson.parse` succeeds, every
`.num _ sp` in the value, however deeply nested, has `sp` a `number` token of
RFC 8259 §6 under the §9 exponent limit (and the token it was read from:
`Den`). -/
theorem parse_spelled {s : String} {d : Nat} {v : ListJson} (h : parse s d = .ok v) : Spelled v := by
  obtain ⟨_, t, _, _, ht, _, _⟩ := parse_denotes h
  exact den_spelled d t v ht

/-! ## The policy, with a wrong implementation it rejects -/

/-- Writes a number's canonical spelling (`toString` of its value) in place of
the token — what a reader does that keeps "the spelling" by printing the value
back (`printNumber`), instead of capturing the bytes. Shown on a top-level
number. -/
def normalisingParse (s : String) : Except Parse.Error ListJson :=
  (parse s).map fun
    | .num n _ => .num n (printNumber n)
    | v => v

/-- **The denotation policy**: what the reader returns is what the text
denotes (`JsonTextDen`) — names, order, repeats and spellings as written. The
counter is the normalising reader: `1E+03` comes back spelled `1000`, which
is not the text's own token. -/
def denotesSpec : Formality.Spec (String → Except Parse.Error ListJson) where
  prop p := ∀ s v, p s = .ok v → JsonTextDen defaultMaxDepth s.toList v
  impl := fun s => parse s
  satisfies := fun _ _ h => parse_denotes h
  counter := normalisingParse
  rejects := by
    intro h
    have hk : (match normalisingParse "1E+03" with
        | .ok (.num _ sp) => sp == "1000" | _ => false) = true := by kernel_decide
    split at hk
    · rename_i n sp heq
      have hsp : sp = "1000" := by simpa using hk
      subst hsp
      obtain ⟨w₁, t, w₂, h₁, ht, -, hs⟩ := h _ _ heq
      have ht' : t = ['1', '0', '0', '0'] := by
        rw [show defaultMaxDepth = 511 + 1 from rfl, Den] at ht
        rcases ht with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · injection h with _ h2
          have e2 : (String.ofList t).toList = ['1', '0', '0', '0'] := by rw [← h2]; decide
          rw [String.toList_ofList] at e2
          exact e2
        · cases h
      subst ht'
      have hs' : w₁ ++ ['1', '0', '0', '0'] ++ w₂ = ['1', 'E', '+', '0', '3'] := hs.symm
      cases w₁ with
      | nil => simp at hs'
      | cons c w =>
        simp only [List.cons_append, List.cons.injEq] at hs'
        have hw := h₁ c List.mem_cons_self
        rw [hs'.1] at hw
        exact absurd hw (by unfold WsChar; decide)
    · simp at hk

end ListJson
end Rfc8259
