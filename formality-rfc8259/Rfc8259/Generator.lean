-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Object
import Rfc8259.Grammar

/-!
# RFC 8259 §10 — the generator's output is in the grammar

"A JSON generator produces JSON text. The resulting text MUST strictly conform
to the JSON grammar." Stated over `print?`, the printer every entry point
(`print`, `printD`) applies, and over `Grammar.Value` — the ABNF of §2–§7,
transcribed in `Grammar.lean` without reference to the code.

`print?_grammatical`: whatever `print? d j` returns is a `JsonText` at nesting
`d`, in fact in the *limited* grammar `within` (no exponent at all, every
`\uXXXX` a non-surrogate), hence in RFC 8259's (`Grammar.within_sub_rfc`). No
hypothesis on `j`: objects nested in objects included — the case the round-trip
law (`Object.lean`) still leaves to measurement.

Also here, because they are statements about the same printer:

* §7 — `escapeChar_escaped_iff`: the printer emits an escape sequence for a
  character exactly when §7 says it MUST be escaped (`"`, `\`, U+0000–U+001F);
* §8.1 — `print?_utf8`, `print?_no_bom`: the output is UTF-8 and does not begin
  with U+FEFF;
* §4 — `print?_obj_names_unique`: an object's printed member names are pairwise
  distinct.
-/

open Lean (Json JsonNumber)

namespace Rfc8259
open Parse

open Grammar

/-! ## Character-level helpers -/

theorem digit_of_toDigits {k : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 k) : Digit c := by
  have := toDigits_range h
  exact ⟨this.1, this.2⟩

theorem intPart_toDigits (k : Nat) : IntPart (Nat.toDigits 10 k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (by decide)
  · obtain ⟨d, t, hdt, hne⟩ := toDigits_head_ne_zero k hk
    right
    refine ⟨d, t, ?_, fun c hc => digit_of_toDigits (k := k) (by rw [hdt]; exact List.mem_cons_of_mem _ hc), hdt⟩
    have hd := digit_of_toDigits (k := k) (c := d) (by rw [hdt]; exact List.mem_cons_self)
    refine ⟨?_, hd.2⟩
    have : d.toNat ≠ 0x30 := fun h => hne (Char.ext (UInt32.toNat_inj.mp (by
      show d.val.toNat = (48 : UInt32).toNat
      rw [show (48 : UInt32).toNat = 48 from rfl]; exact h)))
    have := hd.1
    omega

theorem intPart_of_validInt {l : List Char} (h : ValidInt l) : IntPart l := by
  rcases h with h | ⟨d, t, rfl, hne, hall⟩
  · exact Or.inl h
  · right
    have hd := hall d List.mem_cons_self
    refine ⟨d, t, ⟨?_, hd.2⟩, fun c hc => hall c (List.mem_cons_of_mem _ hc), rfl⟩
    have : d.toNat ≠ 0x30 := fun h => hne (Char.ext (UInt32.toNat_inj.mp (by
      show d.val.toNat = (48 : UInt32).toNat
      rw [show (48 : UInt32).toNat = 48 from rfl]; exact h)))
    have := hd.1
    omega

/-- `toString (m : Int)` as characters: an optional `-`, then the decimal of
`m.natAbs`. -/
theorem toString_int_toList (m : Int) :
    (toString m).toList = (if m < 0 then ['-'] else []) ++ Nat.toDigits 10 m.natAbs := by
  match m with
  | .ofNat k =>
    have hnn : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
    simp only [hnn, ite_false, List.nil_append]
    show (String.ofList (Nat.toDigits 10 k)).toList = _
    simp
  | .negSucc k =>
    rw [ite_eq_left (by omega)]
    show ("-" ++ String.ofList (Nat.toDigits 10 (k + 1))).toList = _
    simp

/-! ## §6 — every printed number is a `number` (with no exponent) -/

/-- **`printNumber` emits a `number`**, under the limit too: it never writes an
exponent, so `ExpWithin` is vacuous. -/
theorem printNumber_within (n : Decimal) : NumberWithin (printNumber n).toList := by
  obtain ⟨m, e⟩ := n
  by_cases he : e = 0
  · subst he
    have h : printNumber ⟨m, 0⟩ = toString m := rfl
    rw [h, toString_int_toList]
    refine ⟨if m < 0 then ['-'] else [], Nat.toDigits 10 m.natAbs, [], [], ?_,
      intPart_toDigits _, Or.inl rfl, Or.inl rfl, by simp⟩
    split <;> simp
  · rw [printNumber_frac_eq m e he]
    obtain ⟨l, hl⟩ : ∃ l, l = padList m.natAbs e := ⟨_, rfl⟩
    rw [← hl]
    have hlen : e < l.length := hl ▸ padList_length_gt m.natAbs e
    refine ⟨if m < 0 then ['-'] else [], l.take (l.length - e), '.' :: l.drop (l.length - e), [],
      ?_, ?_, Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩, Or.inl rfl, ?_⟩
    · split <;> simp
    · rw [hl]; exact intPart_of_validInt (validInt_padList _ _ he)
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at this
      omega
    · intro c hc
      have := padList_digits m.natAbs e c (hl ▸ List.mem_of_mem_drop hc)
      exact ⟨this.1, this.2⟩
    · simp only [String.toList_append]
      split <;> simp

/-! ## §7 — every printed string is a `string`; escaping is exactly §7's -/

/-- **RFC 8259 §7: the characters that MUST be escaped are exactly the ones
the printer escapes.** `escapeChar c` differs from `c` itself if and only if `c`
is a quotation mark, a reverse solidus, or a control character U+0000–U+001F. -/
theorem escapeChar_length_of (c : Char) (h : c = '"' ∨ c = '\\' ∨ c.toNat ≤ 0x1F) :
    (escapeChar c).length ≠ 1 := by
  unfold escapeChar
  repeat' split
  all_goals (try (simp [hex2]; done))
  all_goals (try decide)
  rename_i h1 h2 h3 h4 h5 h6 h7 h8
  rcases h with rfl | rfl | h
  · simp at h1
  · simp at h2
  · exact absurd (by omega) h8

theorem escapeChar_escaped_iff (c : Char) :
    escapeChar c ≠ String.singleton c ↔ (c = '"' ∨ c = '\\' ∨ c.toNat ≤ 0x1F) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => h ?_
    simp only [not_or, Nat.not_le] at hn
    apply escapeChar_of_not_isEscaped
    simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
      Nat.not_lt]
    exact ⟨⟨hn.1, hn.2.1⟩, by omega⟩
  · intro h heq
    apply escapeChar_length_of c h
    rw [heq]; simp

/-! ## §7 — every printed string is a `string` -/

theorem hexDig_table (k : Nat) : HexDig ("0123456789abcdef".toList.getD k '0') := by
  by_cases hk : k < 16
  · have : ∀ k < 16, HexDig ("0123456789abcdef".toList.getD k '0') := by
      unfold HexDig Digit Range; decide
    exact this k hk
  · have : "0123456789abcdef".toList.getD k '0' = '0' := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simp; omega)]; rfl
    rw [this]; unfold HexDig Digit Range; decide

theorem hexDigValue_le {c : Char} (h : HexDig c) : hexDigValue c ≤ 15 := by
  unfold HexDig Digit Range at h
  unfold hexDigValue
  split <;> (try split) <;> omega

theorem hex2_toList (n : Nat) : (hex2 n).toList =
    ["0123456789abcdef".toList.getD (n / 16) '0', "0123456789abcdef".toList.getD (n % 16) '0'] := by
  simp [hex2]

theorem toNat_ne_of_ne {c d : Char} (h : c ≠ d) : c.toNat ≠ d.toNat := fun e =>
  h (Char.ext (UInt32.toNat_inj.mp e))

theorem esc_lit {s : String} {x : Char} (h : s.toList = ['\\', x]) (hx : SimpleEscape x) :
    ScalarChar s.toList := h ▸ .escape hx

theorem scalarChar_escapeChar (c : Char) : ScalarChar (escapeChar c).toList := by
  unfold escapeChar
  repeat' split
  · exact esc_lit (x := '"') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := '\\') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := 'n') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := 'r') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := 't') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := 'b') (by decide) (by unfold SimpleEscape; simp)
  · exact esc_lit (x := 'f') (by decide) (by unfold SimpleEscape; simp)
  · rw [String.toList_append, hex2_toList, show "\\u00".toList = ['\\', 'u', '0', '0'] by decide]
    have h0 : HexDig '0' := by unfold HexDig Digit Range; decide
    refine ScalarChar.u h0 h0 (hexDig_table _) (hexDig_table _) (Or.inl ?_)
    have := hexDigValue_le (hexDig_table (c.toNat / 16))
    have := hexDigValue_le (hexDig_table (c.toNat % 16))
    unfold hex4Value
    have : hexDigValue '0' = 0 := by decide
    omega
  · rename_i h1 h2 _ _ _ _ _ h8
    simp only [String.toList_singleton]
    refine ScalarChar.unescaped ?_
    have a1 := toNat_ne_of_ne (show c ≠ '"' by simpa using h1)
    have a2 := toNat_ne_of_ne (show c ≠ '\\' by simpa using h2)
    have a3 := char_toNat_le c
    have e1 : '"'.toNat = 34 := rfl
    have e2 : '\\'.toNat = 92 := rfl
    unfold Unescaped Range
    omega

theorem printString_toList (s : String) :
    (printString s).toList = '"' :: (s.toList.flatMap (fun c => (escapeChar c).toList) ++ ['"']) := by
  simp [printString, List.flatMap, Function.comp_def]

theorem star_escapes (l : List Char) :
    Star ScalarChar (l.flatMap fun c => (escapeChar c).toList) := by
  induction l with
  | nil => exact .nil
  | cons c t ih => rw [List.flatMap_cons]; exact .cons (scalarChar_escapeChar c) ih

theorem printString_within (s : String) : JStringWithin (printString s).toList :=
  ⟨_, star_escapes _, printString_toList s⟩

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h => by simp at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_mem hl y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem intercalate_comma_toList (p : String) (ps : List String) :
    (String.intercalate "," (p :: ps)).toList = p.toList ++ ps.flatMap (fun q => ',' :: q.toList) := by
  rw [intercalate_cons]
  simp [List.flatMap, Function.comp_def]

theorem valueSeparator_comma : ValueSeparator [','] := ⟨[], [], by simp [Ws], by simp [Ws], rfl⟩
theorem nameSeparator_colon : NameSeparator [':'] := ⟨[], [], by simp [Ws], by simp [Ws], rfl⟩

theorem star_tail {V : Text → Prop} :
    ∀ (ps : List String), (∀ q ∈ ps, V q.toList) →
      Star (fun y => ∃ s w, ValueSeparator s ∧ V w ∧ y = s ++ w)
        (ps.flatMap (fun q => ',' :: q.toList))
  | [], _ => .nil
  | q :: ps, h => by
    rw [List.flatMap_cons]
    exact .cons ⟨[','], q.toList, valueSeparator_comma, h q List.mem_cons_self, rfl⟩
      (star_tail ps (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The bracketed, comma-separated shape both containers print. -/
theorem bracketed {V : Text → Prop} {B E : Text → Prop} (open_ close_ : Char)
    (hB : B [open_]) (hE : E [close_]) (parts : List String) (h : ∀ q ∈ parts, V q.toList) :
    ∃ b es e, B b ∧ E e ∧
      Opt (fun x => ∃ v r, V v ∧
        Star (fun y => ∃ s w, ValueSeparator s ∧ V w ∧ y = s ++ w) r ∧ x = v ++ r) es ∧
      (String.singleton open_ ++ String.intercalate "," parts ++ String.singleton close_).toList
        = b ++ es ++ e := by
  refine ⟨[open_], (String.intercalate "," parts).toList, [close_], hB, hE, ?_, by simp⟩
  cases parts with
  | nil => exact Or.inl (by simp)
  | cons p ps =>
    refine Or.inr ⟨p.toList, _, h p List.mem_cons_self,
      star_tail ps (fun x hx => h x (List.mem_cons_of_mem _ hx)), intercalate_comma_toList p ps⟩

theorem structural_single (ch : Char) : Structural ch [ch] := ⟨[], [], by simp [Ws], by simp [Ws], rfl⟩

/-- **RFC 8259 §10, generator soundness**: whatever `print? d` emits is a value
of the (limited) grammar, at nesting `d`. -/
theorem print?_value : ∀ (d : Nat) (j : Json) (out : String),
    print? d j = some out → Value within d out.toList
  | 0, _, _, h => by simp [print?] at h
  | d + 1, .null, out, h => by
    rw [print?_null] at h; cases h; exact Or.inr (Or.inl (by decide))
  | d + 1, .bool true, out, h => by
    rw [print?_true] at h; cases h; exact Or.inr (Or.inr (Or.inl (by decide)))
  | d + 1, .bool false, out, h => by
    rw [print?_false] at h; cases h; exact Or.inl (by decide)
  | d + 1, .num n, out, h => by
    rw [print?_num] at h; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (printNumber_within (.ofLean n)))))))
  | d + 1, .str s, out, h => by
    rw [print?_str] at h; cases h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (printString_within s))))))
  | d + 1, .arr elems, out, h => by
    obtain ⟨parts, hm, rfl⟩ := arr_parts_of_print? h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    have hv : ∀ q ∈ parts, Value within d q.toList := by
      intro q hq
      obtain ⟨x, _, hx⟩ := mapM_mem hm q hq
      exact print?_value d x q hx
    obtain ⟨b, es, e, hb, he, hes, heq⟩ :=
      bracketed (V := Value within d) '[' ']' (structural_single _) (structural_single _) parts hv
    exact ⟨b, es, e, hb, he, hes, heq⟩
  | d + 1, .obj kvs, out, h => by
    obtain ⟨parts, hm, rfl⟩ := obj_parts_of_print? h
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have hv : ∀ q ∈ parts, MemberOf JStringWithin (Value within d) q.toList := by
      intro q hq
      obtain ⟨kv, _, hx⟩ := mapM_mem hm q hq
      cases hp : print? d kv.2 with
      | none => simp [hp] at hx
      | some v =>
        simp [hp] at hx
        subst hx
        exact ⟨(printString kv.1).toList, [':'], v.toList, printString_within _, nameSeparator_colon,
          print?_value d kv.2 v hp, by simp⟩
    obtain ⟨b, es, e, hb, he, hes, heq⟩ :=
      bracketed (V := MemberOf JStringWithin (Value within d)) '{' '}'
        (structural_single _) (structural_single _) parts hv
    exact ⟨b, es, e, hb, he, hes, heq⟩

/-- The first character of a text, if any, is ASCII. -/
def HeadAscii (t : Text) : Prop := ∀ c ∈ t.head?, c.toNat < 0x80

theorem headAscii_append {a b : Text} (ha : HeadAscii a) (hb : HeadAscii b) : HeadAscii (a ++ b) := by
  cases a with
  | nil => simpa using hb
  | cons x t => intro c hc; simp at hc; subst hc; exact ha x (by simp)

theorem headAscii_ws {w : Text} (h : Ws w) : HeadAscii w := by
  intro c hc
  have := h c (List.mem_of_mem_head? hc)
  unfold WsChar at this; omega

theorem headAscii_structural {ch : Char} {t : Text} (hc : ch.toNat < 0x80) (h : Structural ch t)
    (r : Text) : HeadAscii (t ++ r) := by
  obtain ⟨w₁, w₂, h1, _, rfl⟩ := h
  rw [List.append_assoc, List.cons_append]
  exact headAscii_append (headAscii_ws h1) (by intro c hc'; simp at hc'; subst hc'; exact hc)

theorem headAscii_cons {c : Char} {t : Text} (h : c.toNat < 0x80) : HeadAscii (c :: t) := by
  intro x hx; simp at hx; subst hx; exact h

theorem headAscii_number {t : Text} (h : NumberWithin t) : HeadAscii t := by
  obtain ⟨m, i, f, x, hm, hi, _, _, rfl⟩ := h
  rcases hm with rfl | rfl
  · rcases hi with rfl | ⟨d, ds, hd, _, rfl⟩
    · exact headAscii_cons (by decide)
    · simp only [List.nil_append, List.cons_append]
      exact headAscii_cons (by unfold Range at hd; omega)
  · simp only [List.cons_append, List.nil_append]; exact headAscii_cons (by decide)

/-- Every value of the limited grammar begins with an ASCII character (a
literal's first letter, a bracket, `"`, `-` or a digit — or, for a container,
the whitespace its `begin-*` allows). -/
theorem value_headAscii : ∀ (d : Nat) (t : Text), Value within d t → HeadAscii t
  | 0, _, h => h.elim
  | d + 1, t, h => by
    rcases h with rfl | rfl | rfl | h | h | h | h
    · exact headAscii_cons (by decide)
    · exact headAscii_cons (by decide)
    · exact headAscii_cons (by decide)
    · obtain ⟨b, ms, e, hb, _, _, rfl⟩ := h
      rw [List.append_assoc]
      exact headAscii_structural (by decide) hb _
    · obtain ⟨b, es, e, hb, _, _, rfl⟩ := h
      rw [List.append_assoc]
      exact headAscii_structural (by decide) hb _
    · exact headAscii_number h
    · obtain ⟨cs, _, rfl⟩ := h; exact headAscii_cons (by decide)

/-! ## The top level: `JSON-text` -/

/-- **RFC 8259 §10 for `print?`**: the output is a `JSON-text` of the limited
grammar at nesting `d` (with empty surrounding `ws`). -/
theorem print?_jsonText {d : Nat} {j : Lean.Json} {out : String} (h : print? d j = some out) :
    JsonText within d out.toList :=
  ⟨[], out.toList, [], by simp [Ws], print?_value d j out h, by simp [Ws], by simp⟩

/-- … and so a JSON text of RFC 8259's own grammar. -/
theorem print?_grammatical {d : Nat} {j : Lean.Json} {out : String} (h : print? d j = some out) :
    Grammatical out.toList :=
  within_sub_rfc (print?_jsonText h)

/-- `printD`, the total printer: its fallback `"null"` is grammatical too. -/
theorem printD_jsonText (j : Lean.Json) : JsonText within defaultMaxDepth (printD j).toList := by
  unfold printD print
  cases h : print? defaultMaxDepth j with
  | none =>
    exact ⟨[], nullLit, [], by simp [Ws], Or.inr (Or.inl rfl), by simp [Ws], by decide⟩
  | some out => exact print?_jsonText h

/-- **RFC 8259 §10 for `printD`.** -/
theorem printD_grammatical (j : Lean.Json) : Grammatical (printD j).toList :=
  within_sub_rfc (printD_jsonText j)

/-! ## §8.1 — UTF-8, and no byte order mark -/

theorem printD_headAscii (j : Lean.Json) : HeadAscii (printD j).toList := by
  unfold printD print
  cases h : print? defaultMaxDepth j with
  | none => exact headAscii_cons (by decide)
  | some out => exact value_headAscii _ _ (print?_value _ j out h)

/-- **RFC 8259 §8.1: the generator adds no byte order mark.** The first
character of `printD j` is ASCII, so it is not U+FEFF … -/
theorem printD_no_bom (j : Lean.Json) : (printD j).toList.head? ≠ some '﻿' := by
  intro h
  have := printD_headAscii j _ h
  revert this; decide

/-- … and, on the wire, its first byte is below `0x80` — in particular not
`0xEF`, the first byte of U+FEFF's UTF-8 encoding `EF BB BF`. -/
theorem printD_first_byte (j : Lean.Json) :
    ∀ b ∈ (printD j).toUTF8.data.toList.head?, b.toNat < 0x80 := by
  intro b hb
  have hbytes : (printD j).toUTF8.data.toList = (printD j).toList.flatMap String.utf8EncodeChar := by
    conv => lhs; rw [← String.ofList_toList (s := printD j)]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
    simp [List.utf8Encode]
  rw [hbytes] at hb
  cases hl : (printD j).toList with
  | nil => simp [hl] at hb
  | cons c t =>
    rw [hl] at hb
    have hc := printD_headAscii j c (by simp [hl])
    rw [List.flatMap_cons, utf8EncodeChar_ascii (by omega)] at hb
    simp at hb; subst hb
    simp; omega

/-- **RFC 8259 §8.1: the generator's output is UTF-8.** Its bytes are the
UTF-8 encoding (`List.utf8Encode`, RFC 3629) of its characters, and are valid
UTF-8 — the latter by `String`'s own invariant. -/
theorem printD_utf8 (j : Lean.Json) :
    (printD j).toUTF8 = List.utf8Encode (printD j).toList ∧ (printD j).toUTF8.IsValidUTF8 := by
  refine ⟨?_, (printD j).isValidUTF8⟩
  conv => lhs; rw [← String.ofList_toList (s := printD j)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]

/-! ## §4 — the printer never repeats a member name -/

/-- `printString` is injective: `jsonString` reads `s` back out of
`printString s` (`runs_jsonString`), and a parser is a function. -/
theorem printString_injective {a b : String} (h : printString a = printString b) : a = b := by
  have ha := runs_jsonString a (Parse.Cursor.ofByteArray (printString a).toUTF8)
    (sees_self _) (by simp [Parse.Cursor.ofByteArray])
  have hb := runs_jsonString b (Parse.Cursor.ofByteArray (printString b).toUTF8)
    (sees_self _) (by simp [Parse.Cursor.ofByteArray])
  rw [h] at ha
  rw [ha] at hb
  cases hb; rfl

theorem mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r →
      ∃ hlen : r.length = l.length, ∀ (i : Nat) (hi : i < l.length), f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun i hi => absurd hi (by simp)⟩
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp [ha, hl] at h
        subst h
        obtain ⟨hlen, hall⟩ := mapM_getElem hl
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using hall i (by simp at hi; omega)

/-- **RFC 8259 §4 ("The names within an object SHOULD be unique"), for the
printer.** Printing an object emits one member per entry of the map — the
`i`-th is the `i`-th key's printed name, `:`, and a printed value — and those
printed names are pairwise distinct, for every well-formed map: every map the
parser builds is one (`wf_rebuildMap`), as is every map `Std.TreeMap.Raw`'s
API builds. (`Json.obj` holds a bare `TreeMap.Raw`, whose constructor accepts
any tree; for an ill-formed one `toList` can repeat a key. That is the
residue, and it is `Lean.Json`'s type, not this printer.) -/
theorem print?_obj_names_unique {d : Nat} {kvs : ObjMap} {out : String} (hwf : kvs.WF)
    (h : print? (d + 1) (Lean.Json.obj kvs) = some out) :
    ∃ parts : List String, out = "{" ++ String.intercalate "," parts ++ "}" ∧
      ∃ hlen : parts.length = kvs.toList.length,
        (∀ (i : Nat) (hi : i < kvs.toList.length),
          ∃ v, parts[i] = printString kvs.toList[i].1 ++ ":" ++ v) ∧
      (kvs.toList.map (fun kv => printString kv.1)).Nodup := by
  obtain ⟨parts, hm, rfl⟩ := obj_parts_of_print? h
  obtain ⟨hlen, hall⟩ := mapM_getElem hm
  refine ⟨parts, rfl, hlen, fun i hi => ?_, ?_⟩
  · have := hall i hi
    cases hv : print? d kvs.toList[i].2 with
    | none => simp [hv] at this
    | some v => simp [hv] at this; exact ⟨v, this.symm⟩
  · have hpw := toList_pairwise_bne kvs hwf
    unfold List.Nodup
    rw [List.pairwise_map]
    refine hpw.imp ?_
    intro a b hab heq
    exact hab (beq_iff_eq.mpr (printString_injective heq))

end Rfc8259
