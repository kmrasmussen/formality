-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Accept
import Rfc8259.Grammar
import Rfc8259.ValueRoundTrip

/-!
# RFC 8259 §9 — the parser accepts every text of the grammar

"A JSON parser MUST accept all texts that conform to the JSON grammar."

`JsonValue.parse_complete`: for every `s : String` whose characters form a
`JSON-text` of `Grammar.within` at nesting `maxDepth`, `JsonValue.parse s
maxDepth` succeeds. Stated over the stack's parser and over the grammar of
`Grammar.lean`, which transcribes the RFC's ABNF without reference to this
parser.

## The hub: `JsonValue`'s group, and nothing `Lean*` (since 2026-11-11)

This file and `Sound.lean` are stated over `JsonValue`'s mutual group
(`Rfc8259/Value.lean`) and import no `Lean*` module, so a run-time module may
import them — and the theorems built on them (`ListJsonGrammar`,
import Rfc8259.Number
`ListJsonDenote`, `ValueGrammar`) — without linking libLean (FP-nkahmgsx,
goal FP-vpemghft). The other two views inherit the results by theorems, not
by second proofs: `ListJson`'s through `JsonValue.parse_eq_listJson`
(`ListJsonGrammar.lean`), and `Lean.Json`'s through `JsonValue.toLean_parse`
(`LeanGrammar.lean`, the `LeanJson.*` theorems).

Until 2026-11-11 the development was written against the `Lean.Json` group and
the other views inherited it through `Sim`. The lemma names are unchanged —
`value_nf`, `acc_container`, `literal_sound`, `rej_parseValue` now name the
`JsonValue` group's facts. Three of the old *top-level* names
(`parse_complete`, `parse_complete_default`, `parse_bom_rejected`) and
`parse_printD_ok` are kept here as deprecated aliases of the `JsonValue`
theorems, because the RFC 8259 matrix cites them at this file; the
`Lean.Json` view's statements are `LeanJson.parse_complete` and friends.

## The limits, and what each rejects

`within` is RFC 8259's grammar under three limits, each one §9 permits ("An
implementation may set limits on the maximum depth of nesting … on the range
and precision of numbers … on the length and character contents of strings"):

| limit | grammatical but rejected | why |
|---|---|---|
| nesting `maxDepth` (default 512) | 512 nested arrays | the recursion's termination measure; no stack exhaustion (`defaultMaxDepth`) |
| exponent: ≤ 4 digits, value < 1000 | `1e1000`, `1E00001` | `10 ^ e` is computed exactly; `[123123e100000]` was a 13-byte DoS (`maxExponent`) |
| `\uXXXX` must denote scalar values | `"\uDEAD"` (lone surrogate) | Lean's `String` cannot hold a surrogate; §8.2 calls such texts' behaviour "unpredictable" |

`Grammar.within_sub_rfc` proves these only remove texts. There is no limit on
text size, string length, or number of digits in a mantissa or fraction.

## How

Over `Accept.Acc`: each grammar production gets a lemma saying the parser for
it consumes exactly the production's bytes, given what may follow. The value
lemma (`value_acc`) is by induction on the nesting depth. Its statement carries
the whitespace normalisation the grammar forces: RFC 8259 puts `ws` on *both*
sides of every structural character, so a container value may begin and end
with whitespace that the parser's `ws` before it has already eaten. A value's
text is therefore `a ++ core ++ z` with `a`, `z` whitespace, and `parseValue`
runs exactly on `core`.
-/

namespace Rfc8259
open Parse

open Grammar Accept Parse.Parser
open JsonValue (literal parseValue parseArray parseObject arrayTail member memberTail
  runs_literal_tru runs_literal_fls runs_literal_nul)

/-! ## Characters to bytes -/

/-- The UTF-8 encoding of a text. -/
def enc (t : Text) : List UInt8 := t.flatMap String.utf8EncodeChar

@[simp] theorem enc_nil : enc [] = [] := rfl
@[simp] theorem enc_cons (c : Char) (t : Text) : enc (c :: t) = String.utf8EncodeChar c ++ enc t := rfl
@[simp] theorem enc_append (a b : Text) : enc (a ++ b) = enc a ++ enc b := by simp [enc]

theorem toUTF8_enc (s : String) : s.toUTF8.data.toList = enc s.toList := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  simp [List.utf8Encode, enc]

theorem enc_ascii {c : Char} (h : c.toNat < 0x80) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := utf8EncodeChar_ascii (by omega)

/-! ## From `Runs` to `Acc`

The string escapes and literals were already proved in `Runs` form for the round
trip; a `Runs` is an `Acc` with any follow condition. -/

theorem ba_getElem? (b : ByteArray) (i : Nat) : b[i]? = b.data[i]? := by
  by_cases h : i < b.size
  · rw [getElem?_pos b i h, getElem?_pos b.data i (by simpa using h)]; rfl
  · rw [getElem?_neg b i h, getElem?_neg b.data i (by simpa using h)]

theorem sees_of_rest {c : Cursor} {bs : ByteArray} {r : List UInt8}
    (h : c.rest = bs.data.toList ++ r) : Sees c bs := by
  intro k hk
  have h1 := congrArg (·[k]?) h
  simp only [Cursor.rest, List.getElem?_drop] at h1
  rw [List.getElem?_append_left (by simpa using hk)] at h1
  rw [ba_getElem?, ba_getElem?]
  simpa [Array.getElem?_toList] using h1

theorem acc_of_runs {α : Type} {b : Bool} {p : Parser b α} {bs : ByteArray} {v : α}
    (h : Runs p bs v) (F : List UInt8 → Prop) : Acc p bs.data.toList F (· = v) := by
  intro c r hr _
  have hlen := congrArg List.length hr
  simp only [Cursor.rest, List.length_drop, List.length_append, Array.length_toList,
    ByteArray.size_data] at hlen
  have hle : c.pos + bs.size ≤ c.input.size := by have := c.hle; omega
  refine ⟨v, advCur c bs.size hle, h c (sees_of_rest hr) hle, rfl, rfl, ?_⟩
  simp only [Cursor.rest, advCur_input, advCur_pos]
  rw [← List.drop_drop]
  unfold Cursor.rest at hr
  rw [hr, List.drop_append_of_le_length (by simp)]
  simp

/-! ## Literals -/

theorem acc_literal_false (F : List UInt8 → Prop) :
    Acc literal (enc falseLit) F (fun _ => True) :=
  acc_mono (acc_congr (by decide) (acc_of_runs runs_literal_fls F)) (fun _ h => h) (fun _ _ => trivial)

theorem acc_literal_true (F : List UInt8 → Prop) :
    Acc literal (enc trueLit) F (fun _ => True) :=
  acc_mono (acc_congr (by decide) (acc_of_runs runs_literal_tru F)) (fun _ h => h) (fun _ _ => trivial)

theorem acc_literal_null (F : List UInt8 → Prop) :
    Acc literal (enc nullLit) F (fun _ => True) :=
  acc_mono (acc_congr (by decide) (acc_of_runs runs_literal_nul F)) (fun _ h => h) (fun _ _ => trivial)

/-! ## Refusals by first byte

`parseValue` tries its alternatives in order, so reaching the right one needs
the earlier ones to fail; each fails on a first byte it cannot start with. -/

/-- The remaining input begins with a byte satisfying `P`. -/
def HeadIs (P : UInt8 → Prop) (r : List UInt8) : Prop := ∃ x r', r = x :: r' ∧ P x

theorem head_of_headIs {P : UInt8 → Prop} {r : List UInt8} (h : HeadIs P r) :
    ∀ x ∈ r.head?, P x := by
  obtain ⟨y, r', rfl, hy⟩ := h
  intro x hx; simp at hx; subst hx; exact hy

theorem rej_literal {P : UInt8 → Prop} (hP : ∀ x, P x → x ≠ 0x74 ∧ x ≠ 0x66 ∧ x ≠ 0x6E) :
    Rej literal (HeadIs P) := by
  unfold literal
  refine rej_orElse (rej_map (rej_bytes1 _ _ ?_))
    (rej_orElse (rej_map (rej_bytes1 _ _ ?_)) (rej_map (rej_bytes1 _ _ ?_)))
  all_goals
    intro r hr x hx
    have := hP x (head_of_headIs hr x hx)
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem rej_jsonString {P : UInt8 → Prop} (hP : ∀ x, P x → x ≠ 0x22) :
    Rej jsonString (HeadIs P) := by
  unfold jsonString
  refine rej_cast _ (rej_bind_left (rej_bind_left (rej_bytes1 _ _ ?_)))
  intro r hr x hx
  exact hP x (head_of_headIs hr x hx)

theorem isDigit_of_isDigit1to9 {x : UInt8} (h : isDigit1to9 x = true) : isDigit x = true := by
  simp only [isDigit1to9, isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h ⊢
  have : (0x31 : UInt8).toNat = 0x31 := rfl
  have : (0x30 : UInt8).toNat = 0x30 := rfl
  omega

theorem rej_intDigits {P : UInt8 → Prop} (hP : ∀ x, P x → isDigit x = false) :
    Rej intDigits (HeadIs P) := by
  unfold intDigits
  refine rej_orElse (rej_map (rej_satisfy ?_)) (rej_cast _ (rej_bind_left (rej_satisfy ?_)))
  · intro r hr x hx
    have := hP x (head_of_headIs hr x hx)
    cases h : (x == 0x30)
    · rfl
    · simp at h; subst h; revert this; decide
  · intro r hr x hx
    have := hP x (head_of_headIs hr x hx)
    cases h : isDigit1to9 x
    · rfl
    · rw [isDigit_of_isDigit1to9 h] at this; exact this

/-- `number` refuses a first byte that is neither `-` nor a digit: `optional '-'`
passes without consuming, and `intDigits` refuses. -/
theorem rej_number {P : UInt8 → Prop} (hP : ∀ x, P x → x ≠ 0x2D ∧ isDigit x = false) :
    Rej number (HeadIs P) := by
  unfold number
  refine rej_cast _ (rej_bind_right (Qp := fun o => o = none) (G := HeadIs P) ?_ ?_)
  · intro c hc
    have hrej : Rej (Parser.satisfy (· == 0x2D) "'-'") (HeadIs P) := by
      refine rej_satisfy ?_
      intro r hr x hx
      have := (hP x (head_of_headIs hr x hx)).1
      simpa using this
    obtain ⟨v, c', h1, h2, _, h4⟩ := acc_optional_none hrej c (c.rest) rfl hc
    exact ⟨v, c', h1, h2, h4 ▸ hc⟩
  · intro v _
    exact rej_bind_left (rej_intDigits (fun x hx => (hP x hx).2))

theorem rej_parseArray (d : Nat) {P : UInt8 → Prop} (hP : ∀ x, P x → x ≠ 0x5B) :
    Rej (parseArray d) (HeadIs P) := by
  rw [parseArray]
  refine rej_weaken (rej_bind_left (rej_bind_left (rej_bytes1 _ _ ?_)))
  intro r hr x hx
  exact hP x (head_of_headIs hr x hx)

theorem rej_parseObject (d : Nat) {P : UInt8 → Prop} (hP : ∀ x, P x → x ≠ 0x7B) :
    Rej (parseObject d) (HeadIs P) := by
  rw [parseObject]
  refine rej_weaken (rej_bind_left (rej_bind_left (rej_bytes1 _ _ ?_)))
  intro r hr x hx
  exact hP x (head_of_headIs hr x hx)

/-! ## Strings (§7)

A `string` is accepted by `jsonString` from any position: the closing `"` is
its last byte, so nothing after it is read. The body is a `many stringChar`
loop over *units* — one per byte of an unescaped character (the parser reads
multi-byte UTF-8 a byte at a time), one per escape, one per surrogate pair —
and its output, flattened, is the UTF-8 encoding of the characters the string
denotes, which is what makes the final `String.fromUTF8?` succeed. -/

/-- The facts about one ASCII hex digit byte the parser needs, for every
`HexDig` code point, decided over all 128 ASCII values. -/
theorem hexByte_facts : ∀ n, n < 128 →
    (48 ≤ n ∧ n ≤ 57 ∨ 65 ≤ n ∧ n ≤ 70 ∨ 97 ≤ n ∧ n ≤ 102) →
    isHexDigit (UInt8.ofNat n) = true ∧
      hexVal (UInt8.ofNat n) = (if n ≤ 0x39 then n - 0x30 else if n ≤ 0x46 then n - 0x41 + 10
        else n - 0x61 + 10) := by
  decide

theorem hexDig_ascii {c : Char} (h : HexDig c) : c.toNat < 0x80 := by
  unfold HexDig Digit Range at h; omega

theorem hexDig_byte {c : Char} (h : HexDig c) :
    isHexDigit (UInt8.ofNat c.toNat) = true ∧ hexVal (UInt8.ofNat c.toNat) = hexDigValue c := by
  have := hexByte_facts c.toNat (hexDig_ascii h) (by unfold HexDig Digit Range at h; omega)
  exact ⟨this.1, this.2.trans rfl⟩

theorem enc_hexDig {c : Char} (h : HexDig c) : enc [c] = [UInt8.ofNat c.toNat] := by
  simp [enc_ascii (hexDig_ascii h)]

theorem acc_hex4 {a b c d : Char} (ha : HexDig a) (hb : HexDig b) (hc : HexDig c) (hd : HexDig d)
    (F : List UInt8 → Prop) : Acc hex4 (enc [a, b, c, d]) F (· = hex4Value a b c d) := by
  have he : enc [a, b, c, d] = [UInt8.ofNat a.toNat] ++ ([UInt8.ofNat b.toNat] ++
      ([UInt8.ofNat c.toNat] ++ ([UInt8.ofNat d.toNat] ++ []))) := by
    simp [enc_ascii (hexDig_ascii ha), enc_ascii (hexDig_ascii hb), enc_ascii (hexDig_ascii hc),
      enc_ascii (hexDig_ascii hd)]
  rw [he]
  unfold hex4
  refine acc_cast _ (acc_bind (acc_satisfy (hexDig_byte ha).1 rfl) fun _ h1 => ?_)
  refine acc_bind (acc_satisfy (hexDig_byte hb).1 rfl) fun _ h2 => ?_
  refine acc_bind (acc_satisfy (hexDig_byte hc).1 rfl) fun _ h3 => ?_
  refine acc_bind (acc_satisfy (hexDig_byte hd).1 rfl) fun _ h4 => ?_
  subst h1 h2 h3 h4
  refine acc_pure ?_
  rw [(hexDig_byte ha).2, (hexDig_byte hb).2, (hexDig_byte hc).2, (hexDig_byte hd).2]
  rfl

theorem not_high_of {n : Nat} (h : n < 0xD800 ∨ 0xDFFF < n) : isHighSurrogate n = false := by
  simp only [isHighSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]; omega

theorem not_low_of {n : Nat} (h : n < 0xD800 ∨ 0xDFFF < n) : isLowSurrogate n = false := by
  simp only [isLowSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]; omega

theorem acc_unicodeEscape_bmp {a b c d : Char} (ha : HexDig a) (hb : HexDig b) (hc : HexDig c)
    (hd : HexDig d) (hn : hex4Value a b c d < 0xD800 ∨ 0xDFFF < hex4Value a b c d)
    (F : List UInt8 → Prop) :
    Acc unicodeEscape (enc [a, b, c, d]) F (· = Char.ofNat (hex4Value a b c d)) := by
  unfold unicodeEscape
  refine acc_cast _ (acc_congr (List.append_nil _) (acc_bind (acc_hex4 ha hb hc hd _) fun n hn' => ?_))
  subst hn'
  rw [ite_eq_right (by simp [not_high_of hn]), ite_eq_right (by simp [not_low_of hn])]
  exact acc_pure rfl

theorem acc_unicodeEscape_pair {a b c d e f g h : Char}
    (ha : HexDig a) (hb : HexDig b) (hc : HexDig c) (hd : HexDig d)
    (he : HexDig e) (hf : HexDig f) (hg : HexDig g) (hh : HexDig h)
    (h1 : 0xD800 ≤ hex4Value a b c d) (h2 : hex4Value a b c d ≤ 0xDBFF)
    (h3 : 0xDC00 ≤ hex4Value e f g h) (h4 : hex4Value e f g h ≤ 0xDFFF)
    (F : List UInt8 → Prop) :
    Acc unicodeEscape (enc [a, b, c, d, '\\', 'u', e, f, g, h]) F
      (· = Char.ofNat (combineSurrogates (hex4Value a b c d) (hex4Value e f g h))) := by
  have hsplit : enc [a, b, c, d, '\\', 'u', e, f, g, h]
      = enc [a, b, c, d] ++ (("\\u".toUTF8.data.toList ++ enc [e, f, g, h]) ++ []) := by
    simp only [List.append_nil]
    show enc ([a, b, c, d] ++ ['\\', 'u'] ++ [e, f, g, h]) = _
    rw [enc_append, enc_append, List.append_assoc]
    rfl
  unfold unicodeEscape
  refine acc_cast _ (acc_congr hsplit.symm (acc_bind (acc_hex4 ha hb hc hd _) fun n hn => ?_))
  subst hn
  rw [ite_eq_left (by simp [isHighSurrogate]; omega)]
  refine acc_weaken (acc_bind (acc_seqRight (acc_bytes1 _ _) (acc_hex4 he hf hg hh _)) fun lo hlo => ?_)
  subst hlo
  rw [ite_eq_left (by simp [isLowSurrogate]; omega)]
  exact acc_pure rfl

theorem rej_unescaped_backslash {F : List UInt8 → Prop}
    (hF : ∀ r, F r → ∀ x ∈ r.head?, x = 0x5C) :
    Rej (Parser.map (fun b => (#[b] : Array UInt8)) (Parser.satisfy isUnescaped "unescaped character")) F :=
  rej_map (rej_satisfy fun r hr x hx => by rw [hF r hr x hx]; decide)

theorem then_head {u : List UInt8} {x : UInt8} {F : List UInt8 → Prop} :
    ∀ r, (fun r => ∃ r', r = (x :: u) ++ r' ∧ F r') r → ∀ y ∈ r.head?, y = x := by
  rintro r ⟨r', rfl, _⟩ y hy; simp at hy; exact hy.symm

theorem enc_bs_u : enc ['\\', 'u'] = "\\".toUTF8.data.toList ++ [0x75] := by decide

/-- A `\uXXXX` escape naming a non-surrogate is one `stringChar` unit. -/
theorem acc_stringChar_u {a b c d : Char} (ha : HexDig a) (hb : HexDig b) (hc : HexDig c)
    (hd : HexDig d) (hn : hex4Value a b c d < 0xD800 ∨ 0xDFFF < hex4Value a b c d)
    (F : List UInt8 → Prop) :
    Acc stringChar (enc ['\\', 'u', a, b, c, d]) F
      (· = (String.singleton (Char.ofNat (hex4Value a b c d))).toUTF8.data) := by
  have hsplit : enc ['\\', 'u', a, b, c, d] = ("\\".toUTF8.data.toList ++ [0x75]) ++ enc [a, b, c, d] := by
    show enc (['\\', 'u'] ++ [a, b, c, d]) = _
    rw [enc_append, enc_bs_u]
  rw [hsplit]
  refine acc_orElse_right (rej_unescaped_backslash (then_head (x := 0x5C))) ?_
  refine acc_cast _ (acc_bind (u2 := enc [a, b, c, d])
    (acc_seqRight (acc_bytes1 _ _) (acc_satisfy (x := 0x75) (by decide) rfl)) ?_)
  intro e he
  subst he
  simp only [beq_self_eq_true, ite_true]
  refine acc_weaken (acc_mono (acc_map (acc_unicodeEscape_bmp ha hb hc hd hn F)) (fun _ h => h) ?_)
  rintro _ ⟨_, rfl, rfl⟩; rfl

/-- A surrogate pair `\uD8xx\uDCxx` is one `stringChar` unit. -/
theorem acc_stringChar_pair {a b c d e f g h : Char}
    (ha : HexDig a) (hb : HexDig b) (hc : HexDig c) (hd : HexDig d)
    (he : HexDig e) (hf : HexDig f) (hg : HexDig g) (hh : HexDig h)
    (h1 : 0xD800 ≤ hex4Value a b c d) (h2 : hex4Value a b c d ≤ 0xDBFF)
    (h3 : 0xDC00 ≤ hex4Value e f g h) (h4 : hex4Value e f g h ≤ 0xDFFF)
    (F : List UInt8 → Prop) :
    Acc stringChar (enc ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h]) F
      (· = (String.singleton (Char.ofNat
        (combineSurrogates (hex4Value a b c d) (hex4Value e f g h)))).toUTF8.data) := by
  have hsplit : enc ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h]
      = ("\\".toUTF8.data.toList ++ [0x75]) ++ enc [a, b, c, d, '\\', 'u', e, f, g, h] := by
    show enc (['\\', 'u'] ++ [a, b, c, d, '\\', 'u', e, f, g, h]) = _
    rw [enc_append, enc_bs_u]
  rw [hsplit]
  refine acc_orElse_right (rej_unescaped_backslash (then_head (x := 0x5C))) ?_
  refine acc_cast _ (acc_bind (acc_seqRight (acc_bytes1 _ _) (acc_satisfy (x := 0x75) (by decide) rfl)) ?_)
  intro x hx
  subst hx
  simp only [beq_self_eq_true, ite_true]
  refine acc_weaken (acc_mono (acc_map (acc_unicodeEscape_pair ha hb hc hd he hf hg hh h1 h2 h3 h4 F))
    (fun _ h => h) ?_)
  rintro _ ⟨_, h5, h6⟩
  rw [h6, h5]

/-- The eight two-character escapes, each one `stringChar` unit. -/
theorem acc_stringChar_simple {x : Char} (hx : SimpleEscape x) :
    ∃ ch : Char, ∀ F, Acc stringChar (enc ['\\', x]) F (· = (String.singleton ch).toUTF8.data) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨'"', fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x22) rfl (by decide) (by decide)) F)⟩
  · exact ⟨'\\', fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x5C) rfl (by decide) (by decide)) F)⟩
  · exact ⟨'/', fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x2F) rfl (by decide) (by decide)) F)⟩
  · exact ⟨_, fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x62) rfl (by decide) (by decide)) F)⟩
  · exact ⟨_, fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x66) rfl (by decide) (by decide)) F)⟩
  · exact ⟨_, fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x6E) rfl (by decide) (by decide)) F)⟩
  · exact ⟨_, fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x72) rfl (by decide) (by decide)) F)⟩
  · exact ⟨_, fun F => acc_congr (by decide)
      (acc_of_runs (runs_stringChar_simple (e := 0x74) rfl (by decide) (by decide)) F)⟩

/-- Units the `many stringChar` loop can consume one by one. -/
def StrUnitsOK (us : List (List UInt8 × Array UInt8)) : Prop :=
  ∀ x ∈ us, x.1 ≠ [] ∧ ∀ F, Acc stringChar x.1 F (· = x.2)

theorem strUnitsOK_append {a b : List (List UInt8 × Array UInt8)} (ha : StrUnitsOK a)
    (hb : StrUnitsOK b) : StrUnitsOK (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem strUnitsOK_single {u : List UInt8} {v : Array UInt8} (hu : u ≠ [])
    (h : ∀ F, Acc stringChar u F (· = v)) : StrUnitsOK [(u, v)] := by
  intro x hx; simp at hx; subst hx; exact ⟨hu, h⟩

theorem unescaped_not_isEscaped {c : Char} (h : Unescaped c) : isEscaped c = false := by
  unfold Unescaped Range at h
  simp only [isEscaped, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not,
    Nat.not_lt, ne_eq]
  have e1 : '"'.toNat = 34 := rfl
  have e2 : '\\'.toNat = 92 := rfl
  refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, by omega⟩
  · subst h'; omega
  · subst h'; omega

/-- The units of one `ScalarChar`, and the characters their outputs encode. -/
theorem scalarChar_units {t : Text} (h : ScalarChar t) :
    ∃ (us : List (List UInt8 × Array UInt8)) (chs : List Char),
      us.flatMap (·.1) = enc t ∧ StrUnitsOK us ∧ (us.map (·.2.toList)).flatten = enc chs := by
  cases h with
  | unescaped hc =>
    rename_i c
    refine ⟨(String.utf8EncodeChar c).map (fun b => ([b], #[b])), [c], ?_, ?_, ?_⟩
    · simp [enc]
      induction String.utf8EncodeChar c with
      | nil => rfl
      | cons x t ih => simp [ih]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      refine ⟨by simp, fun F => ?_⟩
      exact acc_of_runs (runs_stringChar_byte
        (isUnescaped_utf8EncodeChar c (unescaped_not_isEscaped hc) b hb)) F
    · simp [enc]
      induction String.utf8EncodeChar c with
      | nil => rfl
      | cons x t ih => simp [ih]
  | escape hx =>
    rename_i x
    obtain ⟨ch, hch⟩ := acc_stringChar_simple hx
    refine ⟨[(enc ['\\', x], (String.singleton ch).toUTF8.data)], [ch], by simp,
      strUnitsOK_single (by simp [enc]) hch, ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]
  | @u a b c d ha hb hc hd hn =>
    refine ⟨[(_, _)], [Char.ofNat (hex4Value a b c d)], by simp,
      strUnitsOK_single (by simp [enc]) (acc_stringChar_u ha hb hc hd hn), ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]
  | @pair a b c d e f g h ha hb hc hd he hf hg hh h1 h2 h3 h4 =>
    refine ⟨[(_, _)], [Char.ofNat (combineSurrogates (hex4Value a b c d) (hex4Value e f g h))], by simp,
      strUnitsOK_single (by simp [enc]) (acc_stringChar_pair ha hb hc hd he hf hg hh h1 h2 h3 h4), ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]

theorem star_units {cs : Text} (h : Star ScalarChar cs) :
    ∃ (us : List (List UInt8 × Array UInt8)) (chs : List Char),
      us.flatMap (·.1) = enc cs ∧ StrUnitsOK us ∧ (us.map (·.2.toList)).flatten = enc chs := by
  induction h with
  | nil => exact ⟨[], [], rfl, fun _ h => absurd h (by simp), rfl⟩
  | cons ha _ ih =>
    obtain ⟨us1, chs1, h1, h2, h3⟩ := scalarChar_units ha
    obtain ⟨us2, chs2, h4, h5, h6⟩ := ih
    refine ⟨us1 ++ us2, chs1 ++ chs2, by simp [h1, h4], strUnitsOK_append h2 h5, ?_⟩
    simp only [List.map_append, List.flatten_append, h3, h6, enc_append]

theorem chain_of_ok {F : List UInt8 → Prop} :
    ∀ (us : List (List UInt8 × Array UInt8)), StrUnitsOK us → Chain stringChar F us
  | [], _ => trivial
  | (u, v) :: us, h => by
    obtain ⟨hne, hacc⟩ := h (u, v) List.mem_cons_self
    exact ⟨hne, hacc _, chain_of_ok us (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- `stringChar` refuses the closing quote. -/
theorem rej_stringChar_quote {F : List UInt8 → Prop}
    (hF : ∀ r, F r → ∀ x ∈ r.head?, x = 0x22) : Rej stringChar F := by
  unfold stringChar
  refine rej_orElse (rej_map (rej_satisfy fun r hr x hx => by rw [hF r hr x hx]; decide))
    (rej_cast _ (rej_bind_left (rej_bind_left (rej_bytes1 _ _ ?_))))
  intro r hr x hx
  rw [hF r hr x hx]; decide

/-- **Every `string` of the limited grammar is accepted by `jsonString`**,
whatever follows it. -/
theorem acc_jsonString {t : Text} (h : JStringWithin t) (F : List UInt8 → Prop) :
    Acc jsonString (enc t) F (fun _ => True) := by
  obtain ⟨cs, hcs, rfl⟩ := h
  obtain ⟨us, chs, hflat, hok, hout⟩ := star_units hcs
  have hbytes : enc ('"' :: (cs ++ ['"']))
      = ("\"".toUTF8.data.toList ++ us.flatMap (·.1)) ++ ("\"".toUTF8.data.toList ++ []) := by
    rw [hflat]; simp [enc]; rfl
  rw [hbytes]
  unfold jsonString
  refine acc_cast _ (acc_bind (acc_seqRight (acc_bytes1 _ _)
    (acc_many (F := Then ("\"".toUTF8.data.toList ++ []) F) ?_ us (chain_of_ok us hok))) ?_)
  · refine rej_stringChar_quote ?_
    rintro r ⟨r', rfl, _⟩ x hx
    rw [show "\"".toUTF8.data.toList = [0x22] by decide] at hx
    simp at hx; exact hx.symm
  · intro parts hparts
    refine acc_seqRight (acc_bytes1 _ _) ?_
    have hfold : parts.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)
        = ((us.map (·.2.toList)).flatten).toArray := by
      have := foldl_append_eq_flatten parts.toList
      rw [Array.toArray_toList] at this
      rw [this, hparts]
      simp [Function.comp_def]
    have hdec : String.fromUTF8? (ByteArray.mk (parts.foldl (fun acc a => acc ++ a) (#[] : Array UInt8)))
        = some (String.ofList chs) := by
      rw [hfold, hout]
      have : (ByteArray.mk (enc chs).toArray) = (String.ofList chs).toUTF8 := by
        rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
        apply ByteArray.ext
        simp [List.utf8Encode, enc]
      rw [this, fromUTF8?_toUTF8]
    simp only []
    rw [hdec]
    exact acc_pure trivial

/-! ## Numbers (§6)

`number` is greedy (`takeWhile isDigit`), so it is accepted only before a byte
that cannot continue a number: `NotNum`. In the grammar a number is followed by
`ws`, `,`, `]`, `}` or the end of the text — never by a digit, `.`, `e` or `E`. -/

/-- The next byte, if any, does not continue a number. -/
def NotNum (r : List UInt8) : Prop :=
  ∀ x ∈ r.head?, isDigit x = false ∧ x ≠ 0x2E ∧ x ≠ 0x65 ∧ x ≠ 0x45

theorem digit_ascii {c : Char} (h : Digit c) : c.toNat < 0x80 := by
  unfold Digit Range at h; omega

theorem digit_byte {c : Char} (h : Digit c) : isDigit (UInt8.ofNat c.toNat) = true := by
  unfold Digit Range at h
  have : ∀ n, n < 58 → 48 ≤ n → isDigit (UInt8.ofNat n) = true := by decide
  exact this _ (by omega) h.1

theorem digit19_byte {c : Char} (h : Range 0x31 0x39 c) :
    isDigit1to9 (UInt8.ofNat c.toNat) = true ∧ UInt8.ofNat c.toNat ≠ 0x30 := by
  unfold Range at h
  have : ∀ n, n < 58 → 49 ≤ n → isDigit1to9 (UInt8.ofNat n) = true ∧ UInt8.ofNat n ≠ 0x30 := by
    decide
  exact this _ (by omega) h.1

/-- The bytes of a digit string: one per digit, each `isDigit`. -/
theorem enc_digits {ds : Text} (h : Digits ds) :
    enc ds = ds.map (fun c => UInt8.ofNat c.toNat) ∧ ∀ x ∈ enc ds, isDigit x = true := by
  induction ds with
  | nil => exact ⟨rfl, by simp⟩
  | cons c t ih =>
    have hc := h c List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp [enc_ascii (digit_ascii hc), h1], ?_⟩
    intro x hx
    simp only [enc_cons, enc_ascii (digit_ascii hc), List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact digit_byte hc
    · exact h2 x hx

theorem digitsToNat_enc {ds : Text} (h : Digits ds) {ba : ByteArray} (hb : ba.data.toList = enc ds) :
    digitsToNat ba.data = digitsValue ds := by
  unfold digitsToNat digitsValue
  rw [← Array.foldl_toList, hb, (enc_digits h).1, List.foldl_map]
  have : ∀ (l : Text), Digits l → ∀ n,
      List.foldl (fun acc c => acc * 10 + digitVal (UInt8.ofNat c.toNat)) n l
        = List.foldl (fun n c => 10 * n + (c.toNat - 0x30)) n l := by
    intro l hl
    induction l with
    | nil => intro n; rfl
    | cons c t ih =>
      intro n
      have hc := hl c List.mem_cons_self
      unfold Digit Range at hc
      simp only [List.foldl_cons]
      rw [digitVal_ofNat hc.1 hc.2, Nat.mul_comm]
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
  exact this ds h 0

/-- A text's first byte, when the text begins with an ASCII character. -/
theorem enc_head_ascii {c : Char} {t : Text} (r : List UInt8) (h : c.toNat < 0x80) :
    (enc (c :: t) ++ r).head? = some (UInt8.ofNat c.toNat) := by
  simp [enc_ascii h]

theorem acc_intPart {i : Text} (hi : IntPart i) {F : List UInt8 → Prop}
    (hF : ∀ r, F r → ∀ x ∈ r.head?, isDigit x = false) :
    Acc intDigits (enc i) F (fun _ => True) := by
  unfold intDigits
  rcases hi with rfl | ⟨d, ds, hd, hds, rfl⟩
  · exact acc_orElse_left (acc_map' (acc_congr (by decide) (acc_satisfy (x := 0x30) (by decide) trivial)))
  · obtain ⟨h19, hne⟩ := digit19_byte hd
    have hdascii : d.toNat < 0x80 := by unfold Range at hd; omega
    have hbytes : enc (d :: ds) = [UInt8.ofNat d.toNat] ++ enc ds := by simp [enc_ascii hdascii]
    rw [hbytes]
    refine acc_orElse_right ?_ ?_
    · refine rej_map (rej_satisfy ?_)
      rintro r ⟨r', rfl, _⟩ x hx
      simp at hx; subst hx; simpa using hne
    · refine acc_cast _ (acc_bind (acc_satisfy h19 rfl) fun _ _ => ?_)
      refine acc_map' (acc_mono (acc_takeWhile isDigit _ (enc_digits hds).2) hF (fun _ _ => trivial))

theorem acc_frac {f : Text} (hf : Frac f) {F : List UInt8 → Prop}
    (hF : ∀ r, F r → ∀ x ∈ r.head?, isDigit x = false) :
    Acc (Parser.satisfy (· == 0x2E) "'.'" *>>
        Parser.takeWhile1 isDigit "digit after '.'") (enc f) F (fun _ => True) := by
  obtain ⟨ds, ⟨hne, hds⟩, rfl⟩ := hf
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hb := (enc_digits hds)
  have hbytes : enc ('.' :: d :: ds') = [0x2E] ++ (UInt8.ofNat d.toNat :: enc ds') := by
    have hd := hds d List.mem_cons_self
    simp [enc_ascii (digit_ascii hd)]; rfl
  rw [hbytes]
  refine acc_seqRight (Qp := fun _ => True) (acc_satisfy (x := 0x2E) (by decide) trivial) ?_
  refine acc_mono (acc_takeWhile1 isDigit _ _ _ ?_) hF (fun _ _ => trivial)
  intro y hy
  apply hb.2
  have hd := hds d List.mem_cons_self
  simpa [enc_ascii (digit_ascii hd)] using hy

/-- What the exponent parser returns, under the limit: the digits, at most
four of them, denoting less than `maxExponent`. -/
def ExpOk (ex : Option (Option UInt8 × ByteArray)) : Prop :=
  ∀ s ba, ex = some (s, ba) → ba.size ≤ 4 ∧ digitsToNat ba.data < maxExponent

theorem acc_exp {x : Text} (hx : ExpWithin x) {F : List UInt8 → Prop}
    (hF : ∀ r, F r → ∀ y ∈ r.head?, isDigit y = false) :
    Acc (Parser.satisfy (fun b => b == 0x65 || b == 0x45) "'e'" *>>
        Parser.optional (Parser.satisfy (fun b => b == 0x2B || b == 0x2D) "sign") >>== fun sign =>
        ((fun ds => (sign, ds)) <$$> Parser.takeWhile1 isDigit "digit in exponent"))
      (enc x) F (fun r => ExpOk (some r)) := by
  obtain ⟨e, sign, ds, ⟨he, hsign, hne, hds⟩, hlen, hval, rfl⟩ := hx
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd := hds d List.mem_cons_self
  have hdb := enc_digits hds
  have hebyte : ∃ eb, enc [e] = [eb] ∧ (eb == 0x65 || eb == 0x45) = true := by
    rcases he with rfl | rfl
    · exact ⟨0x65, by decide, by decide⟩
    · exact ⟨0x45, by decide, by decide⟩
  obtain ⟨eb, hencE, heb⟩ := hebyte
  have hbytes : enc (e :: (sign ++ d :: ds')) = (enc [e] ++ enc sign) ++ (UInt8.ofNat d.toNat :: enc ds') := by
    simp only [enc_cons, enc_append, enc_ascii (digit_ascii hd)]
    simp [enc]
  rw [hbytes, hencE]
  have hdigs : ∀ y ∈ UInt8.ofNat d.toNat :: enc ds', isDigit y = true := by
    intro y hy
    apply hdb.2
    simpa [enc_ascii (digit_ascii hd)] using hy
  -- The sign: absent before a digit, or one of `+`/`-`.
  have hsignAcc : Acc (Parser.optional (Parser.satisfy (fun b => b == 0x2B || b == 0x2D) "sign"))
      (enc sign) (Then (UInt8.ofNat d.toNat :: enc ds') F) (fun _ => True) := by
    rcases hsign with rfl | rfl | rfl
    · refine acc_mono (acc_optional_none (rej_satisfy ?_)) (fun _ h => h) (fun _ _ => trivial)
      rintro r ⟨r', rfl, _⟩ y hy
      simp at hy; subst hy
      have := digit_byte hd
      revert this
      generalize UInt8.ofNat d.toNat = z
      intro hz
      cases h1 : (z == 0x2B) <;> cases h2 : (z == 0x2D) <;> simp_all <;> revert hz <;> decide
    · exact acc_mono (acc_optional_some (acc_congr (by decide) (acc_satisfy (Q := fun _ => True) (x := 0x2D) (by decide) trivial)))
        (fun _ h => h) (fun _ _ => trivial)
    · exact acc_mono (acc_optional_some (acc_congr (by decide) (acc_satisfy (Q := fun _ => True) (x := 0x2B) (by decide) trivial)))
        (fun _ h => h) (fun _ _ => trivial)
  refine acc_bind (acc_seqRight (Qp := fun _ => True) (acc_satisfy heb trivial) hsignAcc) fun sv _ => ?_
  refine acc_mono (acc_map (acc_takeWhile1 isDigit _ _ _ hdigs)) hF ?_
  rintro _ ⟨ba, hba, rfl⟩ s' ba' heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨-, rfl⟩ := heq
  refine ⟨?_, ?_⟩
  · have := congrArg List.length hba
    simp only [Array.length_toList, ByteArray.size_data, List.length_cons] at this
    have hl : (enc ds').length = ds'.length := by rw [(enc_digits (fun c hc => hds c (List.mem_cons_of_mem _ hc))).1]; simp
    simp only [List.length_cons] at hlen
    omega
  · have : ba.data.toList = enc (d :: ds') := by
      rw [hba]; simp [enc_ascii (digit_ascii hd)]
    rw [digitsToNat_enc hds this]; exact hval

theorem notNum_digit {r : List UInt8} (h : NotNum r) : ∀ x ∈ r.head?, isDigit x = false :=
  fun x hx => (h x hx).1

/-- The first byte of `enc i ++ r` for an `int`: a digit. -/
theorem intPart_head {i : Text} (hi : IntPart i) (r : List UInt8) :
    ∃ x, (enc i ++ r).head? = some x ∧ isDigit x = true := by
  rcases hi with rfl | ⟨d, ds, hd, _, rfl⟩
  · exact ⟨0x30, by simp [enc_ascii (show '0'.toNat < 0x80 by decide)], by decide⟩
  · have hda : d.toNat < 0x80 := by unfold Range at hd; omega
    exact ⟨_, enc_head_ascii r hda,
      isDigit_of_isDigit1to9 (digit19_byte hd).1⟩

theorem frac_head {f : Text} (hf : Frac f) (r : List UInt8) : (enc f ++ r).head? = some 0x2E := by
  obtain ⟨ds, _, rfl⟩ := hf
  rw [enc_head_ascii r (by decide)]; rfl

theorem exp_head {x : Text} (hx : ExpWithin x) (r : List UInt8) :
    ∃ y, (enc x ++ r).head? = some y ∧ (y = 0x65 ∨ y = 0x45) := by
  obtain ⟨e, _, _, ⟨he, _⟩, _, _, rfl⟩ := hx
  rcases he with rfl | rfl
  · exact ⟨_, enc_head_ascii r (by decide), Or.inl rfl⟩
  · exact ⟨_, enc_head_ascii r (by decide), Or.inr rfl⟩

/-- **Every `number` of the limited grammar is accepted by `number`**, before
any byte that cannot continue it. -/
theorem acc_number {t : Text} (ht : NumberWithin t) : Acc number (enc t) NotNum (fun _ => True) := by
  obtain ⟨m, i, f, x, hm, hi, hf, hx, rfl⟩ := ht
  have hbytes : enc (m ++ i ++ f ++ x) = enc m ++ (enc i ++ (enc f ++ (enc x ++ []))) := by
    simp [List.append_assoc]
  rw [hbytes]
  unfold number
  refine acc_cast _ (acc_bind (Qp := fun _ => True) ?_ fun neg _ => ?_)
  · -- `[ minus ]`
    rcases hm with rfl | rfl
    · refine acc_mono (acc_optional_none (rej_satisfy ?_)) (fun _ h => h) (fun _ _ => trivial)
      rintro r ⟨r', rfl, _⟩ y hy
      simp only [List.append_assoc, List.append_nil] at hy
      obtain ⟨z, hz, hzd⟩ := intPart_head hi (enc f ++ (enc x ++ r'))
      rw [hz] at hy; simp at hy; subst hy
      cases h : (z == 0x2D)
      · rfl
      · simp at h; subst h; revert hzd; decide
    · exact acc_mono (acc_optional_some (acc_congr (by decide)
        (acc_satisfy (Q := fun _ => True) (x := 0x2D) (by decide) trivial)))
        (fun _ h => h) (fun _ _ => trivial)
  refine acc_bind (Qp := fun _ => True) (acc_intPart hi ?_) fun intPart _ => ?_
  · -- after `int`: `.`, `e`/`E`, or a byte that is no digit
    rintro r ⟨r', rfl, hr'⟩ y hy
    simp only [List.append_assoc, List.append_nil] at hy
    rcases hf with rfl | hf
    · rcases hx with rfl | hx
      · simp at hy; exact (hr' y hy).1
      · obtain ⟨z, hz, hze⟩ := exp_head hx r'
        try simp only [enc_nil, List.nil_append] at hy
        rw [hz] at hy; simp at hy; subst hy
        rcases hze with rfl | rfl <;> decide
    · have := frac_head hf (enc x ++ r')
      rw [this] at hy; simp at hy; subst hy; decide
  refine acc_bind (Qp := fun _ => True) ?_ fun frac _ => ?_
  · -- `[ frac ]`
    rcases hf with rfl | hf
    · refine acc_mono (acc_optional_none (rej_cast _ (rej_bind_left (rej_satisfy ?_))))
        (fun _ h => h) (fun _ _ => trivial)
      rintro r ⟨r', rfl, hr'⟩ y hy
      simp only [List.append_nil] at hy
      rcases hx with rfl | hx
      · simp at hy; have := (hr' y hy).2.1; simpa using this
      · obtain ⟨z, hz, hze⟩ := exp_head hx r'
        try simp only [enc_nil, List.nil_append] at hy
        rw [hz] at hy; simp at hy; subst hy
        rcases hze with rfl | rfl <;> decide
    · refine acc_mono (acc_optional_some (acc_cast _ (acc_frac hf ?_))) (fun _ h => h) (fun _ _ => trivial)
      rintro r ⟨r', rfl, hr'⟩ y hy
      simp only [List.append_nil] at hy
      rcases hx with rfl | hx
      · simp at hy; exact (hr' y hy).1
      · obtain ⟨z, hz, hze⟩ := exp_head hx r'
        try simp only [enc_nil, List.nil_append] at hy
        rw [hz] at hy; simp at hy; subst hy
        rcases hze with rfl | rfl <;> decide
  refine acc_bind (Qp := ExpOk) ?_ fun ex hex => ?_
  · -- `[ exp ]`
    rcases hx with rfl | hx
    · refine acc_mono (acc_optional_none (rej_cast _ (rej_bind_left (rej_bind_left (rej_satisfy ?_)))))
        (fun _ h => h) ?_
      · rintro r ⟨r', rfl, hr'⟩ y hy
        try simp only [List.append_assoc, List.append_nil, List.nil_append, enc_nil] at hy
        try simp at hy
        obtain ⟨-, -, h1, h2⟩ := hr' y hy
        simp [h1, h2]
      · rintro _ rfl s ba h; cases h
    · refine acc_mono (acc_optional_some (acc_cast _ (acc_exp hx ?_))) (fun _ h => h) ?_
      · rintro r ⟨r', rfl, hr'⟩ y hy
        try simp only [List.append_assoc, List.append_nil, List.nil_append, enc_nil] at hy
        try simp at hy
        exact (hr' y hy).1
      · rintro _ ⟨v, rfl, hv⟩; exact hv
  · -- the assembly: under the limit no `fail` is reached
    cases ex with
    | none => exact acc_pure (Q := fun _ => True) trivial
    | some p =>
      obtain ⟨s', ba⟩ := p
      obtain ⟨h4, hlt⟩ := hex s' ba rfl
      simp only []
      rw [ite_eq_right (by omega)]
      rw [ite_eq_right (by omega)]
      repeat' split
      all_goals exact acc_pure (Q := fun _ => True) trivial

/-! ## Whitespace, and what may follow a value -/

theorem wsChar_byte {c : Char} (h : WsChar c) :
    c.toNat < 0x80 ∧ isWs (UInt8.ofNat c.toNat) = true := by
  unfold WsChar at h
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem enc_ws {w : Text} (h : Ws w) : ∀ x ∈ enc w, isWs x = true := by
  induction w with
  | nil => simp
  | cons c t ih =>
    have hc := wsChar_byte (h c List.mem_cons_self)
    intro x hx
    simp only [enc_cons, enc_ascii hc.1, List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hc.2
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

theorem ws_append {a b : Text} (ha : Ws a) (hb : Ws b) : Ws (a ++ b) := by
  intro c hc; rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem ws_nil : Ws [] := fun _ h => absurd h (by simp)

/-- A byte that may follow a value: whitespace, `,`, `]` or `}`. -/
def StopByte (x : UInt8) : Prop := isWs x = true ∨ x = 0x2C ∨ x = 0x5D ∨ x = 0x7D

/-- What may follow a value: a `StopByte`, or nothing. -/
def Stop (r : List UInt8) : Prop := ∀ x ∈ r.head?, StopByte x

theorem isWs_cases {x : UInt8} (h : isWs x = true) : x = 0x20 ∨ x = 0x09 ∨ x = 0x0A ∨ x = 0x0D := by
  simp only [isWs, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> simp [h]

theorem notNum_of_stop {r : List UInt8} (h : Stop r) : NotNum r := by
  intro x hx
  rcases h x hx with hw | rfl | rfl | rfl
  · rcases isWs_cases hw with rfl | rfl | rfl | rfl <;> decide
  all_goals decide

/-- A container element's core starts with an ASCII character that is not
whitespace and not one of `,` `]` `}` — so the `ws` before it stops there, and
the closing-bracket alternative refuses it. -/
def StartOK (c : Text) : Prop :=
  ∃ ch rest, c = ch :: rest ∧ ch.toNat < 0x80 ∧ ¬ WsChar ch ∧ ch ≠ ',' ∧ ch ≠ ']' ∧ ch ≠ '}'

theorem ascii_byte_facts : ∀ n, n < 128 →
    (isWs (UInt8.ofNat n) = true ↔ (n = 0x20 ∨ n = 0x09 ∨ n = 0x0A ∨ n = 0x0D)) ∧
    (UInt8.ofNat n = 0x2C ↔ n = 0x2C) ∧ (UInt8.ofNat n = 0x5D ↔ n = 0x5D) ∧
    (UInt8.ofNat n = 0x7D ↔ n = 0x7D) := by
  decide

theorem startOK_head {c : Text} (h : StartOK c) :
    ∃ x, (∀ r, (enc c ++ r).head? = some x) ∧ isWs x = false ∧ x ≠ 0x2C ∧ x ≠ 0x5D ∧ x ≠ 0x7D := by
  obtain ⟨ch, rest, rfl, ha, hws, h1, h2, h3⟩ := h
  have hf := ascii_byte_facts ch.toNat ha
  have e1 : ','.toNat = 0x2C := rfl
  have e2 : ']'.toNat = 0x5D := rfl
  have e3 : '}'.toNat = 0x7D := rfl
  refine ⟨UInt8.ofNat ch.toNat, fun r => enc_head_ascii r ha, ?_, ?_, ?_, ?_⟩
  · cases hw : isWs (UInt8.ofNat ch.toNat)
    · rfl
    · exact absurd (by unfold WsChar; exact hf.1.mp hw) hws
  · intro he; exact h1 (Char.ext (UInt32.toNat_inj.mp (by
      show ch.toNat = _; rw [hf.2.1.mp he]; rfl)))
  · intro he; exact h2 (Char.ext (UInt32.toNat_inj.mp (by
      show ch.toNat = _; rw [hf.2.2.1.mp he]; rfl)))
  · intro he; exact h3 (Char.ext (UInt32.toNat_inj.mp (by
      show ch.toNat = _; rw [hf.2.2.2.mp he]; rfl)))

theorem wsFollow_startOK {c : Text} (h : StartOK c) (r : List UInt8) : WsFollow (enc c ++ r) := by
  obtain ⟨x, hx, hws, _⟩ := startOK_head h
  intro y hy; rw [hx r] at hy; simp at hy; subst hy; exact hws

/-- An element text in normal form for `P`: whitespace, a core `P` accepts
before any `Stop` byte, whitespace. -/
def NF {α : Type} {b : Bool} (P : Parser b α) (v : Text) : Prop :=
  ∃ a c z, v = a ++ c ++ z ∧ Ws a ∧ Ws z ∧ StartOK c ∧ Acc P (enc c) Stop (fun _ => True)

/-- The rest of the input is whitespace and then the byte of `cl`. -/
def EndAt (cl : Char) (r : List UInt8) : Prop :=
  ∃ W R, Ws W ∧ r = enc W ++ (enc [cl] ++ R)

theorem wsFollow_byte {x : UInt8} (hx : isWs x = false) (r : List UInt8) : WsFollow (x :: r) := by
  intro y hy; simp at hy; subst hy; exact hx

theorem then_wsFollow {u : List UInt8} {x : UInt8} (hx : isWs x = false) (F : List UInt8 → Prop) :
    ∀ r, Then (x :: u) F r → WsFollow r := by
  rintro r ⟨r', rfl, _⟩; exact wsFollow_byte hx _

theorem enc_comma : enc [','] = ",".toUTF8.data.toList := by decide
theorem enc_colon : enc [':'] = ":".toUTF8.data.toList := by decide

/-- **One `, value` (or `, member`) unit**: the `value-separator`'s whitespace,
the comma, whitespace, and an element core. -/
theorem acc_tail {α : Type} {b : Bool} {P : Parser b α} (h1 : 0 < ",".toUTF8.size)
    {W Y a c : Text} (hW : Ws W) (hY : Ws Y) (ha : Ws a) (hc : StartOK c)
    (hP : Acc P (enc c) Stop (fun _ => True)) :
    Acc (Parser.cast (c₂ := true) rfl
        (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P))
      (enc (W ++ ',' :: (Y ++ a ++ c))) Stop (fun _ => True) := by
  have hbytes : enc (W ++ ',' :: (Y ++ a ++ c))
      = ((enc W ++ ",".toUTF8.data.toList) ++ enc (Y ++ a)) ++ enc c := by
    rw [← enc_comma]; simp [List.append_assoc]
  rw [hbytes]
  refine acc_cast _ (acc_seqRight (acc_seqRight (acc_seqRight
    (acc_mono (acc_ws _ (enc_ws hW)) ?_ (fun _ _ => trivial)) (acc_bytes1 _ _))
    (acc_mono (acc_ws _ (enc_ws (ws_append hY ha))) ?_ (fun _ _ => trivial))) hP)
  · rintro r ⟨r', rfl, _⟩
    rw [show ",".toUTF8.data.toList = [0x2C] by decide]
    exact wsFollow_byte (by decide) _
  · rintro r ⟨r', rfl, _⟩
    exact wsFollow_startOK hc _

/-- The unit refuses the closing bracket: its `ws` eats the whitespace before
it, and the comma is not there. -/
theorem rej_tail {α : Type} {b : Bool} {P : Parser b α} (h1 : 0 < ",".toUTF8.size) {cl : Char}
    (hcl : cl = ']' ∨ cl = '}') :
    Rej (Parser.cast (c₂ := true) rfl
        (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)) (EndAt cl) := by
  have hclb : ∃ y, enc [cl] = [y] ∧ isWs y = false ∧ y ≠ 0x2C := by
    rcases hcl with rfl | rfl
    · exact ⟨0x5D, by decide, by decide, by decide⟩
    · exact ⟨0x7D, by decide, by decide, by decide⟩
  obtain ⟨y, hy, hyws, hyc⟩ := hclb
  refine rej_cast _ (rej_bind_left (rej_bind_left
    (rej_bind_right (Qp := fun _ => True) (G := fun r => ∀ x ∈ r.head?, x = y) ?_ ?_)))
  · rintro c ⟨W, R, hW, hr⟩
    rw [hy] at hr
    obtain ⟨v, c', h1, _, h4⟩ := acc_run (acc_ws _ (enc_ws hW)) hr (wsFollow_byte hyws R)
    refine ⟨v, c', h1, trivial, ?_⟩
    rw [h4]; intro x hx; simp at hx; exact hx.symm
  · intro _ _
    refine rej_bytes1 _ _ ?_
    intro r hr x hx
    rw [hr x hx]
    have : (",".toUTF8)[0]'h1 = 0x2C := by rfl
    rw [this]
    exact hyc

/-! ## Containers (§4, §5)

`parseArray` and `parseObject` have one shape — open bracket, `ws`, then either
the close bracket or an element, `ws`, `many (, element)`, `ws`, close — and so
one lemma (`acc_container`), over the element parser `P` and its unit parser
`T`. The RFC's `*( value-separator element )` is first read into a list of
`Elt`s: each carries the whitespace around its comma and its element's normal
form. -/

/-- One `value-separator element` of a container, in normal form. -/
structure Elt where
  /-- whitespace before the comma -/
  x : Text
  /-- whitespace after the comma, before the element -/
  y : Text
  /-- the element's leading whitespace -/
  a : Text
  /-- the element's core -/
  c : Text
  /-- the element's trailing whitespace -/
  z : Text

/-- The text of an `Elt`. -/
def Elt.text (q : Elt) : Text := q.x ++ ',' :: (q.y ++ q.a ++ q.c ++ q.z)

/-- An `Elt` whose whitespace is whitespace and whose core `P` accepts. -/
def Elt.Good {α : Type} {b : Bool} (P : Parser b α) (q : Elt) : Prop :=
  Ws q.x ∧ Ws q.y ∧ Ws q.a ∧ Ws q.z ∧ StartOK q.c ∧ Acc P (enc q.c) Stop (fun _ => True)

theorem star_elts {α : Type} {b : Bool} {P : Parser b α} {E : Text → Prop}
    (hE : ∀ v, E v → NF P v) {r : Text}
    (h : Star (fun y => ∃ s w, ValueSeparator s ∧ E w ∧ y = s ++ w) r) :
    ∃ l : List Elt, r = (l.map Elt.text).flatten ∧ ∀ q ∈ l, q.Good P := by
  induction h with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons hy _ ih =>
    obtain ⟨s, w, ⟨x, y, hx, hyw, rfl⟩, hw, rfl⟩ := hy
    obtain ⟨a, c, z, rfl, ha, hz, hc, hP⟩ := hE w hw
    obtain ⟨l, rfl, hl⟩ := ih
    refine ⟨⟨x, y, a, c, z⟩ :: l, by simp [Elt.text], ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hx, hyw, ha, hz, hc, hP⟩
    · exact hl q hq

/-- The `many` units of a list of `Elt`s, the first one's leading whitespace
being `prev`: each unit runs from the whitespace before a comma to the end of
the element's core. -/
def units (prev : Text) : List Elt → List Text
  | [] => []
  | q :: l => (prev ++ q.x ++ ',' :: (q.y ++ q.a ++ q.c)) :: units q.z l

/-- The whitespace left after the last unit. -/
def lastZ (prev : Text) : List Elt → Text
  | [] => prev
  | q :: l => lastZ q.z l

theorem flat_units (prev : Text) :
    ∀ l : List Elt, prev ++ (l.map Elt.text).flatten = (units prev l).flatten ++ lastZ prev l
  | [] => by simp [units, lastZ]
  | q :: l => by
    have := flat_units q.z l
    simp only [List.map_cons, List.flatten_cons, units, lastZ, Elt.text] at this ⊢
    simp only [List.append_assoc, List.cons_append] at this ⊢
    rw [this]

theorem lastZ_ws {α : Type} {b : Bool} {P : Parser b α} {prev : Text} (hp : Ws prev) :
    ∀ l : List Elt, (∀ q ∈ l, q.Good P) → Ws (lastZ prev l)
  | [] => fun _ => hp
  | q :: l => fun h => lastZ_ws (h q List.mem_cons_self).2.2.2.1 l
      (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

theorem stop_ws_comma {W t : Text} (hW : Ws W) (r : List UInt8) : Stop (enc (W ++ ',' :: t) ++ r) := by
  cases W with
  | nil =>
    intro x hx
    rw [List.nil_append, enc_head_ascii r (by decide)] at hx
    simp at hx; subst hx; right; left; rfl
  | cons w W' =>
    have hw := wsChar_byte (hW w List.mem_cons_self)
    intro x hx
    rw [List.cons_append, enc_head_ascii r hw.1] at hx
    simp at hx; subst hx; left; exact hw.2

theorem stop_of_endAt {cl : Char} (hcl : cl = ']' ∨ cl = '}') {r : List UInt8} (h : EndAt cl r) :
    Stop r := by
  obtain ⟨W, R, hW, rfl⟩ := h
  cases W with
  | nil =>
    intro x hx
    rcases hcl with rfl | rfl
    · rw [enc_nil, List.nil_append, show enc [']'] = [0x5D] by decide] at hx
      simp at hx; subst hx
      right; right; left; rfl
    · rw [enc_nil, List.nil_append, show enc ['}'] = [0x7D] by decide] at hx
      simp at hx; subst hx
      right; right; right; rfl
  | cons w W' =>
    have hw := wsChar_byte (hW w List.mem_cons_self)
    intro x hx
    rw [enc_cons, enc_ascii hw.1] at hx
    simp at hx; subst hx; left; exact hw.2

theorem chain_units {α : Type} {b : Bool} {P : Parser b α} (h1 : 0 < ",".toUTF8.size)
    {cl : Char} (hcl : cl = ']' ∨ cl = '}') :
    ∀ (l : List Elt) (prev : Text), Ws prev → (∀ q ∈ l, q.Good P) →
      ChainT (Parser.cast (c₂ := true) rfl
          (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)) (EndAt cl)
        ((units prev l).map enc)
  | [], _, _, _ => trivial
  | q :: l, prev, hp, h => by
    obtain ⟨hx, hy, ha, hz, hc, hP⟩ := h q List.mem_cons_self
    have hl : ∀ q' ∈ l, q'.Good P := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨by simp [enc], ?_, chain_units h1 hcl l q.z hz hl⟩
    have := acc_tail (P := P) h1 (ws_append hp hx) hy ha hc hP
    refine acc_mono this ?_ (fun _ _ => trivial)
    rintro r ⟨r', rfl, hr'⟩
    cases l with
    | nil => simpa [units] using stop_of_endAt hcl hr'
    | cons q' l' =>
      simp only [units, List.map_cons, List.flatten_cons, List.append_assoc]
      have := stop_ws_comma (W := q.z ++ q'.x) (t := q'.y ++ q'.a ++ q'.c)
        (ws_append hz (hl q' List.mem_cons_self).1) (((units q'.z l').map enc).flatten ++ r')
      simpa [List.append_assoc] using this

theorem enc_flatten (us : List Text) : enc us.flatten = (us.map enc).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [ih]

/-- After the first element: `ws`, the `many` loop over `us`, `ws`, the closing
bracket. `W1` is what the first `ws` eats — everything up to the first unit's
comma, or up to the bracket when there are no units. -/
theorem acc_after {α β : Type} {T : Parser true α} {cl : ByteArray} (hcl0 : 0 < cl.size)
    {clc : Char} (hclb : cl.data.toList = enc [clc]) (hcl : clc = ']' ∨ clc = '}')
    (hTrej : Rej T (EndAt clc)) (k : Array α → β)
    {W1 W2 : Text} (hW1 : Ws W1) (hW2 : Ws W2) (us : List Text) (hch : ChainT T (EndAt clc) (us.map enc))
    (hfollow : ∀ R, WsFollow (enc (us.flatten ++ W2 ++ [clc]) ++ R)) (F : List UInt8 → Prop) :
    Acc ((ws.seqRight T.many).bind fun rest =>
        (ws.seqRight (Parser.bytes1 cl hcl0).weaken).bind fun _ => Parser.pure (k rest))
      (enc (W1 ++ us.flatten ++ W2 ++ [clc])) F (fun _ => True) := by
  have hclbyte : ∃ y, enc [clc] = [y] ∧ isWs y = false := by
    rcases hcl with rfl | rfl
    · exact ⟨0x5D, by decide, by decide⟩
    · exact ⟨0x7D, by decide, by decide⟩
  obtain ⟨y, hy, hyws⟩ := hclbyte
  have hbytes : enc (W1 ++ us.flatten ++ W2 ++ [clc])
      = (enc W1 ++ (us.map enc).flatten) ++ ((enc W2 ++ cl.data.toList) ++ []) := by
    rw [hclb]; simp [enc_flatten, List.append_assoc]
  rw [hbytes]
  refine acc_bind (acc_seqRight (acc_mono (acc_ws _ (enc_ws hW1)) ?_ (fun _ _ => trivial))
    (acc_mono (acc_manyT hTrej _ hch) ?_ (fun _ _ => trivial))) fun _ _ => ?_
  · rintro r ⟨r', rfl, R, rfl, _⟩
    have := hfollow R
    simpa [enc_flatten, List.append_assoc, hclb] using this
  · rintro r ⟨r', rfl, _⟩
    exact ⟨W2, r', hW2, by rw [hclb]; simp⟩
  · refine acc_bind (acc_seqRight (acc_mono (acc_ws _ (enc_ws hW2)) ?_ (fun _ _ => trivial))
      (acc_weaken (acc_bytes1 _ _))) fun _ _ => acc_pure trivial
    rintro r ⟨r', rfl, _⟩
    rw [hclb, hy]; exact wsFollow_byte hyws _

/-- **The container lemma**: `begin [ element *( , element ) ] end`, for the
shape `parseArray` and `parseObject` share. -/
theorem acc_container {α β : Type} {b : Bool} (P : Parser b α) (h1 : 0 < ",".toUTF8.size)
    {op cl : ByteArray} (hop : 0 < op.size) (hcl0 : 0 < cl.size) {opc clc : Char}
    (hopb : op.data.toList = enc [opc]) (hclb : cl.data.toList = enc [clc])
    (hcl : clc = ']' ∨ clc = '}') (empty : β) (g : α → Array α → β)
    {E : Text → Prop} (hE : ∀ v, E v → NF P v)
    {w2 es w3 : Text} (hw2 : Ws w2) (hw3 : Ws w3)
    (hes : Opt (fun x => ∃ v r, E v ∧
      Star (fun y => ∃ s w, ValueSeparator s ∧ E w ∧ y = s ++ w) r ∧ x = v ++ r) es)
    (F : List UInt8 → Prop) :
    Acc (Parser.weaken
      (((Parser.bytes1 op hop).seqRight ws).seqRight
        ((((Parser.bytes1 cl hcl0).weaken).bind fun _ => Parser.pure empty).orElse
          (P.bind fun first =>
            (ws.seqRight (Parser.cast (c₂ := true) rfl
              (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)).many).bind
            fun rest =>
              (ws.seqRight (Parser.bytes1 cl hcl0).weaken).bind fun _ =>
                Parser.pure (g first rest)))))
      (enc (opc :: (w2 ++ es ++ w3 ++ [clc]))) F (fun _ => True) := by
  have hclbyte : ∃ y, enc [clc] = [y] ∧ isWs y = false ∧ y ≠ 0x2C := by
    rcases hcl with rfl | rfl
    · exact ⟨0x5D, by decide, by decide, by decide⟩
    · exact ⟨0x7D, by decide, by decide, by decide⟩
  obtain ⟨y, hy, hyws, _⟩ := hclbyte
  have hTrej := rej_tail (P := P) h1 hcl
  rcases hes with rfl | ⟨v, r, hv, hr, rfl⟩
  · -- `begin end`
    have hbytes : enc (opc :: (w2 ++ [] ++ w3 ++ [clc]))
        = (op.data.toList ++ enc (w2 ++ w3)) ++ (cl.data.toList ++ []) := by
      rw [hopb, hclb]; simp [List.append_assoc]
    rw [hbytes]
    refine acc_weaken (acc_seqRight (acc_seqRight (acc_bytes1 _ _)
      (acc_mono (acc_ws _ (enc_ws (ws_append hw2 hw3))) ?_ (fun _ _ => trivial)))
      (acc_orElse_left (acc_bind (acc_weaken (acc_bytes1 _ _)) fun _ _ => acc_pure trivial)))
    rintro r ⟨r', rfl, _⟩
    rw [hclb, hy]; exact wsFollow_byte hyws _
  · obtain ⟨a0, c0, z0, rfl, ha0, hz0, hc0, hP0⟩ := hE v hv
    obtain ⟨l, rfl, hl⟩ := star_elts hE hr
    -- what the first `ws` after the first element eats, the units, the trailing whitespace
    obtain ⟨W1, us, W2, htext, hW1, hW2, hch, hstop, hfollow⟩ : ∃ (W1 : Text) (us : List Text) (W2 : Text),
        z0 ++ (l.map Elt.text).flatten ++ w3 = W1 ++ us.flatten ++ W2 ∧ Ws W1 ∧ Ws W2 ∧
        ChainT (Parser.cast (c₂ := true) rfl
          (((ws.seqRight (Parser.bytes1 ",".toUTF8 h1)).seqRight ws).seqRight P)) (EndAt clc)
          (us.map enc) ∧
        (∀ R, Stop (enc (W1 ++ us.flatten ++ W2 ++ [clc]) ++ R)) ∧
        (∀ R, WsFollow (enc (us.flatten ++ W2 ++ [clc]) ++ R)) := by
      cases l with
      | nil =>
        refine ⟨z0 ++ w3, [], [], by simp, ws_append hz0 hw3, ws_nil, trivial, ?_, ?_⟩
        · intro R
          exact stop_of_endAt hcl ⟨z0 ++ w3, R, ws_append hz0 hw3, by simp⟩
        · intro R; simp [hy]; exact wsFollow_byte hyws _
      | cons q l' =>
        have hq := hl q List.mem_cons_self
        have hl' : ∀ q' ∈ l', q'.Good P := fun q' h => hl q' (List.mem_cons_of_mem _ h)
        let q0 : Elt := { q with x := [] }
        have hq0 : ∀ q' ∈ q0 :: l', q'.Good P := by
          intro q' h
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨ws_nil, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
          · exact hl' q' h
        refine ⟨z0 ++ q.x, units [] (q0 :: l'), lastZ q.z l' ++ w3, ?_, ws_append hz0 hq.1,
          ws_append (lastZ_ws hq.2.2.2.1 l' hl') hw3, chain_units h1 hcl _ [] ws_nil hq0, ?_, ?_⟩
        · have h := flat_units q.z l'
          simp only [units, q0, Elt.text, List.map_cons, List.flatten_cons, List.append_assoc,
            List.cons_append, List.nil_append]
          rw [← List.append_assoc (units q.z l').flatten, ← h]
          simp only [List.append_assoc]
        · intro R
          have := stop_ws_comma (W := z0 ++ q.x) (t := q.y ++ q.a ++ q.c ++
            ((units q.z l').flatten ++ (lastZ q.z l' ++ w3 ++ [clc]))) (ws_append hz0 hq.1) R
          simpa [units, q0, List.append_assoc] using this
        · intro R
          simp only [units, q0, List.nil_append, List.flatten_cons, List.cons_append, enc_cons]
          rw [enc_ascii (by decide)]
          exact wsFollow_byte (by decide) _
    have hbytes : enc (opc :: (w2 ++ (a0 ++ c0 ++ z0 ++ (l.map Elt.text).flatten) ++ w3 ++ [clc]))
        = (op.data.toList ++ enc (w2 ++ a0)) ++ (enc c0 ++ enc (W1 ++ us.flatten ++ W2 ++ [clc])) := by
      have : w2 ++ (a0 ++ c0 ++ z0 ++ (l.map Elt.text).flatten) ++ w3 ++ [clc]
          = (w2 ++ a0) ++ (c0 ++ ((z0 ++ (l.map Elt.text).flatten ++ w3) ++ [clc])) := by
        simp [List.append_assoc]
      rw [this, htext, hopb]
      simp [List.append_assoc]
    rw [hbytes]
    obtain ⟨x0, hx0, hx0ws, _, hx0r, hx0b⟩ := startOK_head hc0
    refine acc_weaken (acc_seqRight (acc_seqRight (acc_bytes1 _ _)
      (acc_mono (acc_ws _ (enc_ws (ws_append hw2 ha0))) ?_ (fun _ _ => trivial)))
      (acc_orElse_right ?_ (acc_bind (acc_mono hP0 ?_ (fun _ _ => trivial)) fun first _ =>
        acc_after hcl0 hclb hcl hTrej _ hW1 hW2 us hch hfollow F)))
    · rintro r ⟨r', rfl, _⟩
      rw [List.append_assoc]
      exact wsFollow_startOK hc0 _
    · refine rej_bind_left (rej_weaken (rej_bytes1 _ _ ?_))
      rintro r ⟨r', rfl, _⟩ x hx
      rw [List.append_assoc, hx0 _] at hx; simp at hx; subst hx
      have : cl[0]'hcl0 = y := by
        have h2 : cl.data.toList = [y] := by rw [hclb, hy]
        have : cl.data.toList[0]'(by rw [h2]; simp) = y := by simp [h2]
        simpa [ByteArray.getElem_eq_getElem_data] using this
      rw [this]
      rcases hcl with rfl | rfl
      · rw [show enc [']'] = [0x5D] by decide] at hy; simp at hy; subst hy; exact hx0r
      · rw [show enc ['}'] = [0x7D] by decide] at hy; simp at hy; subst hy; exact hx0b
    · rintro r ⟨r', rfl, _⟩
      exact hstop r'

/-! ## Members and values -/

theorem headIs_enc {c : Char} {t : Text} {F : List UInt8 → Prop} (hc : c.toNat < 0x80) :
    ∀ r, (∃ r', r = enc (c :: t) ++ r' ∧ F r') → HeadIs (· = UInt8.ofNat c.toNat) r := by
  rintro r ⟨r', rfl, _⟩
  rw [enc_cons, enc_ascii hc]
  exact ⟨_, _, rfl, rfl⟩

theorem startOK_ascii {ch : Char} (rest : Text) (ha : ch.toNat < 0x80)
    (hn : ch.toNat ≠ 0x20 ∧ ch.toNat ≠ 0x09 ∧ ch.toNat ≠ 0x0A ∧ ch.toNat ≠ 0x0D ∧
      ch.toNat ≠ 0x2C ∧ ch.toNat ≠ 0x5D ∧ ch.toNat ≠ 0x7D) : StartOK (ch :: rest) := by
  refine ⟨ch, rest, rfl, ha, ?_, ?_, ?_, ?_⟩
  · unfold WsChar; omega
  · intro h; subst h; exact hn.2.2.2.2.1 rfl
  · intro h; subst h; exact hn.2.2.2.2.2.1 rfl
  · intro h; subst h; exact hn.2.2.2.2.2.2 rfl

theorem jStringWithin_cons {k : Text} (h : JStringWithin k) : ∃ t, k = '"' :: t := by
  obtain ⟨cs, _, rfl⟩ := h; exact ⟨_, rfl⟩

/-- **A member is in normal form for `member d`**, given that its value is for
`parseValue d`. -/
theorem member_nf (d : Nat) (hV : ∀ v, Value within d v → NF (parseValue d) v) {m : Text}
    (hm : MemberOf JStringWithin (Value within d) m) : NF (member d) m := by
  obtain ⟨k, s, v, hk, ⟨x, y, hx, hy, rfl⟩, hv, rfl⟩ := hm
  obtain ⟨a, c, z, rfl, ha, hz, hc, hP⟩ := hV v hv
  obtain ⟨kt, rfl⟩ := jStringWithin_cons hk
  refine ⟨[], '"' :: kt ++ (x ++ ':' :: (y ++ a ++ c)), z, by simp [List.append_assoc], ws_nil, hz,
    startOK_ascii _ (by decide) (by decide), ?_⟩
  have hbytes : enc ('"' :: kt ++ (x ++ ':' :: (y ++ a ++ c)))
      = enc ('"' :: kt) ++ ((((enc x ++ ":".toUTF8.data.toList) ++ enc (y ++ a)) ++ enc c) ++ []) := by
    rw [← enc_colon]; simp [List.append_assoc]
  rw [hbytes, member]
  refine acc_cast _ (acc_bind (acc_jsonString hk _) fun _ _ => ?_)
  refine acc_bind (acc_seqRight (acc_seqRight (acc_seqRight
    (acc_mono (acc_ws _ (enc_ws hx)) ?_ (fun _ _ => trivial)) (acc_bytes1 _ _))
    (acc_mono (acc_ws _ (enc_ws (ws_append hy ha))) ?_ (fun _ _ => trivial)))
    (acc_mono hP (fun r ⟨r', h, hs⟩ => by simp at h; subst h; exact hs) (fun _ _ => trivial)))
    fun _ _ => acc_pure trivial
  · rintro r ⟨r', rfl, _⟩
    rw [show ":".toUTF8.data.toList = [0x3A] by decide]
    exact wsFollow_byte (by decide) _
  · rintro r ⟨r', rfl, _⟩
    exact wsFollow_startOK hc _

theorem rej_scalars_at {x : UInt8} (hx : x = 0x5B ∨ x = 0x7B) :
    Rej literal (HeadIs (· = x)) ∧ Rej jsonString (HeadIs (· = x)) ∧ Rej number (HeadIs (· = x)) := by
  refine ⟨rej_literal ?_, rej_jsonString ?_, rej_number ?_⟩ <;>
    (intro y hy; subst hy; rcases hx with rfl | rfl <;> decide)

theorem number_cons {t : Text} (h : NumberWithin t) :
    ∃ ch rest, t = ch :: rest ∧ (ch.toNat = 0x2D ∨ (0x30 ≤ ch.toNat ∧ ch.toNat ≤ 0x39)) := by
  obtain ⟨m, i, f, x, hm, hi, _, _, rfl⟩ := h
  rcases hm with rfl | rfl
  · rcases hi with rfl | ⟨d, ds, hd, _, rfl⟩
    · exact ⟨'0', _, rfl, Or.inr (by decide)⟩
    · unfold Range at hd; exact ⟨d, _, rfl, Or.inr (by omega)⟩
  · exact ⟨'-', _, rfl, Or.inl rfl⟩

theorem numByte_facts : ∀ n, n < 128 → (n = 0x2D ∨ (0x30 ≤ n ∧ n ≤ 0x39)) →
    UInt8.ofNat n ≠ 0x74 ∧ UInt8.ofNat n ≠ 0x66 ∧ UInt8.ofNat n ≠ 0x6E ∧ UInt8.ofNat n ≠ 0x22 := by
  decide

/-- **The value lemma.** Every value of the limited grammar at nesting `d` is,
up to surrounding whitespace, a core that `parseValue d` accepts before any byte
that may follow a value. By induction on `d`; containers through
`acc_container`. -/
theorem value_nf : ∀ (d : Nat) (t : Text), Value within d t → NF (parseValue d) t
  | 0, _, h => h.elim
  | d + 1, t, h => by
    have ih := value_nf d
    rcases h with rfl | rfl | rfl | ho | ha | hn | hs
    · refine ⟨[], falseLit, [], by simp, ws_nil, ws_nil, startOK_ascii _ (by decide) (by decide), ?_⟩
      rw [parseValue]
      exact acc_label _ (acc_orElse_left (acc_weaken (acc_literal_false _)))
    · refine ⟨[], nullLit, [], by simp, ws_nil, ws_nil, startOK_ascii _ (by decide) (by decide), ?_⟩
      rw [parseValue]
      exact acc_label _ (acc_orElse_left (acc_weaken (acc_literal_null _)))
    · refine ⟨[], trueLit, [], by simp, ws_nil, ws_nil, startOK_ascii _ (by decide) (by decide), ?_⟩
      rw [parseValue]
      exact acc_label _ (acc_orElse_left (acc_weaken (acc_literal_true _)))
    · -- object
      obtain ⟨b, ms, e, ⟨w1, w2, hw1, hw2, rfl⟩, ⟨w3, w4, hw3, hw4, rfl⟩, hms, rfl⟩ := ho
      refine ⟨w1, '{' :: (w2 ++ ms ++ w3 ++ ['}']), w4, by simp [List.append_assoc], hw1, hw4,
        startOK_ascii _ (by decide) (by decide), ?_⟩
      obtain ⟨hl, hj, hn⟩ := rej_scalars_at (x := 0x7B) (Or.inr rfl)
      rw [parseValue]
      refine acc_label _ (acc_orElse_right (rej_weaken (rej_mono hl (headIs_enc (by decide))))
        (acc_orElse_right (rej_weaken (rej_map (rej_mono hj (headIs_enc (by decide)))))
        (acc_orElse_right (rej_weaken (rej_map (rej_mono hn (headIs_enc (by decide)))))
        (acc_orElse_right (rej_mono (rej_parseArray d (P := (· = 0x7B)) (by intro y hy; subst hy; decide))
          (headIs_enc (by decide))) ?_))))
      rw [parseObject, memberTail]
      exact acc_container (member d) _ _ _ (by decide) (by decide) (Or.inr rfl) _ _
        (fun m hm => member_nf d ih hm) hw2 hw3 hms Stop
    · -- array
      obtain ⟨b, es, e, ⟨w1, w2, hw1, hw2, rfl⟩, ⟨w3, w4, hw3, hw4, rfl⟩, hes, rfl⟩ := ha
      refine ⟨w1, '[' :: (w2 ++ es ++ w3 ++ [']']), w4, by simp [List.append_assoc], hw1, hw4,
        startOK_ascii _ (by decide) (by decide), ?_⟩
      obtain ⟨hl, hj, hn⟩ := rej_scalars_at (x := 0x5B) (Or.inl rfl)
      rw [parseValue]
      refine acc_label _ (acc_orElse_right (rej_weaken (rej_mono hl (headIs_enc (by decide))))
        (acc_orElse_right (rej_weaken (rej_map (rej_mono hj (headIs_enc (by decide)))))
        (acc_orElse_right (rej_weaken (rej_map (rej_mono hn (headIs_enc (by decide)))))
        (acc_orElse_left ?_))))
      rw [parseArray, arrayTail]
      exact acc_container (parseValue d) _ _ _ (by decide) (by decide) (Or.inl rfl) _ _
        ih hw2 hw3 hes Stop
    · -- number
      obtain ⟨ch, rest, rfl, hch⟩ := number_cons hn
      have ha : ch.toNat < 0x80 := by omega
      have hf := numByte_facts ch.toNat ha hch
      refine ⟨[], ch :: rest, [], by simp, ws_nil, ws_nil, startOK_ascii _ ha (by omega), ?_⟩
      rw [parseValue]
      refine acc_label _ (acc_orElse_right (rej_weaken (rej_mono (rej_literal ?_) (headIs_enc ha)))
        (acc_orElse_right (rej_weaken (rej_map (rej_mono (rej_jsonString ?_) (headIs_enc ha))))
        (acc_orElse_left (acc_weaken (acc_map' (acc_mono (acc_number hn)
          (fun _ h => notNum_of_stop h) (fun _ _ => trivial)))))))
      · intro y hy; subst hy; exact ⟨hf.1, hf.2.1, hf.2.2.1⟩
      · intro y hy; subst hy; exact hf.2.2.2
    · -- string
      obtain ⟨kt, rfl⟩ := jStringWithin_cons hs
      refine ⟨[], '"' :: kt, [], by simp, ws_nil, ws_nil, startOK_ascii _ (by decide) (by decide), ?_⟩
      rw [parseValue]
      refine acc_label _ (acc_orElse_right (rej_weaken (rej_mono (rej_literal ?_) (headIs_enc (by decide))))
        (acc_orElse_left (acc_weaken (acc_map' (acc_jsonString hs _)))))
      intro y hy; subst hy; decide

/-! ## The top level: `JSON-text = ws value ws` -/

theorem stop_ws {w : Text} (hw : Ws w) (r : List UInt8) (hr : r = []) : Stop (enc w ++ r) := by
  subst hr
  intro x hx
  left
  exact enc_ws hw x (List.mem_of_mem_head? (by simpa using hx))

/-- **RFC 8259 §9 — "A JSON parser MUST accept all texts that conform to the
JSON grammar."** Every `s` whose characters form a `JSON-text` of the grammar,
under the limits §9 permits (`Grammar.within`: nesting at most `maxDepth`,
exponents of at most four digits below 1000, `\uXXXX` escapes that denote
Unicode scalar values), is accepted by `parse s maxDepth`. -/
theorem JsonValue.parse_complete (s : String) (maxDepth : Nat)
    (h : JsonText within maxDepth s.toList) :
    ∃ j, JsonValue.parse s maxDepth = .ok j := by
  obtain ⟨w1, v, w2, hw1, hv, hw2, hs⟩ := h
  obtain ⟨a, c, z, rfl, ha, hz, hc, hP⟩ := value_nf maxDepth v hv
  have hbytes : s.toUTF8.data.toList = (enc (w1 ++ a) ++ enc c) ++ (enc (z ++ w2) ++ []) := by
    rw [toUTF8_enc, hs]; simp [List.append_assoc]
  have hacc : Acc (ws *>> parseValue maxDepth <<* ws) ((enc (w1 ++ a) ++ enc c) ++ enc (z ++ w2))
      (· = []) (fun _ => True) := by
    refine acc_seqLeft (acc_seqRight (acc_mono (acc_ws _ (enc_ws (ws_append hw1 ha))) ?_
      (fun _ _ => trivial)) (acc_mono hP ?_ (fun _ _ => trivial)))
      (acc_mono (acc_ws _ (enc_ws (ws_append hz hw2))) ?_ (fun _ _ => trivial))
    · rintro r ⟨r', rfl, _⟩; exact wsFollow_startOK hc _
    · rintro r ⟨r', rfl, hr'⟩; exact stop_ws (ws_append hz hw2) r' hr'
    · rintro r rfl; intro x hx; simp at hx
  obtain ⟨j, c', hrun, _, hinput, hrest⟩ := hacc (Cursor.ofByteArray s.toUTF8) []
    (by rw [Cursor.rest_ofByteArray, List.append_nil, hbytes]; simp)
    rfl
  refine ⟨j, ?_⟩
  show Parser.parseCompleteStr _ s = _
  rw [Parser.parseCompleteStr_eq]
  exact Parser.parseComplete_eq_ok_iff.mpr ⟨c', hrun, by
    rw [(Cursor.rest_eq_nil_iff_pos c').mp hrest, hinput, Cursor.input_ofByteArray]⟩

/-- At the default nesting limit (512). -/
theorem JsonValue.parse_complete_default (s : String)
    (h : JsonText within defaultMaxDepth s.toList) : ∃ j, JsonValue.parse s = .ok j :=
  JsonValue.parse_complete s defaultMaxDepth h

/-- **Every text the printer emits is accepted by the parser**, with the
default's fallback: for every `JsonValue`, what `print` writes — or `"null"`
for a value nested deeper than `defaultMaxDepth` — parses. The round trip
(`JsonValue.parse_print`, `ValueRoundTrip.lean`) says more, for every value:
the text parses back *to the value*. This is its acceptance half, in the shape
`Lean.Json`'s `parse_printD_ok` had (`LeanJson.parse_printD_ok` is that one). -/
theorem JsonValue.parse_printD_ok (j : JsonValue) :
    ∃ j', JsonValue.parse ((JsonValue.print j).getD "null") = .ok j' := by
  cases h : JsonValue.print j with
  | some out => exact ⟨j, JsonValue.parse_print h⟩
  | none => exact ⟨.null, JsonValue.parse_print (j := .null) rfl⟩

/-! ### The names the RFC 8259 matrix cites at this file

`formality-standards/RFC8259-MATRIX.md` cites `parse_complete`,
`parse_complete_default`, `parse_printD_ok` and `parse_bom_rejected` here, from
when the development was stated over `Lean.Json`. They are kept, as
deprecated aliases of the `JsonValue` theorems — the parser the rows are now
about, of which `Rfc8259.parse` is the `toLean` image (`toLean_parse`) — until
the matrix is re-pointed (a formality-standards edit, outside this package).
The `Lean.Json` view's own statements are `LeanJson.*` (`LeanGrammar.lean`). -/

@[deprecated JsonValue.parse_complete (since := "2026-11-11")]
theorem parse_complete (s : String) (maxDepth : Nat) (h : JsonText within maxDepth s.toList) :
    ∃ j, JsonValue.parse s maxDepth = .ok j :=
  JsonValue.parse_complete s maxDepth h

@[deprecated JsonValue.parse_complete_default (since := "2026-11-11")]
theorem parse_complete_default (s : String) (h : JsonText within defaultMaxDepth s.toList) :
    ∃ j, JsonValue.parse s = .ok j :=
  JsonValue.parse_complete_default s h

@[deprecated JsonValue.parse_printD_ok (since := "2026-11-11")]
theorem parse_printD_ok (j : JsonValue) :
    ∃ j', JsonValue.parse ((JsonValue.print j).getD "null") = .ok j' :=
  JsonValue.parse_printD_ok j

/-! ## §3 — only lowercase literal names are read -/

theorem rest_of_hasNext (c : Cursor) (h : c.hasNext = true) : c.rest = c.curr h :: Cursor.rest (c.next h) := by
  have hlt : c.pos < c.input.data.toList.length := by
    simp only [Cursor.hasNext, decide_eq_true_eq] at h; simpa using h
  unfold Cursor.rest
  rw [List.drop_eq_getElem_cons hlt]
  simp [Cursor.curr, Cursor.next, ByteArray.getElem_eq_getElem_data]

theorem bytesAux_sound (lit : ByteArray) :
    ∀ (n i : Nat), lit.size - i = n → ∀ (c c' : Cursor), bytesAux lit i c = .ok () c' →
      c.rest = lit.data.toList.drop i ++ Cursor.rest c' := by
  intro n
  induction n with
  | zero =>
    intro i hi c c' h
    rw [bytesAux, dite_eq_right (by omega)] at h
    cases h
    have : lit.data.toList.drop i = [] := by simp [List.drop_eq_nil_iff] at hi ⊢; omega
    rw [this]; rfl
  | succ n ih =>
    intro i hi c c' h
    have hil : i < lit.size := by omega
    rw [bytesAux, dite_eq_left hil] at h
    by_cases hn : c.hasNext = true
    · rw [dite_eq_left hn] at h
      by_cases hc : c.curr hn = lit[i]
      · rw [ite_eq_left hc] at h
        have := ih (i + 1) (by omega) (c.next hn) c' h
        rw [rest_of_hasNext c hn, this, hc]
        have hlt : i < lit.data.toList.length := by simpa using hil
        rw [List.drop_eq_getElem_cons hlt]
        simp [ByteArray.getElem_eq_getElem_data]
      · rw [ite_eq_right hc] at h; cases h
    · rw [dite_eq_right hn] at h; cases h

theorem bytes1_sound {lit : ByteArray} {h0 : 0 < lit.size} {c c' : Cursor} {u : Unit}
    (h : (Parser.bytes1 lit h0).run c = .ok u c') : c.rest = lit.data.toList ++ Cursor.rest c' := by
  have := bytesAux_sound lit _ 0 rfl c c' h
  simpa using this

/-- **RFC 8259 §3 ("The literal names MUST be lowercase"), for the parser.**
Whenever `literal` succeeds it has read exactly `true`, `false` or `null` — in
lowercase, byte for byte — and returned the matching value. No other spelling
(`True`, `NULL`, …) is ever read as a literal name. -/
theorem literal_sound {c c' : Cursor} {v : JsonValue} (h : literal.run c = .ok v c') :
    (c.rest = enc trueLit ++ Cursor.rest c' ∧ v = .bool true) ∨
    (c.rest = enc falseLit ++ Cursor.rest c' ∧ v = .bool false) ∨
    (c.rest = enc nullLit ++ Cursor.rest c' ∧ v = .null) := by
  unfold literal at h
  simp only [Parser.orElse, Parser.map] at h
  have et : "true".toUTF8.data.toList = enc trueLit := by decide
  have ef : "false".toUTF8.data.toList = enc falseLit := by decide
  have en : "null".toUTF8.data.toList = enc nullLit := by decide
  split at h
  · rename_i heq
    split at heq
    · rename_i u c1 h1
      cases heq; cases h
      exact Or.inl ⟨et ▸ bytes1_sound h1, rfl⟩
    · cases heq
  · split at h
    · rename_i heq
      split at heq
      · rename_i heq2
        split at heq2
        · rename_i u c1 h1
          cases heq2; cases heq; cases h
          exact Or.inr (Or.inl ⟨ef ▸ bytes1_sound h1, rfl⟩)
        · cases heq2
      · split at heq
        · rename_i heq3
          split at heq3
          · rename_i u c1 h1
            cases heq3; cases heq; cases h
            exact Or.inr (Or.inr ⟨en ▸ bytes1_sound h1, rfl⟩)
          · cases heq3
        · cases heq
    · cases h

/-! ## §8.1 — a byte order mark is not ignored (the MAY, declined) -/

/-- `parseValue` refuses a first byte no value starts with. -/
theorem rej_parseValue (d : Nat) {P : UInt8 → Prop}
    (hP : ∀ x, P x → x ≠ 0x74 ∧ x ≠ 0x66 ∧ x ≠ 0x6E ∧ x ≠ 0x22 ∧ x ≠ 0x2D ∧ isDigit x = false ∧
      x ≠ 0x5B ∧ x ≠ 0x7B) :
    Rej (parseValue d) (HeadIs P) := by
  cases d with
  | zero =>
    intro c _; rw [parseValue]; exact ⟨_, rfl⟩
  | succ d =>
    rw [parseValue]
    refine rej_label _ (rej_orElse (rej_weaken (rej_literal fun x hx => ?_))
      (rej_orElse (rej_weaken (rej_map (rej_jsonString fun x hx => ?_)))
      (rej_orElse (rej_weaken (rej_map (rej_number fun x hx => ?_)))
      (rej_orElse (rej_parseArray d fun x hx => ?_) (rej_parseObject d fun x hx => ?_)))))
    · exact ⟨(hP x hx).1, (hP x hx).2.1, (hP x hx).2.2.1⟩
    · exact (hP x hx).2.2.2.1
    · exact ⟨(hP x hx).2.2.2.2.1, (hP x hx).2.2.2.2.2.1⟩
    · exact (hP x hx).2.2.2.2.2.2.1
    · exact (hP x hx).2.2.2.2.2.2.2

/-- **RFC 8259 §8.1 ("implementations that parse JSON texts MAY ignore the
presence of a byte order mark rather than treating it as an error") — the
option declined.** A text beginning with U+FEFF is refused, whatever follows
and at every depth limit: its first byte, `0xEF`, is not whitespace and begins
no value. (§8.1 also forbids *adding* one: `printD_no_bom`.) -/
theorem JsonValue.parse_bom_rejected (s : String) (maxDepth : Nat) :
    ∃ e, JsonValue.parse ("\uFEFF" ++ s) maxDepth = .error e := by
  have hbytes : ("\uFEFF" ++ s).toUTF8.data.toList = 0xEF :: (0xBB :: 0xBF :: s.toUTF8.data.toList) := by
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_append]
    simp only [ByteArray.data_append, Array.toList_append]
    rw [show ("\uFEFF".toByteArray.data.toList) = [0xEF, 0xBB, 0xBF] by decide]
    simp [String.toUTF8_eq_toByteArray]
  have hrej : Rej (ws *>> parseValue maxDepth <<* ws) (fun r => r = 0xEF :: (0xBB :: 0xBF :: s.toUTF8.data.toList)) := by
    refine rej_bind_left (rej_bind_right (Qp := fun _ => True) (G := HeadIs (· = 0xEF)) ?_ ?_)
    · intro c hc
      obtain ⟨v, c', h1, _, h4⟩ := acc_run (acc_ws [] (by simp)) (by rw [hc]; rfl)
        (wsFollow_byte (by decide) (0xBB :: 0xBF :: s.toUTF8.data.toList))
      exact ⟨v, c', h1, trivial, ⟨_, _, h4, rfl⟩⟩
    · intro _ _
      exact rej_parseValue maxDepth (by intro x hx; subst hx; decide)
  obtain ⟨e, he⟩ := hrej (Cursor.ofByteArray ("\uFEFF" ++ s).toUTF8)
    (by rw [Cursor.rest_ofByteArray]; exact hbytes)
  refine ⟨e, ?_⟩
  show Parser.parseCompleteStr _ _ = _
  rw [Parser.parseCompleteStr_eq, Parser.parseComplete_of_run_err he]

@[deprecated JsonValue.parse_bom_rejected (since := "2026-11-11")]
theorem parse_bom_rejected (s : String) (maxDepth : Nat) :
    ∃ e, JsonValue.parse ("\uFEFF" ++ s) maxDepth = .error e :=
  JsonValue.parse_bom_rejected s maxDepth

/-! ## §3 — what a parsed value can be -/

/-- **RFC 8259 §3 ("A JSON value MUST be an object, array, number, or string,
or one of the following three literal names"), for the parser's output.** The
parser returns a `JsonValue`, and a `JsonValue` is exactly one of these kinds —
the type has no other constructor. (On the grammar side, `Grammar.value_kinds`;
for the `Lean.Json` view, `LeanJson.json_kinds`.) -/
theorem json_kinds (j : JsonValue) :
    j = .null ∨ j = .bool false ∨ j = .bool true ∨ (∃ ms, j = .obj ms) ∨ (∃ xs, j = .arr xs) ∨
      (∃ n, j = .num n) ∨ (∃ s, j = .str s) := by
  cases j with
  | null => exact Or.inl rfl
  | bool b => cases b <;> simp
  | num n => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))))
  | str s => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩)))))
  | arr xs => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xs, rfl⟩))))
  | obj ms => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ms, rfl⟩)))

end Rfc8259
