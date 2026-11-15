-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Sound
import Rfc8259.ListJson
import Rfc8259.ListJsonRoundTrip
import KernelDecide
import Spec
import Rfc8259.Number

/-!
# The member-list view's grammar theorems, and what a string denotes

`JsonValue.parse_eq_listJson` says `JsonValue.parse` is `ListJson.parse`
followed by `toValue`. This file carries the grammar theorems of
`Complete.lean` and `Sound.lean` — stated over `JsonValue`'s group — across
that equation, and adds the one thing the grammar files never said: **what a
string means**. (Until 2026-11-11 they were carried from the `Lean.Json`
group, across `ListJson.parse_eq`; the hub is now `JsonValue`, and this file
imports no `Lean*` module of formality-parse — `KernelDecide`, for the
kernel-checked instances, is formality-core's.)

## The language, exactly (RFC 8259 §2, §9; RFC 7515 §10.12)

`ListJson.parse_ok_iff`: `ListJson.parse s d` succeeds **if and only if** the
characters of `s` form a `JSON-text` of `Grammar.lean`'s grammar under the §9
limits (`Grammar.within`). Three consequences a reader asks for by name, all
read off that one equivalence rather than proved again:

* **whitespace** is accepted exactly where §2 puts `ws` — before and after
  the value and around every structural character (`Grammar.Structural`), and
  nowhere else: only the four bytes §2 lists are whitespace;
* **non-conforming input is refused in its entirety** (`parse_sound`): a text
  outside the grammar has no parse at all, not a partial one;
* **trailing input is refused**: `JSON-text = ws value ws` ends where its
  value's trailing whitespace ends, so `{"a":1}ABCD` and `{"a":1} {"b":2}`
  are not JSON texts and do not parse (`trailing_refused`, a kernel-checked
  instance; the universal statement is `parse_sound`).

## What a string denotes (§7, RFC 2781 §2.2)

`Grammar.lean` says which texts are strings, not which characters they stand
for. `Denotes` is §7's answer, transcribed without reference to the parser:
an unescaped character stands for itself, the eight two-character escapes for
the characters §7's table names, `\uXXXX` for the code point it spells, and a
`\uD8xx\uDCxx` surrogate pair for the supplementary-plane character RFC 2781
§2.2's decoding gives (`utf16Pair`, written with that RFC's masks, not the
parser's subtraction). `acc_jsonString_denotes`: wherever `jsonString` runs on
a string whose characters denote `cs` — a top-level string, an array item, an
object member's **name** or value — it returns exactly `String.ofList cs`.

So a character outside the Basic Multilingual Plane is **preserved**: written
raw (four UTF-8 bytes) it denotes itself; written as a surrogate pair it
denotes the one character the pair encodes (`utf16Pair_range`: in
`U+10000`–`U+10FFFF`), never two, never a replacement character, and a lone
surrogate is refused (`Grammar.within`). Distinct pairs denote distinct
characters (`utf16Pair_injective`), so two names compare equal after
decoding exactly when they spell the same code points — `String` equality is
code-point equality.
-/

namespace Rfc8259
open Parse

open Grammar Accept Parse.Parser

namespace ListJson

/-! ## §2, §9 — the language, through `JsonValue.parse_eq_listJson` -/

/-- **RFC 8259 §9, declined universally, for the member-list view**: whenever
`ListJson.parse s d` succeeds, the characters of `s` form a `JSON-text` of the
limited grammar at nesting `d`. -/
theorem parse_sound {s : String} {d : Nat} {v : ListJson} (h : parse s d = .ok v) :
    JsonText within d s.toList :=
  JsonValue.parse_sound (j := toValue v) (by rw [JsonValue.parse_eq_listJson, h]; rfl)

/-- … hence RFC 8259's grammar. -/
theorem parse_grammatical {s : String} {d : Nat} {v : ListJson} (h : parse s d = .ok v) :
    Grammatical s.toList :=
  within_sub_rfc (parse_sound h)

/-- **RFC 8259 §9's MUST, for the member-list view**: every `JSON-text` of the
grammar under the §9 limits is accepted. -/
theorem parse_complete (s : String) (d : Nat) (h : JsonText within d s.toList) :
    ∃ v, parse s d = .ok v := by
  obtain ⟨j, hj⟩ := JsonValue.parse_complete s d h
  rw [JsonValue.parse_eq_listJson] at hj
  cases hl : parse s d with
  | ok v => exact ⟨v, rfl⟩
  | error e => rw [hl] at hj; cases hj

/-- **The member-list parser's language, exactly**: `ListJson.parse s d`
succeeds if and only if `s` is a `JSON-text` of the grammar under the §9
limits. Whitespace where §2 allows it, nothing that is not JSON, nothing after
the text. -/
theorem parse_ok_iff (s : String) (d : Nat) :
    (∃ v, parse s d = .ok v) ↔ JsonText within d s.toList :=
  ⟨fun ⟨_, h⟩ => parse_sound h, parse_complete s d⟩

/-- **Whitespace around a text is accepted, and changes nothing about whether
it parses** — the half of §2's "insignificant whitespace is allowed before or
after any of the six structural characters" that is about the text's ends.
(The structural characters inside a value carry `ws` in `Grammar.Structural`
itself, so `parse_ok_iff` covers them.) -/
theorem parse_ws_around {w₁ w₂ t : Text} (h₁ : Ws w₁) (h₂ : Ws w₂) {d : Nat}
    (ht : JsonText within d t) : ∃ v, parse (String.ofList (w₁ ++ t ++ w₂)) d = .ok v := by
  apply parse_complete
  obtain ⟨a, v, b, ha, hv, hb, rfl⟩ := ht
  refine ⟨w₁ ++ a, v, b ++ w₂, ?_, hv, ?_, by simp [List.append_assoc]⟩
  · intro c hc; rcases List.mem_append.mp hc with h | h; exact h₁ c h; exact ha c h
  · intro c hc; rcases List.mem_append.mp hc with h | h; exact hb c h; exact h₂ c h

/-! ## §7 — what a string denotes -/

end ListJson

namespace Grammar

/-- §7's table of two-character escapes: the character each one stands for.
`\"`, `\\` and `\/` stand for the character after the backslash. -/
def escapeDenotes (x : Char) : Char :=
  if x = 'b' then Char.ofNat 0x08       -- backspace
  else if x = 'f' then Char.ofNat 0x0C  -- form feed
  else if x = 'n' then Char.ofNat 0x0A  -- line feed
  else if x = 'r' then Char.ofNat 0x0D  -- carriage return
  else if x = 't' then Char.ofNat 0x09  -- tab
  else x                                -- quotation mark, reverse solidus, solidus

/-- RFC 2781 §2.2: the code point a UTF-16 surrogate pair `W1 W2` encodes —
"the 10 low-order bits of W1 as its 10 high-order bits and the 10 low-order
bits of W2 as its 10 low-order bits", plus `0x10000`. -/
def utf16Pair (w1 w2 : Nat) : Nat := 0x10000 + (w1 % 0x400) * 0x400 + w2 % 0x400

/-- **What one `char` of a string stands for** (RFC 8259 §7), over the
scalar-value grammar `ScalarChar`. -/
inductive Denotes : Text → Char → Prop
  | unescaped {c : Char} : Unescaped c → Denotes [c] c
  | escape {x : Char} : SimpleEscape x → Denotes ['\\', x] (escapeDenotes x)
  | u {a b c d : Char} : HexDig a → HexDig b → HexDig c → HexDig d →
      (hex4Value a b c d < 0xD800 ∨ 0xDFFF < hex4Value a b c d) →
      Denotes ['\\', 'u', a, b, c, d] (Char.ofNat (hex4Value a b c d))
  | pair {a b c d e f g h : Char} :
      HexDig a → HexDig b → HexDig c → HexDig d →
      HexDig e → HexDig f → HexDig g → HexDig h →
      0xD800 ≤ hex4Value a b c d → hex4Value a b c d ≤ 0xDBFF →
      0xDC00 ≤ hex4Value e f g h → hex4Value e f g h ≤ 0xDFFF →
      Denotes ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h]
        (Char.ofNat (utf16Pair (hex4Value a b c d) (hex4Value e f g h)))

/-- A sequence of `char`s and the characters it stands for. -/
inductive DenotesStar : Text → List Char → Prop
  | nil : DenotesStar [] []
  | cons {t r : Text} {c : Char} {cs : List Char} :
      Denotes t c → DenotesStar r cs → DenotesStar (t ++ r) (c :: cs)

/-- **The string token `t` stands for the characters `cs`.** -/
def StringDenotes (t : Text) (cs : List Char) : Prop :=
  ∃ body, DenotesStar body cs ∧ t = '"' :: (body ++ ['"'])

theorem denotes_scalarChar {t : Text} {c : Char} (h : Denotes t c) : ScalarChar t := by
  cases h with
  | unescaped hc => exact .unescaped hc
  | escape hx => exact .escape hx
  | u ha hb hc hd hn => exact .u ha hb hc hd hn
  | pair ha hb hc hd he hf hg hh h1 h2 h3 h4 => exact .pair ha hb hc hd he hf hg hh h1 h2 h3 h4

/-- Every `char` of the scalar-value grammar stands for some character. -/
theorem scalarChar_denotes {t : Text} (h : ScalarChar t) : ∃ c, Denotes t c := by
  cases h with
  | unescaped hc => exact ⟨_, .unescaped hc⟩
  | escape hx => exact ⟨_, .escape hx⟩
  | u ha hb hc hd hn => exact ⟨_, .u ha hb hc hd hn⟩
  | pair ha hb hc hd he hf hg hh h1 h2 h3 h4 =>
    exact ⟨_, .pair ha hb hc hd he hf hg hh h1 h2 h3 h4⟩

theorem denotesStar_star {t : Text} {cs : List Char} (h : DenotesStar t cs) : Star ScalarChar t := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (denotes_scalarChar hd) ih

theorem star_denotesStar {t : Text} (h : Star ScalarChar t) : ∃ cs, DenotesStar t cs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | cons ha _ ih =>
    obtain ⟨c, hc⟩ := scalarChar_denotes ha
    obtain ⟨cs, hcs⟩ := ih
    exact ⟨c :: cs, .cons hc hcs⟩

/-- A denoted string is a string of the limited grammar … -/
theorem stringDenotes_within {t : Text} {cs : List Char} (h : StringDenotes t cs) :
    JStringWithin t := by
  obtain ⟨body, hb, rfl⟩ := h
  exact ⟨body, denotesStar_star hb, rfl⟩

/-- … and every string of the limited grammar denotes something. -/
theorem within_stringDenotes {t : Text} (h : JStringWithin t) : ∃ cs, StringDenotes t cs := by
  obtain ⟨body, hb, rfl⟩ := h
  obtain ⟨cs, hcs⟩ := star_denotesStar hb
  exact ⟨cs, body, hcs, rfl⟩

/-! ### Surrogate pairs: supplementary characters, one each -/

/-- A surrogate pair stands for a character **outside the BMP** —
`U+10000`–`U+10FFFF` — and in particular for a Unicode scalar value. (It
holds for any two numbers: the masks keep ten bits of each.) -/
theorem utf16Pair_range (w1 w2 : Nat) :
    0x10000 ≤ utf16Pair w1 w2 ∧ utf16Pair w1 w2 ≤ 0x10FFFF := by
  unfold utf16Pair; omega

/-- **Distinct pairs stand for distinct characters**: decoding loses nothing,
so two names compare equal after decoding exactly when their pairs did. -/
theorem utf16Pair_injective {w1 w2 v1 v2 : Nat}
    (h1 : 0xD800 ≤ w1) (h2 : w1 ≤ 0xDBFF) (h3 : 0xDC00 ≤ w2) (h4 : w2 ≤ 0xDFFF)
    (g1 : 0xD800 ≤ v1) (g2 : v1 ≤ 0xDBFF) (g3 : 0xDC00 ≤ v2) (g4 : v2 ≤ 0xDFFF)
    (h : utf16Pair w1 w2 = utf16Pair v1 v2) : w1 = v1 ∧ w2 = v2 := by
  unfold utf16Pair at h; omega

/-- **Every supplementary character has a pair** — so a non-BMP character can
always be written escaped, and `utf16Pair` is onto the supplementary planes. -/
theorem utf16Pair_surjective {n : Nat} (h1 : 0x10000 ≤ n) (h2 : n ≤ 0x10FFFF) :
    ∃ w1 w2, 0xD800 ≤ w1 ∧ w1 ≤ 0xDBFF ∧ 0xDC00 ≤ w2 ∧ w2 ≤ 0xDFFF ∧ utf16Pair w1 w2 = n :=
  ⟨0xD800 + (n - 0x10000) / 0x400, 0xDC00 + (n - 0x10000) % 0x400,
    by omega, by omega, by omega, by omega, by unfold utf16Pair; omega⟩

/-- The parser's recombination (`Rfc8259.combineSurrogates`, by subtraction)
is RFC 2781's (by masking) on every surrogate pair. -/
theorem combineSurrogates_eq_utf16Pair {w1 w2 : Nat} (h1 : 0xD800 ≤ w1) (h2 : w1 ≤ 0xDBFF)
    (h3 : 0xDC00 ≤ w2) (h4 : w2 ≤ 0xDFFF) : combineSurrogates w1 w2 = utf16Pair w1 w2 := by
  unfold combineSurrogates utf16Pair; omega

end Grammar

namespace ListJson

/-! ### `jsonString` returns what the string denotes -/

/-- The units of one denoted `char`, and the bytes they produce: the UTF-8
encoding of the character it denotes. -/
theorem denotes_units {t : Text} {ch : Char} (h : Denotes t ch) :
    ∃ (us : List (List UInt8 × Array UInt8)),
      us.flatMap (·.1) = enc t ∧ StrUnitsOK us ∧ (us.map (·.2.toList)).flatten = enc [ch] := by
  cases h with
  | unescaped hc =>
    refine ⟨(String.utf8EncodeChar ch).map (fun b => ([b], #[b])), ?_, ?_, ?_⟩
    · simp [enc]
      induction String.utf8EncodeChar ch with
      | nil => rfl
      | cons x t ih => simp [ih]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      refine ⟨by simp, fun F => ?_⟩
      exact acc_of_runs (runs_stringChar_byte
        (isUnescaped_utf8EncodeChar ch (unescaped_not_isEscaped hc) b hb)) F
    · simp [enc]
      induction String.utf8EncodeChar ch with
      | nil => rfl
      | cons x t ih => simp [ih]
  | escape hx =>
    rename_i x
    have hacc : ∀ F, Acc stringChar (enc ['\\', x]) F
        (· = (String.singleton (escapeDenotes x)).toUTF8.data) := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x22) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x5C) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x2F) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x62) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x66) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x6E) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x72) rfl (by decide) (by decide)) F)
      · exact fun F => acc_congr (by decide)
          (acc_of_runs (runs_stringChar_simple (e := 0x74) rfl (by decide) (by decide)) F)
    refine ⟨[(enc ['\\', x], (String.singleton (escapeDenotes x)).toUTF8.data)], by simp,
      strUnitsOK_single (by simp [enc]) hacc, ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]
  | @u a b c d ha hb hc hd hn =>
    refine ⟨[(_, _)], by simp,
      strUnitsOK_single (by simp [enc]) (acc_stringChar_u ha hb hc hd hn), ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]
  | @pair a b c d e f g h ha hb hc hd he hf hg hh h1 h2 h3 h4 =>
    rw [← combineSurrogates_eq_utf16Pair h1 h2 h3 h4]
    refine ⟨[(_, _)], by simp,
      strUnitsOK_single (by simp [enc]) (acc_stringChar_pair ha hb hc hd he hf hg hh h1 h2 h3 h4), ?_⟩
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      singleton_toUTF8_data, enc_cons, enc_nil]

theorem denotesStar_units {t : Text} {cs : List Char} (h : DenotesStar t cs) :
    ∃ (us : List (List UInt8 × Array UInt8)),
      us.flatMap (·.1) = enc t ∧ StrUnitsOK us ∧ (us.map (·.2.toList)).flatten = enc cs := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ h => absurd h (by simp), rfl⟩
  | @cons t r c cs hd _ ih =>
    obtain ⟨us1, h1, h2, h3⟩ := denotes_units hd
    obtain ⟨us2, h4, h5, h6⟩ := ih
    refine ⟨us1 ++ us2, by simp [h1, h4], strUnitsOK_append h2 h5, ?_⟩
    simp only [List.map_append, List.flatten_append, h3, h6]
    rw [show c :: cs = [c] ++ cs from rfl, enc_append]

/-- **`jsonString` returns exactly what the string denotes**, wherever it
runs and whatever follows: for a top-level string, an array item, an object
member's value — and an object member's **name**, which `member` reads with
this same parser in both views. -/
theorem acc_jsonString_denotes {t : Text} {cs : List Char} (h : StringDenotes t cs)
    (F : List UInt8 → Prop) : Acc jsonString (enc t) F (· = String.ofList cs) := by
  obtain ⟨body, hbody, rfl⟩ := h
  obtain ⟨us, hflat, hok, hout⟩ := denotesStar_units hbody
  have hbytes : enc ('"' :: (body ++ ['"']))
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
        = some (String.ofList cs) := by
      rw [hfold, hout]
      have : (ByteArray.mk (enc cs).toArray) = (String.ofList cs).toUTF8 := by
        rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
        apply ByteArray.ext
        simp [List.utf8Encode, enc]
      rw [this, fromUTF8?_toUTF8]
    simp only []
    rw [hdec]
    exact acc_pure rfl

end ListJson

/-- **A string text reads as the characters it denotes** (§7, RFC 2781 §2.2
for surrogate pairs) — at the top level, through `JsonValue.parse`, and hence
(`parse_eq_listJson`) through `ListJson.parse` (`ListJson.parse_string`). -/
theorem JsonValue.parse_string {t : Text} {cs : List Char} (h : StringDenotes t cs) (d : Nat) :
    JsonValue.parse (String.ofList t) (d + 1) = .ok (.str (String.ofList cs)) := by
  have hs := stringDenotes_within h
  obtain ⟨kt, rfl⟩ := jStringWithin_cons hs
  have hv : Acc (JsonValue.parseValue (d + 1)) (enc ('"' :: kt)) (Then [] (· = []))
      (· = JsonValue.str (String.ofList cs)) := by
    rw [JsonValue.parseValue]
    refine acc_label _ (acc_orElse_right (rej_weaken (rej_mono (rej_literal ?_) (headIs_enc (by decide))))
      (acc_orElse_left (acc_weaken ?_)))
    · intro y hy; subst hy; decide
    · exact acc_mono (acc_map (ListJson.acc_jsonString_denotes h _)) (fun _ h => h)
        (by rintro _ ⟨_, rfl, rfl⟩; rfl)
  have hacc : Acc (ws *>> JsonValue.parseValue (d + 1) <<* ws) ([] ++ enc ('"' :: kt) ++ [])
      (· = []) (· = JsonValue.str (String.ofList cs)) := by
    refine acc_seqLeft (acc_seqRight (acc_mono (acc_ws [] (by simp)) ?_ (fun _ _ => trivial)) hv)
      (acc_mono (acc_ws [] (by simp)) ?_ (fun _ _ => trivial))
    · rintro r ⟨r', rfl, _⟩
      intro y hy
      simp [enc_cons, enc_ascii (show ('"' : Char).toNat < 0x80 by decide)] at hy
      subst hy; decide
    · rintro r rfl; intro x hx; simp at hx
  obtain ⟨j, c', hrun, hj, hinput, hrest⟩ := hacc (Cursor.ofByteArray (String.ofList ('"' :: kt)).toUTF8) []
    (by simp only [Cursor.rest_ofByteArray, List.append_nil, List.nil_append]
        rw [toUTF8_enc, String.toList_ofList])
    rfl
  subst hj
  have hpos := (Cursor.rest_eq_nil_iff_pos c').mp hrest
  show Parser.parseComplete _ _ = _
  unfold Parser.parseComplete Parser.runOn
  rw [hrun]
  simp only [hinput, Cursor.ofByteArray] at hpos
  simp [hpos]

namespace ListJson

theorem toValue_eq_str {v : ListJson} {s : String} (h : toValue v = .str s) : v = .str s := by
  cases v <;> simp [toValue] at h ⊢ <;> exact h

/-- **The member-list view reads a string text as the characters it
denotes.** -/
theorem parse_string {t : Text} {cs : List Char} (h : StringDenotes t cs) (d : Nat) :
    parse (String.ofList t) (d + 1) = .ok (.str (String.ofList cs)) := by
  have h' := JsonValue.parse_string h d
  rw [JsonValue.parse_eq_listJson] at h'
  cases hp : parse (String.ofList t) (d + 1) with
  | ok v =>
    rw [hp] at h'
    have : toValue v = .str (String.ofList cs) := by injection h'
    rw [toValue_eq_str this]
  | error e => rw [hp] at h'; cases h'

/-! ## Kernel-checked instances, on the parser that runs

`kernel_decide` (formality-core), not `decide +kernel`: a false instance here
is a compile error that costs only what the kernel spent, never the unbounded
elaborator-side diagnosis that once OOM-killed the coordinator. -/

/-- The names of a parse's top-level object, in document order. -/
def namesOf (s : String) : Option (List String) :=
  match parse s with
  | .ok v => some v.names
  | .error _ => none

/-- **Repeated names are kept** — what the tree-map view cannot do. -/
theorem duplicates_kept : namesOf "{\"a\":1,\"a\":2}" = some ["a", "a"] := by kernel_decide

/-- Document order is kept (the tree map sorts). -/
theorem order_kept : namesOf "{\"b\":1,\"a\":2}" = some ["b", "a"] := by kernel_decide

/-- The detector finds the repeat. -/
theorem duplicate_detected :
    ((parse "{\"exp\":1,\"exp\":9}").toOption.bind duplicateName?) = some "exp" := by
  kernel_decide

/-- A number keeps its spelling beside its value. -/
theorem spelling_kept :
    (match parse "1E+03" with | .ok (.num n sp) => n == ⟨1000, 0⟩ && sp == "1E+03" | _ => false)
      = true := by kernel_decide

/-- RFC 7515 §10.12's example of trailing characters, refused. -/
theorem trailing_refused : (parse "{\"tag\":\"value\"}ABCD").toOption.isNone = true := by
  kernel_decide

/-- A second document after the first, refused. -/
theorem second_document_refused : (parse "{\"a\":1} {\"b\":2}").toOption.isNone = true := by
  kernel_decide

/-- Whitespace around every structural character, accepted. -/
theorem whitespace_accepted :
    namesOf " \t\r\n{ \"a\" : [ 1 , 2 ] ,\n\"b\":null } \n" = some ["a", "b"] := by kernel_decide

/-- RFC 7515 §10.13's example: the G clef, U+1D11E, as the surrogate pair
`\uD834\uDD1E`, is one character. -/
theorem g_clef_pair :
    (match parse "\"\\uD834\\uDD1E\"" with
      | .ok (.str s) => s.toList == [Char.ofNat 0x1D11E] | _ => false) = true := by kernel_decide

/-- … and written raw, as four UTF-8 bytes, the same character. -/
theorem g_clef_raw :
    (match parse "\"𝄞\"" with
      | .ok (.str s) => s.toList == [Char.ofNat 0x1D11E] | _ => false) = true := by kernel_decide

/-- A lone surrogate is refused, not replaced. -/
theorem lone_surrogate_refused : (parse "\"\\uD834\"").toOption.isNone = true := by kernel_decide

/-! ## The policies, with a wrong implementation each rejects -/

/-- A repeat detector that compares neighbours only — correct on a sorted
list, and the shortcut someone takes after reading names out of a tree map. -/
def adjacentRepeat : List String → Option String
  | a :: b :: rest => if a == b then some a else adjacentRepeat (b :: rest)
  | _ => none

/-- **The detector policy**: `none` exactly on distinct names. -/
def detectorSpec : Formality.Spec (List String → Option String) where
  prop det := ∀ ns, det ns = none ↔ ns.Nodup
  impl := firstRepeated
  satisfies := firstRepeated_eq_none_iff
  counter := adjacentRepeat
  rejects := fun h => by
    have := (h ["a", "b", "a"]).mp (by kernel_decide)
    exact absurd this (by kernel_decide)

/-- Collapse repeated names, last-wins — what `toJson`'s tree map does to an
object's members, and what a member-list view built by reading a tree map back
out would hand a JOSE reader. -/
def collapseLastWins : List (String × ListJson) → List (String × ListJson)
  | [] => []
  | (k, v) :: ms => if ms.any (·.1 == k) then collapseLastWins ms else (k, v) :: collapseLastWins ms

/-- The view a reader gets if it reads the tree map and lists it back. -/
def collapsingParse (s : String) : Except Parse.Error ListJson :=
  (parse s).map fun
    | .obj ms => .obj (collapseLastWins ms)
    | v => v

/-- **The member-list policy**: an object written with a repeated name is
read with the repeat, so a reader can refuse it (RFC 7515 §10.12's first
branch). The counter is the collapsing reader, which can only take the
second branch and cannot say it did. -/
def keepsRepeatsSpec : Formality.Spec (String → Except Parse.Error ListJson) where
  prop p := ((p "{\"alg\":\"RS256\",\"alg\":\"none\"}").toOption.bind duplicateName?) = some "alg"
  impl := fun s => parse s
  satisfies := by kernel_decide
  counter := collapsingParse
  rejects := by kernel_decide


/-- **The read-back policy** (FP-ed7jsfqn): a reader of printed documents
returns, for every printed number-free value, exactly that value — what
`ListJson.parse_print_numFree` proves of `parse`, and what a JOSE producer
needs to know its header reads back. The counter is the collapsing reader:
correct on every object whose names are distinct, so a test suite of
well-formed headers never notices it, and wrong on the first repeated name. -/
def readsBackSpec : Formality.Spec (String → Except Parse.Error ListJson) where
  prop R := ∀ (j : JsonValue) (out : String), JsonValue.print j = some out →
    j.numFree = true → R out = .ok (ofValue j)
  impl := fun s => parse s
  satisfies := fun _ _ h hj => parse_print_numFree h hj
  counter := collapsingParse
  rejects := fun h => by
    have := congrArg (fun r => (Except.toOption r).map names)
      (h (.obj [("a", .str "x"), ("a", .str "y")]) "{\"a\":\"x\",\"a\":\"y\"}" rfl rfl)
    exact absurd this (by kernel_decide)

end ListJson
end Rfc8259
