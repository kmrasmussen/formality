-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Lexical

/-!
# RFC 8259 §2–§7 — the JSON grammar, as a specification

The ABNF of RFC 8259, transcribed production by production as predicates over a
`Text` — a list of Unicode scalar values (`Char`). Nothing here mentions the
parser or the printer: this file is what `parse` and `print?` are *judged
against* (`Rfc8259/Generator.lean`: every printed text is in the grammar, §10;
`Rfc8259/Complete.lean`: every text in the grammar is accepted, §9).

## Reading it against the RFC

Each definition carries the ABNF line it transcribes. The ABNF operators map
one-to-one:

| ABNF | here |
|---|---|
| `a b` (concatenation) | `t = a ++ b`, with each part satisfying its rule |
| `a / b` (alternation) | `∨` |
| `[ a ]` (optional) | `Opt a` |
| `*a` (repetition) | `Star a` — and `∀ c ∈ t, …` for a repetition of one-character rules |
| `1*a` | `t ≠ [] ∧ …` |
| `%xNN`, `%xNN-MM` | `c.toNat = 0xNN`, `Range 0xNN 0xMM c` |
| `"A"-"F"` in `HEXDIG` | `Range 0x41 0x46 c ∨ Range 0x61 0x66 c` — ABNF string literals are case-insensitive (RFC 5234 §2.3) |

Two choices of representation, both forced by the RFC rather than by
convenience:

* **The alphabet is `Char`.** The ABNF ranges over code points
  (`unescaped = … / %x5D-10FFFF`), not bytes, and §8.1 makes the encoding
  UTF-8. A `Char` is a Unicode scalar value — every code point *except* the
  surrogates `U+D800`–`U+DFFF`, which UTF-8 cannot encode (RFC 3629 §3). So a
  `Text` is exactly what a UTF-8 JSON text can carry; the parser's input
  `s : String` is such a text (`s.toList`).
* **Nesting is indexed.** `Value T d t` says `t` is a value whose arrays and
  objects nest at most `d - 1` deep — the RFC's `value` is `∃ d, Value rfc d t`
  (`Grammatical`). The index is a *count* on the RFC's grammar, not a change
  to it, and it is there because §9 lets a parser limit nesting depth and ours
  does: `parse s maxDepth` is complete for `JsonText within maxDepth`.

## The token languages are parameters

`Value` is stated over `Tokens` — which texts are numbers and which are
strings. `rfc` is the RFC's own (`Number`, `JString`). `within` is the
sub-language our parser accepts under the limits §9 permits ("An
implementation may set limits on the range and precision of numbers … on the
length and character contents of strings"):

* `ExpWithin` — an exponent's value is below `maxExponent` (1000), however
  many leading zeros spell it. `1E400` and `1e00001` are in; `1e1000` is not.
  (Until 2026-11-17 it also bounded the digit count to four, which refused
  `1e00001` — the limit judged the spelling, not the range §9 lets a parser
  limit. Found by the differential farm: J1.)
  (`maxExponent`'s docstring has the denial of service it closes.)
* `ScalarChar` — a `\uXXXX` escape denotes a Unicode scalar value: a
  surrogate escape is accepted only as a high surrogate immediately followed
  by a low one. A lone `\uDEAD` is grammatical (§8.2 says so, and calls the
  behaviour of software receiving it "unpredictable") but denotes no
  character, and Lean's `String` cannot hold it.

`within_sub_rfc` proves `within` is a sub-language of `rfc` — the limits only
ever remove texts.
-/

namespace Rfc8259.Grammar
open Parse

/-- A text: a sequence of Unicode scalar values. -/
abbrev Text := List Char

/-! ## ABNF operators -/

/-- `[ a ]` — optional. -/
def Opt (P : Text → Prop) (t : Text) : Prop := t = [] ∨ P t

/-- `*a` — zero or more repetitions. -/
inductive Star (P : Text → Prop) : Text → Prop
  | nil : Star P []
  | cons {a b : Text} : P a → Star P b → Star P (a ++ b)

/-- `%xLO-HI` — one character in a range of code points. -/
def Range (lo hi : Nat) (c : Char) : Prop := lo ≤ c.toNat ∧ c.toNat ≤ hi

/-! ## §2 — whitespace and the six structural characters -/

/-- One `ws` character: `%x20 / %x09 / %x0A / %x0D` (space, tab, LF, CR). -/
def WsChar (c : Char) : Prop :=
  c.toNat = 0x20 ∨ c.toNat = 0x09 ∨ c.toNat = 0x0A ∨ c.toNat = 0x0D

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )` -/
def Ws (t : Text) : Prop := ∀ c ∈ t, WsChar c

/-- `ws %xNN ws` — the shape of all six structural characters. -/
def Structural (ch : Char) (t : Text) : Prop :=
  ∃ w₁ w₂, Ws w₁ ∧ Ws w₂ ∧ t = w₁ ++ ch :: w₂

/-- `begin-array = ws %x5B ws` -/
def BeginArray : Text → Prop := Structural '['
/-- `begin-object = ws %x7B ws` -/
def BeginObject : Text → Prop := Structural '{'
/-- `end-array = ws %x5D ws` -/
def EndArray : Text → Prop := Structural ']'
/-- `end-object = ws %x7D ws` -/
def EndObject : Text → Prop := Structural '}'
/-- `name-separator = ws %x3A ws` -/
def NameSeparator : Text → Prop := Structural ':'
/-- `value-separator = ws %x2C ws` -/
def ValueSeparator : Text → Prop := Structural ','

/-! ## §3 — the literal names -/

/-- `false = %x66.61.6c.73.65` -/
def falseLit : Text := ['f', 'a', 'l', 's', 'e']
/-- `null = %x6e.75.6c.6c` -/
def nullLit : Text := ['n', 'u', 'l', 'l']
/-- `true = %x74.72.75.65` -/
def trueLit : Text := ['t', 'r', 'u', 'e']

/-! ## §6 — numbers -/

/-- `DIGIT = %x30-39` (RFC 5234 core rule). -/
def Digit (c : Char) : Prop := Range 0x30 0x39 c

/-- `*DIGIT` -/
def Digits (t : Text) : Prop := ∀ c ∈ t, Digit c

/-- `1*DIGIT` -/
def Digits1 (t : Text) : Prop := t ≠ [] ∧ Digits t

/-- `int = zero / ( digit1-9 *DIGIT )`, with `zero = %x30` and
`digit1-9 = %x31-39`. -/
def IntPart (t : Text) : Prop :=
  t = ['0'] ∨ ∃ d ds, Range 0x31 0x39 d ∧ Digits ds ∧ t = d :: ds

/-- `frac = decimal-point 1*DIGIT`, with `decimal-point = %x2E`. -/
def Frac (t : Text) : Prop := ∃ ds, Digits1 ds ∧ t = '.' :: ds

/-- `exp = e [ minus / plus ] 1*DIGIT`, with `e = %x65 / %x45`,
`minus = %x2D`, `plus = %x2B`. The parts are exposed as arguments so the limit
below can speak about the digits. -/
def ExpParts (e : Char) (sign ds : Text) : Prop :=
  (e = 'e' ∨ e = 'E') ∧ (sign = [] ∨ sign = ['-'] ∨ sign = ['+']) ∧ Digits1 ds

/-- `exp` -/
def Exp (t : Text) : Prop := ∃ e sign ds, ExpParts e sign ds ∧ t = e :: (sign ++ ds)

/-- `number = [ minus ] int [ frac ] [ exp ]`, over a choice of `exp` language
(`Number` is the RFC's; `NumberWithin` the limited one). -/
def NumberWith (E : Text → Prop) (t : Text) : Prop :=
  ∃ m i f x, (m = [] ∨ m = ['-']) ∧ IntPart i ∧ Opt Frac f ∧ Opt E x ∧
    t = m ++ i ++ f ++ x

/-- `number` — RFC 8259 §6. -/
def Number : Text → Prop := NumberWith Exp

/-- The decimal value of a digit string. -/
def digitsValue (ds : Text) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 0x30)) 0

/-- **Limit** (§9: "limits on the range … of numbers"): an exponent whose
value is below `maxExponent`. A limit on the *range*, so on the value alone —
never on how many digits (leading zeros included) write it. -/
def ExpWithin (t : Text) : Prop :=
  ∃ e sign ds, ExpParts e sign ds ∧ digitsValue ds < maxExponent ∧
    t = e :: (sign ++ ds)

/-- `number`, under the exponent limit. -/
def NumberWithin : Text → Prop := NumberWith ExpWithin

/-! ## §7 — strings -/

/-- `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF` -/
def Unescaped (c : Char) : Prop :=
  Range 0x20 0x21 c ∨ Range 0x23 0x5B c ∨ Range 0x5D 0x10FFFF c

/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"` (RFC 5234 core
rule; quoted ABNF strings are case-insensitive, so `a`–`f` too). -/
def HexDig (c : Char) : Prop := Digit c ∨ Range 0x41 0x46 c ∨ Range 0x61 0x66 c

/-- The characters `escape` may be followed by, other than `u`:
`%x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74`. -/
def SimpleEscape (c : Char) : Prop :=
  c = '"' ∨ c = '\\' ∨ c = '/' ∨ c = 'b' ∨ c = 'f' ∨ c = 'n' ∨ c = 'r' ∨ c = 't'

/-- ```
char = unescaped /
    escape (
        %x22 / %x5C / %x2F / %x62 / %x66 / %x6E / %x72 / %x74 /
        %x75 4HEXDIG )
escape = %x5C
``` -/
inductive StrChar : Text → Prop
  | unescaped {c : Char} : Unescaped c → StrChar [c]
  | escape {x : Char} : SimpleEscape x → StrChar ['\\', x]
  | u {a b c d : Char} : HexDig a → HexDig b → HexDig c → HexDig d →
      StrChar ['\\', 'u', a, b, c, d]

/-- `quotation-mark *char quotation-mark`, over a choice of `char` language. -/
def Quoted (C : Text → Prop) (t : Text) : Prop :=
  ∃ cs, Star C cs ∧ t = '"' :: (cs ++ ['"'])

/-- `string = quotation-mark *char quotation-mark` — RFC 8259 §7. -/
def JString : Text → Prop := Quoted StrChar

/-- The value of a hexadecimal digit (meaningful under `HexDig`). -/
def hexDigValue (c : Char) : Nat :=
  if c.toNat ≤ 0x39 then c.toNat - 0x30
  else if c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else c.toNat - 0x61 + 10

/-- The 16-bit code unit four hex digits denote. -/
def hex4Value (a b c d : Char) : Nat :=
  ((hexDigValue a * 16 + hexDigValue b) * 16 + hexDigValue c) * 16 + hexDigValue d

/-- **Limit** (§9: "limits on the … character contents of strings"; §8.2):
a `char` sequence that denotes Unicode scalar values. As `StrChar`, except that
a `\uXXXX` naming a UTF-16 surrogate is admitted only as a high surrogate
(`D800`–`DBFF`) immediately followed by a `\uXXXX` low one (`DC00`–`DFFF`) —
the pair is one `ScalarChar` of twelve characters. -/
inductive ScalarChar : Text → Prop
  | unescaped {c : Char} : Unescaped c → ScalarChar [c]
  | escape {x : Char} : SimpleEscape x → ScalarChar ['\\', x]
  | u {a b c d : Char} : HexDig a → HexDig b → HexDig c → HexDig d →
      (hex4Value a b c d < 0xD800 ∨ 0xDFFF < hex4Value a b c d) →
      ScalarChar ['\\', 'u', a, b, c, d]
  | pair {a b c d e f g h : Char} :
      HexDig a → HexDig b → HexDig c → HexDig d →
      HexDig e → HexDig f → HexDig g → HexDig h →
      0xD800 ≤ hex4Value a b c d → hex4Value a b c d ≤ 0xDBFF →
      0xDC00 ≤ hex4Value e f g h → hex4Value e f g h ≤ 0xDFFF →
      ScalarChar ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h]

/-- `string`, under the scalar-value limit. -/
def JStringWithin : Text → Prop := Quoted ScalarChar

/-! ## §3–§5 — values, objects, arrays -/

/-- The token languages a value grammar is stated over. -/
structure Tokens where
  /-- Which texts are `number`s. -/
  number : Text → Prop
  /-- Which texts are `string`s. -/
  string : Text → Prop

/-- RFC 8259's own tokens. -/
def rfc : Tokens := ⟨Number, JString⟩

/-- The tokens under the limits our parser sets (§9). -/
def within : Tokens := ⟨NumberWithin, JStringWithin⟩

/-- `array = begin-array [ value *( value-separator value ) ] end-array`,
over a value language `V`. -/
def ArrayOf (V : Text → Prop) (t : Text) : Prop :=
  ∃ b es e, BeginArray b ∧ EndArray e ∧
    Opt (fun x => ∃ v r, V v ∧
      Star (fun y => ∃ s w, ValueSeparator s ∧ V w ∧ y = s ++ w) r ∧ x = v ++ r) es ∧
    t = b ++ es ++ e

/-- `member = string name-separator value` -/
def MemberOf (S V : Text → Prop) (t : Text) : Prop :=
  ∃ k s v, S k ∧ NameSeparator s ∧ V v ∧ t = k ++ s ++ v

/-- `object = begin-object [ member *( value-separator member ) ] end-object` -/
def ObjectOf (S V : Text → Prop) (t : Text) : Prop :=
  ∃ b ms e, BeginObject b ∧ EndObject e ∧
    Opt (fun x => ∃ m r, MemberOf S V m ∧
      Star (fun y => ∃ s w, ValueSeparator s ∧ MemberOf S V w ∧ y = s ++ w) r ∧
      x = m ++ r) ms ∧
    t = b ++ ms ++ e

/-- `value = false / null / true / object / array / number / string`, with the
nesting of arrays and objects counted: `Value T (d + 1)` admits containers
whose elements are `Value T d`, and `Value T 0` is empty. -/
def Value (T : Tokens) : Nat → Text → Prop
  | 0, _ => False
  | d + 1, t =>
      t = falseLit ∨ t = nullLit ∨ t = trueLit ∨
      ObjectOf T.string (Value T d) t ∨ ArrayOf (Value T d) t ∨
      T.number t ∨ T.string t

/-- `JSON-text = ws value ws` -/
def JsonText (T : Tokens) (d : Nat) (t : Text) : Prop :=
  ∃ w₁ v w₂, Ws w₁ ∧ Value T d v ∧ Ws w₂ ∧ t = w₁ ++ v ++ w₂

/-- **A JSON text** in RFC 8259's sense: in the grammar, at some nesting depth. -/
def Grammatical (t : Text) : Prop := ∃ d, JsonText rfc d t

/-! ## The limits only remove texts -/

theorem star_mono {P Q : Text → Prop} (h : ∀ t, P t → Q t) :
    ∀ {t}, Star P t → Star Q t
  | _, .nil => .nil
  | _, .cons ha hb => .cons (h _ ha) (star_mono h hb)

theorem scalarChar_star_strChar : ∀ {t}, Star ScalarChar t → Star StrChar t
  | _, .nil => .nil
  | _, .cons ha hb => by
    cases ha with
    | unescaped h => exact .cons (.unescaped h) (scalarChar_star_strChar hb)
    | escape h => exact .cons (.escape h) (scalarChar_star_strChar hb)
    | u ha hb' hc hd _ => exact .cons (.u ha hb' hc hd) (scalarChar_star_strChar hb)
    | pair ha hb' hc hd he hf hg hh _ _ _ _ =>
      have := Star.cons (P := StrChar) (.u ha hb' hc hd)
        (Star.cons (.u he hf hg hh) (scalarChar_star_strChar hb))
      simpa using this

theorem jStringWithin_jString {t : Text} (h : JStringWithin t) : JString t := by
  obtain ⟨cs, hcs, rfl⟩ := h
  exact ⟨cs, scalarChar_star_strChar hcs, rfl⟩

theorem expWithin_exp {t : Text} (h : ExpWithin t) : Exp t := by
  obtain ⟨e, s, ds, hp, _, rfl⟩ := h
  exact ⟨e, s, ds, hp, rfl⟩

/-- Leading zeros add nothing to a digit string's value. -/
theorem digitsValue_zeros_append (z : Nat) (ds : Text) :
    digitsValue (List.replicate z '0' ++ ds) = digitsValue ds := by
  unfold digitsValue
  rw [List.foldl_append]
  congr 1
  induction z with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl

/-- **Regression theorem (J1): the exponent limit is on the
value, never the spelling.** Prefix any exponent within the limit with any
number of zeros and it stays within the limit — so `JsonValue.parse_complete`
accepts `1e00001` and `1E+00999`, as RFC 8259 §6 requires (`exp = e [ minus /
plus ] 1*DIGIT` has no leading-zero rule, unlike `int`). False for the old
`ExpWithin`, which also demanded at most four digits: `z = 5` refutes it. -/
theorem expWithin_leading_zeros {e : Char} {sign ds : Text} (hp : ExpParts e sign ds)
    (hv : digitsValue ds < maxExponent) (z : Nat) :
    ExpWithin (e :: (sign ++ (List.replicate z '0' ++ ds))) := by
  obtain ⟨he, hs, hne, hds⟩ := hp
  refine ⟨e, sign, List.replicate z '0' ++ ds, ⟨he, hs, by simp [hne], ?_⟩, ?_, rfl⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [List.eq_of_mem_replicate hc]; unfold Digit Range; decide
    · exact hds c hc
  · rw [digitsValue_zeros_append]; exact hv

theorem numberWithin_number {t : Text} (h : NumberWithin t) : Number t := by
  obtain ⟨m, i, f, x, hm, hi, hf, hx, rfl⟩ := h
  exact ⟨m, i, f, x, hm, hi, hf, hx.imp id expWithin_exp, rfl⟩

theorem arrayOf_mono {V W : Text → Prop} (h : ∀ t, V t → W t) {t : Text}
    (ha : ArrayOf V t) : ArrayOf W t := by
  obtain ⟨b, es, e, hb, he, hes, rfl⟩ := ha
  refine ⟨b, es, e, hb, he, hes.imp id ?_, rfl⟩
  rintro ⟨v, r, hv, hr, rfl⟩
  exact ⟨v, r, h _ hv, star_mono (fun y ⟨s, w, hs, hw, hy⟩ => ⟨s, w, hs, h _ hw, hy⟩) hr, rfl⟩

theorem memberOf_mono {S S' V W : Text → Prop} (hs : ∀ t, S t → S' t) (h : ∀ t, V t → W t)
    {t : Text} (hm : MemberOf S V t) : MemberOf S' W t := by
  obtain ⟨k, s, v, hk, hsep, hv, rfl⟩ := hm
  exact ⟨k, s, v, hs _ hk, hsep, h _ hv, rfl⟩

theorem objectOf_mono {S S' V W : Text → Prop} (hs : ∀ t, S t → S' t) (h : ∀ t, V t → W t)
    {t : Text} (ho : ObjectOf S V t) : ObjectOf S' W t := by
  obtain ⟨b, ms, e, hb, he, hms, rfl⟩ := ho
  refine ⟨b, ms, e, hb, he, hms.imp id ?_, rfl⟩
  rintro ⟨m, r, hm, hr, rfl⟩
  exact ⟨m, r, memberOf_mono hs h hm,
    star_mono (fun y ⟨s, w, hsep, hw, hy⟩ => ⟨s, w, hsep, memberOf_mono hs h hw, hy⟩) hr, rfl⟩

/-- **The limited grammar is a sub-language of RFC 8259's**, at every depth. -/
theorem value_within_rfc : ∀ (d : Nat) (t : Text), Value within d t → Value rfc d t
  | 0, _, h => h
  | d + 1, t, h => by
    rcases h with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (objectOf_mono (fun _ => jStringWithin_jString) (value_within_rfc d) h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (arrayOf_mono (value_within_rfc d) h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (numberWithin_number h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (jStringWithin_jString h))))))

theorem within_sub_rfc {d : Nat} {t : Text} (h : JsonText within d t) : Grammatical t := by
  obtain ⟨w₁, v, w₂, h1, hv, h2, rfl⟩ := h
  exact ⟨d, w₁, v, w₂, h1, value_within_rfc d v hv, h2, rfl⟩

/-! ## §3: a value is one of seven kinds -/

/-- **RFC 8259 §3, as the grammar states it**: a value is exactly one of
`false`, `null`, `true`, an object, an array, a number or a string. This is
`Value`'s definition read back — the transcription of the `value` production —
and is stated so a reader can see the seven alternatives without unfolding. -/
theorem value_kinds (T : Tokens) (d : Nat) (t : Text) :
    Value T (d + 1) t ↔
      t = falseLit ∨ t = nullLit ∨ t = trueLit ∨
      ObjectOf T.string (Value T d) t ∨ ArrayOf (Value T d) t ∨
      T.number t ∨ T.string t := Iff.rfl

end Rfc8259.Grammar
