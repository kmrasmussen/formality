-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc4648.Codec
-- `import all`: `base16_padCount` reasons about `Scheme.padCount`, which no
-- other package needs; this package's own proofs see its own bodies.
import all Rfc4648.Codec

/-!
# `Rfc4648.Encoding` — the encodings RFC 4648 names, and text typed by encoding

## The encodings

| `Encoding` | RFC 4648 | alphabet | quantum | final quantum |
|---|---|---|---|---|
| `base64` | §4 "base64" | Table 1 | 3 octets, 4 characters | padded |
| `base64url` | §5 "base64url" | Table 2 | 3, 4 | padded |
| `base64urlUnpadded` | §5 with §3.2's exception | Table 2 | 3, 4 | unpadded |
| `base32` | §6 "base32" | Table 3 | 5, 8 | padded |
| `base32hex` | §7 "base32hex" | Table 4 | 5, 8 | padded |
| `base16` | §8 "base16" | Table 5 | 1, 2 | (never needs it) |
| `base16Lower` | §8, lower case | Table 5, lower | 1, 2 | (never needs it) |

`base64urlUnpadded` exists because §3.2 lets "the specification referring to
this document" waive padding, and two such specifications are the tree's
largest base64 users: JOSE (RFC 7515 §2, *"Base64url Encoding … with all
trailing '=' characters omitted"*) and our signed cookies (a cookie value
where `=` is a separator). It is a separate encoding, not a flag on
`base64url`: a padded and an unpadded base64url string are different texts.

## Text typed by its encoding

`Text e` is a string together with the proof that it is the `e`-encoding of
some bytes — which it carries. The point is the index: `Text .base64` and
`Text .base64url` are different types, so a function that needs §4 base64
(HTTP Basic credentials, RFC 7617 §2; a `data:` URL, RFC 2397) can say so
and cannot be handed the other. That confusion is not hypothetical:
`Oauth.basicAuthHeader` built `"client_secret_basic"` with unpadded base64url
until 2026-09-27.

* `encode e bytes : Text e` — total;
* `Text.parse? e s : Option (Text e)` — strict: `none` unless `s` is exactly
  the encoding of something (`Scheme.encode_decode`);
* `decode e s : Option ByteArray` — the two together.

Both directions are proved at the `String` level (`decode_encodeString`,
`encodeString_of_decode`): an encoding is ASCII, so its UTF-8 is itself.
-/

public section

namespace Rfc4648

/-! ## The schemes

`@[expose]`d, with `Encoding.scheme` (FP-cgdv0as7): each is the RFC's own
parameter table (group size, alphabet, padding), and the §5/§7 statements
below compute with them. The encoder and decoder (`Rfc4648.Codec`) stay
unexposed: they are reached through their theorems. -/

/-- §4: Table 1, 24-bit groups as 4 characters, padded. -/
@[expose] def Scheme.base64 : Scheme where
  alphabet := Alphabet.base64
  q := 3
  c := 4
  padded := true
  quantum := rfl
  q_pos := by decide
  bits_pos := by decide
  bits_le := by decide

/-- §6: Table 3, 40-bit groups as 8 characters, padded. -/
@[expose] def Scheme.base32 : Scheme where
  alphabet := Alphabet.base32
  q := 5
  c := 8
  padded := true
  quantum := rfl
  q_pos := by decide
  bits_pos := by decide
  bits_le := by decide

/-- §8: Table 5, one octet as 2 characters. A full code word is always
available, so the padding flag is never exercised (`base16_padCount`). -/
@[expose] def Scheme.base16 : Scheme where
  alphabet := Alphabet.base16
  q := 1
  c := 2
  padded := true
  quantum := rfl
  q_pos := by decide
  bits_pos := by decide
  bits_le := by decide

/-- An RFC 4648 encoding, by the name the RFC gives it. -/
inductive Encoding where
  | base64
  | base64url
  | base64urlUnpadded
  | base32
  | base32hex
  | base16
  | base16Lower
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- Each encoding's scheme. §5 and §7 are stated as "identical, except for the
alphabet", and so are these (`base64url_scheme`, `base32hex_scheme`). -/
@[expose] def Encoding.scheme : Encoding → Scheme
  | .base64 => Scheme.base64
  | .base64url => { Scheme.base64 with alphabet := Alphabet.base64url }
  | .base64urlUnpadded => { Scheme.base64 with alphabet := Alphabet.base64url }.unpadded
  | .base32 => Scheme.base32
  | .base32hex => { Scheme.base32 with alphabet := Alphabet.base32hex }
  | .base16 => Scheme.base16
  | .base16Lower => { Scheme.base16 with alphabet := Alphabet.base16Lower }

/-- §5: *"This encoding is technically identical to the previous one, except
for the 62:nd and 63:rd alphabet character"* — the same scheme as §4 but for
the table. -/
theorem base64url_scheme :
    Encoding.base64url.scheme = { Encoding.base64.scheme with alphabet := Alphabet.base64url } := rfl

/-- §7: *"This encoding is identical to the previous one, except for the
alphabet."* -/
theorem base32hex_scheme :
    Encoding.base32hex.scheme = { Encoding.base32.scheme with alphabet := Alphabet.base32hex } := rfl

/-- §5 with §3.2's exception: base64url, the final quantum unpadded. -/
theorem base64urlUnpadded_scheme :
    Encoding.base64urlUnpadded.scheme = Encoding.base64url.scheme.unpadded := rfl

/-- Unpadded base64url's parameters, in the form `Scheme`'s §4 theorems
(`Scheme.encode_bits6_cons3`, `Scheme.encode_bits6_one`,
`Scheme.encode_bits6_two`, `Scheme.padding_of_padded_false`) take them: 6-bit characters, 3-octet quanta, no
`=`. With those, a client computes an encoding on closed octets by citing
the RFC rather than evaluating the codec (FP-npwac33f). -/
theorem base64urlUnpadded_bits : Encoding.base64urlUnpadded.scheme.alphabet.bits = 6 := rfl
theorem base64urlUnpadded_q : Encoding.base64urlUnpadded.scheme.q = 3 := rfl
theorem base64urlUnpadded_padded : Encoding.base64urlUnpadded.scheme.padded = false := rfl

/-- §8: *"Unlike base 32 and base 64, no special padding is necessary since a
full code word is always available."* -/
theorem base16_padCount (e : Encoding) (he : e = .base16 ∨ e = .base16Lower) (n : Nat) :
    e.scheme.padCount (sig e.scheme.alphabet.bits n) = 0 := by
  rcases he with rfl | rfl <;>
  · simp only [Scheme.padCount, Encoding.scheme, Scheme.base16, Alphabet.base16, Alphabet.base16Lower, sig]
    omega

/-- §8: Base 16 is "case-insensitive": the lower-case table is the upper-case
one with each letter lowered. -/
theorem base16Lower_table :
    Alphabet.base16Lower.chars = Alphabet.base16.chars.map Char.toLower := by
  decide +kernel

/-! ## Every encoding is ASCII -/

/-- Every character of every encoding is US-ASCII (§4: "a 65-character subset
of US-ASCII"). -/
theorem encode_ascii (e : Encoding) (bs : List UInt8) : ∀ x ∈ e.scheme.encode bs, x.toNat < 128 := by
  intro x hx
  rcases e.scheme.mem_encode bs x hx with ⟨i, hi, rfl⟩ | ⟨-, rfl⟩
  · have := (e.scheme.alphabet.enc_printable hi).2.1; omega
  · decide

/-- Bytes as the `String` with one `Char` per byte; exact for ASCII
(`asciiString_toByteArray`). -/
def asciiString (l : List UInt8) : String := String.ofList (l.map fun b => Char.ofNat b.toNat)

/-- `asciiString`, stated: one `Char` per byte, its code. -/
theorem asciiString_eq (l : List UInt8) :
    asciiString l = String.ofList (l.map fun b => Char.ofNat b.toNat) := (rfl)

theorem utf8EncodeChar_ascii {b : UInt8} (h : b.toNat < 128) :
    String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
  have hv : b.toNat.isValidChar := Or.inl (by omega)
  simp [String.utf8EncodeChar, Char.ofNat, hv, Char.ofNatAux]
  intro; omega

/-- For ASCII bytes, the string's UTF-8 is the bytes themselves. -/
theorem asciiString_toByteArray : ∀ (l : List UInt8), (∀ c ∈ l, c.toNat < 128) →
    (asciiString l).toByteArray = l.toByteArray
  | [], _ => by simp [asciiString]
  | b :: l, h => by
    have ih := asciiString_toByteArray l (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hb := h b List.mem_cons_self
    simp only [asciiString, String.toByteArray_ofList, List.map_cons] at ih ⊢
    rw [List.utf8Encode_cons, ih, List.utf8Encode_singleton, utf8EncodeChar_ascii hb]
    rw [← List.toByteArray_append]
    rfl

theorem toByteArray_data_toList (bs : ByteArray) : bs.data.toList.toByteArray = bs :=
  ByteArray.ext (by simp [List.data_toByteArray])

/-! ## Strings and byte arrays -/

/-- The `e`-encoding of `bs`, as a string. -/
def encodeString (e : Encoding) (bs : ByteArray) : String := asciiString (e.scheme.encode bs.data.toList)

/-- **Every character of an encoded string is a table character or `=`**
(§3.1, §3.2, §4): `Scheme.mem_encode` at the `String` level, over the alphabet's
printed `chars`. What a client needs to show the output fits a grammar
(a header's token68, a CSP source) without unfolding `encodeString`. -/
theorem mem_encodeString (e : Encoding) (bs : ByteArray) :
    ∀ c ∈ (encodeString e bs).toList, c ∈ e.scheme.alphabet.chars ∨ c = '=' := by
  intro c hc
  simp only [encodeString, asciiString, String.toList_ofList, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  rcases e.scheme.mem_encode _ b hb with ⟨i, hi, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl (e.scheme.alphabet.enc_mem_chars hi)
  · exact Or.inr (by decide)

/-- Decode a string, strictly: its UTF-8 must be exactly the `e`-encoding of
some bytes. A non-ASCII character is bytes ≥ 128, which no table holds. -/
def decode (e : Encoding) (s : String) : Option ByteArray :=
  (e.scheme.decode s.toByteArray.data.toList).map List.toByteArray

theorem encodeString_toByteArray (e : Encoding) (bs : ByteArray) :
    (encodeString e bs).toByteArray = (e.scheme.encode bs.data.toList).toByteArray :=
  asciiString_toByteArray _ (encode_ascii e _)

/-- **Round trip**, at the `String` level. -/
theorem decode_encodeString (e : Encoding) (bs : ByteArray) : decode e (encodeString e bs) = some bs := by
  simp only [decode, encodeString_toByteArray, List.toList_data_toByteArray, Scheme.decode_encode,
    Option.map_some, toByteArray_data_toList]

/-- **The string is the encoder's bytes, one character each** (§3.1: the
encoded output is US-ASCII). The `String` layer's meaning, stated so a client
computes an encoding on closed data through `Scheme.encode_quantum` and the
tables rather than through this function's body (FP-npwac33f). -/
theorem encodeString_eq_ofList (e : Encoding) (bs : ByteArray) :
    encodeString e bs = String.ofList ((e.scheme.encode bs.data.toList).map fun b => Char.ofNat b.toNat) :=
  (rfl)

/-- **Every character of an encoded string is printable US-ASCII** (`!` …
`~`; §4: the alphabet and `=` are all printable): `mem_encodeString` with the
tables' printability. What a client whose grammar is "printable ASCII" (a
WebAuthn user name, a header token) needs, without unfolding `encodeString`. -/
theorem printable_encodeString (e : Encoding) (bs : ByteArray) :
    ∀ c ∈ (encodeString e bs).toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  intro c hc
  simp only [encodeString, asciiString, String.toList_ofList, List.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  have hr : 33 ≤ x.toNat ∧ x.toNat ≤ 126 := by
    rcases e.scheme.mem_encode _ x hx with ⟨i, hi, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨(e.scheme.alphabet.enc_printable hi).1, (e.scheme.alphabet.enc_printable hi).2.1⟩
    · decide
  have hv : x.toNat.isValidChar := Or.inl (by omega)
  have hc : (Char.ofNat x.toNat).toNat = x.toNat := by simp [Char.ofNat, hv, Char.ofNatAux]
  rw [hc]; exact hr

/-- **An unpadded encoding holds table characters only** (§3.2's exception:
no `=`): `mem_encodeString` without its padding case. What a client needs to
show an unpadded encoding fits a character class (RFC 7636's unreserved
characters, a JWS segment) by deciding over the printed table. -/
theorem mem_encodeString_of_unpadded {e : Encoding} (hp : e.scheme.padded = false) (bs : ByteArray) :
    ∀ c ∈ (encodeString e bs).toList, c ∈ e.scheme.alphabet.chars := by
  intro c hc
  simp only [encodeString, asciiString, String.toList_ofList, List.mem_map] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  rcases e.scheme.mem_encode _ b hb with ⟨i, hi, rfl⟩ | ⟨hpd, -⟩
  · exact e.scheme.alphabet.enc_mem_chars hi
  · rw [hp] at hpd; cases hpd

/-- **An unpadded encoding of m octets has ⌈8m / bits⌉ characters**
(`Scheme.length_unpadded`, at the `String` level; `sig_eq` gives the
formula). -/
theorem length_encodeString_of_unpadded {e : Encoding} (hp : e.scheme.padded = false) (bs : ByteArray) :
    (encodeString e bs).length = sig e.scheme.alphabet.bits bs.size := by
  simp only [encodeString, asciiString, String.length_ofList, List.length_map]
  rw [← e.scheme.unpadded_eq_self hp, Scheme.length_unpadded, Scheme.unpadded_alphabet]
  simp

/-- **The empty input encodes to the empty string**, in every encoding
(§10's first vector of each, `BASE64("") = ""`, for all five). Stated so
that a client needing the fact cites it instead of evaluating the codec
(FP-npwac33f: the codec's bodies are not exposed). -/
@[simp] theorem encodeString_empty (e : Encoding) : encodeString e ByteArray.empty = "" := by
  simp [encodeString, asciiString, Scheme.encode_nil]

/-- **The empty string decodes to the empty input**, in every encoding:
`encodeString_empty` read backwards. What `formality-jose` (an empty JWS
segment) and `formality-webauthn` (an empty user handle) evaluated the
decoder for until FP-npwac33f. -/
@[simp] theorem decode_empty (e : Encoding) : decode e "" = some ByteArray.empty := by
  simpa using decode_encodeString e ByteArray.empty

/-- **Only the empty input encodes to the empty string**: a nonempty input
has a nonempty encoding (`Scheme.encode_ne_nil`). What `formality-jose` (no
JWS segment of nonempty octets is empty) and `formality-webauthn` (a user
handle's fallback name is not empty) need. -/
theorem encodeString_eq_empty_iff (e : Encoding) (bs : ByteArray) :
    encodeString e bs = "" ↔ bs = ByteArray.empty := by
  constructor
  · intro h
    have := decode_encodeString e bs
    rw [h, decode_empty] at this
    exact (Option.some.inj this).symm
  · rintro rfl; exact encodeString_empty e

/-- **Canonicality**, at the `String` level: a string that decodes is the
encoding of what it decoded to. -/
theorem encodeString_of_decode {e : Encoding} {s : String} {bs : ByteArray}
    (h : decode e s = some bs) : encodeString e bs = s := by
  simp only [decode, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  have he := e.scheme.encode_decode _ hl
  rw [← String.toByteArray_inj, encodeString_toByteArray, List.toList_data_toByteArray, he,
    toByteArray_data_toList]

/-- No two strings decode to the same bytes. -/
theorem decode_injective {e : Encoding} {s t : String} {bs : ByteArray}
    (hs : decode e s = some bs) (ht : decode e t = some bs) : s = t := by
  rw [← encodeString_of_decode hs, ← encodeString_of_decode ht]

/-- **A string that decodes holds only encoding characters**: a character
that is no alphabet entry (and, in a padded scheme, not `=`) does not occur in
any string `decode e` accepts.

The fact token formats built on this codec use as a delimiter argument —
`Crypto.signToken` splits at `.` because `.` "is not in the base64url
alphabet" — as a theorem rather than a sentence. -/
theorem not_mem_of_decode {e : Encoding} {s : String} {bs : ByteArray}
    (h : decode e s = some bs) {c : Char}
    (hc : ∀ i, i < 2 ^ e.scheme.alphabet.bits → (e.scheme.alphabet.enc i).toNat ≠ c.toNat)
    (hp : e.scheme.padded = true → pad.toNat ≠ c.toNat) : c ∉ s.toList := by
  rw [← encodeString_of_decode h]
  intro hm
  simp only [encodeString, asciiString, String.toList_ofList, List.mem_map] at hm
  obtain ⟨x, hx, hxc⟩ := hm
  have hasc := encode_ascii e _ x hx
  have hcx : c.toNat = x.toNat := by
    have hv : x.toNat.isValidChar := Or.inl (by omega)
    rw [← hxc]
    simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]
  rcases e.scheme.mem_encode _ x hx with ⟨i, hi, rfl⟩ | ⟨hpd, rfl⟩
  · exact hc i hi hcx.symm
  · exact hp hpd hcx.symm

/-- **No `.` in unpadded base64url** (§5's table is `A–Z a–z 0–9 - _`). -/
theorem base64urlUnpadded_no_dot {s : String} {bs : ByteArray}
    (h : decode .base64urlUnpadded s = some bs) : '.' ∉ s.toList :=
  not_mem_of_decode h (by decide +kernel) (by decide)

/-! ## `Text e` -/

/-- A string that is the `e`-encoding of `bytes`. The constructor is public
and needs no guarding: its third field is the proof that the other two agree,
so no `Text` can hold a string that is not the encoding of its bytes. -/
structure Text (e : Encoding) where
  /-- The encoded characters. -/
  toString : String
  /-- What they encode. -/
  bytes : ByteArray
  spec : encodeString e bytes = toString

/-- Encode: total. -/
def encode (e : Encoding) (bs : ByteArray) : Text e := ⟨encodeString e bs, bs, rfl⟩

/-- Parse a string as `e`-text, strictly (§3.3, §3.5): `none` unless it is
exactly the encoding of something. -/
def Text.parse? (e : Encoding) (s : String) : Option (Text e) :=
  match h : decode e s with
  | some bs => some ⟨s, bs, encodeString_of_decode h⟩
  | none => none

instance {e : Encoding} : ToString (Text e) := ⟨Text.toString⟩

namespace Text

variable {e : Encoding}

/-- A text is determined by its bytes. -/
theorem ext_bytes : ∀ {t u : Text e}, t.bytes = u.bytes → t = u
  | ⟨s, b, hs⟩, ⟨s', b', hs'⟩, h => by
    simp only at h; subst h
    have : s = s' := hs.symm.trans hs'
    subst this; rfl

/-- …and by its string. -/
theorem ext_toString {t u : Text e} (h : t.toString = u.toString) : t = u := by
  apply ext_bytes
  have ht := decode_encodeString e t.bytes
  have hu := decode_encodeString e u.bytes
  rw [t.spec, h] at ht
  rw [u.spec] at hu
  exact Option.some.inj (ht.symm.trans hu)

theorem decode_toString (t : Text e) : decode e t.toString = some t.bytes := by
  rw [← t.spec, decode_encodeString]

@[simp] theorem bytes_encode (bs : ByteArray) : (encode e bs).bytes = bs := (rfl)

@[simp] theorem toString_encode (bs : ByteArray) : (encode e bs).toString = encodeString e bs := (rfl)

theorem encode_bytes (t : Text e) : encode e t.bytes = t := ext_bytes rfl

/-- Parsing a text's own string gives the text back. -/
theorem parse?_toString (t : Text e) : Text.parse? e t.toString = some t := by
  unfold Text.parse?
  split
  · rename_i bs h
    rw [decode_toString] at h
    cases h
    exact congrArg some (ext_bytes rfl)
  · rename_i h
    rw [decode_toString] at h
    cases h

/-- What `parse?` accepts it accepts with the string unchanged. -/
theorem toString_of_parse? {s : String} {t : Text e} (h : Text.parse? e s = some t) : t.toString = s := by
  unfold Text.parse? at h
  split at h
  · cases h; rfl
  · cases h

theorem parse?_eq_none {s : String} : Text.parse? e s = none ↔ decode e s = none := by
  unfold Text.parse?
  split <;> simp_all

end Text

/-- `decode` is `parse?` then `bytes`. -/
theorem decode_eq (e : Encoding) (s : String) : decode e s = (Text.parse? e s).map Text.bytes := by
  unfold Text.parse?
  split <;> simp_all

end Rfc4648
