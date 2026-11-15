-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Proofs here reduce core String/ByteArray bodies, which modules do not export:
-- visible to this file only.
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Iter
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
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Prelude
import all Init.Data.Array.Basic
import all Init.Data.Nat.ToString

public section

/-!
# UTF-8 facts about `String`, in bytes

What a byte-level parser needs to know about `String.toUTF8` and
`String.utf8ByteSize` that Lean's core library (v4.35) does not state:

* **decoding inverts encoding** — `fromUTF8?_toUTF8`. Core has the pieces
  (`String.isValidUTF8`, `String.toUTF8_eq_toByteArray`) but not the composite;
* **ASCII is its own encoding** — `utf8EncodeChar_ascii`,
  `toUTF8_data_ofList_ascii` and their size and indexing forms: a string of
  code points `≤ 127` is one byte per character, byte `i` being character `i`;
* **sizes** — a string's byte size is the sum of its characters'
  (`utf8ByteSize_ofList`, `utf8ByteSize_eq_sum`, `utf8ByteSize_join`), at least
  its length and at most four times it (`length_le_utf8ByteSize`,
  `utf8ByteSize_le_four_mul_length`);
* `toUTF8_append`, and `char_toNat_le` (a `Char` is a Unicode scalar value).

Not one of them mentions a grammar. They were written for the JSON round trip
(`Rfc8259/RoundTrip.lean`, `Number.lean`, `Size.lean`) and moved here on
2026-11-12 (FP-wm6mdjn5), names unchanged, namespace `Parse.Rfc8259` →
`Parse`, so that HTTP (`Rfc9112/Request.lean`), JSON Pointer and the packages
downstream (formality-jose, parfit-frontdesk) reach them without reaching JSON.

**Upstream candidates.** `fromUTF8?_toUTF8`, `toUTF8_append`,
`utf8ByteSize_ofList`, `utf8ByteSize_join`, `length_le_utf8ByteSize` and
`utf8ByteSize_le_four_mul_length` are statements about core's `String` alone
and belong in `Init/Data/String/Lemmas` (as `String.fromUTF8?_toUTF8` etc.);
checked absent from the v4.35.0 sources on 2026-11-12. `utf8EncodeChar_ascii`
is the ASCII case of `Parse.Ascii.utf8EncodeChar_cases`.

`String.toUTF8` is `@[extern "lean_string_to_utf8"]`, which usually means no
kernel reduction. These are nevertheless provable, because the attribute
supplies a *compiler* implementation while the Lean definition
(`a.toByteArray`) remains the one the kernel unfolds. The FFI is an
optimisation here, not an axiom.
-/

namespace Parse

/-! ## Decoding inverts encoding -/

/-- Decoding a string's own UTF-8 bytes returns the string. -/
theorem ofByteArray_toByteArray (s : String) (h : s.toByteArray.IsValidUTF8) :
    String.ofByteArray s.toByteArray h = s :=
  (String.append_left_inj s).mp rfl

/-- `String.fromUTF8?` inverts `String.toUTF8`. The lemma the string case of
every round-trip law over text rests on (JSON's strings, JSON Pointer's
fragments, JWS's decoded segments). -/
theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  simp only [String.toUTF8_eq_toByteArray]
  rw [dite_eq_left s.isValidUTF8]
  rw [show String.fromUTF8 s.toByteArray s.isValidUTF8 = s from
        ofByteArray_toByteArray s s.isValidUTF8]

/-- A `Char` is at most `U+10FFFF` (a Unicode scalar value). Used by the JSON
grammar's soundness proof (`Rfc8259/Sound.lean`) and the printer's
(`Rfc8259/Generator.lean`). -/
theorem char_toNat_le (c : Char) : c.toNat ≤ 0x10FFFF := by
  have := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at this
  have h : c.toNat = c.val.toNat := rfl
  omega

/-- `toUTF8` distributes over string append (definitionally). -/
theorem toUTF8_append (a b : String) : (a ++ b).toUTF8 = a.toUTF8 ++ b.toUTF8 :=
  ByteArray.ext rfl

/-! ## ASCII: one byte per character -/

/-- A `Char` with code point ≤ 127 encodes to a single byte. -/
theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat ≤ 127) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  show (if c.val.toNat ≤ 127 then _ else _) = _
  rw [ite_eq_left (show c.val.toNat ≤ 127 from h)]
  rfl

/-- The bytes of a string of ASCII characters are that char list mapped through
`UInt8.ofNat ∘ Char.toNat`. -/
theorem toUTF8_data_ofList_ascii :
    ∀ (l : List Char), (∀ c ∈ l, c.toNat ≤ 127) →
      (String.ofList l).toUTF8.data.toList = l.map (fun c => UInt8.ofNat c.toNat) := by
  intro l hall
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  show (List.toByteArray (List.flatMap String.utf8EncodeChar l)).data.toList = _
  rw [List.data_toByteArray, List.toList_toArray]
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, utf8EncodeChar_ascii (hall a (by simp)),
        List.map_cons, List.singleton_append]
    exact congrArg _ (ih (fun c hc => hall c (by simp [hc])))

/-- An all-ASCII string has one byte per character. -/
theorem ofList_bytes_size (l : List Char) (h : ∀ c ∈ l, c.toNat ≤ 127) :
    (String.ofList l).toUTF8.size = l.length := by
  have h2 := toUTF8_data_ofList_ascii l h
  show (String.ofList l).toUTF8.data.size = _
  have : (String.ofList l).toUTF8.data.toList.length = l.length := by rw [h2]; simp
  simpa using this

/-- Byte `i` of an all-ASCII string is character `i`'s code point. -/
theorem ofList_bytes_getElem (l : List Char) (h : ∀ c ∈ l, c.toNat ≤ 127)
    (i : Nat) (hi : i < (String.ofList l).toUTF8.size) :
    (String.ofList l).toUTF8[i] = UInt8.ofNat (l[i]'(by
      rw [ofList_bytes_size l h] at hi; exact hi)).toNat := by
  have h2 := toUTF8_data_ofList_ascii l h
  have hsz := ofList_bytes_size l h
  show (String.ofList l).toUTF8.data[i] = _
  have hg : (String.ofList l).toUTF8.data.toList[i]?
      = ((l.map (fun c => UInt8.ofNat c.toNat))[i]?) := by rw [h2]
  rw [List.getElem?_eq_getElem (by simpa [hsz] using hi)] at hg
  rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hsz] at hi; exact hi)] at hg
  simp only [Option.map_some] at hg
  simpa using Option.some.inj hg

/-! ## Byte sizes -/

/-- A string's UTF-8 size is the sum of its characters' — what `String.ofList`
lays down. -/
theorem utf8ByteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = (l.map Char.utf8Size).sum := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [show c :: cs = [c] ++ cs from rfl, String.ofList_append, String.utf8ByteSize_append, ih]
    simp [String.utf8ByteSize_singleton]

theorem utf8ByteSize_eq_sum (s : String) : s.utf8ByteSize = (s.toList.map Char.utf8Size).sum := by
  conv => lhs; rw [← String.ofList_toList (s := s)]
  exact utf8ByteSize_ofList _

/-- **A string has at most as many characters as bytes.** -/
theorem length_le_utf8ByteSize (s : String) : s.length ≤ s.utf8ByteSize := by
  rw [utf8ByteSize_eq_sum, ← String.length_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons c cs ih =>
    have := Char.utf8Size_pos c
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- **…and at most four bytes per character** (`Char.utf8Size_le_four`). -/
theorem utf8ByteSize_le_four_mul_length (s : String) : s.utf8ByteSize ≤ 4 * s.length := by
  rw [utf8ByteSize_eq_sum, ← String.length_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons c cs ih =>
    have := Char.utf8Size_le_four c
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem utf8ByteSize_join (l : List String) : (String.join l).utf8ByteSize = (l.map String.utf8ByteSize).sum := by
  induction l with
  | nil => simp [String.join_nil]
  | cons s ss ih => simp [String.join_cons, String.utf8ByteSize_append, ih]

end Parse
