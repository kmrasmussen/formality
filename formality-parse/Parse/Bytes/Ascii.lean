-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module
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

public section
/-!
# `Parse.Ascii` — what a byte-level fact says about a `String`'s characters

Several grammars are checked on bytes (percent-encoding, base64, cookie
octets) while their consumers reason about `String`s as `List Char` (an HTTP
`Authorization` reader splits a `Basic` credential at the first `':'`
*character*). Crossing that line needs one fact about UTF-8:

> if every byte of `s.toUTF8` satisfies a predicate that only ASCII bytes can
> satisfy, then every character of `s` is ASCII, and its byte satisfies it.

That is `chars_of_bytes` below. It is true because UTF-8 encodes a character
`≥ 0x80` using *only* bytes `≥ 0x80` (lead bytes `0xC0`–`0xF7`, continuation
bytes `0x80`–`0xBF`), so no byte of a multi-byte character can pass an
ASCII-only predicate, and an ASCII character is its own single byte.

Written for an OAuth client's `client_secret_basic` header — "the header the
client builds is the credential the server parses" needs "percent-encoding
emits no `':'` character", and percent-encoding is specified on bytes.

A leaf: imports nothing, like `Parse.BytesTheory`.
-/

namespace Parse.Ascii

/-- Every byte of a character's UTF-8 encoding is `≥ 0x80` unless the character
is ASCII, in which case the encoding is the single byte itself. -/
theorem utf8EncodeChar_cases (c : Char) :
    (c.toNat < 128 ∧ String.utf8EncodeChar c = [UInt8.ofNat c.toNat])
    ∨ (128 ≤ c.toNat ∧ ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat) := by
  have hv : c.val.toNat = c.toNat := rfl
  have hlt : c.toNat < 4294967296 := c.val.toNat_lt
  unfold String.utf8EncodeChar
  simp only [hv]
  by_cases h1 : c.toNat ≤ 0x7f
  · left; exact ⟨by omega, by simp [h1]⟩
  · right
    refine ⟨by omega, ?_⟩
    intro b hb
    by_cases h2 : c.toNat ≤ 0x7ff
    · simp only [h1, h2, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> simp [UInt8.toNat_ofNat] <;> omega
    · by_cases h3 : c.toNat ≤ 0xffff
      · simp only [h1, h2, h3, ite_false, ite_true, List.mem_cons, List.not_mem_nil,
          or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp [UInt8.toNat_ofNat] <;> omega
      · simp only [h1, h2, h3, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [UInt8.toNat_ofNat] <;> omega

/-- A string's bytes are its characters' encodings, concatenated. -/
theorem toUTF8_data (s : String) :
    s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  have : s.toUTF8 = (s.toList.flatMap String.utf8EncodeChar).toByteArray := by
    rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]; rfl
  rw [this]; simp

/-- **The bridge.** If every byte of `s` satisfies `P`, and `P` holds only of
ASCII bytes, then every character of `s` is ASCII and its byte satisfies `P`. -/
theorem chars_of_bytes (s : String) (P : UInt8 → Prop)
    (hbytes : ∀ b ∈ s.toUTF8.data.toList, P b) (hascii : ∀ b, P b → b.toNat < 128) :
    ∀ c ∈ s.toList, c.toNat < 128 ∧ P (UInt8.ofNat c.toNat) := by
  intro c hc
  have hsub : ∀ b ∈ String.utf8EncodeChar c, P b := by
    intro b hb
    apply hbytes
    rw [toUTF8_data]
    exact List.mem_flatMap.mpr ⟨c, hc, hb⟩
  rcases utf8EncodeChar_cases c with ⟨hlt, henc⟩ | ⟨_, hbig⟩
  · exact ⟨hlt, hsub _ (by rw [henc]; exact List.mem_singleton_self _)⟩
  · exfalso
    -- The encoding is non-empty, and its first byte cannot satisfy `P`.
    have hne : String.utf8EncodeChar c ≠ [] := by
      unfold String.utf8EncodeChar; simp only; split <;> (try split) <;> (try split) <;> simp
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    have := hascii b (hsub b hb)
    have := hbig b hb
    omega

end Parse.Ascii
