-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Bytes
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A Worker module links this; its initializer must not call `lean_initialize()`.
#lean_free_at_runtime

public section

/-! **Exposed bodies**: `encode`, `decode`, `Fits`, `Total`, `iso`, `refine`, `unit`, `bool`, `nat`, `natLt`, `uint64`, `uint32`, `uint8`, `int`, `int64`, `bytes`, `string`, `prod`, `option`, `sum`, `except`, `list`, `array`; and `byteLen`, `payload`, `bigValue`, `bigOf`, `stripBig`, `normBig`, `normBigList`, `normBigPairs`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its statement, and a
type-level construction is one code elsewhere is typed against. -/

/-!
# `Effects.Codec` — a value as deterministic CBOR, with the round trip proved

What crosses a host boundary (`Effects.Boundary`) is an operation and, later,
its answer. Both are bytes, and this module is how a Lean value becomes bytes
and back.

## The choice: CBOR, deterministically encoded

An earlier experiment in this project used a hand-written length-prefixed
format, mirrored by hand in JavaScript and checked on a corpus. Two things are wrong with taking that into a package: it is a
second binary format nobody else speaks, and its JavaScript half agrees with
the Lean half only on the corpus. **RFC 8949 (CBOR)** is a standard binary
encoding with decoders in every host language, and `formality-rfc8949` already
has, without `sorry` or axiom, a total decoder that accepts exactly the
well-formed encodings and §4.2.1's deterministic encoder with its decoder
(`Rfc8949.decodeDet_encodeDet`, `decodeDet_canonical`). So the host speaks a
standard, and this side's round trip is a theorem about the standard's own
encoder.

JSON (`formality-parse`'s `JsonValue`) was the other candidate. Rejected: the
boundary carries byte strings (request and response bodies, SQL blobs), which
JSON can only carry re-encoded, and it needs no text.

## What a `Codec` is

A map into §2's data model (`Rfc8949.Value`) and a partial map back, with four
laws, each a field so that no codec exists without them:

* `dec_enc` — decoding an encoding gives the value back;
* `enc_dec` — **decoding is strict**: whatever decodes is the encoding of what
  it decodes to. With `Rfc8949.decodeDet_canonical` this makes the byte level
  non-malleable: one value, one byte string (`decode_sound`);
* `plain`, `distinct` — the value survives deterministic encoding unchanged
  (no map whose order the encoder would sort, no duplicate key);
* `nesting_le` — a bound on nesting depth, which is the decoder's recursion
  limit: a host that sends ten thousand nested arrays is refused at the
  codec's depth, never recursed into.

The one thing a codec cannot promise for every value is that it fits: CBOR
lengths stop at 2^64 (`Rfc8949.Value.encodable`), and a Lean `ByteArray`,
`String` or `List` has no proved bound on its size. Integers beyond 64 bits are
RFC 8949 §3.4.3 bignums (`Codec.nat`, `Codec.int`), so for them
too the only limit left is a length — the payload's. So the byte-level round
trip carries `Fits` as a premise, which is `True` for every fixed-width codec
(`Codec.Total`), and is a length bound where a string, a list or an integer
occurs (`nat_fits_iff`). No codec over an infinite type can be total: the
encodable items of bounded nesting are finitely many (`nat_not_total`).
A value that does not fit is encoded as the empty byte string — nothing,
never another value's bytes (`encode_sound`, `decode_encode_eq`). Making that
refusal unrepresentable instead — a payload type whose bound is part of its
type — is what `Effects.Bounded` does.
-/

namespace Effects

open Rfc8949

universe u

/-! ## Facts about arrays, which every composite codec is -/

namespace Codec

theorem keysDistinctList_eq (xs : List Value) :
    Value.keysDistinctList xs = xs.all Value.keysDistinct := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.keysDistinctList, ih]

theorem plain_array {xs : List Value} (h : ∀ x ∈ xs, x.toDet.value = x) :
    (Value.array xs).toDet.value = .array xs := by
  simp only [Value.toDet_array, Item.value, Item.valueList_eq, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => h x hx

theorem distinct_array {xs : List Value} (h : ∀ x ∈ xs, x.keysDistinct = true) :
    (Value.array xs).keysDistinct = true := by
  simp only [Value.keysDistinct, keysDistinctList_eq, List.all_eq_true]
  exact h

theorem depth_array {xs : List Value} {d : Nat} (h : ∀ x ∈ xs, Rfc8949.depth x.toDet ≤ d) :
    Rfc8949.depth (Value.array xs).toDet ≤ d + 1 := by
  simp only [Value.toDet_array, Rfc8949.depth]
  have : depthList (xs.map Value.toDet) ≤ d :=
    (depthList_le _ _).mpr fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact h x hx
  omega

theorem encodable_array (xs : List Value) :
    (Value.array xs).encodable = (decide (xs.length < 2 ^ 64) && xs.all Value.encodable) := by
  simp [Value.encodable, Value.encodableList_eq]

end Codec

/-! ## §3.4.3's reading of a bignum: leading zero bytes mean nothing

"Decoders that understand these tags MUST be able to decode bignums that do
have leading zeroes" (RFC 8949 §3.4.3). Every codec here understands tags 2
and 3 the same way, so the reading is stated once, on the data model, and the
byte-level decoder applies it before any codec looks (`Codec.decode`):
`normBig` drops the leading zero bytes of every tag-2/3 byte string, at any
depth, and changes nothing else. A codec's own decoder (`Codec.dec`) then sees
only the normal form, and stays strict over it (`enc_dec`); what the encoder
writes is already normal (`Codec.normal`). Accepting them is
required by the RFC. -/

/-- A bignum's byte string with its leading zero bytes dropped; any other
value unchanged. -/
@[expose] def stripBig : Value → Value
  | .bytes b => .bytes (b.dropWhile (· == 0))
  | v => v

mutual
/-- **The §3.4.3 normal form**: every tag-2/3 byte string without its leading
zero bytes, at every depth. -/
@[expose] def normBig : Value → Value
  | .tag t x => .tag t (if t = 2 ∨ t = 3 then stripBig (normBig x) else normBig x)
  | .array xs => .array (normBigList xs)
  | .map kvs => .map (normBigPairs kvs)
  | v => v
/-- `normBig` over a list. -/
@[expose] def normBigList : List Value → List Value
  | [] => []
  | x :: xs => normBig x :: normBigList xs
/-- `normBig` over map entries. -/
@[expose] def normBigPairs : List (Value × Value) → List (Value × Value)
  | [] => []
  | (k, v) :: kvs => (normBig k, normBig v) :: normBigPairs kvs
end

theorem normBigList_eq (xs : List Value) : normBigList xs = xs.map normBig := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [normBigList, ih]

theorem normBig_array (xs : List Value) : normBig (.array xs) = .array (xs.map normBig) := by
  simp [normBig, normBigList_eq]

/-- A scalar is its own normal form. -/
theorem normBig_scalar {v : Value} (h : v.scalar = true) : normBig v = v := by
  cases v <;> simp_all [Value.scalar, normBig]

/-- A bignum's byte string, read as §3.4.3 reads it. -/
theorem normBig_tag_bytes (t : Nat) (b : List UInt8) :
    normBig (.tag t (.bytes b)) = .tag t (.bytes (if t = 2 ∨ t = 3 then b.dropWhile (· == 0) else b)) := by
  simp only [normBig]
  split <;> rfl

theorem normBig_array_of {xs : List Value} (h : ∀ x ∈ xs, normBig x = x) :
    normBig (.array xs) = .array xs := by
  rw [normBig_array]
  congr 1
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => h x hx

theorem dropWhile_zero_head (b : List UInt8) : (b.dropWhile (· == 0)).head? ≠ some 0 := by
  induction b with
  | nil => simp
  | cons c l ih =>
    by_cases hc : c = 0
    · simp [hc, ih]
    · simp [hc]

theorem beNat_dropWhile_zero (b : List UInt8) : beNat (b.dropWhile (· == 0)) = beNat b := by
  induction b with
  | nil => rfl
  | cons c l ih =>
    by_cases hc : c = 0
    · subst hc; simp [ih, beNat_cons]
    · simp [hc]

theorem dropWhile_zero_of_head {b : List UInt8} (h : b.head? ≠ some 0) : b.dropWhile (· == 0) = b := by
  cases b with
  | nil => rfl
  | cons c l =>
    have : c ≠ 0 := fun e => h (by simp [e])
    simp [this]

/-! ## The codec -/

/-- **A value's encoding in §2's data model**, with the laws that make the
byte-level round trip a theorem (module docstring). -/
structure Codec (α : Type u) where
  /-- Encode. -/
  enc : α → Value
  /-- Decode, strictly: `none` for anything that is not an encoding. -/
  dec : Value → Option α
  /-- The deepest nesting `enc` produces; the decoder's recursion limit. -/
  nesting : Nat
  dec_enc : ∀ a, dec (enc a) = some a
  enc_dec : ∀ x a, dec x = some a → enc a = x
  plain : ∀ a, (enc a).toDet.value = enc a
  distinct : ∀ a, (enc a).keysDistinct = true
  nesting_le : ∀ a, Rfc8949.depth (enc a).toDet ≤ nesting
  /-- The encoding is in §3.4.3's normal form: no bignum written with a
  leading zero byte, so reading it back through `normBig` changes nothing. -/
  normal : ∀ a, normBig (enc a) = enc a

namespace Codec

variable {α β : Type u}

/-! ### Bytes -/

/-- The deterministic CBOR encoding of `a` (§4.2.1) — or, when `a` does not
fit CBOR's limits (`Fits`), **the empty byte string**, which is no CBOR data
item at all (`Rfc8949.encode_ne_nil`), so no decoder on either side of the
boundary reads it as a value (`decode_empty`; the reference host answers it
with the empty reply, and the module faults with both halves in the
`Fault`). Never the encoding of a *different* value: until 2026-11-17 this
was `(c.enc a).encodeDetBytes` over the total encoder, which sent
`Codec.nat`'s `2 ^ 64` as `1b 00…00`, which a host's CBOR decoder reads as
`0` (`encode_sound` is the regression theorem). Integers beyond 64 bits are now
bignums and fit, so only a value with a length of 2^64 or more (a byte string,
a text, a list, a bignum's payload) is refused.

Why the empty string and not `Option ByteArray`: the boundary's semantics
(`Step.request`, `Fault`, a Worker host's stated axioms) speak of the
bytes of an operation; an `Option` there is a third outcome every one of them
would have to carry, for an input that — outside `Codec.nat`/`Codec.int` above
2^64 — needs a byte string of 2^64 bytes to exist. The empty string is
already the boundary's "no message" (`Step.refHost`).

`Value.encodeDetBytes?` is the checked encoder of `formality-rfc8949`; its
`ByteArray` encoder runs as one accumulator
(`Rfc8949.Fast.encodeDetBytes_eq_fast`). -/
@[expose] def encode (c : Codec α) (a : α) : ByteArray := ((c.enc a).encodeDetBytes?).getD .empty

/-- Decode bytes: deterministic CBOR only, nested at most `c.nesting` deep,
then the codec's own decoder. Total; never reads past the end; trailing bytes
are refused (`Rfc8949.decode`). `decodeDetBytes d b` is `decodeDet d
b.data.toList` by definition, and runs as an index walk over `b`
(`Rfc8949.Fast.decodeDetBytes_eq_fast`). -/
@[expose] def decode (c : Codec α) (b : ByteArray) : Option α :=
  match decodeDetBytes c.nesting b with
  | .ok x => c.dec (normBig x.value)
  | .error _ => none

/-- `a`'s encoding is within CBOR's limits (every length and integer below
2^64). -/
@[expose] def Fits (c : Codec α) (a : α) : Prop := (c.enc a).encodable = true

/-- Every value fits: the codec has no unbounded length in it. -/
@[expose] def Total (c : Codec α) : Prop := ∀ a, c.Fits a

/-- A fitting value is encoded by `Rfc8949`'s encoder, as itself. -/
theorem encode_of_fits (c : Codec α) {a : α} (h : c.Fits a) :
    c.encode a = (EncodableValue.mk (c.enc a) h).encodeDetBytes := by
  simp only [encode, (EncodableValue.mk (c.enc a) h).encodeDetBytes?_value, Option.getD_some]

/-- A value that does not fit is sent as nothing. -/
theorem encode_of_not_fits (c : Codec α) {a : α} (h : ¬ c.Fits a) : c.encode a = .empty := by
  have : (c.enc a).encodable = false := by simpa [Fits] using h
  simp [encode, (Value.encodeDetBytes?_eq_none_iff _).mpr this]

/-- The encoding is empty exactly when the value does not fit. -/
theorem encode_eq_empty_iff (c : Codec α) (a : α) : c.encode a = .empty ↔ ¬ c.Fits a := by
  constructor
  · intro he hf
    have := encode_of_fits c hf
    rw [he] at this
    have hs := congrArg (fun b : ByteArray => b.data.toList) this
    simp only [EncodableValue.encodeDetBytes, EncodableValue.encodeDet, List.toList_toArray] at hs
    exact encode_ne_nil _ (by simpa using hs.symm)
  · exact encode_of_not_fits c

/-- **Regression theorem: what crosses the boundary is the
CBOR of the value, or nothing.** For every `a` — no `Fits` premise — the
bytes are either empty or the well-formed encoding a generic CBOR decoder
(a host's) reads as `a`'s own deterministic item. The total encoder of
before 2026-11-17 fails it at `2 ^ 64` under the major-type-0-only `nat` of
then, whose bytes a generic decoder reads as `0`. -/
theorem encode_sound (c : Codec α) (a : α) :
    c.encode a = .empty ∨
      decodeBytes (c.encode a).size (c.encode a) = .ok (c.enc a).toDet := by
  by_cases h : c.Fits a
  · refine .inr ?_
    rw [encode_of_fits c h]
    simp only [decodeBytes, EncodableValue.encodeDetBytes, List.toList_toArray, ByteArray.size,
      List.size_toArray]
    exact (EncodableValue.mk (c.enc a) h).decode_encodeDet
  · exact .inl (encode_of_not_fits c h)

/-- **The round trip.** -/
theorem decode_encode (c : Codec α) (a : α) (h : c.Fits a) : c.decode (c.encode a) = some a := by
  simp only [decode, encode_of_fits c h]
  rw [decodeDetBytes_encodeDetBytes _ _ (c.distinct a) (c.nesting_le a)]
  simp only [c.plain a, c.normal a, c.dec_enc a]

/-- **The empty input decodes to nothing**: no CBOR data item is spelled by
zero bytes (`Rfc8949.encode_ne_nil`), whatever the codec. -/
theorem decode_empty (c : Codec α) : c.decode ByteArray.empty = none := by
  unfold decode
  cases h : decodeDetBytes c.nesting ByteArray.empty with
  | error _ => rfl
  | ok x =>
    obtain ⟨-, -, -, he⟩ := (decodeDet_iff _ _ _).mp h
    exact absurd he (encode_ne_nil x)

/-- **Non-malleability, up to §3.4.3**: bytes that decode are the
deterministic encoding of a data item whose §3.4.3 reading is the encoding of
what they decode to. The only second spelling a host can send is a bignum with
leading zero bytes — which the RFC says denotes the same integer
(`Codec.normBig`); with none, it is exactly the encoding (`decode_sound_eq`). -/
theorem decode_sound (c : Codec α) {b : ByteArray} {a : α} (h : c.decode b = some a) :
    ∃ v : Value, v.encodeDetBytes? = some b ∧ normBig v = c.enc a := by
  simp only [decode] at h
  split at h
  · rename_i x hx
    exact ⟨x.value, decodeDetBytes_canonical _ _ _ hx, (c.enc_dec _ _ h).symm⟩
  · cases h

/-- **Strict where §3.4.3 does not apply**: if the item the bytes spell is
already in normal form (no bignum with a leading zero), the bytes are exactly
the encoding. -/
theorem decode_sound_eq (c : Codec α) {b : ByteArray} {a : α} (h : c.decode b = some a)
    (hn : ∀ v : Value, v.encodeDetBytes? = some b → normBig v = v) : b = c.encode a := by
  obtain ⟨v, hv, he⟩ := c.decode_sound h
  rw [hn v hv] at he
  simp only [encode, ← he, hv, Option.getD_some]

/-- **No confusion**: whatever this side decodes from this side's encoding of
`a` is `a` — for every `a`, fitting or not (an unfitting one is sent as
nothing, which decodes to nothing). -/
theorem decode_encode_eq (c : Codec α) {a b : α} (h : c.decode (c.encode a) = some b) : b = a := by
  by_cases hf : c.Fits a
  · rw [c.decode_encode a hf] at h; exact (Option.some.inj h).symm
  · rw [encode_of_not_fits c hf, decode_empty] at h; cases h

/-- Two fitting values with the same encoding are the same value. -/
theorem encode_injective (c : Codec α) {a a' : α} (ha : c.Fits a) (ha' : c.Fits a')
    (h : c.encode a = c.encode a') : a = a' := by
  have := c.decode_encode a ha
  rw [h, c.decode_encode a' ha'] at this
  exact (Option.some.inj this).symm

/-! ### Transport along an isomorphism -/

/-- A codec for `β`, given one for `α` and an isomorphism. The way an
application's inductive gets a codec: an iso to a sum or a product. -/
@[expose] def iso (c : Codec α) (f : α → β) (g : β → α) (gf : ∀ a, g (f a) = a) (fg : ∀ b, f (g b) = b) :
    Codec β where
  enc b := c.enc (g b)
  dec x := (c.dec x).map f
  nesting := c.nesting
  dec_enc b := by simp [c.dec_enc, fg]
  enc_dec x b h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [gf, c.enc_dec _ _ ha]
  plain b := c.plain (g b)
  distinct b := c.distinct (g b)
  nesting_le b := c.nesting_le (g b)
  normal b := c.normal (g b)

theorem iso_fits (c : Codec α) (f : α → β) (g : β → α) gf fg (b : β) :
    (c.iso f g gf fg).Fits b ↔ c.Fits (g b) := Iff.rfl

/-- **A refinement of a codec**: the values of `β` are those `α`s the check `f`
accepts, printed as `g` prints them. Decoding re-checks — a value the check
refuses is `none`, never a `β` — so a type whose invariant is decidable from
its encoding (a fit RSA key, `Rs256.PublicKey.ofBytes`; a 96-bit nonce) crosses
a boundary with the invariant re-established by the receiver. The two laws
are the check's: it accepts what `g` prints, and what it accepts `g` prints
back (a Worker host's `exactly` is an instance). -/
@[expose] def refine (c : Codec α) (f : α → Option β) (g : β → α) (fg : ∀ b, f (g b) = some b)
    (gf : ∀ a b, f a = some b → g b = a) : Codec β where
  enc b := c.enc (g b)
  dec x := (c.dec x).bind f
  nesting := c.nesting
  dec_enc b := by simp [c.dec_enc, fg]
  enc_dec x b h := by
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hf⟩ := h
    rw [gf a b hf, c.enc_dec _ _ ha]
  plain b := c.plain (g b)
  distinct b := c.distinct (g b)
  nesting_le b := c.nesting_le (g b)
  normal b := c.normal (g b)

theorem refine_fits (c : Codec α) (f : α → Option β) (g : β → α) fg gf (b : β) :
    (c.refine f g fg gf).Fits b ↔ c.Fits (g b) := Iff.rfl

/-! ### Scalars -/

/-- `()`, as CBOR `null`. -/
@[expose] def unit : Codec Unit where
  enc _ := .simple 22
  dec
    | .simple v => if v = 22 then some () else none
    | _ => none
  nesting := 0
  dec_enc _ := rfl
  enc_dec x a h := by
    cases x <;> simp_all
  plain _ := toDet_value_scalar _ rfl
  distinct _ := rfl
  nesting_le _ := Nat.le_of_eq (depth_toDet_scalar rfl)
  normal _ := normBig_scalar rfl

/-- `Bool`, as CBOR `false`/`true`. -/
@[expose] def bool : Codec Bool where
  enc b := .simple (if b then 21 else 20)
  dec
    | .simple v => if v = 20 then some false else if v = 21 then some true else none
    | _ => none
  nesting := 0
  dec_enc b := by cases b <;> rfl
  enc_dec x a h := by
    cases x <;> simp at h
    rename_i v
    split at h
    · cases h; simp_all
    · split at h
      · cases h; simp_all
      · cases h
  plain b := toDet_value_scalar _ (by cases b <;> rfl)
  distinct b := by cases b <;> rfl
  nesting_le b := Nat.le_of_eq (depth_toDet_scalar (by cases b <;> rfl))
  normal b := normBig_scalar (by cases b <;> rfl)

/-! ### Integers: major types 0 and 1, and §3.4.3 bignums beyond them

CBOR's integer heads stop at 2^64 (§3.1: major type 0 carries `0 … 2^64-1`,
major type 1 carries `-2^64 … -1`). Beyond them RFC 8949 §3.4.3 has
**bignums**: tag 2 over a byte string read as an unsigned integer `n` in
network byte order (the value `n`), tag 3 over one (the value `-1 - n`).
`Codec.nat` and `Codec.int` use both, with the one serialization §3.4.3 calls
preferred and §4.2.2 asks a deterministic protocol to fix:

* **major type 0/1 whenever the integer fits it — never a bignum** (§3.4.3:
  "The preferred serialization of an integer that can be represented using
  major type 0 or 1 is to encode it this way instead of as a bignum"; §4.2.2:
  a protocol with bignums "needs to specify whether smaller integers are also
  expressed using these tags … Preferred serialization uses the latter
  choice"): `bigValue_of_lt`;
* **no leading zero byte in a bignum's payload** (§3.4.3: "The preferred
  serialization of the byte string is to leave out any leading zeroes"):
  `payload_minimal`, `payload_head_ne_zero`.

Decoding is strict, as every codec's is (`enc_dec`): a bignum for an integer
that fits major type 0/1, or one with a leading zero, decodes to nothing.
§3.4.3 asks a decoder that understands the tags to "be able to decode bignums
that do have leading zeroes"; this codec is a decoder of a protocol that
requires deterministic encoding, which §4.2 lets "have the decoders check
that their input is in that deterministic format" — and the strictness is
what makes the byte level non-malleable (`decode_sound`). The peer is this
project's own Worker host, whose decoder encodes the same way and refuses the
same spellings (`bigOf_tag_iff` is its rule, stated here).

**What still does not fit.** A bignum's payload is a byte string, and a byte
string's length is a CBOR head too: an integer needing 2^64 bytes or more
(`n ≥ 256 ^ (2 ^ 64 - 1)`) has no encoding at all (`bigValue_encodable`).
That is not this codec's gap but the standard's: every encodable data item
of bounded nesting is one of finitely many (each integer, length, tag and
simple value in a head is below 2^64), so no codec over an infinite type is
total. What changed is *which* values miss: before bignums, `2 ^ 64`; now
only integers whose bytes alone would fill a 64-bit address space. -/

/-- The number of bytes `n` needs: the least `k` with `n < 256 ^ k`
(`byteLen_le_iff`). `0` for `0`. -/
@[expose] def byteLen (n : Nat) : Nat := if n = 0 then 0 else byteLen (n / 256) + 1
decreasing_by omega

/-- **`byteLen n` is the least length that holds `n`.** -/
theorem byteLen_le_iff (n k : Nat) : byteLen n ≤ k ↔ n < 256 ^ k := by
  induction k generalizing n with
  | zero =>
    rw [byteLen]
    split <;> simp_all
  | succ k ih =>
    rw [byteLen]
    split
    · subst_vars; exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
    · rw [Nat.add_le_add_iff_right, ih, Nat.div_lt_iff_lt_mul (by decide), Nat.pow_succ]

theorem lt_byteLen (n : Nat) : n < 256 ^ byteLen n := (byteLen_le_iff n _).mp (Nat.le_refl _)

/-- **A bignum's payload** (§3.4.3): `n` in network byte order, in exactly
`byteLen n` bytes — no leading zero. -/
@[expose] def payload (n : Nat) : List UInt8 := be (byteLen n) n

theorem length_payload (n : Nat) : (payload n).length = byteLen n := length_be _ _

/-- The payload denotes `n` (§3.4.3's reading of the byte string). -/
theorem beNat_payload (n : Nat) : beNat (payload n) = n := by
  rw [payload, beNat_be, Nat.mod_eq_of_lt (lt_byteLen n)]

/-- **The payload is minimal**: no byte string shorter than it denotes `n`,
since `n < 256 ^ k` for any `k` bytes that hold it. -/
theorem payload_minimal (n : Nat) {l : List UInt8} (h : beNat l = n) :
    (payload n).length ≤ l.length := by
  rw [length_payload, byteLen_le_iff, ← h]
  exact beNat_lt l

/-- **No leading zero**: the payload's first byte, when it has one, is not
`0` (§3.4.3's preferred serialization). From minimality: a leading zero
could be dropped. -/
theorem payload_head_ne_zero (n : Nat) : (payload n).head? ≠ some 0 := by
  intro h
  cases hp : payload n with
  | nil => simp [hp] at h
  | cons b l =>
    simp only [hp, List.head?_cons, Option.some.injEq] at h
    subst h
    have hl : beNat l = n := by
      have := beNat_payload n
      rw [hp, beNat_cons] at this
      simpa using this
    have := payload_minimal n hl
    rw [hp] at this
    simp only [List.length_cons] at this
    omega

/-- Two byte strings of one length denote one number only if they are one
string. -/
theorem beNat_inj : ∀ {l l' : List UInt8}, l.length = l'.length → beNat l = beNat l' → l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [beNat_cons, hlen] at h
    have hr := beNat_lt l
    have hr' := beNat_lt l'
    rw [hlen] at hr
    have hpos : 256 ^ l'.length > 0 := Nat.pow_pos (by decide)
    have hd := congrArg (· / 256 ^ l'.length) h
    have hm := congrArg (· % 256 ^ l'.length) h
    simp only [Nat.mul_comm _ (256 ^ l'.length), Nat.mul_add_div hpos, Nat.mul_add_mod,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr',
      Nat.add_zero] at hd hm
    rw [UInt8.toNat_inj.mp hd, beNat_inj hlen hm]

/-- A byte string whose first byte is not zero denotes at least
`256 ^ (its length - 1)`: its leading byte counts. -/
theorem pow_le_beNat {b : UInt8} {l : List UInt8} (hb : b ≠ 0) : 256 ^ l.length ≤ beNat (b :: l) := by
  have : b.toNat ≠ 0 := fun e => hb (UInt8.toNat_inj.mp (by simpa using e))
  have := Nat.le_mul_of_pos_left (256 ^ l.length) (Nat.pos_of_ne_zero this)
  rw [beNat_cons]
  omega

/-- The payload of what a byte string without a leading zero denotes is that
byte string: such a string is the only minimal spelling. -/
theorem payload_beNat {l : List UInt8} (h : l.head? ≠ some 0) : payload (beNat l) = l := by
  refine beNat_inj ?_ (beNat_payload _)
  apply Nat.le_antisymm (payload_minimal _ rfl)
  cases l with
  | nil => exact Nat.zero_le _
  | cons b l =>
    have hb : b ≠ 0 := fun e => h (by simp [e])
    rw [length_payload, List.length_cons]
    refine Nat.succ_le_of_lt (Nat.lt_of_not_le fun hk => ?_)
    have := (byteLen_le_iff _ _).mp hk
    have := pow_le_beNat (l := l) hb
    omega

/-- Some magnitude needs at least `K` bytes — `256 ^ K`, generically, so that
no proof ever evaluates the power at `K = 2 ^ 64`. -/
theorem exists_le_byteLen (K : Nat) : ∃ n, K ≤ byteLen n := by
  refine ⟨256 ^ K, Nat.le_of_not_lt fun h => ?_⟩
  have h1 := (byteLen_le_iff _ _).mp (Nat.le_sub_one_of_lt h)
  have h2 : 256 ^ (K - 1) ≤ 256 ^ K := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  omega

/-- **An integer's magnitude as a data item**, for a sign (`neg`): major type 0
(`neg = false`) or 1 (`neg = true`) below 2^64, else the bignum of tag 2 or 3
over its payload. `n` stands for `n` (`neg = false`) or `-1 - n` (`neg = true`),
§3.1's and §3.4.3's reading alike. -/
@[expose] def bigValue (neg : Bool) (n : Nat) : Value :=
  if n < 2 ^ 64 then (if neg then .nint n else .uint n)
  else .tag (if neg then 3 else 2) (.bytes (payload n))

/-- Reading `bigValue neg` back, strictly over §3.4.3's normal form (what
`Codec.decode` hands a codec, `normBig`): the magnitude from a
major-type-0/1 integer of the sign, or from a bignum of the sign whose
magnitude does not fit that. A payload's leading zeros were already dropped
by `normBig`, so the `head?` check here only keeps `dec` strict over normal
forms (`bigValue_of_bigOf`); on the wire, leading zeros are read
(`bigOf_normBig_tag_isSome`). -/
@[expose] def bigOf (neg : Bool) : Value → Option Nat
  | .uint n => if neg = false ∧ n < 2 ^ 64 then some n else none
  | .nint n => if neg = true ∧ n < 2 ^ 64 then some n else none
  | .tag t (.bytes b) =>
      if t = (if neg then 3 else 2) ∧ 2 ^ 64 ≤ beNat b ∧ b.head? ≠ some 0 then some (beNat b) else none
  | _ => none

/-- **A fitting integer never uses a tag**: below 2^64, major type 0 or 1. -/
theorem bigValue_of_lt (neg : Bool) {n : Nat} (h : n < 2 ^ 64) :
    bigValue neg n = if neg then .nint n else .uint n := by
  simp [bigValue, h]

/-- And only an integer that does not fit is a bignum. -/
theorem bigValue_of_le (neg : Bool) {n : Nat} (h : 2 ^ 64 ≤ n) :
    bigValue neg n = .tag (if neg then 3 else 2) (.bytes (payload n)) := by
  simp [bigValue, Nat.not_lt.mpr h]

theorem bigOf_bigValue (neg : Bool) (n : Nat) : bigOf neg (bigValue neg n) = some n := by
  by_cases h : n < 2 ^ 64
  · cases neg <;> simp [bigValue, bigOf, h]
  · cases neg <;> simp [bigValue, bigOf, h, beNat_payload, payload_head_ne_zero, Nat.le_of_not_lt h]

theorem bigOf_bigValue_not (neg : Bool) (n : Nat) : bigOf (!neg) (bigValue neg n) = none := by
  by_cases h : n < 2 ^ 64 <;> cases neg <;> simp [bigValue, bigOf, h]

theorem bigValue_of_bigOf {neg : Bool} {x : Value} {n : Nat} (h : bigOf neg x = some n) :
    bigValue neg n = x := by
  match x, h with
  | .uint m, h =>
    simp only [bigOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, hm⟩, rfl⟩ := h
    simp [bigValue, hm]
  | .nint m, h =>
    simp only [bigOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, hm⟩, rfl⟩ := h
    simp [bigValue, hm]
  | .tag t (.bytes b), h =>
    simp only [bigOf, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨rfl, hle, hz⟩, rfl⟩ := h
    rw [bigValue_of_le neg hle, payload_beNat hz]

/-- Over normal forms: a tag-2 or tag-3 bignum with no leading zero is read
exactly when it is of the sign's tag and its payload is at least nine bytes
(so it does not fit 64 bits). -/
theorem bigOf_tag_isSome (neg : Bool) (t : Nat) (b : List UInt8) :
    (bigOf neg (.tag t (.bytes b))).isSome ↔
      t = (if neg then 3 else 2) ∧ 9 ≤ b.length ∧ b.head? ≠ some 0 := by
  have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have key : b.head? ≠ some 0 → (2 ^ 64 ≤ beNat b ↔ 9 ≤ b.length) := fun hz => by
    constructor
    · intro hle
      have := beNat_lt b
      refine Nat.le_of_not_lt fun hl => ?_
      have : 256 ^ b.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro hl
      cases b with
      | nil => simp at hl
      | cons c l =>
        have hc : c ≠ 0 := fun e => hz (by simp [e])
        have h1 := pow_le_beNat (l := l) hc
        have h2 : 256 ^ 8 ≤ 256 ^ l.length :=
          Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hl; omega)
        omega
  simp only [bigOf]
  generalize (if neg = true then 3 else 2) = T
  split
  · rename_i h
    exact iff_of_true rfl ⟨h.1, (key h.2.2).mp h.2.1, h.2.2⟩
  · rename_i h
    exact iff_of_false (by simp) fun hc => h ⟨hc.1, (key hc.2.2).mpr hc.2.1, hc.2.2⟩

/-- **The host's rule, on the wire** (a Worker host's JavaScript decoder): a
tag-2 or tag-3 bignum, as `Codec.decode` reads it (through
§3.4.3's `normBig`), is read exactly when it is of the sign's tag and the
integer its payload denotes does not fit 64 bits — leading zero bytes
accepted, as §3.4.3 requires ("Decoders that understand these tags MUST be
able to decode bignums that do have leading zeroes"). The JavaScript decoder
checks these two things and nothing else; this is that check, proved equal to
the Lean decoder's. -/
theorem bigOf_normBig_tag_isSome (neg : Bool) (t : Nat) (b : List UInt8) :
    (bigOf neg (normBig (.tag t (.bytes b)))).isSome ↔
      t = (if neg then 3 else 2) ∧ 2 ^ 64 ≤ beNat b := by
  rw [normBig_tag_bytes]
  by_cases ht : t = 2 ∨ t = 3
  · simp only [ht, ↓reduceIte]
    rw [bigOf_tag_isSome]
    have hz := dropWhile_zero_head b
    have hb := beNat_dropWhile_zero b
    have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    have key : 9 ≤ (b.dropWhile (· == 0)).length ↔ 2 ^ 64 ≤ beNat b := by
      rw [← hb]
      constructor
      · intro hl
        cases hc : b.dropWhile (· == 0) with
        | nil => rw [hc] at hl; simp at hl
        | cons c l =>
          rw [hc] at hz hl
          have hc0 : c ≠ 0 := fun e => hz (by simp [e])
          have h1 := pow_le_beNat (l := l) hc0
          have h2 : 256 ^ 8 ≤ 256 ^ l.length :=
            Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hl; omega)
          omega
      · intro hle
        have := beNat_lt (b.dropWhile (· == 0))
        refine Nat.le_of_not_lt fun hl => ?_
        have : 256 ^ (b.dropWhile (· == 0)).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [key]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz⟩⟩
  · simp only [ht, ↓reduceIte, bigOf]
    have : ¬ t = (if neg then 3 else 2) := by cases neg <;> simp_all
    simp [this]

theorem bigValue_plain (neg : Bool) (n : Nat) : (bigValue neg n).toDet.value = bigValue neg n := by
  unfold bigValue
  split
  · cases neg <;> exact toDet_value_scalar _ rfl
  · rw [Value.toDet_tag]
    simp only [Item.value, toDet_value_scalar (.bytes _) rfl]

theorem bigValue_distinct (neg : Bool) (n : Nat) : (bigValue neg n).keysDistinct = true := by
  unfold bigValue
  split
  · cases neg <;> rfl
  · rfl

theorem bigValue_nesting (neg : Bool) (n : Nat) : Rfc8949.depth (bigValue neg n).toDet ≤ 1 := by
  unfold bigValue
  split
  · cases neg <;> exact Nat.le_trans (Nat.le_of_eq (depth_toDet_scalar rfl)) (Nat.zero_le _)
  · rw [Value.toDet_tag]
    simp only [Rfc8949.depth, depth_toDet_scalar (v := .bytes _) rfl, Nat.zero_add, Nat.le_refl]

/-- The encoder writes §3.4.3's normal form: no bignum with a leading zero. -/
theorem bigValue_normal (neg : Bool) (n : Nat) : normBig (bigValue neg n) = bigValue neg n := by
  unfold bigValue
  split
  · cases neg <;> exact normBig_scalar rfl
  · rw [normBig_tag_bytes, dropWhile_zero_of_head (payload_head_ne_zero n)]
    simp

/-- Below 2^64, eight bytes hold a number. -/
theorem byteLen_le_8 {n : Nat} (h : n < 2 ^ 64) : byteLen n ≤ 8 :=
  (byteLen_le_iff n 8).mpr (by simpa using h)

/-- **What fits**: exactly the magnitudes whose payload is shorter than 2^64
bytes (§3.1: a byte string's length is a head argument) — every magnitude
below `256 ^ (2 ^ 64 - 1)` (`nat_fits_iff_lt`). -/
theorem bigValue_encodable (neg : Bool) (n : Nat) :
    (bigValue neg n).encodable = true ↔ byteLen n < 2 ^ 64 := by
  unfold bigValue
  split
  · rename_i h
    have := byteLen_le_8 h
    exact iff_of_true (by cases neg <;> simp [Value.encodable, h]) (by omega)
  · have ht : (if neg then 3 else 2) < 2 ^ 64 := by cases neg <;> decide
    simp only [Value.encodable, ht, decide_true, Bool.true_and, decide_eq_true_eq, length_payload]

/-- A natural number: major type 0 below 2^64, a tag-2 bignum (§3.4.3) from
there (the section above). Fits when its payload is shorter than 2^64 bytes
(`nat_fits_iff`), that is below `256 ^ (2 ^ 64 - 1)` (`nat_fits_iff_lt`). -/
@[expose] def nat : Codec Nat where
  enc := bigValue false
  dec := bigOf false
  nesting := 1
  dec_enc := bigOf_bigValue false
  enc_dec _ _ h := bigValue_of_bigOf h
  plain := bigValue_plain false
  distinct := bigValue_distinct false
  nesting_le := bigValue_nesting false
  normal := bigValue_normal false

theorem nat_fits_iff (n : Nat) : nat.Fits n ↔ byteLen n < 2 ^ 64 := bigValue_encodable false n

/-- The same bound, as a number. -/
theorem nat_fits_iff_lt (n : Nat) : nat.Fits n ↔ n < 256 ^ (2 ^ 64 - 1) :=
  (nat_fits_iff n).trans ((Nat.lt_iff_le_pred (by decide)).trans (byteLen_le_iff n _))

/-- Every number below 2^64 fits (and is major type 0: `nat_enc_of_lt`). -/
theorem nat_fits_of_lt {n : Nat} (h : n < 2 ^ 64) : nat.Fits n :=
  (nat_fits_iff n).mpr (Nat.lt_of_le_of_lt (byteLen_le_8 h) (by decide))

/-- **The round trip, for every natural number CBOR can carry.** -/
theorem nat_decode_encode {n : Nat} (h : byteLen n < 2 ^ 64) : nat.decode (nat.encode n) = some n :=
  decode_encode nat n ((nat_fits_iff n).mpr h)

/-- Below 2^64 a natural number is major type 0, never a tag. -/
theorem nat_enc_of_lt {n : Nat} (h : n < 2 ^ 64) : nat.enc n = .uint n := bigValue_of_lt false h

/-- From 2^64 it is a tag-2 bignum over its minimal payload. -/
theorem nat_enc_of_le {n : Nat} (h : 2 ^ 64 ≤ n) : nat.enc n = .tag 2 (.bytes (payload n)) :=
  bigValue_of_le false h

/-- **The wall, stated**: some natural number does not fit — the standard's
limit on a byte string's length, which bignums cannot pass (section above). -/
theorem nat_not_total : ¬ nat.Total := fun h =>
  let ⟨n, hn⟩ := exists_le_byteLen (2 ^ 64)
  Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hn ((nat_fits_iff n).mp (h n)))

theorem dropWhile_zero_replicate (k : Nat) {b : List UInt8} (h : b.head? ≠ some 0) :
    (List.replicate k 0 ++ b).dropWhile (· == 0) = b := by
  induction k with
  | zero => exact dropWhile_zero_of_head h
  | succ k ih => simp [List.replicate_succ, ih]

/-- **A bignum with leading zero bytes is read** (§3.4.3: "Decoders that
understand these tags MUST be able to decode bignums that do have leading
zeroes"): bytes that spell tag 2 over `k` zero bytes and then `n`'s payload
decode to `n`, whatever `k`. The regression theorem for
that requirement; the corpus line `accept c24a00…` is an instance. -/
theorem nat_decode_leading_zeros {b : ByteArray} {x : Item}
    (hx : decodeDetBytes nat.nesting b = .ok x) {k n : Nat} (hn : 2 ^ 64 ≤ n)
    (hv : x.value = .tag 2 (.bytes (List.replicate k 0 ++ payload n))) : nat.decode b = some n := by
  simp only [decode, hx, hv, normBig_tag_bytes, dropWhile_zero_replicate k (payload_head_ne_zero n)]
  have := bigOf_bigValue false n
  rw [bigValue_of_le false hn] at this
  simpa [nat] using this

/-- A natural number below `b`, refusing anything at or above it: `nat`,
refined (so above 2^64, a bignum as well). -/
@[expose] def natLt (b : Nat) : Codec { n : Nat // n < b } :=
  nat.refine (fun n => if h : n < b then some ⟨n, h⟩ else none) Subtype.val
    (fun n => by simp [n.property])
    (fun a n h => by
      simp only [Option.dite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl)

/-- `UInt64`, as a CBOR unsigned integer. Total. -/
@[expose] def uint64 : Codec UInt64 :=
  (natLt (2 ^ 64)).iso (fun n => UInt64.ofNat n.val) (fun u => ⟨u.toNat, u.toNat_lt⟩)
    (fun n => Subtype.ext (by simp [Nat.mod_eq_of_lt n.property]))
    (fun u => UInt64.ofNat_toNat)

/-- `UInt32`. Total. -/
@[expose] def uint32 : Codec UInt32 :=
  (natLt (2 ^ 32)).iso (fun n => UInt32.ofNat n.val) (fun u => ⟨u.toNat, u.toNat_lt⟩)
    (fun n => Subtype.ext (by simp [Nat.mod_eq_of_lt n.property]))
    (fun u => UInt32.ofNat_toNat)

/-- `UInt8`. Total. -/
@[expose] def uint8 : Codec UInt8 :=
  (natLt (2 ^ 8)).iso (fun n => UInt8.ofNat n.val) (fun u => ⟨u.toNat, u.toNat_lt⟩)
    (fun n => Subtype.ext (by simp [Nat.mod_eq_of_lt n.property]))
    (fun u => UInt8.ofNat_toNat)

/-- **A signed integer**: major type 0 for `0 ≤ i < 2^64`, major type 1
(`-1 - n`) for `-2^64 ≤ i < 0` — RFC 8949 §3.1's two integer kinds, so every
integer has exactly one encoding (`-0` does not exist) — and beyond them the
§3.4.3 bignums of the same sign, tag 2 and tag 3. Fits when its magnitude
does as a `nat` (`int_fits_iff`): every `-256 ^ (2 ^ 64 - 1) ≤ i < 256 ^ (2 ^ 64 - 1)`. Added for the database rows
that cross the Worker boundary (the SQL layer's `Param.int`). -/
@[expose] def int : Codec Int where
  enc i := if 0 ≤ i then bigValue false i.toNat else bigValue true (-1 - i).toNat
  dec x := match bigOf false x, bigOf true x with
    | some n, _ => some (n : Int)
    | none, some m => some (-1 - (m : Int))
    | none, none => none
  nesting := 1
  dec_enc i := by
    by_cases h : 0 ≤ i
    · simp [h, bigOf_bigValue, Int.toNat_of_nonneg h]
    · have hm : (((-1 - i).toNat : Nat) : Int) = -1 - i := Int.toNat_of_nonneg (by omega)
      have := bigOf_bigValue_not true (-1 - i).toNat
      simp only [Bool.not_true] at this
      simp only [h, ↓reduceIte, this, bigOf_bigValue, hm, Option.some.injEq]
      omega
  enc_dec x a h := by
    split at h
    · rename_i n _ hn
      cases h
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact bigValue_of_bigOf hn
    · rename_i m _ hm
      cases h
      have : ¬ (0 ≤ -1 - (m : Int)) := by omega
      simp only [this, ↓reduceIte, show -1 - (-1 - (m : Int)) = (m : Int) by omega, Int.toNat_natCast]
      exact bigValue_of_bigOf hm
    · cases h
  plain i := by by_cases h : 0 ≤ i <;> simp only [h, ↓reduceIte] <;> exact bigValue_plain _ _
  distinct i := by by_cases h : 0 ≤ i <;> simp only [h, ↓reduceIte] <;> exact bigValue_distinct _ _
  nesting_le i := by by_cases h : 0 ≤ i <;> simp only [h, ↓reduceIte] <;> exact bigValue_nesting _ _
  normal i := by by_cases h : 0 ≤ i <;> simp only [h, ↓reduceIte] <;> exact bigValue_normal _ _

/-- **What fits**: the integer's magnitude — `i`, or `-1 - i` below zero —
as a natural number. -/
theorem int_fits_iff (i : Int) :
    int.Fits i ↔ nat.Fits (if 0 ≤ i then i.toNat else (-1 - i).toNat) := by
  simp only [Fits, int, nat]
  split <;> simp only [bigValue_encodable]

/-- Every integer in CBOR's 64-bit range fits. -/
theorem int_fits_of_fits64 {i : Int} (h₁ : -2 ^ 64 ≤ i) (h₂ : i < 2 ^ 64) : int.Fits i := by
  rw [int_fits_iff]
  split <;> exact nat_fits_of_lt (by omega)

/-- **An integer that fits 64 bits is never a tag**: major type 0 or 1. -/
theorem int_enc_of_fits64 {i : Int} (h₁ : -2 ^ 64 ≤ i) (h₂ : i < 2 ^ 64) :
    int.enc i = if 0 ≤ i then .uint i.toNat else .nint (-1 - i).toNat := by
  simp only [int]
  split
  · exact bigValue_of_lt false (by omega)
  · exact bigValue_of_lt true (by omega)

/-- Beyond 64 bits: tag 2 above, tag 3 below, each over its minimal payload. -/
theorem int_enc_of_ge {i : Int} (h : 2 ^ 64 ≤ i) : int.enc i = .tag 2 (.bytes (payload i.toNat)) := by
  simp only [int, show 0 ≤ i by omega, ↓reduceIte]
  exact bigValue_of_le false (by omega)

theorem int_enc_of_lt {i : Int} (h : i < -2 ^ 64) :
    int.enc i = .tag 3 (.bytes (payload (-1 - i).toNat)) := by
  simp only [int, show ¬ 0 ≤ i by omega, ↓reduceIte]
  exact bigValue_of_le true (by omega)

/-- **`Int64`**, as a CBOR integer of either sign. Decoding refuses an
integer outside `[-2^63, 2^63)` rather than wrapping it. Total. -/
@[expose] def int64 : Codec Int64 where
  enc x := int.enc x.toInt
  dec v := match int.dec v with
    | some i => if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then some (Int64.ofInt i) else none
    | none => none
  nesting := int.nesting
  dec_enc x := by
    have h1 := Int64.le_toInt x
    have h2 := Int64.toInt_lt x
    simp only [int.dec_enc, Int64.ofInt_toInt]
    simp_all
  enc_dec v x h := by
    cases hd : int.dec v with
    | none => simp [hd] at h
    | some i =>
      simp only [hd] at h
      split at h
      · rename_i hr
        cases h
        rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]
        exact int.enc_dec v i hd
      · cases h
  plain x := int.plain x.toInt
  distinct x := int.distinct x.toInt
  nesting_le x := int.nesting_le x.toInt
  normal x := int.normal x.toInt

/-- A byte string, as a CBOR byte string. Fits below 2^64 bytes. -/
@[expose] def bytes : Codec ByteArray where
  enc b := .bytes b.data.toList
  dec
    | .bytes l => some ⟨l.toArray⟩
    | _ => none
  nesting := 0
  dec_enc _ := rfl
  enc_dec x a h := by
    cases x <;> simp at h
    subst h
    rfl
  plain _ := toDet_value_scalar _ rfl
  distinct _ := rfl
  nesting_le _ := Nat.le_of_eq (depth_toDet_scalar rfl)
  normal _ := normBig_scalar rfl

theorem String.fromUTF8?_toByteArray (s : String) : String.fromUTF8? s.toByteArray = some s := by
  simp [String.fromUTF8?, s.isValidUTF8, String.fromUTF8]

/-- A `String`, as a CBOR text string. Decoding refuses invalid UTF-8 (§5.3.1)
rather than repairing it. Fits below 2^64 bytes. -/
@[expose] def string : Codec String where
  enc s := .text s.toUTF8.data.toList
  dec
    | .text l => String.fromUTF8? ⟨l.toArray⟩
    | _ => none
  nesting := 0
  dec_enc s := by simpa using String.fromUTF8?_toByteArray s
  enc_dec x a h := by
    cases x <;> simp at h
    rename_i l
    simp only [String.fromUTF8?] at h
    split at h
    · cases h
      simp [String.fromUTF8]
    · cases h
  plain _ := toDet_value_scalar _ rfl
  distinct _ := rfl
  nesting_le _ := Nat.le_of_eq (depth_toDet_scalar rfl)
  normal _ := normBig_scalar rfl

/-! ### Composites: each is a CBOR array -/

/-- A pair, as a two-element array. -/
@[expose] def prod (ca : Codec α) (cb : Codec β) : Codec (α × β) where
  enc p := .array [ca.enc p.1, cb.enc p.2]
  dec
    | .array [x, y] => match ca.dec x, cb.dec y with
      | some a, some b => some (a, b)
      | _, _ => none
    | _ => none
  nesting := max ca.nesting cb.nesting + 1
  dec_enc p := by simp [ca.dec_enc, cb.dec_enc]
  enc_dec x p h := by
    match x, h with
    | .array [x, y], h =>
      simp only at h
      split at h
      · rename_i a b ha hb
        cases h
        simp [ca.enc_dec _ _ ha, cb.enc_dec _ _ hb]
      · cases h
  plain p := plain_array (by simp [ca.plain, cb.plain])
  distinct p := distinct_array (by simp [ca.distinct, cb.distinct])
  nesting_le p := depth_array (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Nat.le_trans (ca.nesting_le _) (Nat.le_max_left _ _),
      Nat.le_trans (cb.nesting_le _) (Nat.le_max_right _ _)⟩)
  normal p := normBig_array_of (by simp [ca.normal, cb.normal])

theorem prod_fits (ca : Codec α) (cb : Codec β) (p : α × β) :
    (ca.prod cb).Fits p ↔ ca.Fits p.1 ∧ cb.Fits p.2 := by
  simp [Fits, prod, encodable_array]

/-- An optional value: `[]` or `[x]`. -/
@[expose] def option (c : Codec α) : Codec (Option α) where
  enc
    | none => .array []
    | some a => .array [c.enc a]
  dec
    | .array [] => some none
    | .array [x] => (c.dec x).map some
    | _ => none
  nesting := c.nesting + 1
  dec_enc o := by cases o <;> simp [c.dec_enc]
  enc_dec x o h := by
    match x, h with
    | .array [], h => cases h; rfl
    | .array [x], h =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      simp [c.enc_dec _ _ ha]
  plain o := by cases o <;> exact plain_array (by simp [c.plain])
  distinct o := by cases o <;> exact distinct_array (by simp [c.distinct])
  nesting_le o := by
    cases o
    · exact depth_array (by simp)
    · exact depth_array (by simpa using c.nesting_le _)
  normal o := by cases o <;> exact normBig_array_of (by simp [c.normal])

theorem option_fits (c : Codec α) (o : Option α) :
    (c.option).Fits o ↔ ∀ a, o = some a → c.Fits a := by
  cases o <;> simp [Fits, option, encodable_array]

/-- A sum: `[0, x]` or `[1, y]`. -/
@[expose] def sum (ca : Codec α) (cb : Codec β) : Codec (α ⊕ β) where
  enc
    | .inl a => .array [.uint 0, ca.enc a]
    | .inr b => .array [.uint 1, cb.enc b]
  dec
    | .array [.uint t, x] => if t = 0 then (ca.dec x).map .inl
        else if t = 1 then (cb.dec x).map .inr else none
    | _ => none
  nesting := max ca.nesting cb.nesting + 1
  dec_enc s := by cases s <;> simp [ca.dec_enc, cb.dec_enc]
  enc_dec x s h := by
    match x, h with
    | .array [.uint t, x], h =>
      simp only at h
      split at h
      · subst t
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        simp [ca.enc_dec _ _ ha]
      · split at h
        · subst t
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b, hb, rfl⟩ := h
          simp [cb.enc_dec _ _ hb]
        · cases h
  plain s := by
    cases s <;> exact plain_array (by simp [ca.plain, cb.plain]; exact toDet_value_scalar _ rfl)
  distinct s := by cases s <;> exact distinct_array (by simp [ca.distinct, cb.distinct]; rfl)
  nesting_le s := by
    cases s
    · exact depth_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by rw [depth_toDet_scalar rfl]; exact Nat.zero_le _,
          Nat.le_trans (ca.nesting_le _) (Nat.le_max_left _ _)⟩)
    · exact depth_array (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by rw [depth_toDet_scalar rfl]; exact Nat.zero_le _,
          Nat.le_trans (cb.nesting_le _) (Nat.le_max_right _ _)⟩)
  normal s := by
    cases s <;> exact normBig_array_of (by simp [ca.normal, cb.normal]; exact normBig_scalar rfl)

/-- `Except ε α`: `[0, error]` or `[1, value]`. -/
@[expose] def except {ε : Type u} {α : Type u} (ce : Codec ε) (ca : Codec α) : Codec (Except ε α) :=
  (ce.sum ca).iso (fun | .inl e => .error e | .inr a => .ok a)
    (fun | .error e => .inl e | .ok a => .inr a)
    (fun s => by cases s <;> rfl) (fun x => by cases x <;> rfl)

theorem decode_mapM {xs : List Value} {l : List α} (c : Codec α) (h : xs.mapM c.dec = some l) :
    l.map c.enc = xs := by
  induction xs generalizing l with
  | nil => simp at h; subst h; rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    simp [c.enc_dec _ _ ha, ih hl']

/-- A list, as an array of its elements. -/
@[expose] def list (c : Codec α) : Codec (List α) where
  enc l := .array (l.map c.enc)
  dec
    | .array xs => xs.mapM c.dec
    | _ => none
  nesting := c.nesting + 1
  dec_enc l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp_all [c.dec_enc]
  enc_dec x l h := by
    cases x <;> simp at h
    simp [decode_mapM c h]
  plain l := by
    refine plain_array fun x hx => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact c.plain a
  distinct l := distinct_array fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact c.distinct a
  nesting_le l := depth_array fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact c.nesting_le a
  normal l := normBig_array_of fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact c.normal a

/-- An array, as a CBOR array of its elements. -/
@[expose] def array (c : Codec α) : Codec (Array α) :=
  c.list.iso List.toArray Array.toList (fun _ => rfl) (fun _ => rfl)

/-! ### Tagged unions -/

/-- The largest of `f 0, …, f (n-1)` (0 when `n = 0`). -/
def maxOf : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (f 0) (maxOf n fun i => f i.succ)

theorem le_maxOf : ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ maxOf n f
  | n + 1, f, i => by
    simp only [maxOf]
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (le_maxOf n (fun i => f i.succ) j) (Nat.le_max_right _ _)

/-- **A tagged union over `n` alternatives**, the `i`-th carrying a `β i`:
`[i, x]`. An application's operation type gets its codec from this and `iso`:
one alternative per constructor, the constructor's fields as a product. -/
def tagged {n : Nat} {β : Fin n → Type u} (c : (i : Fin n) → Codec (β i)) :
    Codec ((i : Fin n) × β i) where
  enc s := .array [.uint s.1.val, (c s.1).enc s.2]
  dec
    | .array [.uint t, x] => if h : t < n then ((c ⟨t, h⟩).dec x).map (⟨⟨t, h⟩, ·⟩) else none
    | _ => none
  nesting := maxOf n (fun i => (c i).nesting) + 1
  dec_enc s := by simp [(c s.1).dec_enc]
  enc_dec x s h := by
    match x, h with
    | .array [.uint t, x], h =>
      simp only at h
      split at h
      · rename_i ht
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨b, hb, rfl⟩ := h
        simp [(c ⟨t, ht⟩).enc_dec _ _ hb]
      · cases h
  plain s := plain_array (by simp [(c s.1).plain]; exact toDet_value_scalar _ rfl)
  distinct s := distinct_array (by simp [(c s.1).distinct]; rfl)
  nesting_le s := depth_array (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [depth_toDet_scalar rfl]; exact Nat.zero_le _,
      Nat.le_trans ((c s.1).nesting_le _) (le_maxOf n (fun i => (c i).nesting) s.1)⟩)
  normal s := normBig_array_of (by simp [(c s.1).normal]; exact normBig_scalar rfl)

theorem tagged_fits {n : Nat} {β : Fin n → Type u} (c : (i : Fin n) → Codec (β i))
    (s : (i : Fin n) × β i) (hn : n ≤ 2 ^ 64) : (tagged c).Fits s ↔ (c s.1).Fits s.2 := by
  have : s.1.val < 2 ^ 64 := Nat.lt_of_lt_of_le s.1.isLt hn
  simp [Fits, tagged, encodable_array, Value.encodable, this]

/-! ### Totality of the fixed-width codecs -/

theorem unit_total : unit.Total := fun _ => rfl
theorem bool_total : bool.Total := fun b => by cases b <;> rfl
theorem natLt_total (b : Nat) (hb : b ≤ 2 ^ 64) : (natLt b).Total := fun n =>
  (refine_fits _ _ _ _ _ n).mpr (nat_fits_of_lt (Nat.lt_of_lt_of_le n.property hb))
theorem uint64_total : uint64.Total := fun u =>
  (iso_fits _ _ _ _ _ u).mpr (natLt_total _ (Nat.le_refl _) _)
theorem uint32_total : uint32.Total := fun u =>
  (iso_fits _ _ _ _ _ u).mpr (natLt_total _ (by decide) _)
theorem uint8_total : uint8.Total := fun u =>
  (iso_fits _ _ _ _ _ u).mpr (natLt_total _ (by decide) _)

theorem int64_total : int64.Total := fun x => by
  have h1 := Int64.le_toInt x
  have h2 := Int64.toInt_lt x
  exact int_fits_of_fits64 (by omega) (by omega)

theorem prod_total {ca : Codec α} {cb : Codec β} (ha : ca.Total) (hb : cb.Total) :
    (ca.prod cb).Total := fun p => (prod_fits ca cb p).mpr ⟨ha _, hb _⟩

theorem option_total {c : Codec α} (h : c.Total) : c.option.Total := fun o =>
  (option_fits c o).mpr fun a _ => h a

theorem sum_total {ca : Codec α} {cb : Codec β} (ha : ca.Total) (hb : cb.Total) :
    (ca.sum cb).Total := fun s => by
  cases s
  · have := ha ‹_›; simp_all [Fits, sum, encodable_array, Value.encodable]
  · have := hb ‹_›; simp_all [Fits, sum, encodable_array, Value.encodable]

theorem tagged_total {n : Nat} {β : Fin n → Type u} {c : (i : Fin n) → Codec (β i)}
    (hn : n ≤ 2 ^ 64) (h : ∀ i, (c i).Total) : (tagged c).Total := fun s =>
  (tagged_fits c s hn).mpr (h s.1 s.2)

/-! ### What crosses the boundary -/

/-- **`Formality.Spec`: every natural number CBOR can carry crosses, and comes
back**. Over encoders of `Nat`, the property: for every `n`
whose bytes fit a byte string's length (`byteLen n < 2 ^ 64`), `Codec.nat`
decodes the encoding back to `n`. Counter: the encoder of before bignums —
`Codec.encode` over a major-type-0-only `nat` — which sends `2 ^ 64` as the
empty byte string (the refusal above), so a host never learns the value
and the module faults. `2 ^ 64` needs nine bytes, far inside the property's
range: the counter fails it by refusing a value the standard can carry. -/
def natSpec : Formality.Spec (Nat → ByteArray) where
  prop enc := ∀ n, byteLen n < 2 ^ 64 → nat.decode (enc n) = some n
  impl := nat.encode
  satisfies _ h := nat_decode_encode h
  counter n := ((Value.uint n).encodeDetBytes?).getD .empty
  rejects h := by
    have h9 : byteLen (2 ^ 64) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt ((byteLen_le_iff _ 9).mpr (by decide)) (by decide)
    have := h (2 ^ 64) h9
    simp only at this
    rw [(Value.encodeDetBytes?_eq_none_iff _).mpr (by decide), Option.getD_none, decode_empty] at this
    cases this

end Codec

end Effects
