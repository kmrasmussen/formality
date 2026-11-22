-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Deterministic
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Head

/-!
# `Rfc8949.Valid` — validity (§5.3), a separate predicate from well-formedness

> A data item that is well-formed and also follows the semantic restrictions
> that apply to CBOR data items (§1.2, "Valid")

Well-formedness is the decoder's business and is decided by it
(`Rfc8949.decode_iff`); validity is a predicate on what it returned,
`Item.valid`, and the two are kept apart in the types: `decode` returns
well-formed items, invalid ones included (§5.3: lower layers "can't notice
any validity errors in data they don't process and MUST forward that data
as-is" — and an `Item` re-encodes byte for byte, `encode_injective`), and
`ValidItem` is the subtype of the shaped items that are valid (§1.2: valid
presupposes well-formed).

What `Item.valid` checks (§5.3.1, §5.3.2, §3.2.3):

* **UTF-8** — every text string is valid UTF-8, and every chunk of an
  indefinite-length text string is (§3.2.3: "If any definite-length text
  string inside an indefinite-length text string is invalid, the
  indefinite-length text string is invalid"). "Valid UTF-8" is Lean core's
  `ByteArray.IsValidUTF8` (the image of `List.utf8Encode`, so RFC 3629's
  shortest forms, no surrogates), decided by core's `validateUTF8`
  (`ByteArray.validateUTF8_eq_true_iff`): `utf8_iff`.
* **Duplicate keys** — no map has two keys that are the same data item, judged
  by their deterministic encodings (`Rfc8949.det_unique`, `toDet_perm`: two
  keys are the same data item exactly when those are equal, whatever their
  own serialization).
* **Tag validity**, for the tags this library understands — 1 (§3.4.2: "The
  tag content MUST be an unsigned or negative integer (major types 0 and 1)
  or a floating-point number"), 2 and 3 (§3.4.3: a byte string; "Contained
  items of other types are invalid"), 4 and 5 (§3.4.4: an array of exactly
  two integers, the exponent "MUST be represented in an integer of major type
  0 or 1, while the mantissa can also be a bignum"). Every other tag number,
  0 included, is not understood: its content is forwarded and not judged.
  Tag 0's content is a date-time *string* (RFC 3339); checking that grammar
  is the job of a layer that understands dates, which this one does not
  claim to be.

`decodeValid` is §5.3's second choice ("Issue an error and stop processing
altogether"), made once for every kind of invalidity: nothing is returned for
an invalid item (`decodeValid_iff`).
-/

public section

namespace Rfc8949

/-- RFC 3629 UTF-8, decided by Lean core's validator. -/
def utf8 (b : List UInt8) : Bool := (ByteArray.mk b.toArray).validateUTF8

theorem utf8_iff (b : List UInt8) : utf8 b = true ↔ (ByteArray.mk b.toArray).IsValidUTF8 :=
  ByteArray.validateUTF8_eq_true_iff

/-- An integer of major type 0 or 1. -/
def Value.isInt : Value → Bool
  | .uint _ | .nint _ => true
  | _ => false

/-- A bignum (§3.4.3): tag 2 or 3 over a byte string. -/
def Value.isBignum : Value → Bool
  | .tag 2 (.bytes _) | .tag 3 (.bytes _) => true
  | _ => false

/-- Tag validity (§5.3.2) for the tags this library understands; `true` for
every other tag number (not understood, not judged). -/
def tagValid (t : Nat) (x : Value) : Bool :=
  match t, x with
  | 1, .uint _ | 1, .nint _ | 1, .float _ => true
  | 1, _ => false
  | 2, .bytes _ | 3, .bytes _ => true
  | 2, _ | 3, _ => false
  | 4, .array [e, m] | 5, .array [e, m] => e.isInt && (m.isInt || m.isBignum)
  | 4, _ | 5, _ => false
  | _, _ => true

/-- A map entry's key, as the data item it denotes, deterministically encoded.
`encode ∘ toDet` and not `EncodableValue.encodeDet`: an identity, compared
and never emitted, so it needs no bound — and over a decoded key, which is
shaped, it is that encoder's output anyway. -/
def keyIdentity (kv : Item × Item) : List UInt8 := encode kv.1.value.toDet

mutual
/-- §5.3's validity, on what a decoder returns. -/
def Item.valid : Item → Bool
  | .text _ b => utf8 b
  | .textIndef cs => cs.all (fun c => utf8 c.2)
  | .array _ xs => Item.validList xs
  | .arrayIndef xs => Item.validList xs
  | .map _ kvs => decide ((kvs.map keyIdentity).Nodup) && Item.validPairs kvs
  | .mapIndef kvs => decide ((kvs.map keyIdentity).Nodup) && Item.validPairs kvs
  | .tag _ t x => tagValid t x.value && x.valid
  | _ => true
def Item.validList : List Item → Bool
  | [] => true
  | x :: xs => x.valid && Item.validList xs
def Item.validPairs : List (Item × Item) → Bool
  | [] => true
  | (k, v) :: kvs => k.valid && v.valid && Item.validPairs kvs
end

/-- A valid item — §1.2: "A data item that is well-formed and also follows
the semantic restrictions", so a shaped item that is valid. Until 2026-11-17
it was `{ x : Item // x.valid = true }`, which forgot the first half: an
unshaped item can be valid (`.uint .w1 300` breaks no semantic rule), and
`encodeValid` wrote it. -/
abbrev ValidItem := { x : ShapedItem // x.item.valid = true }

/-- Decode, then refuse an invalid item: §5.3's "Issue an error and stop
processing altogether". -/
def decodeValid (d : Nat) (bs : List UInt8) : Except Error Item :=
  match decode d bs with
  | .ok x => if x.valid then .ok x else .error .invalid
  | .error e => .error e

theorem decodeValid_iff (d : Nat) (bs : List UInt8) (x : Item) :
    decodeValid d bs = .ok x ↔ shaped x = true ∧ x.valid = true ∧ depth x ≤ d ∧ encode x = bs := by
  constructor
  · intro h
    simp only [decodeValid] at h
    split at h
    · rename_i y hy
      split at h
      · rename_i hv
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨a, b, c⟩ := (decode_iff d bs y).mp hy
        exact ⟨a, hv, b, c⟩
      · cases h
    · cases h
  · rintro ⟨hs, hv, hdp, he⟩
    simp only [decodeValid, (decode_iff d bs x).mpr ⟨hs, hdp, he⟩, hv, ↓reduceIte]

/-- An invalid item is refused, and nothing is returned in its place. -/
theorem decodeValid_invalid (d : Nat) (bs : List UInt8) (x : Item) (h : decode d bs = .ok x)
    (hv : x.valid = false) : decodeValid d bs = .error .invalid := by
  simp [decodeValid, h, hv]

/-- §5's "Encoders for CBOR-based protocols MUST produce only valid items", as a
type: this encoder takes only valid items — well-formed ones, so shaped
(`ValidItem`) — and what it writes decodes, under `decodeValid`, to the item
it was given.
`@[expose]`d: a public name — it IS `ShapedItem.encode` restricted to valid items, by type. -/
@[expose] def encodeValid (x : ValidItem) : List UInt8 := x.1.encode

/-- What `encodeValid` writes, the validating decoder gives back — with no
shape hypothesis: until 2026-11-17 this theorem needed `shaped x.1 = true`,
because `ValidItem` did not carry it. -/
theorem decodeValid_encodeValid (d : Nat) (x : ValidItem)
    (hd : depth x.1.item ≤ d) : decodeValid d (encodeValid x) = .ok x.1.item :=
  (decodeValid_iff _ _ _).mpr ⟨x.1.shaped, x.2, hd, rfl⟩

/-- The deterministic *and* valid decoder: what WebAuthn and COSE-style
profiles start from. -/
def decodeDetValid (d : Nat) (bs : List UInt8) : Except Error Item :=
  match decodeDet d bs with
  | .ok x => if x.valid then .ok x else .error .invalid
  | .error e => .error e

theorem decodeDetValid_iff (d : Nat) (bs : List UInt8) (x : Item) :
    decodeDetValid d bs = .ok x ↔
      shaped x = true ∧ x.deterministic = true ∧ x.valid = true ∧ depth x ≤ d ∧ encode x = bs := by
  constructor
  · intro h
    simp only [decodeDetValid] at h
    split at h
    · rename_i y hy
      split at h
      · rename_i hv
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨a, b, c, e⟩ := (decodeDet_iff d bs y).mp hy
        exact ⟨a, b, hv, c, e⟩
      · cases h
    · cases h
  · rintro ⟨hs, hdt, hv, hdp, he⟩
    simp only [decodeDetValid, (decodeDet_iff d bs x).mpr ⟨hs, hdt, hdp, he⟩, hv, ↓reduceIte]

/-! ## Bignums (§3.4.3) -/

/-- The integer a bignum denotes: tag 2's byte string read as an unsigned
integer in network byte order (`n`), tag 3's as `-1 - n`. -/
def Bignum.value? : Value → Option Int
  | .tag 2 (.bytes b) => some (beNat b)
  | .tag 3 (.bytes b) => some (-1 - (beNat b : Int))
  | _ => none

/-- §3.4.3: "Decoders that understand these tags MUST be able to decode
bignums that do have leading zeroes" — and a leading zero changes nothing. -/
theorem Bignum.leading_zero (b : List UInt8) : beNat (0 :: b) = beNat b := by
  simp [beNat]

theorem Bignum.leading_zeros (k : Nat) (b : List UInt8) :
    beNat (List.replicate k 0 ++ b) = beNat b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, beNat, ih]

theorem Bignum.value?_some (t : Nat) (b : List UInt8) (h : t = 2 ∨ t = 3) :
    (Bignum.value? (.tag t (.bytes b))).isSome = true := by
  rcases h with rfl | rfl <;> rfl

end Rfc8949
