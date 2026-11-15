-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Object
public import Rfc8259.NumberText
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Json.Object

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# The base codecs, each with its round-trip law

| type | JSON | refused on decode |
|---|---|---|
| `Bool`, `String` | `true`/`false`, a string | another kind |
| `Decimal` | the number, exactly | another kind |
| `Nat`, `Int` | an integer | a fraction (`1.5`), a negative `Nat` |
| `UInt8/16/32`, `Int8/16/32` | an integer | out of range |
| `UInt64`, `Int64` | **a string** holding the integer | out of range, not a number |
| `Option α` | `null` / `α` (`Json.Codec`) | |
| `List α`, `Array α` | an array | an element `α` refuses (located by index) |
| `α × β` | `[a, b]` | any other length |
| `α ⊕ β` | `{"inl": a}` / `{"inr": b}` | another tag, more than one member |
| `JsonValue` | itself | **a repeated member name anywhere in it** |
| `Json.Raw` | its value | nothing (the opt-in) |

## Integers

A JSON number is an exact `Decimal`. A decoder for an integer type accepts a
number whose **value** is an integer — `1`, `1.0`, `1E+03` — and refuses a
fraction. That is JSON Schema's `integer` (draft 2020-12, Validation §6.1.1:
"any number with a zero fractional part"), so the decoder accepts exactly what
the schema the type will publish (FP-s2429bvj) admits. Lean's `FromJson Nat`
refuses `1.0`; the difference is deliberate and recorded in NOTES.md.

**`UInt64` and `Int64` are written as strings.** RFC 7493 (I-JSON) §2.2: a
number beyond ±(2^53 − 1) is not exactly interchangeable, "it is RECOMMENDED to
encode them in JSON string values". So the 64-bit types, whose range exceeds it,
are strings — as Lean's own `ToJson UInt64` writes them, so a recorded artefact
reads back unchanged. The string holds a JSON number and is read by the same
`number` parser the JSON reader uses (`Rfc8259.NumberText`). `Nat` and
`Int` are unbounded and stay numbers: a `Nat` beyond 2^53 is written exactly,
and a peer that reads numbers as IEEE doubles will round it (NOTES.md, the
honest wall).

## `JsonValue`: lawful only on what it accepts

`Decode JsonValue` refuses a value that repeats a member name **anywhere**
inside it — the default policy, applied deeply, because a value read as
`JsonValue` is typically forwarded or inspected later, by readers whose
first-wins/last-wins choice we do not control. Encoding is the identity, so
the round trip holds exactly on values without repeats
(`decode_encode_jsonValue`), and there is **no `LawfulCodec JsonValue`**: it
would be false. `Json.Raw` is the explicit opt-in that accepts everything and
is lawful.
-/

namespace Json

universe u v

open Rfc8259 (JsonValue Decimal printNumber number)

/-! ## `Bool`, `String`, `Decimal` -/

instance : Encode Bool := ⟨.bool⟩
instance : Decode Bool := ⟨fun | .bool b => .ok b | v => mismatch .bool v⟩
instance : LawfulCodec Bool := ⟨fun _ => rfl⟩
instance : NeverNull Bool := ⟨fun _ h => nomatch h⟩

instance : Encode String := ⟨.str⟩
instance : Decode String := ⟨fun | .str s => .ok s | v => mismatch .string v⟩
instance : LawfulCodec String := ⟨fun _ => rfl⟩
instance : NeverNull String := ⟨fun _ h => nomatch h⟩

instance : Encode Decimal := ⟨.num⟩
instance : Decode Decimal := ⟨fun | .num d => .ok d | v => mismatch .number v⟩
instance : LawfulCodec Decimal := ⟨fun _ => rfl⟩
instance : NeverNull Decimal := ⟨fun _ h => nomatch h⟩

/-! ## Integers -/

/-- The integer a decimal denotes, if it denotes one: `⟨150, 2⟩` (`1.50`) is
not, `⟨100, 2⟩` (`1.00`) is `1`.

`@[expose]`d: specification vocabulary, the meaning of "a JSON number that is
an integer" which the `Int`/`Nat` decoders and formality-json-schema's
`"integer"` type are stated in. Clients compute it on closed decimals:
`ndugueo-project`'s `Ndugueo.Api.Compat`
(`Json.integral? ⟨-1, 0⟩ = some (-1) := rfl`, inside
`Ndugueo.Api.Teeth.minusOne_refused_by_nat`) and `formality-json-schema`'s
suite (`JsonSchemaTest.read_type_anyOf_refused`, by `decide`). Measured:
hiding it breaks both (FP-3xbcfa5m). -/
@[expose] def integral? (d : Decimal) : Option Int :=
  let p : Int := 10 ^ d.exponent
  if d.mantissa % p = 0 then some (d.mantissa / p) else none

@[simp] theorem integral?_int (i : Int) : integral? ⟨i, 0⟩ = some i := by
  simp [integral?]

/-- Read an integer from a number. -/
def decodeInt (v : JsonValue) : Except DecodeError Int :=
  match v with
  | .num d =>
    match integral? d with
    | some i => .ok i
    | none => .error (.here .notInteger)
  | v => mismatch .number v

/-- Read an integer within `[lo, hi]` (bounds optional). -/
def decodeIntIn (lo hi : Option Int) (v : JsonValue) : Except DecodeError Int :=
  match decodeInt v with
  | .error e => .error e
  | .ok i =>
    if (lo.all (· ≤ i)) && (hi.all (i ≤ ·)) then .ok i
    else .error (.here (.outOfRange lo hi))

theorem decodeInt_num (i : Int) : decodeInt (.num ⟨i, 0⟩) = .ok i := by
  simp [decodeInt]

theorem decodeIntIn_num {lo hi : Option Int} {i : Int}
    (hlo : lo.all (· ≤ i) = true) (hhi : hi.all (i ≤ ·) = true) :
    decodeIntIn lo hi (.num ⟨i, 0⟩) = .ok i := by
  simp [decodeIntIn, decodeInt_num, hlo, hhi]

instance : Encode Int := ⟨fun i => .num ⟨i, 0⟩⟩
instance : Decode Int := ⟨decodeInt⟩
instance : LawfulCodec Int := ⟨decodeInt_num⟩
instance : NeverNull Int := ⟨fun _ h => nomatch h⟩

instance : Encode Nat := ⟨fun n => .num ⟨n, 0⟩⟩
instance : Decode Nat := ⟨fun v => Int.toNat <$> decodeIntIn (some 0) none v⟩
instance : LawfulCodec Nat where
  decode_encode n := by
    show Int.toNat <$> decodeIntIn _ _ (.num ⟨(n : Int), 0⟩) = _
    rw [decodeIntIn_num (by simp) (by simp)]
    rfl
instance : NeverNull Nat := ⟨fun _ h => nomatch h⟩

/-! ### What the integer decoders refuse — pinned, because the round trip
cannot see it (a decoder that also accepted `-1` as `0` would still round-trip). -/

theorem decode_nat_negative : decode (α := Nat) (.num ⟨-1, 0⟩) =
    .error (.here (.outOfRange (some 0) none)) := (rfl)

theorem decode_nat_fraction : decode (α := Nat) (.num ⟨15, 1⟩) = .error (.here .notInteger) :=
  (rfl)

theorem decode_nat_scaled_integer : decode (α := Nat) (.num ⟨100, 2⟩) = .ok 1 := (rfl)

theorem decode_int_fraction : decode (α := Int) (.num ⟨-5, 1⟩) = .error (.here .notInteger) :=
  (rfl)

/-- Read an integer within `[lo, hi]`, converted by `ofInt`: the decoder of a
bounded integer type. -/
def boundedDecode {α : Type} (lo hi : Int) (ofInt : Int → α) (v : JsonValue) :
    Except DecodeError α :=
  ofInt <$> decodeIntIn (some lo) (some hi) v

theorem boundedDecode_ok {α : Type} {lo hi : Int} {ofInt : Int → α} {i : Int}
    (h₁ : lo ≤ i) (h₂ : i ≤ hi) : boundedDecode lo hi ofInt (.num ⟨i, 0⟩) = .ok (ofInt i) := by
  unfold boundedDecode
  rw [decodeIntIn_num (by simpa using h₁) (by simpa using h₂)]
  rfl

instance : Encode UInt8 := ⟨fun n => .num ⟨n.toNat, 0⟩⟩
instance : Decode UInt8 := ⟨boundedDecode 0 (UInt8.size - 1) (fun i => UInt8.ofNat i.toNat)⟩
instance : LawfulCodec UInt8 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨(n.toNat : Int), 0⟩) = _
    rw [boundedDecode_ok (by omega) (by have := n.toNat_lt; simp; omega)]
    simp
instance : NeverNull UInt8 := ⟨fun _ h => nomatch h⟩

instance : Encode UInt16 := ⟨fun n => .num ⟨n.toNat, 0⟩⟩
instance : Decode UInt16 := ⟨boundedDecode 0 (UInt16.size - 1) (fun i => UInt16.ofNat i.toNat)⟩
instance : LawfulCodec UInt16 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨(n.toNat : Int), 0⟩) = _
    rw [boundedDecode_ok (by omega) (by have := n.toNat_lt; simp; omega)]
    simp
instance : NeverNull UInt16 := ⟨fun _ h => nomatch h⟩

instance : Encode UInt32 := ⟨fun n => .num ⟨n.toNat, 0⟩⟩
instance : Decode UInt32 := ⟨boundedDecode 0 (UInt32.size - 1) (fun i => UInt32.ofNat i.toNat)⟩
instance : LawfulCodec UInt32 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨(n.toNat : Int), 0⟩) = _
    rw [boundedDecode_ok (by omega) (by have := n.toNat_lt; simp; omega)]
    simp
instance : NeverNull UInt32 := ⟨fun _ h => nomatch h⟩

instance : Encode Int8 := ⟨fun n => .num ⟨n.toInt, 0⟩⟩
instance : Decode Int8 := ⟨boundedDecode (-2 ^ 7) (2 ^ 7 - 1) Int8.ofInt⟩
instance : LawfulCodec Int8 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨n.toInt, 0⟩) = _
    rw [boundedDecode_ok n.le_toInt (by have := n.toInt_lt; omega), Int8.ofInt_toInt]
instance : NeverNull Int8 := ⟨fun _ h => nomatch h⟩

instance : Encode Int16 := ⟨fun n => .num ⟨n.toInt, 0⟩⟩
instance : Decode Int16 := ⟨boundedDecode (-2 ^ 15) (2 ^ 15 - 1) Int16.ofInt⟩
instance : LawfulCodec Int16 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨n.toInt, 0⟩) = _
    rw [boundedDecode_ok n.le_toInt (by have := n.toInt_lt; omega), Int16.ofInt_toInt]
instance : NeverNull Int16 := ⟨fun _ h => nomatch h⟩

instance : Encode Int32 := ⟨fun n => .num ⟨n.toInt, 0⟩⟩
instance : Decode Int32 := ⟨boundedDecode (-2 ^ 31) (2 ^ 31 - 1) Int32.ofInt⟩
instance : LawfulCodec Int32 where
  decode_encode n := by
    show boundedDecode _ _ _ (.num ⟨n.toInt, 0⟩) = _
    rw [boundedDecode_ok n.le_toInt (by have := n.toInt_lt; omega), Int32.ofInt_toInt]
instance : NeverNull Int32 := ⟨fun _ h => nomatch h⟩

/-! ### 64-bit integers: a string holding the number (RFC 7493 §2.2) -/

/-- An integer written as a JSON string holding a JSON number.

`@[expose]`d (FP-cgdv0as7): a WIRE FORM, the JSON shape the codec writes;
`formality-json-schema`'s conformance proofs are statements about it. -/
@[expose] def encodeIntString (i : Int) : JsonValue := .str (printNumber ⟨i, 0⟩)

/-- Read a JSON string holding a JSON number, as an integer within `[lo, hi]`. -/
def decodeIntString (lo hi : Int) (v : JsonValue) : Except DecodeError Int :=
  match v with
  | .str s =>
    match Parse.Parser.parseCompleteStr number s with
    | .ok d => decodeIntIn (some lo) (some hi) (.num d)
    | .error _ => .error (.here (.other "expected a string holding an integer"))
  | v => mismatch .string v

theorem decodeIntString_encode {lo hi i : Int} (h₁ : lo ≤ i) (h₂ : i ≤ hi) :
    decodeIntString lo hi (encodeIntString i) = .ok i := by
  simp only [decodeIntString, encodeIntString,
    Rfc8259.parseCompleteStr_number_printNumber]
  exact decodeIntIn_num (by simpa using h₁) (by simpa using h₂)

instance : Encode UInt64 := ⟨fun n => encodeIntString n.toNat⟩
instance : Decode UInt64 :=
  ⟨fun v => (fun i => UInt64.ofNat i.toNat) <$> decodeIntString 0 (UInt64.size - 1) v⟩
instance : LawfulCodec UInt64 where
  decode_encode n := by
    show (fun i => UInt64.ofNat i.toNat) <$> decodeIntString _ _ (encodeIntString n.toNat) = _
    rw [decodeIntString_encode (by omega) (by have := n.toNat_lt; simp; omega)]
    simp [Functor.map, Except.map]
instance : NeverNull UInt64 := ⟨fun _ h => nomatch h⟩

instance : Encode Int64 := ⟨fun n => encodeIntString n.toInt⟩
instance : Decode Int64 :=
  ⟨fun v => Int64.ofInt <$> decodeIntString (-2 ^ 63) (2 ^ 63 - 1) v⟩
instance : LawfulCodec Int64 where
  decode_encode n := by
    show Int64.ofInt <$> decodeIntString _ _ (encodeIntString n.toInt) = _
    rw [decodeIntString_encode n.le_toInt (by have := n.toInt_lt; omega)]
    simp [Functor.map, Except.map]
instance : NeverNull Int64 := ⟨fun _ h => nomatch h⟩

/-- **`Int64` refuses, never wraps** — `2^63` is not `-2^63`. Ndugueo's own
`FromJson Int64` was `Int64.ofInt` of any integer until 2026-10, which reduces
modulo 2^64: a request that asked for one value got its opposite. Its
regression theorem (`Ndugueo.int64_refuses_overflow`) moved here with the
codec (FP-vbepsh2c). -/
theorem decode_int64_overflow :
    (decode (α := Int64) (encodeIntString (2 ^ 63))) matches .error _ := by
  simp only [decode, decodeIntString, encodeIntString, Rfc8259.parseCompleteStr_number_printNumber]
  decide

/-- …and the largest one reads. -/
theorem decode_int64_max :
    (decode (α := Int64) (encodeIntString (2 ^ 63 - 1))) matches .ok _ := by
  simp only [decode, decodeIntString, encodeIntString, Rfc8259.parseCompleteStr_number_printNumber]
  decide

/-! ## Lists and arrays -/

/-! `decodeItems` here, and `repeatIn`, `repeatInItems`, `repeatInMembers`
below, are exposed: PENDING formality-mcp (value computation, not
interface; FP-3xbcfa5m): they are in a derived decoder's evaluation closure,
which formality-mcp's `Mcp.Theory` and `Mcp.Unsealed` run by `rfl`. The note
at `Json.Reader` (`Json/Object.lean`) has the clients, the measurement and the
way out. -/

/-- Read the items of an array from position `i`, locating a refusal by its
index. -/
@[expose] def decodeItems {α : Type u} [Decode α] (i : Nat) : List JsonValue → Except DecodeError (List α)
  | [] => .ok []
  | v :: vs =>
    match decode v with
    | .error e => .error (e.within (.index i))
    | .ok a =>
      match decodeItems (i + 1) vs with
      | .error e => .error e
      | .ok as => .ok (a :: as)

theorem decodeItems_encode {α : Type u} [Encode α] [Decode α] [LawfulCodec α] (i : Nat)
    (as : List α) : decodeItems i (as.map encode) = .ok as := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih => simp [decodeItems, LawfulCodec.decode_encode, ih]

instance {α : Type u} [Encode α] : Encode (List α) := ⟨fun as => .arr (as.map encode)⟩
instance {α : Type u} [Decode α] : Decode (List α) :=
  ⟨fun | .arr vs => decodeItems 0 vs | v => mismatch .array v⟩
instance {α : Type u} [Encode α] [Decode α] [LawfulCodec α] : LawfulCodec (List α) :=
  ⟨fun as => decodeItems_encode 0 as⟩
instance {α : Type u} [Encode α] : NeverNull (List α) := ⟨fun _ h => nomatch h⟩

instance {α : Type u} [Encode α] : Encode (Array α) := ⟨fun as => encode as.toList⟩
instance {α : Type u} [Decode α] : Decode (Array α) := ⟨fun v => List.toArray <$> decode v⟩
instance {α : Type u} [Encode α] [Decode α] [LawfulCodec α] : LawfulCodec (Array α) where
  decode_encode as := by
    show List.toArray <$> decode (encode as.toList) = _
    rw [LawfulCodec.decode_encode]
    rfl
instance {α : Type u} [Encode α] : NeverNull (Array α) := ⟨fun _ h => nomatch h⟩

/-! ## Pairs and sums -/

instance {α : Type u} {β : Type v} [Encode α] [Encode β] : Encode (α × β) :=
  ⟨fun (a, b) => .arr [encode a, encode b]⟩

instance {α : Type u} {β : Type v} [Decode α] [Decode β] : Decode (α × β) where
  decode
    | .arr [x, y] =>
      match decode x with
      | .error e => .error (e.within (.index 0))
      | .ok a =>
        match decode y with
        | .error e => .error (e.within (.index 1))
        | .ok b => .ok (a, b)
    | .arr vs => .error (.here (.arity 2 vs.length))
    | v => mismatch .array v

instance {α : Type u} {β : Type v} [Encode α] [Decode α] [LawfulCodec α] [Encode β] [Decode β]
    [LawfulCodec β] : LawfulCodec (α × β) where
  decode_encode
    | (a, b) => by simp [decode, encode, LawfulCodec.decode_encode]

instance {α : Type u} {β : Type v} [Encode α] [Encode β] : NeverNull (α × β) :=
  ⟨fun _ h => nomatch h⟩

/-- A one-member object, the tagged form of a constructor with a payload:
Lean's `ToJson` convention, `{"tag": payload}`.

`@[expose]`d (FP-cgdv0as7): a WIRE FORM, the JSON shape the codec writes;
`formality-json-schema`'s conformance proofs are statements about it. -/
@[expose] def encodeTagged (tag : String) (payload : JsonValue) : JsonValue := .obj [(tag, payload)]

instance {α : Type u} {β : Type v} [Encode α] [Encode β] : Encode (α ⊕ β) :=
  ⟨fun | .inl a => encodeTagged "inl" (encode a) | .inr b => encodeTagged "inr" (encode b)⟩

instance {α : Type u} {β : Type v} [Decode α] [Decode β] : Decode (α ⊕ β) where
  decode
    | .obj [("inl", x)] =>
      match decode x with
      | .ok a => .ok (.inl a)
      | .error e => .error (e.within (.member "inl"))
    | .obj [("inr", y)] =>
      match decode y with
      | .ok b => .ok (.inr b)
      | .error e => .error (e.within (.member "inr"))
    | .obj [(t, _)] => .error (.here (.unknownTag t))
    | .obj _ => .error (.here .badTag)
    | v => mismatch .object v

instance {α : Type u} {β : Type v} [Encode α] [Decode α] [LawfulCodec α] [Encode β] [Decode β]
    [LawfulCodec β] : LawfulCodec (α ⊕ β) where
  decode_encode
    | .inl a => by simp [decode, encode, encodeTagged, LawfulCodec.decode_encode]
    | .inr b => by simp [decode, encode, encodeTagged, LawfulCodec.decode_encode]

instance {α : Type u} {β : Type v} [Encode α] [Encode β] : NeverNull (α ⊕ β) where
  encode_ne_null
    | .inl _, h => nomatch h
    | .inr _, h => nomatch h

/-! ## `JsonValue`, refusing repeats at any depth; `Raw`, the opt-in -/

mutual
/-- The first repeated member name anywhere in a value (an object's own names
before its members' values, then left to right), with the path to the object
that repeats it. -/
@[expose] def repeatIn : JsonValue → Option (List Step × String)
  | .null | .bool _ | .num _ | .str _ => none
  | .arr items => repeatInItems 0 items
  | .obj ms =>
    match Parse.firstRepeated (names ms) with
    | some k => some ([], k)
    | none => repeatInMembers ms

/-- `repeatIn` over the items of an array, from position `i`. -/
@[expose] def repeatInItems : Nat → List JsonValue → Option (List Step × String)
  | _, [] => none
  | i, v :: vs =>
    match repeatIn v with
    | some (p, k) => some (.index i :: p, k)
    | none => repeatInItems (i + 1) vs

/-- `repeatIn` over the values of an object's members. -/
@[expose] def repeatInMembers : List (String × JsonValue) → Option (List Step × String)
  | [] => none
  | (n, v) :: ms =>
    match repeatIn v with
    | some (p, k) => some (.member n :: p, k)
    | none => repeatInMembers ms
end

instance : Encode JsonValue := ⟨id⟩
instance : Decode JsonValue where
  decode v :=
    match repeatIn v with
    | some (p, k) => .error { path := p, reason := .duplicate k }
    | none => .ok v

/-- **What `Decode JsonValue` accepts has no repeated name anywhere.** -/
theorem decode_jsonValue_ok {v w : JsonValue} (h : decode v = .ok w) :
    repeatIn v = none ∧ w = v := by
  change (match repeatIn v with
    | some (p, k) => (Except.error ({ path := p, reason := .duplicate k } : DecodeError) :
        Except DecodeError JsonValue)
    | none => .ok v) = _ at h
  split at h
  · cases h
  · rename_i hr; cases h; exact ⟨hr, rfl⟩

/-- **The `JsonValue` round trip holds exactly on values without repeated
names** — the only ones `decode` accepts. -/
theorem decode_encode_jsonValue {v : JsonValue} (h : repeatIn v = none) :
    decode (encode v) = .ok v := by
  show (match repeatIn v with | some (p, k) => _ | none => _) = _
  rw [h]
  rfl

/-- A JSON value read and written as it is, repeated names included: **the
explicit opt-in** for a field that must carry what a peer sent, unchecked. -/
structure Raw where
  /-- The value, as received. -/
  value : JsonValue
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

instance : Encode Raw := ⟨Raw.value⟩
instance : Decode Raw := ⟨fun v => .ok ⟨v⟩⟩
instance : LawfulCodec Raw := ⟨fun _ => rfl⟩

end Json
