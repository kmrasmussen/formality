-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Item
public import Rfc8949.Float

/-!
# `Rfc8949.Value` — the generic data model (§2), and what an item means in it

> The CBOR data model … consists of the following data items: integers in the
> range -2^(64)..2^(64)-1 inclusive, simple values … floating-point values
> … byte strings, text strings, arrays … maps … tags (§2)

`Value` is that model: one constructor per kind of data item, and none of the
encoding's choices. `Item.value` maps an encoded item to the data item it
denotes, forgetting every serialization choice §2 says is not part of the
data model: a head's width ("0x1800 for 0x00 … not intended to have
application semantics", §3.4.3), definite or indefinite length (an
indefinite-length string *is* "the concatenation of the chunks", §3.2.3), and
a float's precision (the value is the binary64 it widens to, exactly:
`Rfc8949.Float`).

What `Value` deliberately keeps, because §2 keeps it:

* the *kind*: `Value.uint 0` and `Value.float 0` are different data items
  (§2.2: "a valid map MAY have both "0" and "0.0" as keys, and an encoder MUST
  NOT encode "0.0" as an integer");
* a map's entries *in order*. §2 says maps are unordered; the order is kept
  here only so that `Item.value` loses nothing it need not, and data-model
  equality of maps is *stated* — as equality of deterministic encodings,
  which `Rfc8949.Deterministic` proves invariant under reordering
  (`toDet_perm`);
* a text string's bytes, unchecked: invalid UTF-8 is a well-formed but invalid
  item (§3.1), so it must be representable to be refused (`Rfc8949.Valid`).
-/

public section

namespace Rfc8949

/-- A data item of the generic data model (§2). -/
inductive Value where
  /-- An unsigned integer `n` (major type 0). -/
  | uint (n : Nat)
  /-- The negative integer `-1 - n` (major type 1). -/
  | nint (n : Nat)
  | bytes (b : List UInt8)
  /-- A text string, as its UTF-8 bytes (valid or not). -/
  | text (b : List UInt8)
  | array (xs : List Value)
  | map (kvs : List (Value × Value))
  | tag (t : Nat) (x : Value)
  /-- Simple value `v` (§3.3): `false`, `true`, `null`, `undefined` are 20–23. -/
  | simple (v : Nat)
  /-- A floating-point value, as binary64 bits. -/
  | float (bits : Nat)
  deriving Inhabited

-- No `deriving Repr`: on a nested inductive it is a `partial` function, an
-- `opaque` in the trust surface (fl-audit, ceiling 0).

namespace Value
/-- `false` (simple value 20). -/
abbrev false_ : Value := .simple 20
/-- `true` (simple value 21). -/
abbrev true_ : Value := .simple 21
/-- `null` (simple value 22). -/
abbrev null : Value := .simple 22
/-- `undefined` (simple value 23). -/
abbrev undefined : Value := .simple 23
/-- The integer `i`, in major type 0 or 1.
`@[expose]`d: RFC data — §3.1's convention: major type 1 holds −1 − n; a value, not a procedure. -/
@[expose] def int (i : Int) : Value := if 0 ≤ i then .uint i.toNat else .nint (-1 - i).toNat
end Value

mutual
/-- Structural equality of data items, as a function (`Value.beq_iff`), so
that equality of values is decidable — by the kernel too. -/
def Value.beq : Value → Value → Bool
  | .uint a, .uint b => a == b
  | .nint a, .nint b => a == b
  | .bytes a, .bytes b => a == b
  | .text a, .text b => a == b
  | .array a, .array b => Value.beqList a b
  | .map a, .map b => Value.beqPairs a b
  | .tag t x, .tag u y => t == u && Value.beq x y
  | .simple a, .simple b => a == b
  | .float a, .float b => a == b
  | _, _ => false
def Value.beqList : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => Value.beq x y && Value.beqList xs ys
  | _, _ => false
def Value.beqPairs : List (Value × Value) → List (Value × Value) → Bool
  | [], [] => true
  | (k, v) :: xs, (k', v') :: ys => Value.beq k k' && Value.beq v v' && Value.beqPairs xs ys
  | _, _ => false
end

mutual
theorem Value.beq_iff : ∀ a b : Value, Value.beq a b = true ↔ a = b
  | .uint a, b | .nint a, b | .bytes a, b | .text a, b | .simple a, b | .float a, b => by
    cases b <;> simp [Value.beq]
  | .array xs, b => by
    cases b <;> simp [Value.beq, Value.beqList_iff]
  | .map xs, b => by
    cases b <;> simp [Value.beq, Value.beqPairs_iff]
  | .tag t x, b => by
    cases b <;> simp [Value.beq, Value.beq_iff x]
theorem Value.beqList_iff : ∀ a b : List Value, Value.beqList a b = true ↔ a = b
  | [], b => by cases b <;> simp [Value.beqList]
  | x :: xs, b => by
    cases b <;> simp [Value.beqList, Value.beq_iff x, Value.beqList_iff xs]
theorem Value.beqPairs_iff : ∀ a b : List (Value × Value), Value.beqPairs a b = true ↔ a = b
  | [], b => by cases b <;> simp [Value.beqPairs]
  | (k, v) :: xs, b => by
    cases b with
    | nil => simp [Value.beqPairs]
    | cons p ys =>
      obtain ⟨k', v'⟩ := p
      simp [Value.beqPairs, Value.beq_iff k, Value.beq_iff v, Value.beqPairs_iff xs, and_assoc]
end

instance : DecidableEq Value := fun a b => decidable_of_iff _ (Value.beq_iff a b)

/-- A float's value: the binary64 it widens to. -/
def Precision.toDouble : Precision → Nat → Nat
  | .half, b => Float.widen16 b
  | .single, b => Float.widen32 b
  | .double, b => b

/-- An indefinite-length string's bytes: the concatenation of its chunks. -/
def chunkBytes (cs : List (Width × List UInt8)) : List UInt8 := cs.flatMap (·.2)

mutual
/-- The data item an encoded item denotes (§2).
`@[expose]`d: the data model (§2): an item's denotation, what each serialization
means — a specification, not a procedure; `decode_encode`'s and every vector's
statement speak through it. -/
@[expose] def Item.value : Item → Value
  | .uint _ n => .uint n
  | .nint _ n => .nint n
  | .bytes _ b => .bytes b
  | .text _ b => .text b
  | .bytesIndef cs => .bytes (chunkBytes cs)
  | .textIndef cs => .text (chunkBytes cs)
  | .array _ xs => .array (Item.valueList xs)
  | .arrayIndef xs => .array (Item.valueList xs)
  | .map _ kvs => .map (Item.valuePairs kvs)
  | .mapIndef kvs => .map (Item.valuePairs kvs)
  | .tag _ t x => .tag t x.value
  | .simple _ v => .simple v
  | .float p b => .float (p.toDouble b)
/-- `@[expose]`d with `Item.value`, its mutual partner. -/
@[expose] def Item.valueList : List Item → List Value
  | [] => []
  | x :: xs => x.value :: Item.valueList xs
/-- `@[expose]`d with `Item.value`, its mutual partner. -/
@[expose] def Item.valuePairs : List (Item × Item) → List (Value × Value)
  | [] => []
  | (k, v) :: kvs => (k.value, v.value) :: Item.valuePairs kvs
end

theorem Item.valueList_eq (xs : List Item) : Item.valueList xs = xs.map Item.value := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Item.valueList, ih]

theorem Item.valuePairs_eq (kvs : List (Item × Item)) :
    Item.valuePairs kvs = kvs.map (fun kv => (kv.1.value, kv.2.value)) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Item.valuePairs, ih]

mutual
/-- The data items §3 can encode: integers and lengths below 2^64, simple
values 0–23 and 32–255 (§3.3: 24–31 are reserved), binary64 bits.
`@[expose]`d: a specification — a hypothesis of the published round trips
(`decodeDet_encodeDet`, `Ctap2.decode_encodeDet`) a client discharges by
unfolding it on its own values; its body is its meaning. -/
@[expose] def Value.encodable : Value → Bool
  | .uint n => decide (n < 2 ^ 64)
  | .nint n => decide (n < 2 ^ 64)
  | .bytes b => decide (b.length < 2 ^ 64)
  | .text b => decide (b.length < 2 ^ 64)
  | .array xs => decide (xs.length < 2 ^ 64) && Value.encodableList xs
  | .map kvs => decide (kvs.length < 2 ^ 64) && Value.encodablePairs kvs
  | .tag t x => decide (t < 2 ^ 64) && x.encodable
  | .simple v => decide (v < 24 ∨ (32 ≤ v ∧ v < 256))
  | .float x => decide (x < 2 ^ 64)
/-- `@[expose]`d with `Value.encodable`, its mutual partner. -/
@[expose] def Value.encodableList : List Value → Bool
  | [] => true
  | x :: xs => x.encodable && Value.encodableList xs
/-- `@[expose]`d with `Value.encodable`, its mutual partner. -/
@[expose] def Value.encodablePairs : List (Value × Value) → Bool
  | [] => true
  | (k, v) :: kvs => k.encodable && v.encodable && Value.encodablePairs kvs
end

theorem Value.encodableList_eq (xs : List Value) : Value.encodableList xs = xs.all Value.encodable := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.encodableList, ih]

theorem Value.encodablePairs_eq (kvs : List (Value × Value)) :
    Value.encodablePairs kvs = kvs.all (fun kv => kv.1.encodable && kv.2.encodable) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Value.encodablePairs, ih, Bool.and_assoc]

/-- **A data item §3 can encode** — what every public encoder takes
`Value` admits more than CBOR can spell: `.uint (2 ^ 64)` is
not one of §2's "integers in the range -2^(64)..2^(64)-1", and `.simple 24`
is a reserved simple value (§3.3). An encoder total over `Value` must emit
*something* for them, and what it emitted until 2026-11-17 was a well-formed
encoding of a different value (`1b 00…00`, the integer 0) or bytes §3.3 says
an encoder "MUST NOT issue" (`f8 18`). Over `EncodableValue` there is no such
input: the defect has no inhabitant.

Why a proof beside the value rather than a `Value` with bounded fields
(`uint : UInt64 → Value`, …): §3 bounds *lengths* too — a byte string, an
array or a map of 2^64 entries has no head — and a `List`'s length is bounded
by no type, so a bounded-field `Value` would still need this proof for its
lengths, while changing `Item.value`, the decoder's denotation, for every
client.
`Value.toEncodable?` decides it; a deterministic item's value has it
(`Item.value_encodable`). -/
structure EncodableValue where
  /-- The data item. -/
  value : Value
  /-- …within §3's bounds (`Value.encodable`). -/
  encodable : value.encodable = true
  deriving DecidableEq

/-- The data item, if §3 can encode it: `none` exactly when it cannot
(`toEncodable?_eq_none_iff`).
`@[expose]`d: a public name — the identity behind `encodable`'s check; its
body is its meaning. -/
@[expose] def Value.toEncodable? (v : Value) : Option EncodableValue :=
  if h : v.encodable = true then some ⟨v, h⟩ else none

theorem Value.toEncodable?_eq_some_iff {v : Value} {e : EncodableValue} :
    v.toEncodable? = some e ↔ e.value = v := by
  unfold Value.toEncodable?
  split
  · obtain ⟨w, hw⟩ := e
    simp only [Option.some.injEq, EncodableValue.mk.injEq]
    exact eq_comm
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro he; exact h (he ▸ e.encodable)

theorem Value.toEncodable?_eq_none_iff {v : Value} :
    v.toEncodable? = none ↔ v.encodable = false := by
  unfold Value.toEncodable?; split <;> simp_all

theorem EncodableValue.toEncodable?_value (e : EncodableValue) : e.value.toEncodable? = some e :=
  Value.toEncodable?_eq_some_iff.mpr rfl

theorem EncodableValue.ext {a b : EncodableValue} (h : a.value = b.value) : a = b := by
  obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simp_all

/-! ## Bytewise lexicographic order (§4.2.1) -/

/-- `a` sorts strictly before `b` in bytewise lexicographic order: at the
first differing byte, `a`'s is lower; or `a` is a proper prefix of `b`. -/
def lexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLt as bs)

theorem lexLt_irrefl : ∀ a : List UInt8, lexLt a a = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as, UInt8.lt_irrefl]

theorem lexLt_trans : ∀ a b c : List UInt8, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], [], _, h, _ => by simp [lexLt] at h
  | _, [], [], _, h => by simp [lexLt] at h
  | _ :: _, [], _, h, _ => by simp [lexLt] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLt] at h
  | [], _ :: _, [], _, h => by simp [lexLt] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact .inl (UInt8.lt_trans h1 h2)
    · exact .inl h1
    · exact .inl h2
    · exact .inr ⟨rfl, lexLt_trans as bs cs h1 h2⟩

theorem lexLt_total : ∀ a b : List UInt8, a ≠ b → lexLt a b = true ∨ lexLt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => .inl rfl
  | _ :: _, [], _ => .inr rfl
  | a :: as, b :: bs, h => by
    simp only [lexLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    by_cases hab : a = b
    · subst hab
      have : as ≠ bs := fun e => h (by rw [e])
      rcases lexLt_total as bs this with h' | h'
      · exact .inl (.inr ⟨rfl, h'⟩)
      · exact .inr (.inr ⟨rfl, h'⟩)
    · rcases UInt8.lt_or_lt_of_ne hab with h' | h'
      · exact .inl (.inl h')
      · exact .inr (.inl h')

theorem lexLt_asymm (a b : List UInt8) (h : lexLt a b = true) : lexLt b a = false := by
  cases h' : lexLt b a
  · rfl
  · have := lexLt_trans a b a h h'; rw [lexLt_irrefl] at this; cases this

theorem ne_of_lexLt {a b : List UInt8} (h : lexLt a b = true) : a ≠ b := by
  rintro rfl; rw [lexLt_irrefl] at h; cases h

end Rfc8949
