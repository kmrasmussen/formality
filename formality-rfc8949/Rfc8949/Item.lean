-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Head

/-!
# `Rfc8949.Item` — an encoded data item, exactly as its bytes spell it (§3)

`Item` is the *syntax* of CBOR: one constructor per way §3 lets bytes spell a
data item, and every choice an encoder makes recorded in it — each head's
`Width` (`0x17` and `0x1817` are different items), definite or indefinite
length, each chunk of an indefinite-length string, the precision of a float.
Nothing else is recorded, so `encode` is a function of the item alone and the
decoder (`Rfc8949.Decode`) inverts it exactly: the well-formed byte strings
and the `shaped` items are in bijection (`Rfc8949.decode_iff`).

The data model is a different type (`Rfc8949.Value`, §2), reached by
`Item.value`, which forgets every choice above. Keeping the two apart is the
design: "well-formed" (§1.2: "a data item that follows the syntactic structure
of CBOR") is a property of an `Item`; "valid" (§1.2, §5.3) and "deterministic"
(§4.2) are properties stated against the data model.

`shaped` is the side condition §3 places on a head that the type does not:
an argument within its width (an `imm` argument below 24, a `w1` argument
below 256, …), a simple value of major type 7 / additional information 24 at
least 32 (§3.3: "An encoder MUST NOT issue two-byte sequences that start with
0xf8 … and continue with a byte less than 0x20"), and lengths that fit.
-/

public section

namespace Rfc8949

/-- The three IEEE 754 interchange formats major type 7 can carry (§3.3):
binary16 (additional information 25), binary32 (26), binary64 (27). -/
inductive Precision where
  | half
  | single
  | double
  deriving DecidableEq, Repr, Inhabited

/-- The width of a float's head: its bits are the argument.
`@[expose]`d: RFC data — §3.3's table (additional information 25, 26, 27). -/
@[expose] def Precision.width : Precision → Width
  | half => .w2
  | single => .w4
  | double => .w8

/-- An encoded CBOR data item, as its bytes spell it. -/
inductive Item where
  /-- Major type 0: an unsigned integer `n` (§3.1). -/
  | uint (w : Width) (n : Nat)
  /-- Major type 1: the negative integer `-1 - n` (§3.1). -/
  | nint (w : Width) (n : Nat)
  /-- Major type 2: a definite-length byte string (§3.1). -/
  | bytes (w : Width) (b : List UInt8)
  /-- Major type 3: a definite-length text string, its UTF-8 bytes — which
  may be ill-formed UTF-8: that makes the item invalid, not ill-formed
  (§5.3.1). -/
  | text (w : Width) (b : List UInt8)
  /-- Major type 2, additional information 31: an indefinite-length byte
  string, its definite-length chunks (§3.2.3). -/
  | bytesIndef (chunks : List (Width × List UInt8))
  /-- Major type 3, additional information 31 (§3.2.3). -/
  | textIndef (chunks : List (Width × List UInt8))
  /-- Major type 4: a definite-length array (§3.1). -/
  | array (w : Width) (xs : List Item)
  /-- Major type 4, additional information 31 (§3.2.2). -/
  | arrayIndef (xs : List Item)
  /-- Major type 5: a definite-length map, its pairs in the order the bytes
  hold them (§3.1). -/
  | map (w : Width) (kvs : List (Item × Item))
  /-- Major type 5, additional information 31 (§3.2.2). -/
  | mapIndef (kvs : List (Item × Item))
  /-- Major type 6: tag number `t` and its content (§3.4). -/
  | tag (w : Width) (t : Nat) (x : Item)
  /-- Major type 7, additional information 0–24: simple value `v` (§3.3);
  `false`, `true`, `null`, `undefined` are 20–23. -/
  | simple (w : Width) (v : Nat)
  /-- Major type 7, additional information 25–27: a float's bits (§3.3). -/
  | float (p : Precision) (bits : Nat)
  deriving Inhabited

-- No `deriving Repr`: on a nested inductive it is a `partial` function, an
-- `opaque` in the trust surface (fl-audit, ceiling 0).

/-- The initial byte of an indefinite-length item of major type `mt`, and
(at `mt = 7`) the "break" stop code `0xff` (§3.2.1).
`@[expose]`d: RFC data — §3.2.1's initial byte, additional information 31. -/
@[expose] def indefByte (mt : Nat) : UInt8 := UInt8.ofNat (mt * 32 + 31)

/-- The "break" stop code. -/
abbrev breakByte : UInt8 := indefByte 7

/-- The chunks of an indefinite-length string of major type `mt`. -/
def encodeChunks (mt : Nat) : List (Width × List UInt8) → List UInt8
  | [] => []
  | (w, b) :: cs => head mt w b.length ++ b ++ encodeChunks mt cs

mutual
/-- The bytes an item spells (§3).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def encode : Item → List UInt8
  | .uint w n => head 0 w n
  | .nint w n => head 1 w n
  | .bytes w b => head 2 w b.length ++ b
  | .text w b => head 3 w b.length ++ b
  | .bytesIndef cs => indefByte 2 :: (encodeChunks 2 cs ++ [breakByte])
  | .textIndef cs => indefByte 3 :: (encodeChunks 3 cs ++ [breakByte])
  | .array w xs => head 4 w xs.length ++ encodeList xs
  | .arrayIndef xs => indefByte 4 :: (encodeList xs ++ [breakByte])
  | .map w kvs => head 5 w kvs.length ++ encodePairs kvs
  | .mapIndef kvs => indefByte 5 :: (encodePairs kvs ++ [breakByte])
  | .tag w t x => head 6 w t ++ encode x
  | .simple w v => head 7 w v
  | .float p b => head 7 p.width b
/-- The items of an array, one after another.
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def encodeList : List Item → List UInt8
  | [] => []
  | x :: xs => encode x ++ encodeList xs
/-- The pairs of a map, key then value (§3.1, major type 5).
`@[expose]`d: PENDING formality-effects — transportSpec's rejects, in its
Effects/Declared.lean evaluates the codec on closed bytes, and reaches this
body. Its one-proof diff (to its own round-trip theorem) is in NOTES.md,
"What is exposed, and why"; then this goes. -/
@[expose] def encodePairs : List (Item × Item) → List UInt8
  | [] => []
  | (k, v) :: kvs => encode k ++ encode v ++ encodePairs kvs
end

/-- A chunk is shaped when its length fits its head's width. -/
def chunkShaped (c : Width × List UInt8) : Bool := c.1.fits c.2.length

/-- Whether a major-type-7 head of width `w` and argument `v` is a simple
value §3.3 allows: `imm` and below 24, or `w1` and from 32 to 255. -/
def simpleShaped (w : Width) (v : Nat) : Bool :=
  match w with
  | .imm => decide (v < 24)
  | .w1 => decide (32 ≤ v ∧ v < 256)
  | _ => false

mutual
/-- The side conditions of §3 the type does not carry (module docstring). -/
def shaped : Item → Bool
  | .uint w n => w.fits n
  | .nint w n => w.fits n
  | .bytes w b => w.fits b.length
  | .text w b => w.fits b.length
  | .bytesIndef cs => cs.all chunkShaped
  | .textIndef cs => cs.all chunkShaped
  | .array w xs => w.fits xs.length && shapedList xs
  | .arrayIndef xs => shapedList xs
  | .map w kvs => w.fits kvs.length && shapedPairs kvs
  | .mapIndef kvs => shapedPairs kvs
  | .tag w t x => w.fits t && shaped x
  | .simple w v => simpleShaped w v
  | .float p b => p.width.fits b
def shapedList : List Item → Bool
  | [] => true
  | x :: xs => shaped x && shapedList xs
def shapedPairs : List (Item × Item) → Bool
  | [] => true
  | (k, v) :: kvs => shaped k && shaped v && shapedPairs kvs
end

mutual
/-- Nesting depth: arrays, maps and tags count one level each; every other
item is depth 0.
`@[expose]`d: a specification — a hypothesis of the published round trips
(`decodeDet_encodeDet`, `Ctap2.decode_encodeDet`) a client discharges by
unfolding it on its own values; its body is its meaning. -/
@[expose] def depth : Item → Nat
  | .array _ xs => depthList xs + 1
  | .arrayIndef xs => depthList xs + 1
  | .map _ kvs => depthPairs kvs + 1
  | .mapIndef kvs => depthPairs kvs + 1
  | .tag _ _ x => depth x + 1
  | _ => 0
/-- `@[expose]`d with `depth`, its mutual partner. -/
@[expose] def depthList : List Item → Nat
  | [] => 0
  | x :: xs => max (depth x) (depthList xs)
/-- `@[expose]`d with `depth`, its mutual partner. -/
@[expose] def depthPairs : List (Item × Item) → Nat
  | [] => 0
  | (k, v) :: kvs => max (max (depth k) (depth v)) (depthPairs kvs)
end

/-! ## The mutual functions, as list combinators

The decoder's loops are stated once, generically (`Rfc8949.Decode`), over a
parser and an encoder of the elements; these lemmas let the mutual functions
above meet them. -/

theorem encodeList_eq (xs : List Item) : encodeList xs = xs.flatMap encode := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, ih]

/-- A pair's bytes: key, then value. -/
def encodePair (kv : Item × Item) : List UInt8 := encode kv.1 ++ encode kv.2

theorem encodePairs_eq (kvs : List (Item × Item)) : encodePairs kvs = kvs.flatMap encodePair := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [encodePairs, encodePair, ih]

theorem shapedList_eq (xs : List Item) : shapedList xs = xs.all shaped := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [shapedList, ih]

/-- A pair is shaped when its key and value are. -/
def pairShaped (kv : Item × Item) : Bool := shaped kv.1 && shaped kv.2

theorem shapedPairs_eq (kvs : List (Item × Item)) : shapedPairs kvs = kvs.all pairShaped := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [shapedPairs, pairShaped, ih, Bool.and_assoc]

theorem depthList_le (xs : List Item) (d : Nat) : depthList xs ≤ d ↔ ∀ x ∈ xs, depth x ≤ d := by
  induction xs with
  | nil => simp [depthList]
  | cons x xs ih => simp only [depthList, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

theorem depthPairs_le (kvs : List (Item × Item)) (d : Nat) :
    depthPairs kvs ≤ d ↔ ∀ kv ∈ kvs, depth kv.1 ≤ d ∧ depth kv.2 ≤ d := by
  induction kvs with
  | nil => simp [depthPairs]
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [depthPairs, ih, Nat.max_le, and_assoc]

theorem encodeChunks_eq (mt : Nat) (cs : List (Width × List UInt8)) :
    encodeChunks mt cs = cs.flatMap (fun c => head mt c.1 c.2.length ++ c.2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨w, b⟩ := c; simp [encodeChunks, ih]

end Rfc8949
