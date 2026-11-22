-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Decode
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Decode

/-!
# `Rfc8949.WellFormed` — §3 as theorems about `decode`

The two halves of `Rfc8949.Decode` (`item_complete`, `item_sound`) put
together, at the entry point every caller uses:

* `decode_iff` — `decode d bs` returns `x` exactly when `x` is shaped, nests at
  most `d` deep, and `bs` is its encoding. Nothing else is returned (§3: "A
  decoder MUST NOT return a decoded data item when it encounters input that is
  not a well-formed encoded CBOR data item"), and nothing within the limit is
  refused.
* `decode_encode` — the encoder's output always decodes, to the item encoded
  (§3: "An encoder MUST produce only well-formed encoded data items").
* `wellFormed_iff` — with the nesting limit at the input's length, `decode`
  *decides* well-formedness: the limit then refuses nothing
  (`depth_le_length`).
* `encode_injective`, `encode_prefix_free` — no two shaped items share an
  encoding, and no encoding is a proper prefix of another (§4.2.1's
  implementation note: "there are no two well-formed CBOR encoded data items
  where one is a prefix of the other").
* `size_le_length` — a decoded item has no more nodes than its input has
  bytes: the decoder expands nothing.
-/

public section

namespace Rfc8949

theorem decode_iff (d : Nat) (bs : List UInt8) (x : Item) :
    decode d bs = .ok x ↔ shaped x = true ∧ depth x ≤ d ∧ encode x = bs := by
  constructor
  · intro h
    simp only [decode] at h
    split at h
    · rename_i x' hx
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨a, b, c⟩ := item_sound d bs.length bs x' [] hx
      exact ⟨a, b, by simpa using c.symm⟩
    · cases h
    · cases h
  · rintro ⟨hs, hd, rfl⟩
    simp only [decode]
    have := item_complete d x hs hd (encode x).length [] (by simp)
    rw [List.append_nil] at this
    rw [this]

theorem decode_encode (d : Nat) (x : Item) (hs : shaped x = true) (hd : depth x ≤ d) :
    decode d (encode x) = .ok x :=
  (decode_iff d (encode x) x).mpr ⟨hs, hd, rfl⟩

/-- No two shaped items share an encoding: every choice an encoder makes is in
the bytes. -/
theorem encode_injective (x y : Item) (hx : shaped x = true) (hy : shaped y = true)
    (h : encode x = encode y) : x = y := by
  have := decode_encode (max (depth x) (depth y)) x hx (Nat.le_max_left _ _)
  rw [h, decode_encode _ y hy (Nat.le_max_right _ _)] at this
  exact (Except.ok.inj this).symm

/-- §4.2.1's implementation note, for every shaped item: if one encoding,
followed by some bytes, is another encoding followed by some bytes, the two
items and the two remainders are the same. -/
theorem encode_prefix_free (x y : Item) (hx : shaped x = true) (hy : shaped y = true)
    (r s : List UInt8) (h : encode x ++ r = encode y ++ s) : x = y ∧ r = s := by
  have h1 := item_complete (max (depth x) (depth y)) x hx (Nat.le_max_left _ _)
    (encode x ++ r).length r (Nat.le_refl _)
  have h2 := item_complete (max (depth x) (depth y)) y hy (Nat.le_max_right _ _)
    (encode x ++ r).length s (by rw [h]; exact Nat.le_refl _)
  rw [h] at h1 h2
  rw [h2] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

mutual
/-- Every container is at least one byte, so an item's depth is at most its
encoding's length. -/
theorem depth_le_length : ∀ x : Item, depth x ≤ (encode x).length
  | .array w xs => by
    have := depthList_le_length xs
    simp only [depth, encode, List.length_append, length_head]; omega
  | .arrayIndef xs => by
    have := depthList_le_length xs
    simp only [depth, encode, List.length_cons, List.length_append]; omega
  | .map w kvs => by
    have := depthPairs_le_length kvs
    simp only [depth, encode, List.length_append, length_head]; omega
  | .mapIndef kvs => by
    have := depthPairs_le_length kvs
    simp only [depth, encode, List.length_cons, List.length_append]; omega
  | .tag w t x => by
    have := depth_le_length x
    simp only [depth, encode, List.length_append, length_head]; omega
  | .uint _ _ | .nint _ _ | .bytes _ _ | .text _ _ | .bytesIndef _ | .textIndef _
  | .simple _ _ | .float _ _ => by simp [depth]
theorem depthList_le_length : ∀ xs : List Item, depthList xs ≤ (encodeList xs).length
  | [] => by simp [depthList]
  | x :: xs => by
    have := depth_le_length x
    have := depthList_le_length xs
    simp only [depthList, encodeList, List.length_append]; omega
theorem depthPairs_le_length : ∀ kvs : List (Item × Item), depthPairs kvs ≤ (encodePairs kvs).length
  | [] => by simp [depthPairs]
  | (k, v) :: kvs => by
    have := depth_le_length k
    have := depth_le_length v
    have := depthPairs_le_length kvs
    simp only [depthPairs, encodePairs, List.length_append]; omega
end

/-- With the nesting limit at the input's length, `decode` decides §1.2's
well-formedness. -/
theorem wellFormed_iff (bs : List UInt8) : WellFormed bs ↔ ∃ x, decode bs.length bs = .ok x := by
  constructor
  · rintro ⟨x, hs, rfl⟩
    exact ⟨x, decode_encode _ x hs (depth_le_length x)⟩
  · rintro ⟨x, h⟩
    obtain ⟨hs, _, he⟩ := (decode_iff _ _ _).mp h
    exact ⟨x, hs, he⟩

instance (bs : List UInt8) : Decidable (WellFormed bs) :=
  match h : decode bs.length bs with
  | .ok x => isTrue ((wellFormed_iff bs).mpr ⟨x, h⟩)
  | .error _ => isFalse (fun hw => by
      obtain ⟨x, hx⟩ := (wellFormed_iff bs).mp hw
      rw [h] at hx; cases hx)

mutual
/-- The number of nodes of an item: one per head, plus a string's bytes. -/
def size : Item → Nat
  | .array _ xs => sizeList xs + 1
  | .arrayIndef xs => sizeList xs + 1
  | .map _ kvs => sizePairs kvs + 1
  | .mapIndef kvs => sizePairs kvs + 1
  | .tag _ _ x => size x + 1
  | .bytes _ b | .text _ b => b.length + 1
  | .bytesIndef cs | .textIndef cs => (cs.map (·.2.length + 1)).sum + 1
  | _ => 1
def sizeList : List Item → Nat
  | [] => 0
  | x :: xs => size x + sizeList xs
def sizePairs : List (Item × Item) → Nat
  | [] => 0
  | (k, v) :: kvs => size k + size v + sizePairs kvs
end

theorem chunks_size_le (mt : Nat) (cs : List (Width × List UInt8)) :
    (cs.map (·.2.length + 1)).sum ≤ (encodeChunks mt cs).length := by
  induction cs with
  | nil => simp [encodeChunks]
  | cons c cs ih =>
    obtain ⟨w, b⟩ := c
    simp only [List.map_cons, List.sum_cons, encodeChunks, List.length_append, length_head]
    omega

mutual
/-- An item is never larger than its encoding. -/
theorem size_le_length : ∀ x : Item, size x ≤ (encode x).length
  | .array w xs => by
    have := sizeList_le_length xs
    simp only [size, encode, List.length_append, length_head]; omega
  | .arrayIndef xs => by
    have := sizeList_le_length xs
    simp only [size, encode, List.length_cons, List.length_append]; omega
  | .map w kvs => by
    have := sizePairs_le_length kvs
    simp only [size, encode, List.length_append, length_head]; omega
  | .mapIndef kvs => by
    have := sizePairs_le_length kvs
    simp only [size, encode, List.length_cons, List.length_append]; omega
  | .tag w t x => by
    have := size_le_length x
    simp only [size, encode, List.length_append, length_head]; omega
  | .bytes w b => by simp only [size, encode, List.length_append, length_head]; omega
  | .text w b => by simp only [size, encode, List.length_append, length_head]; omega
  | .bytesIndef cs => by
    have := chunks_size_le 2 cs
    simp only [size, encode, List.length_cons, List.length_append]; omega
  | .textIndef cs => by
    have := chunks_size_le 3 cs
    simp only [size, encode, List.length_cons, List.length_append]; omega
  | .uint w n => by simp [size, encode, length_head]
  | .nint w n => by simp [size, encode, length_head]
  | .simple w v => by simp [size, encode, length_head]
  | .float p b => by simp [size, encode, length_head]
theorem sizeList_le_length : ∀ xs : List Item, sizeList xs ≤ (encodeList xs).length
  | [] => by simp [sizeList]
  | x :: xs => by
    have := size_le_length x
    have := sizeList_le_length xs
    simp only [sizeList, encodeList, List.length_append]; omega
theorem sizePairs_le_length : ∀ kvs : List (Item × Item), sizePairs kvs ≤ (encodePairs kvs).length
  | [] => by simp [sizePairs]
  | (k, v) :: kvs => by
    have := size_le_length k
    have := size_le_length v
    have := sizePairs_le_length kvs
    simp only [sizePairs, encodePairs, List.length_append]; omega
end

/-- No amplification: what `decode` returns is no larger than its input. -/
theorem decode_size_le (d : Nat) (bs : List UInt8) (x : Item) (h : decode d bs = .ok x) :
    size x ≤ bs.length := by
  obtain ⟨_, _, rfl⟩ := (decode_iff d bs x).mp h
  exact size_le_length x

/-- The nesting limit is a theorem about the output: no returned item nests
deeper than asked. -/
theorem decode_depth_le (d : Nat) (bs : List UInt8) (x : Item) (h : decode d bs = .ok x) :
    depth x ≤ d :=
  ((decode_iff d bs x).mp h).2.1

/-! ## The run-time encoder, over shaped items -/

/-- What the decoder returns is shaped: a client holding a decoded item
builds the `ShapedItem` a run-time encoder takes from this, with no check
at run time. -/
theorem decode_shaped {d : Nat} {bs : List UInt8} {x : Item} (h : decode d bs = .ok x) :
    shaped x = true :=
  ((decode_iff d bs x).mp h).1

/-- **Regression theorem.** The run-time encoder's output is
the well-formed CBOR of its input, for every input its type admits: the
generic decoder — given the nesting room the output's own length always is
(`depth_le_length`) — returns exactly the item. The old run-time encoder,
`encode` over every `Item`, fails it at `.uint .w1 300`, whose bytes `18 2c`
decode to `.uint .w1 44`; the suite's `itemEncodeSpec` exhibits that counter. -/
theorem ShapedItem.decode_encode (x : ShapedItem) :
    decode x.encode.length x.encode = .ok x.item :=
  Rfc8949.decode_encode _ _ x.shaped (depth_le_length _)

/-- …and under any nesting limit the item fits in. -/
theorem ShapedItem.decode_encode_of_depth_le (d : Nat) (x : ShapedItem) (hd : depth x.item ≤ d) :
    decode d x.encode = .ok x.item :=
  Rfc8949.decode_encode _ _ x.shaped hd

/-- Whatever the run-time encoder emits is well-formed CBOR (§1.2) — never
§3.3's forbidden two-byte simple value below 32, never an argument its head
cannot hold. -/
theorem ShapedItem.wellFormed_encode (x : ShapedItem) : WellFormed x.encode :=
  ⟨x.item, x.shaped, rfl⟩

/-- Two shaped items with one encoding are one item. -/
theorem ShapedItem.encode_injective {x y : ShapedItem} (h : x.encode = y.encode) : x = y :=
  ShapedItem.ext (Rfc8949.encode_injective _ _ x.shaped y.shaped h)

end Rfc8949
