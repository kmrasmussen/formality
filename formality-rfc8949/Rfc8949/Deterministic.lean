-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.WellFormed
public import Rfc8949.Value
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Item
import all Rfc8949.Value

/-!
# `Rfc8949.Deterministic` — §4.2.1's core deterministic encoding, decided and produced

> A CBOR encoding satisfies the "core deterministic encoding requirements" if
> it satisfies the following restrictions: Preferred serialization MUST be
> used. … Indefinite-length items MUST NOT appear. … The keys in every map
> MUST be sorted in the bytewise lexicographic order of their deterministic
> encodings. (§4.2.1)

Three objects, and the theorems that tie them:

* `Item.deterministic` — the requirements as a *decided* predicate on an
  encoded item: every head of the shortest width, floats of the shortest
  precision that preserves the value, no indefinite length, every map's key
  encodings strictly increasing in `lexLt`. Strictly: two equal key encodings
  are a duplicate key, which a deterministic map cannot have.
* `Value.toDet` — the deterministic encoder, from the data model.
* `decodeDet` — the deterministic decoder: `decode`, then the predicate.

Proved:

* `toDet_deterministic` — the encoder's output satisfies the predicate (for
  every encodable value without duplicate keys), and `toDet_shaped` — it is
  well-formed;
* `toDet_value` — on a deterministic item, `toDet ∘ value` is the identity:
  a deterministic encoding is *the* encoding of what it means;
* `det_unique` — two deterministic items that mean the same data item are the
  same item, and `decodeDet_unique` — two byte strings the deterministic
  decoder accepts, meaning the same data item, are the same byte string. This
  is the non-malleability a signature over CBOR needs: there is no second
  spelling to re-encode into;
* `toDet_perm` — reordering a map's entries does not change its deterministic
  encoding: §2's "maps are unordered" made a theorem, and the reason
  data-model equality of maps can be stated as equality of encodings;
* `detFloat_value` / `detFloat_shortest` — a float keeps its value and gets
  the shortest precision with that value (§4.2.1, §4.1's NaN rule).
-/

public section

namespace Rfc8949

open _root_.Rfc8949.Float

/-- §4.2.1 for one float: no shorter precision has its value. -/
def floatShortest : Precision → Nat → Bool
  | .half, _ => true
  | .single, b => (narrow16? (widen32 b)).isNone
  | .double, x => (narrow32? x).isNone && (narrow16? x).isNone

/-- Strictly increasing in bytewise lexicographic order. -/
def sortedKeys : List (List UInt8) → Bool
  | k₁ :: k₂ :: ks => lexLt k₁ k₂ && sortedKeys (k₂ :: ks)
  | _ => true

/-- A map entry's key, encoded.
`@[expose]`d: a public name — a map entry's sort key IS its key's encoding
(§4.2.1); `Value.keysDistinct` states distinctness through it. -/
@[expose] def keyBytes (kv : Item × Item) : List UInt8 := encode kv.1

mutual
/-- §4.2.1's core deterministic encoding requirements, decided.
A procedure, reached through its theorems. -/
def Item.deterministic : Item → Bool
  | .uint w n => w == Width.shortest n
  | .nint w n => w == Width.shortest n
  | .bytes w b => w == Width.shortest b.length
  | .text w b => w == Width.shortest b.length
  | .bytesIndef _ => false
  | .textIndef _ => false
  | .array w xs => w == Width.shortest xs.length && Item.detList xs
  | .arrayIndef _ => false
  | .map w kvs => w == Width.shortest kvs.length && Item.detPairs kvs && sortedKeys (kvs.map keyBytes)
  | .mapIndef _ => false
  | .tag w t x => w == Width.shortest t && x.deterministic
  -- each simple value has one representation (§3.3); `shaped` already pins it
  | .simple _ _ => true
  | .float p b => floatShortest p b
/-- `Item.deterministic` over a list. -/
def Item.detList : List Item → Bool
  | [] => true
  | x :: xs => x.deterministic && Item.detList xs
/-- `Item.deterministic` over a map's pairs. -/
def Item.detPairs : List (Item × Item) → Bool
  | [] => true
  | (k, v) :: kvs => k.deterministic && v.deterministic && Item.detPairs kvs
end

theorem Item.detList_eq (xs : List Item) : Item.detList xs = xs.all Item.deterministic := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Item.detList, ih]

theorem Item.detPairs_eq (kvs : List (Item × Item)) :
    Item.detPairs kvs = kvs.all (fun kv => kv.1.deterministic && kv.2.deterministic) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Item.detPairs, ih, Bool.and_assoc]

/-! ## Sorting, by key encoding -/

/-- `a`'s key sorts no later than `b`'s. -/
def keyLe (a b : Item × Item) : Bool := !lexLt (keyBytes b) (keyBytes a)

theorem keyLe_total (a b : Item × Item) : (keyLe a b || keyLe b a) = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.not_eq_true']
  cases h : lexLt (keyBytes b) (keyBytes a)
  · exact .inl rfl
  · exact .inr (lexLt_asymm _ _ h)

theorem lexLt_or_eq_of_not {a b : List UInt8} (h : lexLt b a = false) : lexLt a b = true ∨ a = b := by
  by_cases e : a = b
  · exact .inr e
  · rcases lexLt_total a b e with h' | h'
    · exact .inl h'
    · rw [h] at h'; cases h'

theorem keyLe_trans (a b c : Item × Item) (h₁ : keyLe a b = true) (h₂ : keyLe b c = true) :
    keyLe a c = true := by
  simp only [keyLe, Bool.not_eq_true'] at h₁ h₂ ⊢
  rcases lexLt_or_eq_of_not h₁ with h₁ | h₁ <;> rcases lexLt_or_eq_of_not h₂ with h₂ | h₂
  · exact lexLt_asymm _ _ (lexLt_trans _ _ _ h₁ h₂)
  · rw [← h₂]; exact lexLt_asymm _ _ h₁
  · rw [h₁]; exact lexLt_asymm _ _ h₂
  · rw [h₁, h₂]; exact lexLt_irrefl _

/-- Map entries in key order. -/
def sortPairs (kvs : List (Item × Item)) : List (Item × Item) := kvs.mergeSort keyLe

theorem sortPairs_perm (kvs : List (Item × Item)) : List.Perm (sortPairs kvs) kvs := List.mergeSort_perm _ _

theorem sortPairs_pairwise (kvs : List (Item × Item)) : (sortPairs kvs).Pairwise (keyLe · · = true) :=
  List.pairwise_mergeSort keyLe_trans keyLe_total kvs

theorem sortedKeys_of_pairwise : ∀ (l : List (List UInt8)), l.Pairwise (lexLt · · = true) →
    sortedKeys l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [sortedKeys, Bool.and_eq_true]
    exact ⟨h.1.1, sortedKeys_of_pairwise (b :: l) (List.pairwise_cons.mpr ⟨h.2.1, h.2.2⟩)⟩

theorem pairwise_of_sortedKeys : ∀ (l : List (List UInt8)), sortedKeys l = true →
    l.Pairwise (lexLt · · = true)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedKeys, Bool.and_eq_true] at h
    have ih := pairwise_of_sortedKeys (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact h.1
    · exact lexLt_trans _ _ _ h.1 ((List.pairwise_cons.mp ih).1 c hc)

/-- In a list whose keys are distinct, two members with the same key are the
same member. -/
theorem eq_of_keyBytes {l : List (Item × Item)} (hn : (l.map keyBytes).Nodup)
    {a b : Item × Item} (ha : a ∈ l) (hb : b ∈ l) (h : keyBytes a = keyBytes b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, h.symm⟩ hn.1
    · exact absurd ⟨a, ha, h⟩ hn.1
    · exact ih hn.2 ha hb

/-- Sorted with distinct keys is strictly sorted. -/
theorem sortedKeys_sortPairs (kvs : List (Item × Item)) (hn : (kvs.map keyBytes).Nodup) :
    sortedKeys ((sortPairs kvs).map keyBytes) = true := by
  apply sortedKeys_of_pairwise
  have hn' : ((sortPairs kvs).map keyBytes).Nodup :=
    ((sortPairs_perm kvs).map keyBytes).nodup_iff.mpr hn
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn'
  rw [List.pairwise_map]
  refine (List.Pairwise.and (sortPairs_pairwise kvs) hn').imp ?_
  intro a b ⟨h₁, h₂⟩
  simp only [keyLe, Bool.not_eq_true'] at h₁
  rcases lexLt_or_eq_of_not h₁ with h | h
  · exact h
  · exact absurd h h₂

/-- Sorting what is strictly sorted changes nothing. -/
theorem sortPairs_of_sorted (kvs : List (Item × Item)) (h : sortedKeys (kvs.map keyBytes) = true) :
    sortPairs kvs = kvs := by
  apply List.mergeSort_of_pairwise
  have := pairwise_of_sortedKeys _ h
  rw [List.pairwise_map] at this
  exact this.imp fun h' => by simp only [keyLe, lexLt_asymm _ _ h', Bool.not_false]

/-- Two orders of one set of entries (distinct keys) sort to one list. -/
theorem sortPairs_eq_of_perm {l₁ l₂ : List (Item × Item)} (hp : List.Perm l₁ l₂)
    (hn : (l₁.map keyBytes).Nodup) : sortPairs l₁ = sortPairs l₂ := by
  have hp' : List.Perm (sortPairs l₁) (sortPairs l₂) :=
    (sortPairs_perm l₁).trans (hp.trans (sortPairs_perm l₂).symm)
  apply List.Perm.eq_of_pairwise _ (sortPairs_pairwise l₁) (sortPairs_pairwise l₂) hp'
  intro a b ha hb hab hba
  simp only [keyLe, Bool.not_eq_true'] at hab hba
  have hk : keyBytes a = keyBytes b := by
    rcases lexLt_or_eq_of_not hab with h | h
    · rw [hba] at h; cases h
    · exact h
  have ha' : a ∈ l₁ := (sortPairs_perm l₁).mem_iff.mp ha
  have hb' : b ∈ l₁ := hp.mem_iff.mpr ((sortPairs_perm l₂).mem_iff.mp hb)
  exact eq_of_keyBytes hn ha' hb' hk

/-! ## The deterministic encoder -/

/-- The shortest precision that holds the binary64 `x`'s value (§4.2.1: "have
all floats start as a 64-bit float, then do a test conversion to a 32-bit
float; if the result is the same numeric value, use the shorter form and
repeat the process with a test conversion to a 16-bit float"). -/
def detFloat (x : Nat) : Item :=
  match narrow16? x with
  | some h => .float .half h
  | none =>
    match narrow32? x with
    | some f => .float .single f
    | none => .float .double x

mutual
/-- The deterministic encoding of a data item (§4.2.1), as an item.
A procedure, stated by §4.2.1's rules (`Value.toDet_uint`, …, `_float`),
`toDet_value_scalar` and `depth_toDet_scalar`. -/
def Value.toDet : Value → Item
  | .uint n => .uint (Width.shortest n) n
  | .nint n => .nint (Width.shortest n) n
  | .bytes b => .bytes (Width.shortest b.length) b
  | .text b => .text (Width.shortest b.length) b
  | .array xs => .array (Width.shortest xs.length) (Value.toDetList xs)
  | .map kvs => .map (Width.shortest kvs.length) (sortPairs (Value.toDetPairs kvs))
  | .tag t x => .tag (Width.shortest t) t x.toDet
  | .simple v => .simple (if v < 24 then .imm else .w1) v
  | .float x => detFloat x
/-- `Value.toDet` over a list. -/
def Value.toDetList : List Value → List Item
  | [] => []
  | x :: xs => x.toDet :: Value.toDetList xs
/-- `Value.toDet` over a map's pairs. -/
def Value.toDetPairs : List (Value × Value) → List (Item × Item)
  | [] => []
  | (k, v) :: kvs => (k.toDet, v.toDet) :: Value.toDetPairs kvs
end

theorem Value.toDetList_eq (xs : List Value) : Value.toDetList xs = xs.map Value.toDet := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.toDetList, ih]

theorem Value.toDetPairs_eq (kvs : List (Value × Value)) :
    Value.toDetPairs kvs = kvs.map (fun kv => (kv.1.toDet, kv.2.toDet)) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Value.toDetPairs, ih]

/-! ### §4.2.1's rules, one per major type

`Value.toDet` is a procedure and not exposed; these are its specification, the
form a client computes a deterministic item with (`simp only
[Value.toDet_map, …]` down a closed value). Each is §4.2.1's rule for its
major type: the shortest head (`Width.shortest`, §4.2.1's first bullet), a
map's entries sorted by their keys' encodings (`sortPairs`), a float in the
shortest precision that keeps its value (`detFloat`). Proved by `(rfl)`: a
theorem, not an unfolding rule (formality-rfc4648's idiom). -/

theorem Value.toDet_uint (n : Nat) : (Value.uint n).toDet = .uint (Width.shortest n) n := (rfl)
theorem Value.toDet_nint (n : Nat) : (Value.nint n).toDet = .nint (Width.shortest n) n := (rfl)
theorem Value.toDet_bytes (b : List UInt8) :
    (Value.bytes b).toDet = .bytes (Width.shortest b.length) b := (rfl)
theorem Value.toDet_text (b : List UInt8) :
    (Value.text b).toDet = .text (Width.shortest b.length) b := (rfl)
theorem Value.toDet_array (xs : List Value) :
    (Value.array xs).toDet = .array (Width.shortest xs.length) (xs.map Value.toDet) := by
  rw [← Value.toDetList_eq]; rfl
theorem Value.toDet_map (kvs : List (Value × Value)) :
    (Value.map kvs).toDet = .map (Width.shortest kvs.length)
      (sortPairs (kvs.map fun kv => (kv.1.toDet, kv.2.toDet))) := by
  rw [← Value.toDetPairs_eq]; rfl
theorem Value.toDet_tag (t : Nat) (x : Value) :
    (Value.tag t x).toDet = .tag (Width.shortest t) t x.toDet := (rfl)
theorem Value.toDet_simple (v : Nat) :
    (Value.simple v).toDet = .simple (if v < 24 then .imm else .w1) v := (rfl)
theorem Value.toDet_float (x : Nat) : (Value.float x).toDet = detFloat x := (rfl)

/-- **The deterministic encoding of a data item, as bytes** (§4.2.1): `encode`
of `toDet`, over the data items §3 can encode (`EncodableValue`). Its output
is always well-formed CBOR that decodes to `v`'s deterministic item
(`EncodableValue.decode_encodeDet`, `wellFormed_encodeDet`): there is no
input on which it emits §3.3's forbidden `f8 18` or a truncated integer,
because there is no such input.
`@[expose]`d: a public name — it IS `encode` of `toDet`; the procedures stay hidden. -/
@[expose] def EncodableValue.encodeDet (v : EncodableValue) : List UInt8 := encode v.value.toDet

/-- The deterministic encoding of any `Value`, refusing what §3 cannot encode:
`none` exactly when `v` is not `Value.encodable` (`encodeDet?_eq_none_iff`).
For a caller holding a bare `Value` it cannot prove bounded.
`@[expose]`d: a public name — `EncodableValue.encodeDet` behind `toEncodable?`. -/
@[expose] def Value.encodeDet? (v : Value) : Option (List UInt8) :=
  v.toEncodable?.map EncodableValue.encodeDet

mutual
/-- No map, at any depth, has two keys with the same deterministic encoding:
§5.6's duplicate keys, judged in the data model (two keys are the same data
item exactly when their deterministic encodings are equal, `det_unique`,
`toDet_perm`).
`@[expose]`d: a specification — a hypothesis of the published round trips
(`decodeDet_encodeDet`, `Ctap2.decode_encodeDet`) a client discharges by
unfolding it on its own values; its body is its meaning. -/
@[expose] def Value.keysDistinct : Value → Bool
  | .array xs => Value.keysDistinctList xs
  | .map kvs => decide (((Value.toDetPairs kvs).map keyBytes).Nodup) && Value.keysDistinctPairs kvs
  | .tag _ x => x.keysDistinct
  | _ => true
/-- `@[expose]`d with `Value.keysDistinct`, its mutual partner. -/
@[expose] def Value.keysDistinctList : List Value → Bool
  | [] => true
  | x :: xs => x.keysDistinct && Value.keysDistinctList xs
/-- `@[expose]`d with `Value.keysDistinct`, its mutual partner. -/
@[expose] def Value.keysDistinctPairs : List (Value × Value) → Bool
  | [] => true
  | (k, v) :: kvs => k.keysDistinct && v.keysDistinct && Value.keysDistinctPairs kvs
end

/-! ## Floats -/

theorem detFloat_shaped (x : Nat) (hx : x < 2 ^ 64) : shaped (detFloat x) = true := by
  simp only [detFloat]
  split
  · rename_i h e
    simp [shaped, Precision.width, Width.fits_iff, Width.bound, (widen_narrow16 e).1]
  · split
    · rename_i f e
      simp [shaped, Precision.width, Width.fits_iff, Width.bound, (widen_narrow32 e).1]
    · simp [shaped, Precision.width, Width.fits_iff, Width.bound, hx]

theorem detFloat_value (x : Nat) : (detFloat x).value = .float x := by
  simp only [detFloat]
  split
  · rename_i h e; simp [Item.value, Precision.toDouble, (widen_narrow16 e).2]
  · split
    · rename_i f e; simp [Item.value, Precision.toDouble, (widen_narrow32 e).2]
    · simp [Item.value, Precision.toDouble]

theorem detFloat_deterministic (x : Nat) : (detFloat x).deterministic = true := by
  simp only [detFloat]
  split
  · simp [Item.deterministic, floatShortest]
  · rename_i h16
    split
    · rename_i f e
      simp [Item.deterministic, floatShortest, (widen_narrow32 e).2, h16]
    · rename_i h32
      simp [Item.deterministic, floatShortest, h16, h32]

/-- The precision `detFloat` picks is the shortest that has the value: half
if any binary16 has it; else single if any binary32 has it; else double. -/
theorem detFloat_shortest (x : Nat) :
    ((∃ h, h < 2 ^ 16 ∧ widen16 h = x) → ∃ h, detFloat x = .float .half h) ∧
    ((¬ ∃ h, h < 2 ^ 16 ∧ widen16 h = x) → (∃ f, f < 2 ^ 32 ∧ widen32 f = x) →
      ∃ f, detFloat x = .float .single f) := by
  refine ⟨fun ⟨h, hh, he⟩ => ⟨h, by simp [detFloat, ← he, narrow_widen16 h hh]⟩, ?_⟩
  intro hn ⟨f, hf, he⟩
  have h16 : narrow16? x = none :=
    (narrow16_none_iff x).mpr fun h hh he' => hn ⟨h, hh, he'⟩
  subst he
  exact ⟨f, by simp [detFloat, h16, narrow_widen32 f hf]⟩

/-! ## The encoder produces shaped, deterministic items -/

theorem simple_shaped (v : Nat) (h : v < 24 ∨ (32 ≤ v ∧ v < 256)) :
    shaped (.simple (if v < 24 then .imm else .w1) v) = true := by
  split <;> simp [shaped, simpleShaped] <;> omega

mutual
theorem toDet_shaped : ∀ v : Value, v.encodable = true → shaped v.toDet = true
  | .uint n, h => by simpa [Value.toDet, shaped, Value.encodable] using Width.fits_shortest n (by simpa [Value.encodable] using h)
  | .nint n, h => by simpa [Value.toDet, shaped, Value.encodable] using Width.fits_shortest n (by simpa [Value.encodable] using h)
  | .bytes b, h => by simpa [Value.toDet, shaped] using Width.fits_shortest _ (by simpa [Value.encodable] using h)
  | .text b, h => by simpa [Value.toDet, shaped] using Width.fits_shortest _ (by simpa [Value.encodable] using h)
  | .array xs, h => by
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq] at h
    have := toDetList_shaped xs h.2
    simp only [Value.toDet, shaped, Bool.and_eq_true, this, and_true]
    rw [show (Value.toDetList xs).length = xs.length by simp [Value.toDetList_eq]]
    exact Width.fits_shortest _ h.1
  | .map kvs, h => by
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := toDetPairs_shaped kvs h.2
    simp only [Value.toDet, shaped, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [show (sortPairs (Value.toDetPairs kvs)).length = kvs.length by
        simp [sortPairs, Value.toDetPairs_eq]]
      exact Width.fits_shortest _ h.1
    · rw [shapedPairs_eq, List.all_eq_true] at hp ⊢
      exact fun kv hkv => hp kv ((sortPairs_perm _).mem_iff.mp hkv)
  | .tag t x, h => by
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Value.toDet, shaped, Bool.and_eq_true]
    exact ⟨Width.fits_shortest _ h.1, toDet_shaped x h.2⟩
  | .simple v, h => by
    simp only [Value.encodable, decide_eq_true_eq] at h
    exact simple_shaped v h
  | .float x, h => by
    simp only [Value.encodable, decide_eq_true_eq] at h
    exact detFloat_shaped x h
theorem toDetList_shaped : ∀ xs : List Value, Value.encodableList xs = true →
    shapedList (Value.toDetList xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Value.encodableList, Bool.and_eq_true] at h
    simp [Value.toDetList, shapedList, toDet_shaped x h.1, toDetList_shaped xs h.2]
theorem toDetPairs_shaped : ∀ kvs : List (Value × Value), Value.encodablePairs kvs = true →
    shapedPairs (Value.toDetPairs kvs) = true
  | [], _ => rfl
  | (k, v) :: kvs, h => by
    simp only [Value.encodablePairs, Bool.and_eq_true] at h
    simp [Value.toDetPairs, shapedPairs, toDet_shaped k h.1.1, toDet_shaped v h.1.2,
      toDetPairs_shaped kvs h.2]
end

theorem beq_shortest (n : Nat) : (Width.shortest n == Width.shortest n) = true := beq_self_eq_true _

mutual
theorem toDet_deterministic : ∀ v : Value, v.keysDistinct = true → v.toDet.deterministic = true
  | .uint n, _ => by simp [Value.toDet, Item.deterministic]
  | .nint n, _ => by simp [Value.toDet, Item.deterministic]
  | .bytes b, _ => by simp [Value.toDet, Item.deterministic]
  | .text b, _ => by simp [Value.toDet, Item.deterministic]
  | .array xs, h => by
    simp only [Value.keysDistinct] at h
    simp only [Value.toDet, Item.deterministic, Bool.and_eq_true, toDetList_deterministic xs h,
      and_true]
    rw [show (Value.toDetList xs).length = xs.length by simp [Value.toDetList_eq]]
    exact beq_shortest _
  | .map kvs, h => by
    simp only [Value.keysDistinct, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := toDetPairs_deterministic kvs h.2
    simp only [Value.toDet, Item.deterministic, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, sortedKeys_sortPairs _ h.1⟩
    · rw [show (sortPairs (Value.toDetPairs kvs)).length = kvs.length by
        simp [sortPairs, Value.toDetPairs_eq]]
      exact beq_shortest _
    · rw [Item.detPairs_eq, List.all_eq_true] at hp ⊢
      exact fun kv hkv => hp kv ((sortPairs_perm _).mem_iff.mp hkv)
  | .tag t x, h => by
    simp only [Value.keysDistinct] at h
    simp [Value.toDet, Item.deterministic, toDet_deterministic x h]
  | .simple v, _ => by simp [Value.toDet, Item.deterministic]
  | .float x, _ => detFloat_deterministic x
theorem toDetList_deterministic : ∀ xs : List Value, Value.keysDistinctList xs = true →
    Item.detList (Value.toDetList xs) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Value.keysDistinctList, Bool.and_eq_true] at h
    simp [Value.toDetList, Item.detList, toDet_deterministic x h.1, toDetList_deterministic xs h.2]
theorem toDetPairs_deterministic : ∀ kvs : List (Value × Value), Value.keysDistinctPairs kvs = true →
    Item.detPairs (Value.toDetPairs kvs) = true
  | [], _ => rfl
  | (k, v) :: kvs, h => by
    simp only [Value.keysDistinctPairs, Bool.and_eq_true] at h
    simp [Value.toDetPairs, Item.detPairs, toDet_deterministic k h.1.1, toDet_deterministic v h.1.2,
      toDetPairs_deterministic kvs h.2]
end

/-! ## A deterministic item is the encoding of its value -/

theorem width_eq_of_beq {w w' : Width} (h : (w == w') = true) : w = w' := by simpa using h

mutual
theorem toDet_value : ∀ x : Item, shaped x = true → x.deterministic = true → x.value.toDet = x
  | .uint w n, _, hd => by
    simp only [Item.deterministic] at hd; simp [Item.value, Value.toDet, width_eq_of_beq hd]
  | .nint w n, _, hd => by
    simp only [Item.deterministic] at hd; simp [Item.value, Value.toDet, width_eq_of_beq hd]
  | .bytes w b, _, hd => by
    simp only [Item.deterministic] at hd; simp [Item.value, Value.toDet, width_eq_of_beq hd]
  | .text w b, _, hd => by
    simp only [Item.deterministic] at hd; simp [Item.value, Value.toDet, width_eq_of_beq hd]
  | .bytesIndef _, _, hd => by simp [Item.deterministic] at hd
  | .textIndef _, _, hd => by simp [Item.deterministic] at hd
  | .arrayIndef _, _, hd => by simp [Item.deterministic] at hd
  | .mapIndef _, _, hd => by simp [Item.deterministic] at hd
  | .array w xs, hs, hd => by
    simp only [shaped, Bool.and_eq_true] at hs
    simp only [Item.deterministic, Bool.and_eq_true] at hd
    have ih := toDetList_valueList xs hs.2 hd.2
    simp only [Item.value, Value.toDet, ih]
    rw [show (Item.valueList xs).length = xs.length by simp [Item.valueList_eq],
      ← width_eq_of_beq hd.1]
  | .map w kvs, hs, hd => by
    simp only [shaped, Bool.and_eq_true] at hs
    simp only [Item.deterministic, Bool.and_eq_true] at hd
    have ih := toDetPairs_valuePairs kvs hs.2 hd.1.2
    simp only [Item.value, Value.toDet, ih, sortPairs_of_sorted kvs hd.2]
    rw [show (Item.valuePairs kvs).length = kvs.length by simp [Item.valuePairs_eq],
      ← width_eq_of_beq hd.1.1]
  | .tag w t x, hs, hd => by
    simp only [shaped, Bool.and_eq_true] at hs
    simp only [Item.deterministic, Bool.and_eq_true] at hd
    simp [Item.value, Value.toDet, toDet_value x hs.2 hd.2, width_eq_of_beq hd.1]
  | .simple w v, hs, _ => by
    simp only [Item.value, Value.toDet]
    cases w <;> simp_all [shaped, simpleShaped] <;> omega
  | .float p b, hs, hd => by
    simp only [Item.value, Value.toDet, detFloat]
    simp only [shaped, Width.fits_iff] at hs
    cases p with
    | half =>
      simp only [Precision.width, Width.bound] at hs
      simp [Precision.toDouble, narrow_widen16 b hs]
    | single =>
      simp only [Precision.width, Width.bound] at hs
      simp only [Item.deterministic, floatShortest, Option.isNone_iff_eq_none] at hd
      simp [Precision.toDouble, hd, narrow_widen32 b hs]
    | double =>
      simp only [Item.deterministic, floatShortest, Bool.and_eq_true,
        Option.isNone_iff_eq_none] at hd
      simp [Precision.toDouble, hd.1, hd.2]
theorem toDetList_valueList : ∀ xs : List Item, shapedList xs = true → Item.detList xs = true →
    Value.toDetList (Item.valueList xs) = xs
  | [], _, _ => rfl
  | x :: xs, hs, hd => by
    simp only [shapedList, Bool.and_eq_true] at hs
    simp only [Item.detList, Bool.and_eq_true] at hd
    simp [Item.valueList, Value.toDetList, toDet_value x hs.1 hd.1, toDetList_valueList xs hs.2 hd.2]
theorem toDetPairs_valuePairs : ∀ kvs : List (Item × Item), shapedPairs kvs = true →
    Item.detPairs kvs = true → Value.toDetPairs (Item.valuePairs kvs) = kvs
  | [], _, _ => rfl
  | (k, v) :: kvs, hs, hd => by
    simp only [shapedPairs, Bool.and_eq_true] at hs
    simp only [Item.detPairs, Bool.and_eq_true] at hd
    simp [Item.valuePairs, Value.toDetPairs, toDet_value k hs.1.1 hd.1.1,
      toDet_value v hs.1.2 hd.1.2, toDetPairs_valuePairs kvs hs.2 hd.2]
end

/-- Two deterministic items that mean the same data item are the same item. -/
theorem det_unique (x y : Item) (hx : shaped x = true) (dx : x.deterministic = true)
    (hy : shaped y = true) (dy : y.deterministic = true) (h : x.value = y.value) : x = y := by
  rw [← toDet_value x hx dx, ← toDet_value y hy dy, h]

/-- §2's unordered maps: the deterministic encoding of a map does not depend
on the order its entries are given in (keys distinct). -/
theorem toDet_perm (kvs kvs' : List (Value × Value)) (hp : List.Perm kvs kvs')
    (hn : ((Value.toDetPairs kvs).map keyBytes).Nodup) :
    (Value.map kvs).toDet = (Value.map kvs').toDet := by
  simp only [Value.toDet]
  rw [hp.length_eq]
  congr 1
  apply sortPairs_eq_of_perm _ hn
  rw [Value.toDetPairs_eq, Value.toDetPairs_eq]
  exact hp.map _

/-! ## The deterministic decoder -/

/-- Decode, and refuse anything not deterministically encoded (§4.2:
"those protocols might also have the decoders check that their input is in
that deterministic format").
A procedure, reached through its theorems. -/
def decodeDet (d : Nat) (bs : List UInt8) : Except Error Item :=
  match decode d bs with
  | .ok x => if x.deterministic then .ok x else .error .notDeterministic
  | .error e => .error e

theorem decodeDet_iff (d : Nat) (bs : List UInt8) (x : Item) :
    decodeDet d bs = .ok x ↔
      shaped x = true ∧ x.deterministic = true ∧ depth x ≤ d ∧ encode x = bs := by
  constructor
  · intro h
    simp only [decodeDet] at h
    split at h
    · rename_i y hy
      split at h
      · rename_i hd
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨a, b, c⟩ := (decode_iff d bs y).mp hy
        exact ⟨a, hd, b, c⟩
      · cases h
    · cases h
  · rintro ⟨hs, hd, hdp, he⟩
    simp only [decodeDet, (decode_iff d bs x).mpr ⟨hs, hdp, he⟩, hd, ↓reduceIte]

/-- Non-malleability: two byte strings the deterministic decoder accepts and
that mean the same data item are the same bytes. -/
theorem decodeDet_unique (d₁ d₂ : Nat) (bs₁ bs₂ : List UInt8) (x₁ x₂ : Item)
    (h₁ : decodeDet d₁ bs₁ = .ok x₁) (h₂ : decodeDet d₂ bs₂ = .ok x₂) (h : x₁.value = x₂.value) :
    bs₁ = bs₂ := by
  obtain ⟨s₁, t₁, _, rfl⟩ := (decodeDet_iff _ _ _).mp h₁
  obtain ⟨s₂, t₂, _, rfl⟩ := (decodeDet_iff _ _ _).mp h₂
  rw [det_unique x₁ x₂ s₁ t₁ s₂ t₂ h]

/-! ## `encodable` is exactly what the deterministic encoder can spell

`toDet_shaped` says every encodable value's deterministic item is shaped; the
converse closes the loop, so `Value.encodable` is not a guess at §3's limits
but *the* set of data items the encoder spells well-formed
(`encodable_iff_toDet_shaped`) — and every deterministic item's value is in
it (`Item.value_encodable`), which is how a decoded value becomes an
`EncodableValue` without a check. -/

theorem Width.lt_of_fits {w : Width} {n : Nat} (h : w.fits n = true) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Width.fits_iff.mp h) (Width.bound_le w)

theorem lt_of_detFloat_shaped (x : Nat) (h : shaped (detFloat x) = true) : x < 2 ^ 64 := by
  simp only [detFloat] at h
  split at h
  · rename_i _ e; rw [← (widen_narrow16 e).2]; exact widen16_lt _
  · split at h
    · rename_i _ e; rw [← (widen_narrow32 e).2]; exact widen32_lt _
    · simp only [shaped, Precision.width] at h
      exact Width.lt_of_fits h

mutual
theorem encodable_of_toDet_shaped : ∀ v : Value, shaped v.toDet = true → v.encodable = true
  | .uint n, h | .nint n, h => by
    simp only [Value.toDet, shaped] at h
    simpa [Value.encodable] using Width.lt_of_fits h
  | .bytes b, h | .text b, h => by
    simp only [Value.toDet, shaped] at h
    simpa [Value.encodable] using Width.lt_of_fits h
  | .array xs, h => by
    simp only [Value.toDet, shaped, Bool.and_eq_true] at h
    rw [show (Value.toDetList xs).length = xs.length by simp [Value.toDetList_eq]] at h
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Width.lt_of_fits h.1, encodableList_of_toDetList_shaped xs h.2⟩
  | .map kvs, h => by
    simp only [Value.toDet, shaped, Bool.and_eq_true] at h
    rw [show (sortPairs (Value.toDetPairs kvs)).length = kvs.length by
      simp [sortPairs, Value.toDetPairs_eq]] at h
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Width.lt_of_fits h.1, encodablePairs_of_toDetPairs_shaped kvs ?_⟩
    have hp := h.2
    rw [shapedPairs_eq, List.all_eq_true] at hp ⊢
    exact fun kv hkv => hp kv ((sortPairs_perm _).mem_iff.mpr hkv)
  | .tag t x, h => by
    simp only [Value.toDet, shaped, Bool.and_eq_true] at h
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Width.lt_of_fits h.1, encodable_of_toDet_shaped x h.2⟩
  | .simple v, h => by
    simp only [Value.toDet, shaped] at h
    simp only [Value.encodable, decide_eq_true_eq]
    split at h <;> simp [simpleShaped] at h <;> omega
  | .float x, h => by
    simpa [Value.encodable] using lt_of_detFloat_shaped x h
theorem encodableList_of_toDetList_shaped : ∀ xs : List Value,
    shapedList (Value.toDetList xs) = true → Value.encodableList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [Value.toDetList, shapedList, Bool.and_eq_true] at h
    simp [Value.encodableList, encodable_of_toDet_shaped x h.1,
      encodableList_of_toDetList_shaped xs h.2]
theorem encodablePairs_of_toDetPairs_shaped : ∀ kvs : List (Value × Value),
    shapedPairs (Value.toDetPairs kvs) = true → Value.encodablePairs kvs = true
  | [], _ => rfl
  | (k, v) :: kvs, h => by
    simp only [Value.toDetPairs, shapedPairs, Bool.and_eq_true] at h
    simp [Value.encodablePairs, encodable_of_toDet_shaped k h.1.1,
      encodable_of_toDet_shaped v h.1.2, encodablePairs_of_toDetPairs_shaped kvs h.2]
end

/-- **`encodable` is exactly well-formed spelling**: a data item is one §3
can encode iff its deterministic item is shaped. -/
theorem encodable_iff_toDet_shaped (v : Value) : v.encodable = true ↔ shaped v.toDet = true :=
  ⟨toDet_shaped v, encodable_of_toDet_shaped v⟩

/-- A deterministic item's value is a data item §3 can encode: it is the
value whose deterministic item it is (`toDet_value`). -/
theorem Item.value_encodable {x : Item} (hs : shaped x = true) (hd : x.deterministic = true) :
    x.value.encodable = true :=
  encodable_of_toDet_shaped _ (by rw [toDet_value x hs hd]; exact hs)

/-! ## The encoder, over what it can encode -/

/-- An encodable value's deterministic item, as the `ShapedItem` it is
(`toDet_shaped`): the deterministic encoder is the run-time item encoder on
it (`EncodableValue.encodeDet_eq`).
`@[expose]`d: a public name — the deterministic item with its shape proof;
its body is its meaning. -/
@[expose] def EncodableValue.toShaped (v : EncodableValue) : ShapedItem :=
  ⟨v.value.toDet, toDet_shaped _ v.encodable⟩

theorem EncodableValue.toShaped_item (v : EncodableValue) : v.toShaped.item = v.value.toDet := rfl

/-- The deterministic encoder is `ShapedItem.encode` on the value's
deterministic item: every byte this package writes at run time is written
by the encoder over shaped items. -/
theorem EncodableValue.encodeDet_eq (v : EncodableValue) : v.encodeDet = v.toShaped.encode := rfl

/-- **Regression theorem.** The encoder's output is the
well-formed CBOR of its input, for every input the type admits: the generic
decoder — given the nesting room the output's own length always is
(`depth_le_length`) — returns exactly `v`'s deterministic item. The old total
encoder fails it at `.uint (2 ^ 64)`, whose bytes decode to `.uint 0`; the
suite's `encodeSpec` exhibits that counter. -/
theorem EncodableValue.decode_encodeDet (v : EncodableValue) :
    decode v.encodeDet.length v.encodeDet = .ok v.value.toDet :=
  decode_encode _ _ (toDet_shaped _ v.encodable) (depth_le_length _)

/-- Whatever the encoder emits is well-formed CBOR (§1.2) — never §3.3's
forbidden two-byte simple value below 32, never a truncated head. -/
theorem EncodableValue.wellFormed_encodeDet (v : EncodableValue) : WellFormed v.encodeDet :=
  ⟨v.value.toDet, toDet_shaped _ v.encodable, rfl⟩

/-- …and the item it decodes to means `v`: its deterministic item is `v`'s
(the package's data-model equality, `toDet_perm`), given no duplicate keys —
with them, §5.6 leaves the meaning to the application. -/
theorem EncodableValue.toDet_value_toDet (v : EncodableValue) (hk : v.value.keysDistinct = true) :
    v.value.toDet.value.toDet = v.value.toDet :=
  toDet_value _ (toDet_shaped _ v.encodable) (toDet_deterministic _ hk)

/-- The deterministic encoding of every encodable data item without duplicate
keys is accepted by the deterministic decoder, given the nesting room. -/
theorem decodeDet_encodeDet (d : Nat) (v : EncodableValue)
    (hk : v.value.keysDistinct = true) (hd : depth v.value.toDet ≤ d) :
    decodeDet d v.encodeDet = .ok v.value.toDet :=
  (decodeDet_iff _ _ _).mpr ⟨toDet_shaped _ v.encodable, toDet_deterministic _ hk, hd, rfl⟩

/-- What the deterministic decoder accepts is exactly the deterministic
encoding of what it returns — a value §3 can encode, so the checked encoder
gives the bytes back. -/
theorem decodeDet_canonical (d : Nat) (bs : List UInt8) (x : Item) (h : decodeDet d bs = .ok x) :
    x.value.encodeDet? = some bs := by
  obtain ⟨s, t, _, rfl⟩ := (decodeDet_iff _ _ _).mp h
  simp [Value.encodeDet?, Value.toEncodable?, Item.value_encodable s t,
    EncodableValue.encodeDet, toDet_value x s t]

/-! ## The checked encoder, for a bare `Value` -/

theorem Value.encodeDet?_eq_some_iff (v : Value) (bs : List UInt8) :
    v.encodeDet? = some bs ↔ ∃ e : EncodableValue, e.value = v ∧ e.encodeDet = bs := by
  simp [Value.encodeDet?, Option.map_eq_some_iff, Value.toEncodable?_eq_some_iff]

theorem Value.encodeDet?_eq_none_iff (v : Value) :
    v.encodeDet? = none ↔ v.encodable = false := by
  simp [Value.encodeDet?, Value.toEncodable?_eq_none_iff]

theorem EncodableValue.encodeDet?_value (e : EncodableValue) :
    e.value.encodeDet? = some e.encodeDet := by
  simp [Value.encodeDet?, e.toEncodable?_value]

/-- Whatever the checked encoder emits is well-formed CBOR. -/
theorem Value.wellFormed_of_encodeDet? {v : Value} {bs : List UInt8}
    (h : v.encodeDet? = some bs) : WellFormed bs := by
  obtain ⟨e, -, rfl⟩ := (Value.encodeDet?_eq_some_iff v bs).mp h
  exact e.wellFormed_encodeDet

/-! ## Scalars

What a client needs about a scalar's deterministic item, as theorems, so that
no client unfolds `Value.toDet`. -/

/-- A scalar data item: major types 0–3 and 7. Here, not in the CTAP2
encoder's module: the facts below about a scalar's
deterministic item need only this one.
`@[expose]`d: a specification — a hypothesis of the published facts
(`toDet_value_scalar`, `depth_toDet_scalar`, CTAP2's round trip) a client
discharges by unfolding it on its own values; its body is its meaning. -/
@[expose] def Value.scalar : Value → Bool
  | .uint _ | .nint _ | .bytes _ | .text _ | .simple _ | .float _ => true
  | _ => false

theorem detFloat_cases (x : Nat) : ∃ p b, detFloat x = .float p b := by
  simp only [detFloat]
  repeat' split
  all_goals exact ⟨_, _, rfl⟩

/-- A scalar's deterministic encoding denotes it. -/
theorem toDet_value_scalar (v : Value) (h : v.scalar = true) : v.toDet.value = v := by
  cases v with
  | float x => exact detFloat_value x
  | simple v =>
    simp only [Value.toDet, Item.value]
  | _ => simp_all [Value.scalar, Value.toDet, Item.value]

/-- A scalar's deterministic encoding nests nothing. Moved down from
formality-cose, where it unfolded `Value.toDet`; a codec over
scalars discharges its nesting bound with it. -/
theorem depth_toDet_scalar {v : Value} (h : v.scalar = true) : depth v.toDet = 0 := by
  cases v with
  | float x => obtain ⟨p, b, e⟩ := detFloat_cases x; simp [Value.toDet, e, depth]
  | _ => simp_all [Value.scalar, Value.toDet, depth]

/-- Distinct scalars have distinct deterministic encodings: what a client
needs to know two map keys' encodings apart without evaluating the encoder
(formality-cose's COSE_Key labels). Not true of every
value — two orders of one map's entries are one encoding (`toDet_perm`). -/
theorem encodeDet_inj_scalar {a b : EncodableValue} (ha : a.value.scalar = true)
    (hb : b.value.scalar = true) (h : a.encodeDet = b.encodeDet) : a = b := by
  have e := encode_injective _ _ (toDet_shaped _ a.encodable) (toDet_shaped _ b.encodable) h
  apply EncodableValue.ext
  rw [← toDet_value_scalar _ ha, ← toDet_value_scalar _ hb, e]

end Rfc8949
