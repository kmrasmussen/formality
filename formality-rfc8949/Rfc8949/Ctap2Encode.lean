-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Ctap2Order
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Valid
import all Rfc8949.Ctap2Order

/-!
# `Rfc8949.Ctap2Encode` — the deterministic encoder is a CTAP2 encoder

WebAuthn L3 §2.4 requires every CBOR encoding a relying party performs to be
in CTAP2's canonical form, and `Rfc8949.Ctap2` shows that form is not
§4.2.1's. This module finds where the two coincide, and proves that there
one encoder serves both:

* `Value.ctap2Ok` — a data item CTAP2 can carry and order like §4.2.1: no
  tags (CTAP2 forbids them), every map key a *scalar* (an integer, a byte or
  text string, a simple value or a float: major types 0–3 and 7), every text
  string valid UTF-8 (§5.3.1);
* `toDet_form`, `toDet_valid` — the deterministic encoding of such an item is
  in CTAP2's form and valid;
* `decode_encodeDet` — so the CTAP2 decoder accepts `EncodableValue.encodeDet v`
  (given the four levels of nesting CTAP2 allows) and returns `v.toDet`.

The order step is `Ctap2Order.sortedCtap2_eq_sortedKeys`: on scalar keys
CTAP2's order *is* bytewise order, so the map `Value.toDet` sorts bytewise is
also sorted CTAP2's way. COSE keys (RFC 9052 §7, labels integers and text) and
WebAuthn's own maps (text keys) are such items; a CTAP2 encoder written
separately would be a second encoder to keep in agreement with the first.
-/

public section

namespace Rfc8949

open Rfc8949.Ctap2

mutual
/-- No tags; every map key scalar; every text string valid UTF-8.
`@[expose]`d: a specification — a hypothesis of the published round trips
(`decodeDet_encodeDet`, `Ctap2.decode_encodeDet`) a client discharges by
unfolding it on its own values; its body is its meaning. -/
@[expose] def Value.ctap2Ok : Value → Bool
  | .text b => utf8 b
  | .array xs => Value.ctap2OkList xs
  | .map kvs => Value.ctap2OkPairs kvs
  | .tag _ _ => false
  | _ => true
/-- `@[expose]`d with `Value.ctap2Ok`, its mutual partner. -/
@[expose] def Value.ctap2OkList : List Value → Bool
  | [] => true
  | x :: xs => x.ctap2Ok && Value.ctap2OkList xs
/-- `@[expose]`d with `Value.ctap2Ok`, its mutual partner. -/
@[expose] def Value.ctap2OkPairs : List (Value × Value) → Bool
  | [] => true
  | (k, v) :: kvs => k.scalar && k.ctap2Ok && v.ctap2Ok && Value.ctap2OkPairs kvs
end

theorem Value.ctap2OkList_eq (xs : List Value) : Value.ctap2OkList xs = xs.all Value.ctap2Ok := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.ctap2OkList, ih]

theorem Value.ctap2OkPairs_eq (kvs : List (Value × Value)) :
    Value.ctap2OkPairs kvs = kvs.all (fun kv => kv.1.scalar && kv.1.ctap2Ok && kv.2.ctap2Ok) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Value.ctap2OkPairs, ih, Bool.and_assoc]

namespace Ctap2

theorem formList_eq (xs : List Item) : formList xs = xs.all form := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [formList, ih]

theorem formPairs_eq (kvs : List (Item × Item)) :
    formPairs kvs = kvs.all (fun kv => form kv.1 && form kv.2) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [formPairs, ih, Bool.and_assoc]

end Ctap2

theorem Item.validList_eq (xs : List Item) : Item.validList xs = xs.all Item.valid := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Item.validList, ih]

theorem Item.validPairs_eq (kvs : List (Item × Item)) :
    Item.validPairs kvs = kvs.all (fun kv => kv.1.valid && kv.2.valid) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, v⟩ := kv; simp [Item.validPairs, ih, Bool.and_assoc]

/-- A scalar's deterministic encoding is a scalar key. -/
theorem toDet_scalar (v : Value) (h : v.scalar = true) : Ctap2.scalar v.toDet = true := by
  cases v with
  | float x => obtain ⟨p, b, e⟩ := detFloat_cases x; simp [Value.toDet, e, Ctap2.scalar]
  | _ => simp_all [Value.scalar, Value.toDet, Ctap2.scalar]

/-- A scalar's deterministic encoding is in CTAP2's form. -/
theorem toDet_form_scalar (v : Value) (h : v.scalar = true) : Ctap2.form v.toDet = true := by
  cases v with
  | float x => obtain ⟨p, b, e⟩ := detFloat_cases x; simp [Value.toDet, e, Ctap2.form]
  | _ => simp_all [Value.scalar, Value.toDet, Ctap2.form]

theorem mem_toDetPairs {kvs : List (Value × Value)} {kv : Item × Item}
    (h : kv ∈ sortPairs (Value.toDetPairs kvs)) :
    ∃ a b, (a, b) ∈ kvs ∧ kv = (a.toDet, b.toDet) := by
  have := (sortPairs_perm _).mem_iff.mp h
  rw [Value.toDetPairs_eq, List.mem_map] at this
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := this
  exact ⟨a, b, hab, rfl⟩

mutual
/-- The deterministic encoding of a CTAP2-safe item is in CTAP2's form. -/
theorem toDet_form : ∀ v : Value, v.encodable = true → v.keysDistinct = true →
    v.ctap2Ok = true → Ctap2.form v.toDet = true
  | .uint _, _, _, _ | .nint _, _, _, _ | .bytes _, _, _, _ | .text _, _, _, _
  | .simple _, _, _, _ | .float _, _, _, _ => toDet_form_scalar _ rfl
  | .tag _ _, _, _, h => by simp [Value.ctap2Ok] at h
  | .array xs, he, hk, hc => by
    simp only [Value.encodable, Bool.and_eq_true] at he
    simp only [Value.keysDistinct] at hk
    simp only [Value.ctap2Ok] at hc
    simp only [Value.toDet, Ctap2.form, Bool.and_eq_true, toDetList_form xs he.2 hk hc, and_true]
    rw [show (Value.toDetList xs).length = xs.length by simp [Value.toDetList_eq]]
    exact beq_shortest _
  | .map kvs, he, hk, hc => by
    simp only [Value.encodable, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [Value.keysDistinct, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [Value.ctap2Ok] at hc
    have hp := toDetPairs_form kvs he.2 hk.2 hc
    simp only [Value.toDet, Ctap2.form, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [show (sortPairs (Value.toDetPairs kvs)).length = kvs.length by
        simp [sortPairs, Value.toDetPairs_eq]]
      exact beq_shortest _
    · rw [Ctap2.formPairs_eq, List.all_eq_true] at hp ⊢
      exact fun kv hkv => hp kv ((sortPairs_perm _).mem_iff.mp hkv)
    · have hks : ((sortPairs (Value.toDetPairs kvs)).map keyBytes) =
          ((sortPairs (Value.toDetPairs kvs)).map Prod.fst).map encode := by
        simp [List.map_map, keyBytes, Function.comp_def]
      rw [hks, sortedCtap2_eq_sortedKeys, ← hks]
      · exact sortedKeys_sortPairs _ hk.1
      · intro k hk'
        rw [List.mem_map] at hk'
        obtain ⟨kv, hkv, rfl⟩ := hk'
        obtain ⟨a, b, hab, rfl⟩ := mem_toDetPairs hkv
        rw [Value.encodablePairs_eq, List.all_eq_true] at he
        rw [Value.ctap2OkPairs_eq, List.all_eq_true] at hc
        have hea := he.2 _ hab
        have hca := hc _ hab
        simp only [Bool.and_eq_true] at hea hca
        exact ⟨toDet_shaped a hea.1, toDet_form_scalar a hca.1.1, toDet_scalar a hca.1.1⟩
theorem toDetList_form : ∀ xs : List Value, Value.encodableList xs = true →
    Value.keysDistinctList xs = true → Value.ctap2OkList xs = true →
    Ctap2.formList (Value.toDetList xs) = true
  | [], _, _, _ => rfl
  | x :: xs, he, hk, hc => by
    simp only [Value.encodableList, Bool.and_eq_true] at he
    simp only [Value.keysDistinctList, Bool.and_eq_true] at hk
    simp only [Value.ctap2OkList, Bool.and_eq_true] at hc
    simp [Value.toDetList, Ctap2.formList, toDet_form x he.1 hk.1 hc.1,
      toDetList_form xs he.2 hk.2 hc.2]
theorem toDetPairs_form : ∀ kvs : List (Value × Value), Value.encodablePairs kvs = true →
    Value.keysDistinctPairs kvs = true → Value.ctap2OkPairs kvs = true →
    Ctap2.formPairs (Value.toDetPairs kvs) = true
  | [], _, _, _ => rfl
  | (k, v) :: kvs, he, hk, hc => by
    simp only [Value.encodablePairs, Bool.and_eq_true] at he
    simp only [Value.keysDistinctPairs, Bool.and_eq_true] at hk
    simp only [Value.ctap2OkPairs, Bool.and_eq_true] at hc
    simp [Value.toDetPairs, Ctap2.formPairs, toDet_form k he.1.1 hk.1.1 hc.1.1.2,
      toDet_form v he.1.2 hk.1.2 hc.1.2, toDetPairs_form kvs he.2 hk.2 hc.2]
end

mutual
/-- The deterministic encoding of a CTAP2-safe item is valid (§5.3): its text
is UTF-8, its maps have no duplicate keys, it has no tags to judge. -/
theorem toDet_valid : ∀ v : Value, v.keysDistinct = true → v.ctap2Ok = true → v.toDet.valid = true
  | .uint _, _, _ | .nint _, _, _ | .bytes _, _, _ | .simple _, _, _ => by
    simp [Value.toDet, Item.valid]
  | .float x, _, _ => by obtain ⟨p, b, e⟩ := detFloat_cases x; simp [Value.toDet, e, Item.valid]
  | .text b, _, h => by simpa [Value.toDet, Item.valid, Value.ctap2Ok] using h
  | .tag _ _, _, h => by simp [Value.ctap2Ok] at h
  | .array xs, hk, hc => by
    simp only [Value.keysDistinct] at hk
    simp only [Value.ctap2Ok] at hc
    simp [Value.toDet, Item.valid, toDetList_valid xs hk hc]
  | .map kvs, hk, hc => by
    simp only [Value.keysDistinct, Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [Value.ctap2Ok] at hc
    have hp := toDetPairs_valid kvs hk.2 hc
    simp only [Value.toDet, Item.valid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · have hid : (sortPairs (Value.toDetPairs kvs)).map keyIdentity =
          (sortPairs (Value.toDetPairs kvs)).map keyBytes := by
        apply List.map_congr_left
        intro kv hkv
        obtain ⟨a, b, hab, rfl⟩ := mem_toDetPairs hkv
        rw [Value.ctap2OkPairs_eq, List.all_eq_true] at hc
        have hca := hc _ hab
        simp only [Bool.and_eq_true] at hca
        simp [keyIdentity, keyBytes, toDet_value_scalar a hca.1.1]
      rw [hid]
      exact ((sortPairs_perm _).map keyBytes).nodup_iff.mpr hk.1
    · rw [Item.validPairs_eq, List.all_eq_true] at hp ⊢
      exact fun kv hkv => hp kv ((sortPairs_perm _).mem_iff.mp hkv)
theorem toDetList_valid : ∀ xs : List Value, Value.keysDistinctList xs = true →
    Value.ctap2OkList xs = true → Item.validList (Value.toDetList xs) = true
  | [], _, _ => rfl
  | x :: xs, hk, hc => by
    simp only [Value.keysDistinctList, Bool.and_eq_true] at hk
    simp only [Value.ctap2OkList, Bool.and_eq_true] at hc
    simp [Value.toDetList, Item.validList, toDet_valid x hk.1 hc.1, toDetList_valid xs hk.2 hc.2]
theorem toDetPairs_valid : ∀ kvs : List (Value × Value), Value.keysDistinctPairs kvs = true →
    Value.ctap2OkPairs kvs = true → Item.validPairs (Value.toDetPairs kvs) = true
  | [], _, _ => rfl
  | (k, v) :: kvs, hk, hc => by
    simp only [Value.keysDistinctPairs, Bool.and_eq_true] at hk
    simp only [Value.ctap2OkPairs, Bool.and_eq_true] at hc
    simp [Value.toDetPairs, Item.validPairs, toDet_valid k hk.1.1 hc.1.1.2,
      toDet_valid v hk.1.2 hc.1.2, toDetPairs_valid kvs hk.2 hc.2]
end

/-- **One encoder for both profiles.** The deterministic encoding of a
CTAP2-safe data item, nested at most four levels, is accepted by CTAP2's
decoder (WebAuthn L3 §2.4) and decodes to the deterministic item. -/
theorem Ctap2.decode_encodeDet (v : EncodableValue) (hk : v.value.keysDistinct = true)
    (hc : v.value.ctap2Ok = true) (hd : depth v.value.toDet ≤ 4) :
    Ctap2.decode v.encodeDet = .ok v.value.toDet :=
  (Ctap2.decode_iff _ _).mpr ⟨toDet_shaped _ v.encodable,
    by simp [Ctap2.canonical, toDet_form _ v.encodable hk hc, hd], toDet_valid _ hk hc, rfl⟩

end Rfc8949
