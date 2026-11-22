-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949.Valid
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Rfc8949.Head
import all Rfc8949.Float
import all Rfc8949.Deterministic

/-!
# `Rfc8949.Ctap2` — CTAP2's canonical CBOR, and exactly how it differs from §4.2.1

WebAuthn Level 3 §2.4: "All CBOR encoding performed by the members of the
above conformance classes MUST be done using the CTAP2 canonical CBOR
encoding form", defined by FIDO CTAP 2.1/2.2 §8 ("Message Encoding"). It is
*not* RFC 8949's core deterministic encoding, and not RFC 8949 §4.2.3's
length-first variant (RFC 7049's "canonical CBOR") either. Its rules, read
from CTAP 2.2 (fido-v2.2-ps-20250714) §8:

1. integers and the lengths of major types 2–5 "as small as possible" — the
   same rule as §4.2.1 (both state the 0..2^32-1 ranges and leave 64-bit
   implicit);
2. "The representations of any floating-point values are not changed", and
   "the size of a floating point value—16-, 32-, or 64-bits—is considered
   part of the value": **no shortest-float rule**, and a different data model
   (in CTAP2, binary16 1.5 and binary32 1.5 are different values; in RFC 8949
   they are the same value, `Item.value`);
3. "Indefinite-length items MUST be made into definite-length items" — as
   §4.2.1;
4. map keys sorted by: major type first, then *encoded length*, then bytewise
   — **a third order** (`ctap2Lt`), neither §4.2.1's bytewise order nor
   §4.2.3's length-first order;
5. "Tags as defined in Section 3.4 in [RFC8949] MUST NOT be present" (CTAP 2.1
   cites "Section 2.4", which is RFC 7049's numbering), where §4.2.1 allows
   them;
6. at most four levels of nested maps and arrays — §4.2.1 has no limit;
7. decoders "SHOULD reject messages with duplicate map keys".

CTAP 2.1's own note says the orders agree for keys of major types 0–3 and 7
and differ for 4–6. The disagreements are stated here as kernel-checked
facts (`ctap2_vs_lengthFirst`, `ctap2_vs_bytewise_arrays`,
`ctap2_vs_bytewise_tags`, `ctap2_keeps_float_width`, `det_tag_not_ctap2`,
`det_deep_not_ctap2`). The agreement for major types 0–3 and 7 is proved
in `Rfc8949.Ctap2Order` (`ctap2Lt_eq_lexLt`, added for formality-cose, whose
COSE_Key labels are such keys), and `Rfc8949.Ctap2Encode` uses it to show the deterministic
encoder is a CTAP2 encoder on tag-free items with scalar keys
(`Ctap2.decode_encodeDet`).
-/

public section

namespace Rfc8949.Ctap2

open Rfc8949

/-- The major type of an encoding's initial byte. -/
def majorOf : List UInt8 → Nat
  | [] => 0
  | b :: _ => b.toNat / 32

/-- CTAP2's key order: "If the major types are different, the one with the
lower value in numerical order sorts earlier. If two keys have different
lengths, the shorter one sorts earlier; If two keys have the same length, the
one with the lower value in (byte-wise) lexical order sorts earlier." -/
def ctap2Lt (a b : List UInt8) : Bool :=
  decide (majorOf a < majorOf b) ||
    (decide (majorOf a = majorOf b) &&
      (decide (a.length < b.length) || (decide (a.length = b.length) && lexLt a b)))

/-- RFC 8949 §4.2.3's length-first order (RFC 7049 §3.9's "canonical"). -/
def lengthFirstLt (a b : List UInt8) : Bool :=
  decide (a.length < b.length) || (decide (a.length = b.length) && lexLt a b)

/-- Strictly increasing in `ctap2Lt`. -/
def sortedCtap2 : List (List UInt8) → Bool
  | k₁ :: k₂ :: ks => ctap2Lt k₁ k₂ && sortedCtap2 (k₂ :: ks)
  | _ => true

mutual
/-- CTAP2's canonical form, rules 1–5 and 7 (rule 6, depth, is `canonical`). -/
def form : Item → Bool
  | .uint w n => w == Width.shortest n
  | .nint w n => w == Width.shortest n
  | .bytes w b => w == Width.shortest b.length
  | .text w b => w == Width.shortest b.length
  | .array w xs => w == Width.shortest xs.length && formList xs
  | .map w kvs => w == Width.shortest kvs.length && formPairs kvs &&
      sortedCtap2 (kvs.map keyBytes)
  | .simple _ _ => true
  | .float _ _ => true
  | _ => false
def formList : List Item → Bool
  | [] => true
  | x :: xs => form x && formList xs
def formPairs : List (Item × Item) → Bool
  | [] => true
  | (k, v) :: kvs => form k && form v && formPairs kvs
end

/-- CTAP2's canonical CBOR encoding form: rules 1–7 (no tags, so `depth`
counts exactly maps and arrays). -/
def canonical (x : Item) : Bool := form x && decide (depth x ≤ 4)

/-- The decoder a WebAuthn relying party is told it SHOULD use (WebAuthn L3
§2.4): well-formed, CTAP2-canonical, at most four levels deep, and (§5.3)
valid — duplicate keys are refused twice over (strict order and validity). -/
def decode (bs : List UInt8) : Except Error Item :=
  match Rfc8949.decode 4 bs with
  | .ok x => if canonical x && x.valid then .ok x else .error .notDeterministic
  | .error e => .error e

theorem decode_iff (bs : List UInt8) (x : Item) :
    decode bs = .ok x ↔ shaped x = true ∧ canonical x = true ∧ x.valid = true ∧ encode x = bs := by
  constructor
  · intro h
    simp only [decode] at h
    split at h
    · rename_i y hy
      split at h
      · rename_i hc
        simp only [Except.ok.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a, _, c⟩ := (Rfc8949.decode_iff 4 bs y).mp hy
        exact ⟨a, hc.1, hc.2, c⟩
      · cases h
    · cases h
  · rintro ⟨hs, hc, hv, he⟩
    have hd : depth x ≤ 4 := by
      simp only [canonical, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    simp only [decode, (Rfc8949.decode_iff 4 bs x).mpr ⟨hs, hd, he⟩, hc, hv, Bool.and_self,
      ↓reduceIte]

/-! ## An item at the front of a byte string

WebAuthn L3's authenticator data (§6.1, §6.5.1) is a concatenation of fixed
fields and **CBOR items with no length prefix of their own**: the credential
public key runs to wherever its encoding ends, and the extensions map (if
any) follows it. Reading one is reading a data item and keeping what follows
— RFC 8949's decoder does exactly that internally (`item`), and `decode`
refuses the remainder (`trailing`). `decodePrefix` keeps it, under the same
CTAP2 rules as `decode`. Added for a WebAuthn relying party (in authenticator data the credential
public key is a CBOR item with more bytes after it), here rather than there because it is a fact
about CBOR. -/

/-- A CTAP2-canonical, valid data item at the front of `bs`, and the bytes
after it. -/
def decodePrefix (bs : List UInt8) : Except Error (Item × List UInt8) :=
  match Rfc8949.item 4 bs.length bs with
  | .ok (x, r) => if canonical x && x.valid then .ok (x, r) else .error .notDeterministic
  | .error e => .error e

/-- **`decodePrefix` is its specification**: it splits `bs` into the
encoding of a well-formed, CTAP2-canonical, valid item and the rest — and
every such split is the one it finds (an encoding is prefix-free, so there
is only one). -/
theorem decodePrefix_iff (bs r : List UInt8) (x : Item) :
    decodePrefix bs = .ok (x, r) ↔
      shaped x = true ∧ canonical x = true ∧ x.valid = true ∧ encode x ++ r = bs := by
  constructor
  · intro h
    simp only [decodePrefix] at h
    split at h
    · rename_i y r' hy
      split at h
      · rename_i hc
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a, _, c⟩ := item_sound 4 bs.length bs y r' hy
        exact ⟨a, hc.1, hc.2, c.symm⟩
      · cases h
    · cases h
  · rintro ⟨hs, hc, hv, he⟩
    have hd : depth x ≤ 4 := by
      simp only [canonical, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    subst he
    simp only [decodePrefix, item_complete 4 x hs hd (encode x ++ r).length r (Nat.le_refl _), hc, hv,
      Bool.and_self, ↓reduceIte]

/-- The whole-input decoder is the prefix decoder with nothing after. -/
theorem decode_eq_decodePrefix (bs : List UInt8) (x : Item) :
    decode bs = .ok x ↔ decodePrefix bs = .ok (x, []) := by
  rw [decode_iff, decodePrefix_iff, List.append_nil]

/-- What CTAP2's decoder returns is shaped: the `ShapedItem` a run-time
encoder takes. -/
theorem decode_shaped {bs : List UInt8} {x : Item} (h : decode bs = .ok x) : shaped x = true :=
  ((decode_iff bs x).mp h).1

/-- What the prefix decoder returns is shaped: how a client that read an item
and the bytes after it holds the item as a `ShapedItem`. -/
theorem decodePrefix_shaped {bs r : List UInt8} {x : Item} (h : decodePrefix bs = .ok (x, r)) :
    shaped x = true :=
  ((decodePrefix_iff bs r x).mp h).1

/-! ## Where CTAP2 and RFC 8949 part -/

/-- CTAP2's order is not §4.2.3's length-first order: `1000` (`0x1903e8`, three
bytes) sorts before `"a"` (`0x6161`, two bytes) in CTAP2 (major type 0 before
3) and in §4.2.1 (bytewise), after it in length-first. So CTAP2 is not RFC
7049's "canonical CBOR", which its §8 says it "differs from". -/
theorem ctap2_vs_lengthFirst :
    ctap2Lt (encode (.uint .w2 1000)) (encode (.text .imm [97])) = true ∧
    lexLt (encode (.uint .w2 1000)) (encode (.text .imm [97])) = true ∧
    lengthFirstLt (encode (.text .imm [97])) (encode (.uint .w2 1000)) = true := by
  decide +kernel

/-- CTAP2's order is not §4.2.1's for array keys: `[1000]` (`0x811903e8`)
sorts before `[0, 0]` (`0x820000`) bytewise, after it in CTAP2 (longer). -/
theorem ctap2_vs_bytewise_arrays :
    lexLt (encode (.array .imm [.uint .w2 1000])) (encode (.array .imm [.uint .imm 0, .uint .imm 0])) = true ∧
    ctap2Lt (encode (.array .imm [.uint .imm 0, .uint .imm 0])) (encode (.array .imm [.uint .w2 1000])) = true := by
  decide +kernel

/-- …and for tag keys: `1(1000)` (`0xc11903e8`) before `2(h'')` (`0xc240`)
bytewise, after it in CTAP2. -/
theorem ctap2_vs_bytewise_tags :
    lexLt (encode (.tag .imm 1 (.uint .w2 1000))) (encode (.tag .imm 2 (.bytes .imm []))) = true ∧
    ctap2Lt (encode (.tag .imm 2 (.bytes .imm []))) (encode (.tag .imm 1 (.uint .w2 1000))) = true := by
  decide +kernel

/-- CTAP2 keeps a float's width: binary32 1.5 (`0xfa3fc00000`) is canonical
in CTAP2 and not deterministic in §4.2.1 (binary16 holds 1.5). -/
theorem ctap2_keeps_float_width :
    canonical (.float .single 0x3fc00000) = true ∧ (Item.float .single 0x3fc00000).deterministic = false := by
  decide +kernel

/-- §4.2.1 allows tags; CTAP2 forbids them. -/
theorem det_tag_not_ctap2 :
    (Item.tag .imm 1 (.uint .imm 0)).deterministic = true ∧ canonical (.tag .imm 1 (.uint .imm 0)) = false := by
  decide +kernel

/-- §4.2.1 has no depth limit; CTAP2 stops at four levels. -/
theorem det_deep_not_ctap2 :
    let x : Item := .array .imm [.array .imm [.array .imm [.array .imm [.array .imm []]]]]
    x.deterministic = true ∧ canonical x = false := by
  decide +kernel

end Rfc8949.Ctap2
