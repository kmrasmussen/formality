-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Cose.Registry
-- `import all`: an importer sees a body only where it is interface; the
-- package's own proofs reason about its siblings' bodies, which no other
-- package sees.
import all Cose.Rfc9052.Key

/-!
# `Cose.Rfc9053.Ec2` — RFC 9053 §7.1.1: an EC2 public key on P-256

> For EC keys with both coordinates, the "kty" member is set to 2 (EC2). …
> x: This contains the x-coordinate for the EC point. The integer is
> converted to a byte string as defined in [SEC1]. Leading-zero octets MUST
> be preserved. … For public keys, it is REQUIRED that "crv", "x", and "y" be
> present in the structure. (RFC 9053 §7.1.1)

The key WebAuthn's ES256 credentials carry (WebAuthn L3 §6.5.1.1):
`{1: 2, 3: -7, -1: 1, -2: x, -3: y}`.

* `P256Key` — the decoded key. Its coordinates are `Coord`, *exactly 32
  bytes* by type: SEC1's field-element encoding for P-256 is 32 octets, and
  "leading-zero octets MUST be preserved", so a 31-byte coordinate is not a
  short P-256 coordinate but no P-256 coordinate. A 31-byte `x` has no
  inhabitant here; a decoder that padded it would be a different function
  (the suite's `coordSpec` names that function and refutes it).
* `ofValue` — the decoder, over the CBOR data model. `ofValue_iff`: it
  accepts exactly `Accepts` — a map; labels integers or text (RFC 9052 §1.5),
  distinct (§9), every one *understood* (below); `kty` 2, `crv` 1 (Table 18:
  P-256 is an EC2 curve, §7.1's consistency check); `x`, `y` byte strings of
  32 bytes; the common parameters well-typed (`Common.Accepts`).
* `ofValue_perm` — entry order is not meaning (RFC 8949 §5.6).
* `P256Key.encode` and the round trips `decodeCtap2_encode`,
  `decodeDet_encode`, `decode_encode` — one encoder, `EncodableValue.encodeDet`, for
  CTAP2's canonical CBOR, RFC 8949 §4.2.1's deterministic CBOR and plain valid
  CBOR, by `Rfc8949.Ctap2.decode_encodeDet` (COSE labels are scalars, where
  CTAP2's key order is bytewise order — `Rfc8949.Ctap2.ctap2Lt_eq_lexLt`).

**Unknown labels are refused** (`Error.unknownLabel`), as the declared
strengthening `cose-unknown-labels` (README.md, "Declared strengthenings").
RFC 9052 §7's grammar has `* label => values`, and COSE has *no criticality mechanism for keys* (`crit`
is a header parameter, §3.1, and §3 says the header buckets are "available
for use in all of the structures except for keys"). So a label a reader does
not understand may change the key's meaning — a future key-type parameter
restricting its use, as `key_ops` does — and a reader that skips it widens
the key's use silently. §7's own rule for a key "not understood by an
application" is that "that key is ignored", which is a refusal. Understood
here: Table 4's `kty`, `kid`, `alg`, `key_ops`, `Base IV` and Table 19's
`crv`, `x`, `y`. `d` (−4) is understood and refused with its own error
(`privateKey`): private-key material has no business in a public key, and a
reader that stores what it is given would store it.

**Not here, deliberately.** Whether `(x, y)` is a point on P-256 is an
elliptic-curve computation, for the ES256 layer above this package (through
OpenSSL's point decoding — never hand-rolled). `ofValue` proves the bytes
have the shape SEC1 requires and nothing about the point. A compressed `y`
(a CBOR boolean, §7.1.1's sign bit) is refused (`compressedPoint`): decompressing
is the same kind of computation, and WebAuthn's authenticators send both
coordinates.
-/

public section

namespace Cose.Ec2

open Rfc8949

/-- Table 19's labels. -/
abbrev crvL : Label := .int (-1)
abbrev xL : Label := .int (-2)
abbrev yL : Label := .int (-3)
abbrev dL : Label := .int (-4)

/-- The labels a P-256 public key is read with: Table 4's five common
parameters and Table 19's public members. Not `"d"` (private), nothing else.
`@[expose]`d: registry data — the labels Tables 4 and 19 define for a P-256
public key. -/
@[expose] def known : Label → Bool
  | .int i => decide (i ∈ ([1, 2, 3, 4, 5, -1, -2, -3] : List Int))
  | .text _ => false

/-- A P-256 field element as SEC1 encodes it: exactly 32 bytes. -/
abbrev Coord := { b : List UInt8 // b.length = 32 }

/-- An EC2 public key on P-256 (RFC 9053 §7.1.1) — one CBOR can carry: its
common parameters are `Common.wf` (labels in CBOR's integer range, text
labels valid UTF-8, strings shorter than 2^64 bytes). The field is what makes
`P256Key.encode` total *and* right: a key whose `alg` is `.int (2 ^ 64)` —
which the encoder of before 2026-11-17 wrote as the integer 0 — has no
inhabitant. Every key the decoder returns has it
(`Common.ofEntries_wf`); a key written as a literal gets it by `decide`. -/
structure P256Key where
  common : Common := {}
  x : Coord
  y : Coord
  wf : common.wf = true := by decide
  deriving DecidableEq

/-- A key from its parts, if CBOR can carry them (`Common.wf`): the
constructor for parts known only at run time — a text label's UTF-8, say,
which `decide` cannot see through. -/
def P256Key.mk? (common : Common) (x y : Coord) : Option P256Key :=
  if h : common.wf = true then some { common, x, y, wf := h } else none

theorem P256Key.mk?_eq_some {common : Common} {x y : Coord} {k : P256Key} :
    P256Key.mk? common x y = some k ↔ k.common = common ∧ k.x = x ∧ k.y = y := by
  unfold P256Key.mk?
  split
  · constructor
    · rintro ⟨⟩; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨c, kx, ky, kw⟩ := k; rintro ⟨rfl, rfl, rfl⟩; rfl
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl - -; exact h k.wf

/-! ## Reading -/

def checkKty : Option Value → Except Error Unit
  | some (.uint 2) => .ok ()
  | some v => .error (.keyType v)
  | none => .error (.missing ktyL)

def checkCrv : Option Value → Except Error Unit
  | some (.uint 1) => .ok ()
  | some v => .error (.curve v)
  | none => .error (.missing crvL)

/-- A coordinate: a byte string of exactly 32 bytes. -/
def readCoord (l : Label) : Option Value → Except Error Coord
  | some (.bytes b) => if h : b.length = 32 then .ok ⟨b, h⟩ else .error (.coordinate l b.length)
  | some (.simple v) =>
    if l = yL ∧ (v = 20 ∨ v = 21) then .error .compressedPoint else .error (.badValue l)
  | some _ => .error (.badValue l)
  | none => .error (.missing l)

/-- The parameters, once the labels are known to be good. -/
def build (kvs : List (Value × Value)) : Except Error P256Key := do
  checkKty (find kvs ktyL)
  checkCrv (find kvs crvL)
  let x ← readCoord xL (find kvs xL)
  let y ← readCoord yL (find kvs yL)
  match h : Common.ofEntries kvs with
  | .ok common => pure { common, x, y, wf := Common.ofEntries_wf h }
  | .error e => .error e

/-- A COSE_Key, over the CBOR data model, as an EC2 public key on P-256. -/
def ofValue : Value → Except Error P256Key
  | .map kvs =>
    match kvs.find? (fun kv => (labelOf kv).isNone) with
    | some kv => .error (.badLabel kv.1)
    | none =>
      if !decide (kvs.map labelOf).Nodup then .error .duplicateLabel
      else if (kvs.map labelOf).contains (some dL) then .error .privateKey
      else
        match kvs.find? (fun kv => !(labelOf kv).all known) with
        | some kv => .error (.unknownLabel kv.1)
        | none => build kvs
  | _ => .error .notAMap

/-! ## What is accepted -/

/-- The parameters of a key, said declaratively.
`@[expose]`d: a specification — what `ofValue` accepts, stated; its body is its meaning. -/
@[expose] def Fields (kvs : List (Value × Value)) (k : P256Key) : Prop :=
  find kvs ktyL = some (.uint 2) ∧ find kvs crvL = some (.uint 1) ∧
    find kvs xL = some (.bytes k.x.1) ∧ find kvs yL = some (.bytes k.y.1) ∧
    Common.Accepts kvs k.common

/-- What `ofValue` accepts: a map whose labels are distinct and understood,
with the parameters `Fields` says.
`@[expose]`d: a specification — what `ofValue` accepts, stated; its body is its meaning. -/
@[expose] def Accepts (v : Value) (k : P256Key) : Prop :=
  ∃ kvs, v = .map kvs ∧ (kvs.map labelOf).Nodup ∧ (∀ kv ∈ kvs, (labelOf kv).any known = true) ∧
    Fields kvs k

theorem checkKty_iff (o : Option Value) : checkKty o = .ok () ↔ o = some (.uint 2) := by
  unfold checkKty; split <;> simp_all

theorem checkCrv_iff (o : Option Value) : checkCrv o = .ok () ↔ o = some (.uint 1) := by
  unfold checkCrv; split <;> simp_all

theorem readCoord_iff (l : Label) (o : Option Value) (c : Coord) :
    readCoord l o = .ok c ↔ o = some (.bytes c.1) := by
  unfold readCoord
  split
  · rename_i b
    split
    · rename_i h
      simp only [Except.ok.injEq, Option.some.injEq, Value.bytes.injEq]
      constructor
      · rintro rfl; rfl
      · intro e; subst e; rfl
    · rename_i h
      simp only [reduceCtorEq, Option.some.injEq, Value.bytes.injEq, false_iff]
      intro e; subst e; exact h c.2
  · split <;> simp
  · simp_all
  · simp

theorem build_iff (kvs : List (Value × Value)) (k : P256Key) : build kvs = .ok k ↔ Fields kvs k := by
  simp only [build, bind_eq_ok, pure, Except.pure, Fields]
  constructor
  · rintro ⟨_, h1, _, h2, x, h3, y, h4, h5⟩
    split at h5
    · rename_i c hc
      cases h5
      exact ⟨(checkKty_iff _).mp h1, (checkCrv_iff _).mp h2, (readCoord_iff _ _ _).mp h3,
        (readCoord_iff _ _ _).mp h4, (Common.ofEntries_iff _ _).mp hc⟩
    · cases h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(), (checkKty_iff _).mpr h1, (), (checkCrv_iff _).mpr h2, _, (readCoord_iff _ _ _).mpr h3,
      _, (readCoord_iff _ _ _).mpr h4, ?_⟩
    split
    · rename_i c hc
      rw [(Common.ofEntries_iff _ _).mpr h5] at hc
      cases hc; rfl
    · rename_i e he
      rw [(Common.ofEntries_iff _ _).mpr h5] at he
      cases he

/-- **The decoder is its specification.** `ofValue` accepts a value exactly
when `Accepts` holds, and returns the key `Accepts` describes. -/
theorem ofValue_iff (v : Value) (k : P256Key) : ofValue v = .ok k ↔ Accepts v k := by
  constructor
  · intro h
    cases v with
    | map kvs =>
      simp only [ofValue] at h
      split at h
      · cases h
      · rename_i hb
        split at h
        · cases h
        · rename_i hn
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i hu
              rw [List.find?_eq_none] at hb hu
              have hn' : (kvs.map labelOf).Nodup := by simpa using hn
              refine ⟨kvs, rfl, hn', ?_, (build_iff _ _).mp h⟩
              intro kv hkv
              have h1 := hb kv hkv
              have h2 := hu kv hkv
              simp only [Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
                Bool.not_true] at h1 h2
              cases e : labelOf kv with
              | none => exact absurd e h1
              | some l => simp_all
    | _ => simp [ofValue] at h
  · rintro ⟨kvs, rfl, hn, hk, hf⟩
    simp only [ofValue]
    have hb : kvs.find? (fun kv => (labelOf kv).isNone) = none := by
      rw [List.find?_eq_none]
      intro kv hkv
      have := hk kv hkv
      cases e : labelOf kv <;> simp_all
    have hd : (kvs.map labelOf).contains (some dL) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [List.contains_iff_mem, List.mem_map] at hc
      obtain ⟨kv, hkv, e⟩ := hc
      have := hk kv hkv
      rw [e] at this
      simp [known] at this
    have hu : kvs.find? (fun kv => !(labelOf kv).all known) = none := by
      rw [List.find?_eq_none]
      intro kv hkv
      have := hk kv hkv
      cases e : labelOf kv <;> simp_all
    simp only [hb, hn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, hu]
    exact (build_iff _ _).mpr hf

/-- Order does not matter: a permutation of an accepted key's entries is the
same key. -/
theorem ofValue_perm {kvs kvs' : List (Value × Value)} (hp : kvs.Perm kvs') {k : P256Key}
    (h : ofValue (.map kvs) = .ok k) : ofValue (.map kvs') = .ok k := by
  obtain ⟨_, he, hn, hk, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (ofValue_iff _ _).mp h
  cases he
  have hf := find_perm hp hn
  refine (ofValue_iff _ _).mpr ⟨kvs', rfl, (hp.map labelOf).nodup_iff.mp hn,
    fun kv hkv => hk kv (hp.mem_iff.mpr hkv), ?_⟩
  simp only [Fields, Common.Accepts, ← hf]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## What is refused (corollaries the matrices cite) -/

/-- An unknown label is refused, whatever else the key holds. -/
theorem ofValue_unknown {kvs : List (Value × Value)} {kv : Value × Value} {l : Label}
    (hkv : kv ∈ kvs) (hl : labelOf kv = some l) (hu : known l = false) (k : P256Key) :
    ofValue (.map kvs) ≠ .ok k := by
  intro h
  obtain ⟨_, he, _, hk, _⟩ := (ofValue_iff _ _).mp h
  cases he
  have := hk kv hkv
  simp [hl, hu] at this

/-- A key with private-key material (`d`, −4) is refused. -/
theorem ofValue_private {kvs : List (Value × Value)} {kv : Value × Value}
    (hkv : kv ∈ kvs) (hl : labelOf kv = some dL) (k : P256Key) : ofValue (.map kvs) ≠ .ok k :=
  ofValue_unknown hkv hl (by decide) k

/-- A label twice is refused (RFC 9052 §9). -/
theorem ofValue_duplicate {kvs : List (Value × Value)} (hd : ¬ (kvs.map labelOf).Nodup)
    (k : P256Key) : ofValue (.map kvs) ≠ .ok k := by
  intro h
  obtain ⟨_, he, hn, _⟩ := (ofValue_iff _ _).mp h
  cases he
  exact hd hn

/-- An accepted key has `kty` EC2 and `crv` P-256 (RFC 9052 §7.1's "MUST be
present"; RFC 9053 §7.1's consistency check, Table 18). -/
theorem ofValue_kty_crv {kvs : List (Value × Value)} {k : P256Key} (h : ofValue (.map kvs) = .ok k) :
    find kvs ktyL = some (.uint (KeyType.ec2.id.toNat)) ∧
      find kvs crvL = some (.uint (Curve.p256.id.toNat)) ∧ Curve.p256.keyType = .ec2 := by
  obtain ⟨_, he, _, _, h1, h2, _⟩ := (ofValue_iff _ _).mp h
  cases he
  exact ⟨h1, h2, rfl⟩

/-- An accepted key's coordinates are the bytes the map holds, 32 of each:
nothing is padded, trimmed or re-encoded (RFC 9053 §7.1.1, "Leading-zero
octets MUST be preserved"). -/
theorem ofValue_coords {kvs : List (Value × Value)} {k : P256Key} (h : ofValue (.map kvs) = .ok k) :
    find kvs xL = some (.bytes k.x.1) ∧ find kvs yL = some (.bytes k.y.1) ∧
      k.x.1.length = 32 ∧ k.y.1.length = 32 := by
  obtain ⟨_, he, _, _, _, _, h3, h4, _⟩ := (ofValue_iff _ _).mp h
  cases he
  exact ⟨h3, h4, k.x.2, k.y.2⟩

/-! ## Writing -/

/-- The key's entries, in label order: `kty`, the common parameters, `crv`,
`x`, `y` (1, 2, 3, 4, 5, −1, −2, −3 — bytewise and CTAP2 order alike). -/
def P256Key.entries (k : P256Key) : List (Value × Value) :=
  entry ktyL (some (.uint 2)) ++ k.common.toEntries ++
    (entry crvL (some (.uint 1)) ++ entry xL (some (.bytes k.x.1)) ++ entry yL (some (.bytes k.y.1)))

/-- The key as a CBOR data item. -/
def P256Key.toValue (k : P256Key) : Value := .map k.entries

/-- The labels an entry list carries, one per present entry. -/
def labelsOpt {α : Type} (l : Label) (o : Option α) : List Label := (o.map fun _ => l).toList

theorem map_labelOf_entry (l : Label) (o : Option Value) :
    (entry l o).map labelOf = (labelsOpt l o).map some := by
  cases o <;> simp [entry, labelsOpt, labelOf, Label.ofValue?_toValue]

theorem map_fst_entry (l : Label) (o : Option Value) :
    (entry l o).map Prod.fst = (labelsOpt l o).map Label.toValue := by
  cases o <;> simp [entry, labelsOpt]

/-- The labels a key's entries carry. -/
def P256Key.labels (k : P256Key) : List Label :=
  [ktyL] ++ (labelsOpt kidL (k.common.kid.map Value.bytes) ++
    labelsOpt algL (k.common.alg.map Label.toValue) ++
    labelsOpt keyOpsL (opsValue k.common.keyOps) ++ labelsOpt baseIVL (k.common.baseIV.map Value.bytes)) ++
    ([crvL] ++ [xL] ++ [yL])

/-- Every label a P-256 public key can carry, in order.
`@[expose]`d: registry data — the same label set, as a list. -/
@[expose] def allLabels : List Label := [ktyL, kidL, algL, keyOpsL, baseIVL, crvL, xL, yL]

theorem labelsOpt_sublist {α : Type} (l : Label) (o : Option α) : List.Sublist (labelsOpt l o) [l] := by
  cases o <;> simp [labelsOpt]

theorem labels_sublist (k : P256Key) : List.Sublist k.labels allLabels := by
  simp only [P256Key.labels, allLabels]
  have h := ((((labelsOpt_sublist kidL (k.common.kid.map Value.bytes)).append
    (labelsOpt_sublist algL (k.common.alg.map Label.toValue))).append
    (labelsOpt_sublist keyOpsL (opsValue k.common.keyOps))).append
    (labelsOpt_sublist baseIVL (k.common.baseIV.map Value.bytes)))
  exact ((List.Sublist.refl [ktyL]).append h).append (List.Sublist.refl _)

theorem map_labelOf_entries (k : P256Key) : k.entries.map labelOf = k.labels.map some := by
  simp only [P256Key.entries, P256Key.labels, Common.toEntries, List.map_append, map_labelOf_entry]
  rfl

theorem map_fst_entries (k : P256Key) : k.entries.map Prod.fst = k.labels.map Label.toValue := by
  simp only [P256Key.entries, P256Key.labels, Common.toEntries, List.map_append, map_fst_entry]
  rfl

theorem find_entry (l l' : Label) (o : Option Value) :
    find (entry l' o) l = if l' = l then o else none := by
  cases o <;> by_cases h : l' = l <;> simp [entry, find_cons, find_nil, labelOf,
    Label.ofValue?_toValue, h]

theorem allLabels_known : ∀ l ∈ allLabels, known l = true := by decide

theorem allLabels_wf : ∀ l ∈ allLabels, l.wf = true := by decide

/-- A key's own entries are what it is. -/
theorem accepts_toValue (k : P256Key) : Accepts k.toValue k := by
  refine ⟨k.entries, rfl, ?_, ?_, ?_⟩
  · rw [map_labelOf_entries]
    exact ((labels_sublist k).map some).nodup (by decide)
  · intro kv hkv
    have hm : labelOf kv ∈ k.entries.map labelOf := List.mem_map_of_mem hkv
    rw [map_labelOf_entries, List.mem_map] at hm
    obtain ⟨l, hl, e⟩ := hm
    rw [← e]
    simpa using allLabels_known l ((labels_sublist k).subset hl)
  · simp only [Fields, Common.Accepts, P256Key.entries, Common.toEntries, find_append, find_entry]
    obtain ⟨⟨kid, alg, ops, iv⟩, x, y, hw⟩ := k
    simp only [reduceCtorEq, Label.int.injEq, ↓reduceIte, Option.or_none, Option.none_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw⟩ <;> first | rfl | decide | simp

/-- Encoding then reading gives the key back, at the data-model level. -/
theorem ofValue_toValue (k : P256Key) : ofValue k.toValue = .ok k :=
  (ofValue_iff _ _).mpr (accepts_toValue k)

/-! ## The round trip through bytes -/

/-- The values a key's entries hold. -/
inductive Param : Value → Prop where
  | uint (n : Nat) (h : n < 2 ^ 64) : Param (.uint n)
  | bytes (b : List UInt8) (h : b.length < 2 ^ 64) : Param (.bytes b)
  | label (l : Label) (h : l.wf = true) : Param l.toValue
  | ops (ls : List Label) (hl : ls.length < 2 ^ 64) (h : ls.all Label.wf = true) :
      Param (.array (ls.map Label.toValue))

theorem mem_entry {l : Label} {o : Option Value} {kv : Value × Value} (h : kv ∈ entry l o) :
    ∃ v, o = some v ∧ kv = (l.toValue, v) := by
  cases o <;> simp_all [entry]

theorem params (k : P256Key) : ∀ kv ∈ k.entries, Param kv.2 := by
  obtain ⟨⟨kid, alg, ops, iv⟩, ⟨x, hx⟩, ⟨y, hy⟩, hw⟩ := k
  simp only [Common.wf, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨hkid, halg⟩, hol⟩, hops⟩, hiv⟩ := hw
  intro kv hkv
  simp only [P256Key.entries, Common.toEntries, List.mem_append, or_assoc] at hkv
  rcases hkv with h | h | h | h | h | h | h | h <;> obtain ⟨v, hv, rfl⟩ := mem_entry h
  · cases hv; exact .uint 2 (by decide)
  · cases kid <;> simp at hv; subst hv; exact .bytes _ (hkid _ rfl)
  · cases alg <;> simp at hv; subst hv; exact .label _ (halg _ rfl)
  · cases ops with
    | nil => simp [opsValue] at hv
    | cons o os => simp only [opsValue, Option.some.injEq] at hv; subst hv; exact .ops _ hol hops
  · cases iv <;> simp at hv; subst hv; exact .bytes _ (hiv _ rfl)
  · cases hv; exact .uint 1 (by decide)
  · cases hv; exact .bytes _ (by simp [hx])
  · cases hv; exact .bytes _ (by simp [hy])

theorem keysDistinctList_eq (xs : List Value) : Value.keysDistinctList xs = xs.all Value.keysDistinct := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Value.keysDistinctList, ih]

theorem keysDistinctPairs_eq (kvs : List (Value × Value)) :
    Value.keysDistinctPairs kvs = kvs.all (fun kv => kv.1.keysDistinct && kv.2.keysDistinct) := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨a, b⟩ := kv; simp [Value.keysDistinctPairs, ih, Bool.and_assoc]

theorem Param.encodable {v : Value} (h : Param v) : v.encodable = true := by
  cases h with
  | uint n h => simpa [Value.encodable] using h
  | bytes b h => simpa [Value.encodable] using h
  | label l h => exact Label.toValue_encodable h
  | ops ls hl h =>
    simp only [Value.encodable, List.length_map, hl, decide_true, Bool.true_and,
      Value.encodableList_eq, List.all_map, List.all_eq_true] at h ⊢
    exact fun l hl' => Label.toValue_encodable (h l hl')

theorem Param.ctap2Ok {v : Value} (h : Param v) : v.ctap2Ok = true := by
  cases h with
  | uint n h => rfl
  | bytes b h => rfl
  | label l h => exact Label.toValue_ctap2Ok h
  | ops ls hl h =>
    simp only [Value.ctap2Ok, Value.ctap2OkList_eq, List.all_map, List.all_eq_true] at h ⊢
    exact fun l hl' => Label.toValue_ctap2Ok (h l hl')

theorem Param.keysDistinct {v : Value} (h : Param v) : v.keysDistinct = true := by
  cases h with
  | uint n h => rfl
  | bytes b h => rfl
  | label l h => exact Label.toValue_keysDistinct l
  | ops ls hl h =>
    simp only [Value.keysDistinct, keysDistinctList_eq, List.all_map, List.all_eq_true]
    exact fun l _ => Label.toValue_keysDistinct l

theorem Param.toDet_value {v : Value} (h : Param v) : v.toDet.value = v := by
  cases h with
  | uint n h => simp [Value.toDet_uint, Item.value]
  | bytes b h => simp [Value.toDet_bytes, Item.value]
  | label l h => exact Label.toDet_value l
  | ops ls hl h =>
    simp only [Value.toDet_array, Item.value, Item.valueList_eq, List.map_map]
    congr 1
    exact List.map_congr_left (fun l _ => Label.toDet_value l)

theorem Param.depth {v : Value} (h : Param v) : Rfc8949.depth v.toDet ≤ 1 := by
  cases h with
  | uint n h => simp [Value.toDet_uint, Rfc8949.depth]
  | bytes b h => simp [Value.toDet_bytes, Rfc8949.depth]
  | label l h => simp [depth_toDet_scalar (Label.toValue_scalar l)]
  | ops ls hl h =>
    simp only [Value.toDet_array, Rfc8949.depth]
    rw [← Value.toDetList_eq]
    have : depthList (Value.toDetList (ls.map Label.toValue)) ≤ 0 := by
      rw [depthList_le, Value.toDetList_eq]
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
      simp [depth_toDet_scalar (Label.toValue_scalar l)]
    omega

theorem key_scalar (k : P256Key) : ∀ kv ∈ k.entries, kv.1.scalar = true ∧ kv.1.ctap2Ok = true ∧
    kv.1.encodable = true ∧ kv.1.keysDistinct = true ∧ kv.1.toDet.value = kv.1 := by
  intro kv hkv
  have hm : kv.1 ∈ k.entries.map Prod.fst := List.mem_map_of_mem hkv
  rw [map_fst_entries, List.mem_map] at hm
  obtain ⟨l, hl, e⟩ := hm
  rw [← e]
  have hw : l.wf = true := allLabels_wf l ((labels_sublist k).subset hl)
  exact ⟨Label.toValue_scalar l, Label.toValue_ctap2Ok hw, Label.toValue_encodable hw,
    Label.toValue_keysDistinct l, Label.toDet_value l⟩

theorem toValue_encodable (k : P256Key) : k.toValue.encodable = true := by
  have hl : k.entries.length < 2 ^ 64 := by
    have := (labels_sublist k).length_le
    have e := congrArg List.length (map_fst_entries k)
    simp only [List.length_map] at e
    simp only [allLabels, List.length_cons, List.length_nil] at this
    omega
  simp only [P256Key.toValue, Value.encodable, hl, decide_true, Bool.true_and,
    Value.encodablePairs_eq, List.all_eq_true, Bool.and_eq_true]
  exact fun kv hkv => ⟨(key_scalar k kv hkv).2.2.1, (params k kv hkv).encodable⟩

/-- The key as a data item CBOR can carry — always: the type carries `wf`. -/
def P256Key.toEncodable (k : P256Key) : EncodableValue := ⟨k.toValue, toValue_encodable k⟩

/-- The key's bytes: its deterministic encoding, which is also CTAP2's
canonical encoding (`decodeCtap2_encode`). Total, and right on every key:
there is no `P256Key` it cannot encode (`P256Key.wf`). -/
def P256Key.encode (k : P256Key) : List UInt8 := k.toEncodable.encodeDet

theorem toValue_ctap2Ok (k : P256Key) : k.toValue.ctap2Ok = true := by
  simp only [P256Key.toValue, Value.ctap2Ok, Value.ctap2OkPairs_eq, List.all_eq_true,
    Bool.and_eq_true]
  exact fun kv hkv => ⟨⟨(key_scalar k kv hkv).1, (key_scalar k kv hkv).2.1⟩,
    (params k kv hkv).ctap2Ok⟩

theorem toValue_keysDistinct (k : P256Key) : k.toValue.keysDistinct = true := by
  simp only [P256Key.toValue, Value.keysDistinct, Bool.and_eq_true, decide_eq_true_eq,
    keysDistinctPairs_eq, List.all_eq_true]
  refine ⟨?_, fun kv hkv => by
    simp [(key_scalar k kv hkv).2.2.2.1, (params k kv hkv).keysDistinct]⟩
  have e : (Value.toDetPairs k.entries).map keyBytes =
      (k.labels.map Label.toValue).map fun v => encode v.toDet := by
    rw [← map_fst_entries, Value.toDetPairs_eq]
    simp [List.map_map, keyBytes, Function.comp_def]
  rw [e, List.map_map]
  -- The labels are distinct (decided over `Label`, on the closed `allLabels`)
  -- and the deterministic encoding is injective on them, each a scalar CBOR
  -- can carry (`encodeDet_inj_scalar`): no evaluation of the encoder.
  refine ((labels_sublist k).map _).nodup ?_
  rw [List.Nodup, List.pairwise_map]
  refine (show allLabels.Nodup by decide).imp_of_mem fun ha hb hne hab => hne ?_
  have := encodeDet_inj_scalar (a := ⟨_, Label.toValue_encodable (allLabels_wf _ ha)⟩)
    (b := ⟨_, Label.toValue_encodable (allLabels_wf _ hb)⟩) (Label.toValue_scalar _)
    (Label.toValue_scalar _) hab
  exact Label.toValue_inj.mp (congrArg EncodableValue.value this)

theorem toValue_depth (k : P256Key) : depth k.toValue.toDet ≤ 4 := by
  simp only [P256Key.toValue, Value.toDet_map, depth]
  rw [← Value.toDetPairs_eq]
  have : depthPairs (sortPairs (Value.toDetPairs k.entries)) ≤ 3 := by
    rw [depthPairs_le]
    intro kv hkv
    obtain ⟨a, b, hab, rfl⟩ := mem_toDetPairs hkv
    have ha := depth_toDet_scalar (key_scalar k _ hab).1
    have hb := (params k _ hab).depth
    simp only at ha hb ⊢
    omega
  omega

/-- The deterministic item of a key denotes a permutation of its entries,
which is the key. -/
theorem ofValue_toDet (k : P256Key) : ofValue k.toValue.toDet.value = .ok k := by
  simp only [P256Key.toValue, Value.toDet_map, Item.value, Item.valuePairs_eq]
  rw [← Value.toDetPairs_eq]
  apply ofValue_perm _ (ofValue_toValue k)
  have hid : (Value.toDetPairs k.entries).map (fun kv => (kv.1.value, kv.2.value)) = k.entries := by
    rw [Value.toDetPairs_eq, List.map_map]
    conv => rhs; rw [← List.map_id k.entries]
    apply List.map_congr_left
    intro kv hkv
    simp [(key_scalar k kv hkv).2.2.2.2, (params k kv hkv).toDet_value]
  have hp := ((sortPairs_perm (Value.toDetPairs k.entries)).map
    (fun kv : Item × Item => (kv.1.value, kv.2.value))).symm
  rw [hid] at hp
  exact hp

/-! ## Entry points -/

/-- WebAuthn's reader (WebAuthn L3 §2.4): CTAP2-canonical, valid CBOR (at most
four levels deep), then `ofValue`. -/
def decodeCtap2 (bs : List UInt8) : Except Error P256Key :=
  match Ctap2.decode bs with
  | .ok x => ofValue x.value
  | .error e => .error (.cbor e)

/-- RFC 8949 §4.2.1 deterministic, valid CBOR, then `ofValue`. -/
def decodeDet (bs : List UInt8) : Except Error P256Key :=
  match decodeDetValid 4 bs with
  | .ok x => ofValue x.value
  | .error e => .error (.cbor e)

/-- Any valid CBOR (RFC 9052 makes no encoding demand on a COSE_Key: its §9
restriction is on the `Sig_structure`, `Enc_structure` and `MAC_structure`),
at most four levels deep, then `ofValue`. -/
def decode (bs : List UInt8) : Except Error P256Key :=
  match decodeValid 4 bs with
  | .ok x => ofValue x.value
  | .error e => .error (.cbor e)

/-- **Round trip, CTAP2.** WebAuthn's reader reads back what `encode` wrote —
every key: `P256Key.wf` is the type's, not a hypothesis. -/
theorem decodeCtap2_encode (k : P256Key) : decodeCtap2 k.encode = .ok k := by
  simp only [decodeCtap2, P256Key.encode,
    Ctap2.decode_encodeDet k.toEncodable (toValue_keysDistinct k) (toValue_ctap2Ok k)
      (toValue_depth k)]
  exact ofValue_toDet k

/-- **Round trip, deterministic.** -/
theorem decodeDet_encode (k : P256Key) : decodeDet k.encode = .ok k := by
  have h : decodeDetValid 4 k.encode = .ok k.toValue.toDet :=
    (decodeDetValid_iff _ _ _).mpr ⟨toDet_shaped _ (toValue_encodable k),
      toDet_deterministic _ (toValue_keysDistinct k),
      toDet_valid _ (toValue_keysDistinct k) (toValue_ctap2Ok k), toValue_depth k, rfl⟩
  simp only [decodeDet, h]
  exact ofValue_toDet k

/-- **Round trip, any valid CBOR.** -/
theorem decode_encode (k : P256Key) : decode k.encode = .ok k := by
  have h : decodeValid 4 k.encode = .ok k.toValue.toDet :=
    (decodeValid_iff _ _ _).mpr ⟨toDet_shaped _ (toValue_encodable k),
      toDet_valid _ (toValue_keysDistinct k) (toValue_ctap2Ok k), toValue_depth k, rfl⟩
  simp only [decode, h]
  exact ofValue_toDet k

end Cose.Ec2
