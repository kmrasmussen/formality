-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8949

/-!
# `Cose.Rfc9052.Key` — RFC 9052 §1.5 labels and §7 COSE_Key common parameters

> In COSE, we use text strings, negative integers, and unsigned integers as
> map keys. … we use the term "label" for this usage as a map key. In a CBOR
> map defined by this specification, the presence a label that is neither a
> text string nor an integer is an error. (§1.5)

> A COSE Key structure is built on a CBOR map. … The element "kty" is a
> required element in a COSE_Key map. (§7)

This module is the part of a COSE_Key that does not depend on the key type:

* `Label` — §1.5's `label = int / tstr`, read from the CBOR data model
  (`Rfc8949.Value`, so a label's meaning does not depend on how wide its head
  was) by `Label.ofValue?`, which is a bijection onto `Label.toValue`'s image
  (`Label.ofValue?_eq_some`);
* `find` — the value at a label, and `find_perm`: with distinct labels (§9),
  a map's entry order changes nothing (RFC 8949 §5.6-3's "a CBOR-based
  protocol MUST NOT specify that changing the key/value pair order in a map
  changes the semantics", kept by this protocol layer);
* `Common` — Table 4's common parameters other than `kty` (`kid` 2, `alg` 3,
  `key_ops` 4, `Base IV` 5), read by `Common.ofEntries`, which is exactly
  `Common.Accepts` (`Common.ofEntries_iff`), and written by
  `Common.toEntries`.

`kty` itself is read by the key type's decoder (`Cose.Rfc9053.Ec2`): what a
`kty` value admits is the key type's business.

What this module does not have: COSE_KeySet (§7's array of keys) and every
message structure (§2–§6). WebAuthn carries one COSE_Key and no COSE message,
and this package is scoped to what WebAuthn needs.
-/

public section

namespace Cose

open Rfc8949

/-- A label (§1.5): an integer or a text string (its UTF-8 bytes). -/
inductive Label where
  | int (i : Int)
  | text (b : List UInt8)
  deriving DecidableEq, Repr, Inhabited

namespace Label

/-- The label a data item is, if it is one: major types 0, 1 and 3. -/
def ofValue? : Value → Option Label
  | .uint n => some (.int n)
  | .nint n => some (.int (-1 - (n : Int)))
  | .text b => some (.text b)
  | _ => none

/-- The data item a label is. -/
def toValue : Label → Value
  | .int i => Value.int i
  | .text b => .text b

/-- `ofValue?` reads exactly what `toValue` writes. -/
theorem ofValue?_eq_some {v : Value} {l : Label} : ofValue? v = some l ↔ v = l.toValue := by
  cases v <;> cases l <;> simp [ofValue?, toValue, Value.int] <;> (try split) <;> simp_all <;> omega

theorem ofValue?_toValue (l : Label) : ofValue? l.toValue = some l := ofValue?_eq_some.mpr rfl

@[simp] theorem toValue_inj {a b : Label} : a.toValue = b.toValue ↔ a = b := by
  constructor
  · intro h; have := congrArg ofValue? h; simpa [ofValue?_toValue] using this
  · rintro rfl; rfl

@[simp] theorem map_toValue_inj {a b : List Label} :
    a.map toValue = b.map toValue ↔ a = b :=
  List.map_inj_right (fun _ _ h => toValue_inj.mp h)

/-- A label CBOR can carry and CTAP2 accepts: an integer in −2^64 … 2^64 − 1,
a text string shorter than 2^64 bytes and valid UTF-8 (RFC 8949 §3.1, §5.3.1).
`@[expose]`d: a specification — part of `Ec2.P256Key.wf`, which a client
building a key discharges (`by decide` on integer labels); its body is its
meaning. -/
@[expose] def wf : Label → Bool
  | .int i => decide (-(2 ^ 64 : Int) ≤ i ∧ i < 2 ^ 64)
  | .text b => decide (b.length < 2 ^ 64) && utf8 b

theorem toValue_scalar (l : Label) : l.toValue.scalar = true := by
  cases l <;> simp [toValue, Value.int] <;> (try split) <;> simp [Value.scalar]

theorem toValue_encodable {l : Label} (h : l.wf = true) : l.toValue.encodable = true := by
  cases l with
  | int i =>
    simp only [wf, decide_eq_true_eq] at h
    simp only [toValue, Value.int]
    split <;> simp [Value.encodable] <;> omega
  | text b =>
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [toValue, Value.encodable, h.1]

theorem toValue_ctap2Ok {l : Label} (h : l.wf = true) : l.toValue.ctap2Ok = true := by
  cases l with
  | int i => simp only [toValue, Value.int]; split <;> simp [Value.ctap2Ok]
  | text b =>
    simp only [wf, Bool.and_eq_true] at h
    simp [toValue, Value.ctap2Ok, h.2]

theorem toValue_keysDistinct (l : Label) : l.toValue.keysDistinct = true := by
  cases l <;> simp [toValue, Value.int] <;> (try split) <;> simp [Value.keysDistinct]

theorem toDet_value (l : Label) : l.toValue.toDet.value = l.toValue :=
  toDet_value_scalar _ (toValue_scalar l)

end Label

/-- Why a byte string is not the COSE_Key this library reads. -/
inductive Error where
  /-- The bytes are not the CBOR the entry point requires (well-formed, valid,
  and — for `decodeCtap2` / `decodeDet` — CTAP2-canonical / deterministic). -/
  | cbor (e : Rfc8949.Error)
  /-- A COSE_Key is a CBOR map (§7). -/
  | notAMap
  /-- A map key that is neither an integer nor a text string (§1.5: "an
  error"; we take its first option, "fail processing"). -/
  | badLabel (key : Value)
  /-- A label twice in one map (§9: "Applications MUST NOT parse and process
  messages with the same label used twice as a key in a single map"). -/
  | duplicateLabel
  /-- A required parameter is absent (`kty`, §7; `crv`, `x`, `y`, RFC 9053
  §7.1.1). -/
  | missing (l : Label)
  /-- A parameter whose value has the wrong CBOR type for its label. -/
  | badValue (l : Label)
  /-- `key_ops` present and empty: Table 4 says `[+ (tstr/int)]`, at least one. -/
  | emptyKeyOps
  /-- `kty` is not the key type this decoder reads. -/
  | keyType (v : Value)
  /-- `crv` is not the curve this decoder reads. -/
  | curve (v : Value)
  /-- A coordinate that is not exactly the curve's size (RFC 9053 §7.1.1:
  "Leading-zero octets MUST be preserved"). -/
  | coordinate (l : Label) (length : Nat)
  /-- `y` as a sign bit (RFC 9053 §7.1.1's compressed point): decompressing is
  an elliptic-curve operation, refused here (`Cose.Rfc9053.Ec2`, "Not here,
  deliberately"). -/
  | compressedPoint
  /-- Private-key material in a public key (RFC 9053 §7.1.1's `d`). -/
  | privateKey
  /-- A label this decoder does not understand — refused, not ignored: the
  declared strengthening `cose-unknown-labels` (README.md, "Declared
  strengthenings"). -/
  | unknownLabel (key : Value)
  deriving DecidableEq

/-! ## Finding a label -/

/-- An entry's label, if its key is one. -/
def labelOf (kv : Value × Value) : Option Label := Label.ofValue? kv.1

/-- The value at label `l`: the first entry whose key is `l`. -/
def find (kvs : List (Value × Value)) (l : Label) : Option Value :=
  (kvs.find? (fun kv => labelOf kv == some l)).map Prod.snd

theorem find_nil (l : Label) : find [] l = none := (rfl)

theorem find_cons (kv : Value × Value) (kvs : List (Value × Value)) (l : Label) :
    find (kv :: kvs) l = if labelOf kv = some l then some kv.2 else find kvs l := by
  simp only [find, List.find?_cons]
  by_cases h : labelOf kv = some l
  · simp [h]
  · have : (labelOf kv == some l) = false := by simpa using h
    simp [this, h]

theorem find_append (a b : List (Value × Value)) (l : Label) :
    find (a ++ b) l = (find a l).or (find b l) := by
  induction a with
  | nil => simp [find_nil]
  | cons kv a ih =>
    rw [List.cons_append, find_cons, find_cons, ih]
    split <;> simp

/-- A list of distinct elements all equal to one value has at most one element. -/
theorem length_le_one_of_nodup {α : Type} {a : α} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, x = a) → xs.length ≤ 1
  | [], _, _ | [_], _, _ => by simp
  | x :: y :: _, hn, h => by
    have hx := h x (by simp)
    have hy := h y (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact absurd (hx.trans hy.symm) hn.1.1

/-- **Order does not matter.** With distinct labels (§9), the value at every
label is the same in every order of a map's entries (RFC 8949 §5.6). -/
theorem find_perm {kvs kvs' : List (Value × Value)} (hp : kvs.Perm kvs')
    (hn : (kvs.map labelOf).Nodup) (l : Label) : find kvs l = find kvs' l := by
  let p : Value × Value → Bool := fun kv => labelOf kv == some l
  have hle : ∀ xs : List (Value × Value), (xs.map labelOf).Nodup → (xs.filter p).length ≤ 1 := by
    intro xs hx
    have hs : ((xs.filter p).map labelOf).Nodup := ((List.filter_sublist).map _).nodup hx
    have := length_le_one_of_nodup (a := some l) hs (by
      intro o ho
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ho
      simpa [p] using (List.mem_filter.mp hkv).2)
    simpa using this
  have hf : (kvs.filter p).Perm (kvs'.filter p) := hp.filter p
  have h1 := hle kvs hn
  have h2 := hle kvs' ((hp.map labelOf).nodup_iff.mp hn)
  have heq : kvs.filter p = kvs'.filter p := by
    rcases hl : kvs.filter p with _ | ⟨x, _ | ⟨y, t⟩⟩
    · rw [hl] at hf; exact List.Perm.nil_eq hf
    · rw [hl] at hf; exact List.singleton_perm.mp hf
    · rw [hl] at h1; simp at h1
  simp only [find, ← List.head?_filter]
  show ((kvs.filter p).head?).map Prod.snd = ((kvs'.filter p).head?).map Prod.snd
  rw [heq]

/-! ## The common parameters (Table 4) -/

/-- Table 4's labels. -/
abbrev ktyL : Label := .int 1
abbrev kidL : Label := .int 2
abbrev algL : Label := .int 3
abbrev keyOpsL : Label := .int 4
abbrev baseIVL : Label := .int 5

/-- Table 5's `verify` and `sign`. -/
abbrev KeyOp.sign : Label := .int 1
abbrev KeyOp.verify : Label := .int 2

/-- The common parameters other than `kty`. `keyOps = []` means `key_ops` is
absent: Table 4 types a present `key_ops` as `[+ (tstr/int)]`, never empty,
so the empty list is free to mean "no restriction stated" and the type has no
state for "present and empty". -/
structure Common where
  kid : Option (List UInt8) := none
  alg : Option Label := none
  keyOps : List Label := []
  baseIV : Option (List UInt8) := none
  deriving DecidableEq, Repr, Inhabited

/-- What CBOR can carry and CTAP2 accepts (`Label.wf`; strings shorter than
2^64 bytes). Every common parameter decoded from bytes has it, and the
readers below refuse what lacks it (`Common.ofEntries_wf`), so a
`Ec2.P256Key` — which carries it — is always encodable.
`@[expose]`d: a specification — the type of `Ec2.P256Key.wf`, which a client
building a key discharges; its body is its meaning. -/
@[expose] def Common.wf (c : Common) : Bool :=
  c.kid.all (fun b => decide (b.length < 2 ^ 64)) && c.alg.all Label.wf &&
    decide (c.keyOps.length < 2 ^ 64) && c.keyOps.all Label.wf &&
    c.baseIV.all (fun b => decide (b.length < 2 ^ 64))

/-- A byte-string parameter, shorter than 2^64 bytes (RFC 8949 §3.1: no
longer one has a head; a decoded one never is). -/
def readBytes (l : Label) : Option Value → Except Error (Option (List UInt8))
  | none => .ok none
  | some (.bytes b) => if b.length < 2 ^ 64 then .ok (some b) else .error (.badValue l)
  | some _ => .error (.badValue l)

/-- A `tstr / int` parameter: a label CBOR can carry, whose text is valid
UTF-8 (`Label.wf`). A `Value` built by hand can hold a text
string of invalid UTF-8 or an integer of 2^64, which no decoder returns and
no encoder can write back; the reader refuses it rather than letting it into
a key. -/
def readLabel (l : Label) : Option Value → Except Error (Option Label)
  | none => .ok none
  | some v =>
    match Label.ofValue? v with
    | some x => if x.wf then .ok (some x) else .error (.badValue l)
    | none => .error (.badValue l)

/-- A list of labels, if every item is one. -/
def labelsOf : List Value → Option (List Label)
  | [] => some []
  | v :: vs =>
    match Label.ofValue? v, labelsOf vs with
    | some l, some ls => some (l :: ls)
    | _, _ => none

/-- `key_ops`'s value as a data item: absent for `[]`. -/
def opsValue : List Label → Option Value
  | [] => none
  | o :: os => some (.array ((o :: os).map Label.toValue))

/-- `key_ops` can be carried: fewer than 2^64 labels, each `Label.wf`.
`@[expose]`d: a specification — `readOps_iff`'s statement; its body is its meaning. -/
@[expose] def opsWf (ls : List Label) : Bool := decide (ls.length < 2 ^ 64) && ls.all Label.wf

/-- `key_ops`: `[+ (tstr/int)]`, each label one CBOR can carry (`opsWf`). -/
def readOps : Option Value → Except Error (List Label)
  | none => .ok []
  | some (.array []) => .error .emptyKeyOps
  | some (.array (x :: xs)) =>
    match labelsOf (x :: xs) with
    | some ls => if opsWf ls then .ok ls else .error (.badValue keyOpsL)
    | none => .error (.badValue keyOpsL)
  | some _ => .error (.badValue keyOpsL)

/-- The common parameters of a map's entries. -/
def Common.ofEntries (kvs : List (Value × Value)) : Except Error Common := do
  let kid ← readBytes kidL (find kvs kidL)
  let alg ← readLabel algL (find kvs algL)
  let keyOps ← readOps (find kvs keyOpsL)
  let baseIV ← readBytes baseIVL (find kvs baseIVL)
  pure { kid, alg, keyOps, baseIV }

/-- What `Common.ofEntries` accepts, said declaratively: the parameters
the entries hold, and only ones CBOR can carry (`Common.wf`).
`@[expose]`d: a specification — what `Common.ofEntries` accepts, stated; its body is its meaning. -/
@[expose] def Common.Accepts (kvs : List (Value × Value)) (c : Common) : Prop :=
  find kvs kidL = c.kid.map .bytes ∧ find kvs algL = c.alg.map Label.toValue ∧
    find kvs keyOpsL = opsValue c.keyOps ∧ find kvs baseIVL = c.baseIV.map .bytes ∧
    c.wf = true

theorem bind_eq_ok {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem readBytes_iff (l : Label) (o : Option Value) (r : Option (List UInt8)) :
    readBytes l o = .ok r ↔
      o = r.map .bytes ∧ r.all (fun b => decide (b.length < 2 ^ 64)) = true := by
  rcases o with _ | v
  · cases r <;> simp [readBytes]
  · cases v with
    | bytes b =>
      simp only [readBytes]
      split <;> cases r <;> simp_all [eq_comm] <;> rintro rfl <;> omega
    | _ => cases r <;> simp [readBytes]

theorem readLabel_iff (l : Label) (o : Option Value) (r : Option Label) :
    readLabel l o = .ok r ↔ o = r.map Label.toValue ∧ r.all Label.wf = true := by
  rcases o with _ | v
  · cases r <;> simp [readLabel]
  · simp only [readLabel]
    cases h : Label.ofValue? v with
    | none => cases r <;> simp <;> (rintro rfl; simp [Label.ofValue?_toValue] at h)
    | some x =>
      rw [Label.ofValue?_eq_some] at h; subst h
      cases r with
      | none => cases hw : x.wf <;> simp [hw]
      | some y =>
        by_cases hxy : x = y
        · subst hxy; cases hw : x.wf <;> simp [hw]
        · cases hw : x.wf <;> simp [hw, hxy]

theorem labelsOf_iff : ∀ (xs : List Value) (ls : List Label),
    labelsOf xs = some ls ↔ xs = ls.map Label.toValue
  | [], ls => by cases ls <;> simp [labelsOf]
  | v :: vs, [] => by simp only [labelsOf]; split <;> simp
  | v :: vs, l :: ls => by
    simp only [labelsOf, List.map_cons, List.cons.injEq]
    rw [← labelsOf_iff vs ls, ← Label.ofValue?_eq_some]
    split <;> simp_all

theorem readOps_iff (o : Option Value) (ops : List Label) :
    readOps o = .ok ops ↔ o = opsValue ops ∧ opsWf ops = true := by
  rcases o with _ | v
  · cases ops <;> simp [readOps, opsValue, opsWf]
  · cases v with
    | array xs =>
      cases xs with
      | nil => cases ops <;> simp [readOps, opsValue]
      | cons x xs =>
        cases h : labelsOf (x :: xs) with
        | some ls =>
          have he := (labelsOf_iff _ _).mp h
          simp only [readOps, h]
          cases ls with
          | nil => simp at he
          | cons l ls' =>
            rw [he]
            cases ops with
            | nil => split <;> simp [opsValue]
            | cons o os =>
              simp only [opsValue, Option.some.injEq, Value.array.injEq, Label.map_toValue_inj]
              split <;> simp_all <;> rintro rfl rfl <;> simp_all
        | none =>
          simp only [readOps, h, reduceCtorEq, false_iff, not_and]
          intro he
          cases ops with
          | nil => simp [opsValue] at he
          | cons o os =>
            simp only [opsValue, Option.some.injEq, Value.array.injEq] at he
            rw [(labelsOf_iff _ _).mpr he] at h
            cases h
    | _ => cases ops <;> simp [readOps, opsValue]

theorem Common.wf_iff (c : Common) :
    c.wf = true ↔ c.kid.all (fun b => decide (b.length < 2 ^ 64)) = true ∧
      c.alg.all Label.wf = true ∧ opsWf c.keyOps = true ∧
      c.baseIV.all (fun b => decide (b.length < 2 ^ 64)) = true := by
  simp only [Common.wf, opsWf, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨a, b, ⟨c, d⟩, e⟩
  · rintro ⟨a, b, ⟨c, d⟩, e⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

/-- `Common.ofEntries` reads exactly `Common.Accepts`. -/
theorem Common.ofEntries_iff (kvs : List (Value × Value)) (c : Common) :
    Common.ofEntries kvs = .ok c ↔ Common.Accepts kvs c := by
  simp only [Common.ofEntries, bind_eq_ok, readBytes_iff, readLabel_iff, readOps_iff, pure,
    Except.pure, Except.ok.injEq, Common.Accepts, Common.wf_iff]
  constructor
  · rintro ⟨kid, ⟨h1, w1⟩, alg, ⟨h2, w2⟩, ops, ⟨h3, w3⟩, iv, ⟨h4, w4⟩, rfl⟩
    exact ⟨h1, h2, h3, h4, w1, w2, w3, w4⟩
  · rintro ⟨h1, h2, h3, h4, w1, w2, w3, w4⟩
    exact ⟨_, ⟨h1, w1⟩, _, ⟨h2, w2⟩, _, ⟨h3, w3⟩, _, ⟨h4, w4⟩, rfl⟩

/-- Whatever `Common.ofEntries` reads, CBOR can carry. -/
theorem Common.ofEntries_wf {kvs : List (Value × Value)} {c : Common}
    (h : Common.ofEntries kvs = .ok c) : c.wf = true :=
  ((Common.ofEntries_iff kvs c).mp h).2.2.2.2

/-! ## Writing a map -/

/-- One optional entry. -/
def entry (l : Label) (o : Option Value) : List (Value × Value) :=
  (o.map (fun v => (l.toValue, v))).toList

theorem find_entry_self (l : Label) (o : Option Value) (rest : List (Value × Value))
    (h : find rest l = none) : find (entry l o ++ rest) l = o := by
  cases o <;> simp [entry, find_cons, labelOf, Label.ofValue?_toValue, h]

theorem find_entry_ne {l l' : Label} (o : Option Value) (rest : List (Value × Value))
    (h : l' ≠ l) : find (entry l' o ++ rest) l = find rest l := by
  cases o <;> simp [entry, find_cons, labelOf, Label.ofValue?_toValue, h]

theorem labels_entry (l : Label) (o : Option Value) :
    (entry l o).map labelOf = (o.map (fun _ => some l)).toList := by
  cases o <;> simp [entry, labelOf, Label.ofValue?_toValue]

/-- The common parameters as entries, in label order (2, 3, 4, 5). -/
def Common.toEntries (c : Common) : List (Value × Value) :=
  entry kidL (c.kid.map .bytes) ++ entry algL (c.alg.map Label.toValue) ++
    entry keyOpsL (opsValue c.keyOps) ++ entry baseIVL (c.baseIV.map .bytes)

end Cose
