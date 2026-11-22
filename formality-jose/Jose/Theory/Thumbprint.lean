-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7638
public import Spec
import KernelDecide
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Jose.Json
import all Jose.Rfc.Rfc7518
import all Jose.Rfc.Rfc7517
import all Jose.Rfc.Rfc7638.Core
import all Jose.Rfc.Rfc7638

public section

/-!
# `Jose.Theory.Thumbprint` — what is proved of RFC 7638's canonical form

* `canonicalJson_ok_iff` — the canonical form exists exactly for a member list
  whose names are distinct, all required, all present, and escape-free; and
  it is then the required members in their listed order.
* `canonicalJson_perm` — **order-independence**: two member lists that are
  permutations of one another have the same canonical form, or none alike.
* `canonicalJson_duplicate`, `canonicalJson_extra`, `canonicalJson_missing` —
  the refusals, each by its own error.
* `requiredNames_sorted` — each key type's required names are in strict
  code-point order (§3.3).
* `canonicalJson_thumbprintMembers` — a key's hash input *is* the general
  rule's output on the key's own members; `thumbprintInput_rsa`,
  `thumbprintInput_ec` — the text, per key type.
* `thumbprint_rfc9449` — RFC 9449 §6.1's example `jkt`, decided by the
  kernel over FIPS 180-4's SHA-256 (any `Crypto.Sha256.Backend`).
* `thumbprint_value_congr`, `thumbprint_canonical` — RFC 7638 §7: an RSA key's
  thumbprint is a function of its modulus and exponent, not of the octets they
  were written in.
* `canonicalSpec : Formality.Spec MemberCanonicalizer` — counter: printing the
  required members in the order received, RFC 7638 §4's warning
  ("JSON.stringify() cannot be counted on to lexicographically sort the
  members"), refuted on the same EC key written in two member orders.
-/

/-! ## What is exposed here, and why

`OrderBlind`, the Prop the Spec is about. Counters and witnesses are hidden. -/

namespace Jose.Theory.Thumbprint

open Jose

/-! ## The lookup lemmas the order-independence rests on -/

private theorem lookup_of_mem {l : List (String × String)} {k b : String}
    (hn : (l.map Prod.fst).Nodup) (hm : (k, b) ∈ l) : l.lookup k = some b := by
  induction l with
  | nil => cases hm
  | cons p l ih =>
    obtain ⟨k', v⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rw [List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true]
      rcases hm with ⟨-, rfl⟩ | hm
      · rfl
      · exact absurd ⟨(k, b), hm, rfl⟩ hn.1
    · have : (k == k') = false := by simpa using hk
      simp only [this]
      rcases hm with ⟨rfl, -⟩ | hm
      · exact absurd rfl hk
      · exact ih hn.2 hm

private theorem mem_of_lookup {l : List (String × String)} {k b : String}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem lookup_perm {l₁ l₂ : List (String × String)} (hp : l₁.Perm l₂)
    (hn : (l₁.map Prod.fst).Nodup) (k : String) : l₁.lookup k = l₂.lookup k := by
  have hn₂ : (l₂.map Prod.fst).Nodup := (hp.map Prod.fst).nodup_iff.mp hn
  cases h : l₁.lookup k with
  | some b => exact (lookup_of_mem hn₂ (hp.mem_iff.mp (mem_of_lookup h))).symm
  | none =>
    rw [List.lookup_eq_none_iff] at h
    symm
    rw [List.lookup_eq_none_iff]
    intro p hp₂
    exact h p (hp.mem_iff.mpr hp₂)

/-! ## What `canonicalJson` accepts -/

/-- **The conditions of §3 and §3.3 on a member list**, for a key type whose
required names are `required`. -/
structure CanonicalOk (required : List String) (l : List (String × String)) : Prop where
  /-- RFC 7517 §4: no name twice. -/
  nodup : (l.map Prod.fst).Nodup
  /-- §3: only required members. -/
  only : ∀ n ∈ l.map Prod.fst, n ∈ required
  /-- §3.2: every required member. -/
  all : ∀ n ∈ required, n ∈ l.map Prod.fst
  /-- §3.3: nothing that would need an escape. -/
  plain : ∀ m ∈ l, escapeFree m.1 = true ∧ escapeFree m.2 = true

/-- The canonical text of an accepted list. -/
def canonicalText (required : List String) (l : List (String × String)) : String :=
  printObject (required.map fun n => (n, (l.lookup n).getD ""))

private theorem contains_iff {l : List String} {n : String} : l.contains n = true ↔ n ∈ l := by
  simp

/-- **`canonicalRefusal` is silent exactly on the lists §3 and §3.3 admit.** -/
theorem canonicalRefusal_eq_none_iff {required : List String} {l : List (String × String)} :
    canonicalRefusal required l = none ↔ CanonicalOk required l := by
  unfold canonicalRefusal
  constructor
  · intro h
    dsimp only at h
    cases h₁ : Parse.firstRepeated (l.map Prod.fst) with
    | some n => simp only [h₁, reduceCtorEq] at h
    | none =>
    cases h₂ : (l.map Prod.fst).find? (fun n => !required.contains n) with
    | some n => simp only [h₁, h₂, reduceCtorEq] at h
    | none =>
    cases h₃ : required.find? (fun n => !(l.map Prod.fst).contains n) with
    | some n => simp only [h₁, h₂, h₃, reduceCtorEq] at h
    | none =>
    simp only [h₁, h₂, h₃, Option.map_eq_none_iff, List.find?_eq_none] at h
    rw [List.find?_eq_none] at h₂ h₃
    refine ⟨(Parse.firstRepeated_eq_none_iff _).mp h₁, ?_, ?_, ?_⟩
    · intro n hn
      have := h₂ n hn
      simpa using this
    · intro n hn
      have := h₃ n hn
      simpa using this
    · intro m hm
      have := h m hm
      by_cases ha : escapeFree m.1 = true <;> by_cases hb : escapeFree m.2 = true <;> simp_all
  · intro hc
    have h₁ : Parse.firstRepeated (l.map Prod.fst) = none := (Parse.firstRepeated_eq_none_iff _).mpr hc.nodup
    have h₂ : (l.map Prod.fst).find? (fun n => !required.contains n) = none := by
      rw [List.find?_eq_none]; intro n hn; simpa using hc.only n hn
    have h₃ : required.find? (fun n => !(l.map Prod.fst).contains n) = none := by
      rw [List.find?_eq_none]; intro n hn; simpa using hc.all n hn
    have h₄ : l.find? (fun m => !(escapeFree m.1 && escapeFree m.2)) = none := by
      rw [List.find?_eq_none]; intro m hm; have := hc.plain m hm; simp [this.1, this.2]
    simp only [h₁, h₂, h₃, h₄, Option.map_none]

/-- **`canonicalJson` exactly**: it returns a text iff the list meets §3 and
§3.3, and the text is the required members, in `required`'s order. -/
theorem canonicalJson_ok_iff {required : List String} {l : List (String × String)} {s : String} :
    canonicalJson required l = .ok s ↔ CanonicalOk required l ∧ s = canonicalText required l := by
  unfold canonicalJson canonicalText
  rw [← canonicalRefusal_eq_none_iff]
  cases canonicalRefusal required l with
  | some e => simp
  | none => simp [eq_comm]

/-- `CanonicalOk` does not see the members' order. -/
theorem CanonicalOk.perm {required : List String} {l₁ l₂ : List (String × String)}
    (hp : l₁.Perm l₂) (h : CanonicalOk required l₁) : CanonicalOk required l₂ where
  nodup := (hp.map Prod.fst).nodup_iff.mp h.nodup
  only n hn := h.only n ((hp.map Prod.fst).mem_iff.mpr hn)
  all n hn := (hp.map Prod.fst).mem_iff.mp (h.all n hn)
  plain m hm := h.plain m (hp.mem_iff.mpr hm)

/-- **Order-independence** (RFC 7638 §3.3: the input is ordered by member
name, so the order a JWK was written in cannot reach it): two member lists
that are permutations of one another have the same canonical form, and one has
none exactly when the other has none. -/
theorem canonicalJson_perm {required : List String} {l₁ l₂ : List (String × String)}
    (hp : l₁.Perm l₂) : (canonicalJson required l₁).toOption = (canonicalJson required l₂).toOption := by
  by_cases h : CanonicalOk required l₁
  · have h₂ := h.perm hp
    have e₁ := canonicalJson_ok_iff.mpr ⟨h, rfl⟩
    have e₂ := canonicalJson_ok_iff.mpr ⟨h₂, rfl⟩
    rw [e₁, e₂]
    simp only [Except.toOption, canonicalText]
    congr 2
    apply List.map_congr_left
    intro n _
    rw [lookup_perm hp h.nodup n]
  · have h₂ : ¬ CanonicalOk required l₂ := fun h₂ => h (h₂.perm hp.symm)
    have none₁ : (canonicalJson required l₁).toOption = none := by
      cases e : canonicalJson required l₁ with
      | error => rfl
      | ok s => exact absurd (canonicalJson_ok_iff.mp e).1 h
    have none₂ : (canonicalJson required l₂).toOption = none := by
      cases e : canonicalJson required l₂ with
      | error => rfl
      | ok s => exact absurd (canonicalJson_ok_iff.mp e).1 h₂
    rw [none₁, none₂]

/-- **A repeated member name is refused** (RFC 7517 §4), whatever else the
list says. -/
theorem canonicalJson_duplicate {required : List String} {l : List (String × String)}
    (h : ¬ (l.map Prod.fst).Nodup) : ∃ n, canonicalJson required l = .error (.duplicateMember n) := by
  unfold canonicalJson canonicalRefusal
  dsimp only
  cases h₁ : Parse.firstRepeated (l.map Prod.fst) with
  | some n => exact ⟨n, by simp⟩
  | none => exact absurd ((Parse.firstRepeated_eq_none_iff _).mp h₁) h

/-- **A member that is not required is refused** (§3: "only the required
members") — never silently dropped from the input. -/
theorem canonicalJson_extra {required : List String} {l : List (String × String)} {n : String}
    (hn : n ∈ l.map Prod.fst) (hr : n ∉ required) :
    ∀ s, canonicalJson required l ≠ .ok s := fun _ h =>
  hr ((canonicalJson_ok_iff.mp h).1.only n hn)

/-- **An absent required member is refused** (§3.2). -/
theorem canonicalJson_missing {required : List String} {l : List (String × String)} {n : String}
    (hr : n ∈ required) (hn : n ∉ l.map Prod.fst) :
    ∀ s, canonicalJson required l ≠ .ok s := fun _ h =>
  hn ((canonicalJson_ok_iff.mp h).1.all n hr)

/-! ## The thumbprint of a key -/

/-- **Each key type's required names are in strict code-point order** (§3.3:
"ordered lexicographically by the Unicode code points of the member names"). -/
theorem requiredNames_sorted (k : VerificationKey) :
    k.requiredNames.Pairwise (fun a b => a < b) := by
  cases k <;> simp only [VerificationKey.requiredNames] <;> decide

/-- **What unpadded base64url writes needs no escape**: its alphabet is
`A–Z a–z 0–9 - _` (RFC 4648 §5), no quotation mark, reverse solidus or
control character among them. -/
theorem escapeFree_base64url (bs : ByteArray) :
    escapeFree (Rfc4648.encodeString .base64urlUnpadded bs) = true := by
  have hd := Rfc4648.decode_encodeString .base64urlUnpadded bs
  have halpha : ∀ i, i < 2 ^ (Rfc4648.Encoding.base64urlUnpadded).scheme.alphabet.bits →
      45 ≤ ((Rfc4648.Encoding.base64urlUnpadded).scheme.alphabet.enc i).toNat ∧
      ((Rfc4648.Encoding.base64urlUnpadded).scheme.alphabet.enc i).toNat ≠ 92 := by
    decide +kernel
  unfold escapeFree
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false]
  intro c hc hesc
  refine Rfc4648.not_mem_of_decode hd ?_ (fun h => absurd h (by decide)) hc
  intro i hi heq
  have h := halpha i hi
  simp only [Rfc8259.JsonValue.Fast.needsEscape, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hesc
  rcases hesc with (rfl | rfl) | hlt
  · rw [heq] at h; exact absurd h.1 (by decide)
  · rw [heq] at h; exact h.2 rfl
  · rw [heq] at h; omega

/-- **A key's required members meet §3 and §3.3**: distinct, exactly the
required names, nothing to escape. -/
theorem thumbprintMembers_ok (k : VerificationKey) :
    CanonicalOk k.requiredNames k.thumbprintMembers := by
  cases k with
  | rs256 r =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [VerificationKey.thumbprintMembers, VerificationKey.kty, VerificationKey.publicMembers,
        VerificationKey.requiredNames, base64urlUInt, escapeFree_base64url]
    all_goals decide
  | es256 e =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [VerificationKey.thumbprintMembers, VerificationKey.kty, VerificationKey.publicMembers,
        VerificationKey.requiredNames, base64urlCoord, escapeFree_base64url]
    all_goals decide

/-- **A key's hash input is the general rule's output on its own members**:
`thumbprintInput` is not a second definition of the canonical form. -/
theorem canonicalJson_thumbprintMembers (k : VerificationKey) :
    canonicalJson k.requiredNames k.thumbprintMembers = .ok k.thumbprintInput :=
  canonicalJson_ok_iff.mpr ⟨thumbprintMembers_ok k, rfl⟩

/-- **The hash input of an RSA key**, as RFC 7638 §3.1's example writes it:
`e`, `kty`, `n`, the integers in their minimal octets. -/
theorem thumbprintInput_rsa (k : Crypto.Rs256.PublicKey) :
    (VerificationKey.rs256 k).thumbprintInput =
      printObject [("e", base64urlUInt k.e), ("kty", "RSA"), ("n", base64urlUInt k.n)] := by
  simp [VerificationKey.thumbprintInput, VerificationKey.requiredNames, VerificationKey.thumbprintMembers,
    VerificationKey.kty, VerificationKey.publicMembers, List.lookup]

/-- **The hash input of a P-256 key**: `crv`, `kty`, `x`, `y`, the coordinates
in their full 32 octets — RFC 9449 §6.1's example key, in the suite, hashes
to its `jkt`. -/
theorem thumbprintInput_ec (k : Crypto.Es256.PublicKey) :
    (VerificationKey.es256 k).thumbprintInput =
      printObject [("crv", "P-256"), ("kty", "EC"), ("x", base64urlCoord k.x), ("y", base64urlCoord k.y)] := by
  simp [VerificationKey.thumbprintInput, VerificationKey.requiredNames, VerificationKey.thumbprintMembers,
    VerificationKey.kty, VerificationKey.publicMembers, List.lookup]

/-- **RFC 7638 §7: a thumbprint identifies the key, not its spelling.** Two RSA
keys with the same modulus and exponent values have the same thumbprint,
whatever octets either was written in — `"e":"AAEAAQ"` and `"e":"AQAB"` are
one key, and one thumbprint. -/
theorem thumbprint_value_congr [Crypto.Sha256.Backend] {k k' : Crypto.Rs256.PublicKey}
    (hn : Crypto.BigEndian.ofBytes k.n.data.toList = Crypto.BigEndian.ofBytes k'.n.data.toList)
    (he : Crypto.BigEndian.ofBytes k.e.data.toList = Crypto.BigEndian.ofBytes k'.e.data.toList) :
    (VerificationKey.rs256 k).thumbprint = (VerificationKey.rs256 k').thumbprint := by
  simp only [VerificationKey.thumbprint, thumbprintInput_rsa, base64urlUInt_congr hn, base64urlUInt_congr he]

/-- **The canonical key has the key's thumbprint** — the key a publisher's
own verifier holds (`PublicJwk.toVerifierKey`) and the key as received hash
alike. -/
theorem thumbprint_canonical [Crypto.Sha256.Backend] (k : VerificationKey) : k.canonical.thumbprint = k.thumbprint := by
  cases k with
  | rs256 r =>
    exact thumbprint_value_congr
      (by rw [Crypto.Rs256.PublicKey.canonical_n, Crypto.BigEndian.ofBytes_minimalBytes])
      (by rw [Crypto.Rs256.PublicKey.canonical_e, Crypto.BigEndian.ofBytes_minimalBytes])
  | es256 _ => rfl

/-- The digest of RFC 9449 Figure 4's hash input, closed, for the kernel
(`kernel_decide` decides closed goals only). -/
private theorem rfc9449_digest :
    Rfc4648.encodeString .base64urlUnpadded (Crypto.Prim.sha256Spec (printObject
      [("crv", "P-256"), ("kty", "EC"), ("x", "l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs"),
        ("y", "9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA")]).toUTF8)
      = "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I" := by
  -- `String.toUTF8`'s body is not exported to a `module`; `toByteArray` is the
  -- string's own bytes, which the kernel reads.
  rw [String.toUTF8_eq_toByteArray]
  -- The digest is the kernel running FIPS 180-4 (`sha256Spec`, exposed: it is
  -- the specification). The base64url step is CITED, not run:
  -- the codec's bodies are not exposed, so RFC 4648 §4 is applied as
  -- theorems, one 24-bit group at a time, and only the table is decided.
  have hd : (Crypto.Prim.sha256Spec (printObject
      [("crv", "P-256"), ("kty", "EC"), ("x", "l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs"),
        ("y", "9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA")]).toByteArray).data.toList
      = [209, 151, 14, 8, 228, 89, 53, 140, 190, 13, 106, 106, 171, 125, 35, 103, 34, 70, 29, 51,
         116, 119, 97, 224, 148, 21, 119, 186, 40, 46, 3, 130] := by kernel_decide
  rw [Rfc4648.encodeString_eq_ofList, hd]
  simp only [Rfc4648.Scheme.encode_bits6_cons3 _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q, Rfc4648.Scheme.encode_bits6_two _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q,
    Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded, List.append_nil, List.cons_append, List.nil_append]
  kernel_decide

/-- **RFC 9449 §6.1's example thumbprint, by the kernel.** The P-256 key of
RFC 9449 Figure 4 (`x`, `y` as printed there) has the `jkt`
`0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I` — for every SHA-256 backend,
since each is FIPS 180-4's (`Crypto.Sha256.hash_eq`). Until 2026-11-14 the
digest was OpenSSL's, opaque to the kernel, and this was a suite check only
(`josetest`); a thumbprint that hashed the wrong octets, or skipped the hash
(mutation J43), now fails the build. Stated for every key whose coordinates
print as the figure's, so no point-on-curve proof is constructed here. -/
theorem thumbprint_rfc9449 [Crypto.Sha256.Backend] (k : Crypto.Es256.PublicKey)
    (hx : base64urlCoord k.x = "l8tFrhx-34tV3hRICRDY9zCkDlpBhF42UQUfWVAWBFs")
    (hy : base64urlCoord k.y = "9VE4jf_Ok_o64zbTTlcuNJajHmt6v9TDVrU0CdvGRDA") :
    (VerificationKey.es256 k).thumbprint.wire = "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I" := by
  rw [VerificationKey.thumbprint_spec, thumbprintInput_ec, hx, hy]
  exact rfc9449_digest

/-! ## The Spec: the hash input does not see the order the members came in

RFC 7638 §4: "JSON.stringify() cannot be counted on to lexicographically sort
the members of JSON objects, so while it could be used to emit some kinds of
member values, different code is likely to be needed to perform the
sorting." The plausible slip is exactly that: a canonicaliser that checks
every member rule and then prints the members in the order it received them.
It agrees with the real one whenever a JWK happens to be written in sorted
order (RFC 9449's own example is not), and gives one key two thumbprints
otherwise. -/

/-- A canonicaliser, observed at its output on a member list. -/
abbrev MemberCanonicalizer := List (String × String) → Option String

/-- The required names of a P-256 key (§3.2). -/
def ecRequired : List String := ["crv", "kty", "x", "y"]

/-- **The property: the output does not depend on the members' order.** -/
@[expose] def OrderBlind (f : MemberCanonicalizer) : Prop :=
  ∀ l₁ l₂, l₁.Perm l₂ → f l₁ = f l₂

/-- The real one, for P-256 keys. -/
def canonicalizer : MemberCanonicalizer := fun l => (canonicalJson ecRequired l).toOption

/-- The plausible wrong one: every member rule checked, then the members
printed in the order received. -/
def receivedOrderCanonicalizer : MemberCanonicalizer := fun l =>
  match canonicalRefusal ecRequired l with
  | some _ => none
  | none => some (printObject l)

/-- RFC 9449 §4.2's example key, as that figure writes it (`kty`, `x`, `y`,
`crv`), coordinates elided to one letter each. -/
def figureOrder : List (String × String) := [("kty", "EC"), ("x", "X"), ("y", "Y"), ("crv", "P-256")]

/-- The same members in code-point order. -/
def sortedOrder : List (String × String) := [("crv", "P-256"), ("kty", "EC"), ("x", "X"), ("y", "Y")]

theorem figureOrder_perm : figureOrder.Perm sortedOrder := by decide

/-- **RFC 7638 §3.3's Spec.** The real canonicaliser is order-blind
(`canonicalJson_perm`); the received-order one hashes RFC 9449's example key
differently in the figure's order and in sorted order. -/
def canonicalSpec : Formality.Spec MemberCanonicalizer where
  prop := OrderBlind
  impl := canonicalizer
  satisfies := fun _ _ hp => canonicalJson_perm hp
  counter := receivedOrderCanonicalizer
  rejects := fun h => absurd (h _ _ figureOrder_perm) (by
    -- Neither order repeats a name (the detector's equations, not its body,
    -- which formality-parse does not export); then the two printed objects
    -- differ, which the kernel decides.
    have hf : Parse.firstRepeated (figureOrder.map Prod.fst) = none := by
      simp [figureOrder, Parse.firstRepeated_cons]
    have hs : Parse.firstRepeated (sortedOrder.map Prod.fst) = none := by
      simp [sortedOrder, Parse.firstRepeated_cons]
    simp only [receivedOrderCanonicalizer, canonicalRefusal, hf, hs]
    decide +kernel)

end Jose.Theory.Thumbprint
