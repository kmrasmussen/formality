-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.P256
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.P256

public section

/-!
# ES256 signatures: one value, two encodings

An ECDSA signature is a pair of integers `(r, s)`. Two specifications that
this stack implements write that pair differently:

* **JOSE** (RFC 7518 §3.4): `R ‖ S`, each "a 32-octet big-endian unsigned
  integer", 64 octets in all; "the octet sequence representations MUST NOT be
  shortened to omit any leading zero octets". COSE writes the same (RFC 9053
  §2.1: `I2OSP(R, n) | I2OSP(S, n)`).
* **WebAuthn** (L3 §6.5.5): "the sig value MUST be encoded as an ASN.1 DER
  Ecdsa-Sig-Value, as defined in [RFC3279] section 2.2.3" —
  `SEQUENCE { r INTEGER, s INTEGER }` in DER (X.690 §10).

So the module has three types, not two:

* `Signature` — the value: `r` and `s` are `Scalar`s, integers in `[1, n − 1]`
  **by type**. FIPS 186-5 §6.4.2 step 1 ("If r and s are not both integers in
  the interval [1, n − 1], output INVALID") has no inhabitant to apply to:
  `r = 0`, `s = n` and their kind are not signatures here, before OpenSSL is
  asked anything.
* `Sig.Raw` and `Sig.Der` — the value *as received in one encoding*. Distinct
  types, so a function that takes a JOSE signature does not take a WebAuthn
  one: "check this DER blob as r ‖ s" does not type-check. Each has a
  parser from bytes (`Sig.Raw.parse`, `Sig.Der.parse`), a printer
  (`.bytes`), and a total conversion to the other (`Sig.Der.toRaw`,
  `Sig.Raw.toDer`) — total because both encode every `Signature`.

## What is proved

* `decodeRaw_iff` / `Sig.Raw.parse_iff` — the raw parser accepts **exactly**
  the 64-octet encodings of signatures, and returns the signature encoded:
  `parse b = ok r ↔ r.bytes = b`. A 63-octet or 65-octet string, a shortened
  `R`, and an `R` or `S` outside `[1, n − 1]` are refused.
* `decodeDer_iff` / `Sig.Der.parse_iff` — the same for DER: `parse b = ok d ↔
  d.bytes = b`. Since `d.bytes` is a function of the value, **every accepted
  byte string is the one DER encoding of its value**: no BER (long-form or
  non-minimal lengths, non-minimal or negative integers, trailing bytes). The
  parser is total (structural recursion, no `partial`, no fuel).
* The round trips, at the level of bytes: `Sig.Der.parse_bytes`,
  `Sig.Raw.parse_bytes`, and the converters' `toRaw_toDer` / `toDer_toRaw`.
* `derExactSpec`, `derNotRawSpec`, `derHighSSpec` — three `Formality.Spec`s
  over DER decoders, one property (`Exact`: accepts exactly the encodings, and
  returns what was encoded) and three plausible wrong decoders it refuses: the
  BER-lenient parser (CVE-2020-14966 and the other Wycheproof
  `BerEncodedSignature` CVEs), the "try DER, else r ‖ s" fallback, and the
  low-S-only decoder borrowed from Bitcoin (see below).

## Low S is not required — and that is pinned, not forgotten

`(r, s)` and `(r, n − s)` verify under the same key and message
(`Crypto.Es256.verify_negS`): ECDSA signatures are malleable. Bitcoin (BIP 62,
BIP 146) refuses the high one. **Neither JOSE, COSE nor WebAuthn does**, and
authenticators produce high-S signatures about half the time; RFC 6979
A.2.5's own SHA-256 "sample" vector has `s > n/2`, and Wycheproof's ES256
files mark high-S signatures *valid*. Requiring low S would refuse conforming
peers — the strengthening CLAUDE.md says must be "careful in what we refuse" —
for an attack (signature malleability) that neither protocol is exposed to:
a WebAuthn assertion is bound to a single-use challenge, a JWS is not
identified by its signature. `derHighSSpec` makes refusing high S a refuted
implementation rather than an unconsidered one. What callers must know
instead is stated as a theorem: **a signature is not a unique identifier of
what was signed** (`Crypto.Es256.verify_malleable`); never deduplicate or key
anything by signature bytes.

## Why DER is parsed here, and not by OpenSSL

OpenSSL never sees either wire encoding. `lean_es256_verify` receives the
signature as `r ‖ s` written by `rawList` from a `Signature` — fixed width,
in range — and builds its own `ECDSA_SIG`. So the strictness of the DER
reader is *this* module's theorem, not an assumption about `d2i_ECDSA_SIG`
(whose strictness changed in OpenSSL 1.0.1k, CVE-2014-8275), and the one
parser on the path from WebAuthn bytes to a verdict is total and proved.
Parsing is not cryptography: nothing secret is read, and the rule against
hand-rolled primitives is about the arithmetic, which stays OpenSSL's.

## How the DER reader is strict

It reads the grammar — `30 L (02 Lr r) (02 Ls s)`, short-form lengths that
must account for every octet — then refuses anything that is not *the*
encoding of what it read: `derList sig = b` is the last check. That one
comparison carries every DER minimality rule at once (a long-form length, a
leading `00` before an octet below `80`, a negative integer), which is why
`decodeDer_iff` is a short proof and why no rule can be forgotten. The
earlier checks exist to read `(r, s)` and to report *which* shape was wrong.
-/

namespace Crypto.Es256

open Crypto.BigEndian

/-! ## The value -/

/-- An ECDSA scalar for P-256: an integer in `[1, n − 1]` (FIPS 186-5 §6.4.2
step 1, SEC1 §4.1.4 step 1). -/
structure Scalar where
  val : Nat
  pos : 0 < val
  lt : val < P256.n
  deriving @[expose] DecidableEq

/-- An ES256 signature `(r, s)`. -/
structure Signature where
  r : Scalar
  s : Scalar
  deriving @[expose] DecidableEq

theorem Scalar.ext {a b : Scalar} (h : a.val = b.val) : a = b := by
  cases a; cases b; subst h; rfl

theorem Signature.ext {a b : Signature} (hr : a.r.val = b.r.val) (hs : a.s.val = b.s.val) :
    a = b := by
  cases a; cases b
  exact congr (congrArg Signature.mk (Scalar.ext hr)) (Scalar.ext hs)

/-- The signature with these integers, if both are in range. -/
def Signature.ofNats? (r s : Nat) : Option Signature :=
  if h : 0 < r ∧ r < P256.n ∧ 0 < s ∧ s < P256.n then
    some ⟨⟨r, h.1, h.2.1⟩, ⟨s, h.2.2.1, h.2.2.2⟩⟩
  else none

theorem Signature.ofNats?_eq_some {r s : Nat} {sig : Signature} :
    Signature.ofNats? r s = some sig ↔ sig.r.val = r ∧ sig.s.val = s := by
  unfold Signature.ofNats?
  constructor
  · intro h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl⟩
    have h : 0 < sig.r.val ∧ sig.r.val < P256.n ∧ 0 < sig.s.val ∧ sig.s.val < P256.n :=
      ⟨sig.r.pos, sig.r.lt, sig.s.pos, sig.s.lt⟩
    simp only [h, and_self, ↓reduceDIte]

/-- `n − k`: the other scalar with the same square class, as ECDSA sees it. -/
def Scalar.neg (k : Scalar) : Scalar :=
  ⟨P256.n - k.val, by have := k.lt; omega, by have := k.pos; have := k.lt; omega⟩

/-- `(r, n − s)`: the other signature that verifies whenever `(r, s)` does. -/
def Signature.negS (sig : Signature) : Signature := { sig with s := sig.s.neg }

/-- It is a different signature: `n` is odd. -/
theorem Signature.negS_ne (sig : Signature) : sig.negS ≠ sig := by
  intro h
  have hs := congrArg (fun t => t.s.val) h
  simp only [Signature.negS, Scalar.neg] at hs
  have := P256.n_odd
  have := sig.s.lt
  omega

theorem Signature.negS_negS (sig : Signature) : sig.negS.negS = sig := by
  refine Signature.ext rfl ?_
  simp only [Signature.negS, Scalar.neg]
  have := sig.s.lt
  omega

theorem Scalar.val_lt_pow (k : Scalar) : k.val < 256 ^ 32 :=
  Nat.lt_trans k.lt P256.n_lt

/-! ## JOSE: `R ‖ S` (RFC 7518 §3.4) -/

/-- `R ‖ S`, each `I2OSP(·, 32)`. -/
def rawList (sig : Signature) : List UInt8 := toBytes 32 sig.r.val ++ toBytes 32 sig.s.val

theorem length_rawList (sig : Signature) : (rawList sig).length = 64 := by
  simp [rawList, length_toBytes]

/-- Why a JOSE signature was refused. -/
inductive RawError where
  /-- RFC 7518 §3.4: "The JWS Signature value MUST be a 64-octet sequence.
  If it is not a 64-octet sequence, the validation has failed." -/
  | length (octets : Nat)
  /-- `R` or `S` is `0` or at least `n` (FIPS 186-5 §6.4.2 step 1). -/
  | outOfRange
  deriving @[expose] DecidableEq, Repr

/-- RFC 7518 §3.4's validation steps 1–2: 64 octets, split in two halves, each
a big-endian integer — and then FIPS 186-5's range check. -/
def decodeRaw (b : List UInt8) : Except RawError Signature :=
  if b.length = 64 then
    match Signature.ofNats? (ofBytes (b.take 32)) (ofBytes (b.drop 32)) with
    | some sig => .ok sig
    | none => .error .outOfRange
  else .error (.length b.length)

theorem decodeRaw_of_length (b : List UInt8) (h : b.length = 64) :
    decodeRaw b = match Signature.ofNats? (ofBytes (b.take 32)) (ofBytes (b.drop 32)) with
      | some sig => .ok sig
      | none => .error .outOfRange := by
  unfold decodeRaw; rw [ite_eq_left h]; rfl

theorem decodeRaw_rawList (sig : Signature) : decodeRaw (rawList sig) = .ok sig := by
  have h1 : (rawList sig).take 32 = toBytes 32 sig.r.val :=
    List.take_left' (length_toBytes _ _)
  have h2 : (rawList sig).drop 32 = toBytes 32 sig.s.val :=
    List.drop_left' (length_toBytes _ _)
  have hv : Signature.ofNats? (ofBytes ((rawList sig).take 32)) (ofBytes ((rawList sig).drop 32))
      = some sig := by
    rw [h1, h2, ofBytes_toBytes, ofBytes_toBytes, Nat.mod_eq_of_lt sig.r.val_lt_pow,
      Nat.mod_eq_of_lt sig.s.val_lt_pow]
    exact (Signature.ofNats?_eq_some (sig := sig)).mpr ⟨rfl, rfl⟩
  rw [decodeRaw_of_length _ (length_rawList sig), hv]

/-- **The raw parser is exactly the encoding.** -/
theorem decodeRaw_iff (b : List UInt8) (sig : Signature) :
    decodeRaw b = .ok sig ↔ b = rawList sig := by
  constructor
  · intro h
    unfold decodeRaw at h
    split at h
    · rename_i hl
      split at h
      · rename_i sig' hs
        cases h
        obtain ⟨hr, hs⟩ := Signature.ofNats?_eq_some.mp hs
        have ht : (b.take 32).length = 32 := by simp [hl]
        have hd : (b.drop 32).length = 32 := by simp [hl]
        have e1 := toBytes_ofBytes (b.take 32)
        have e2 := toBytes_ofBytes (b.drop 32)
        rw [ht] at e1
        rw [hd] at e2
        unfold rawList
        rw [hr, hs, e1, e2, List.take_append_drop]
      · cases h
    · cases h
  · intro h; rw [h]; exact decodeRaw_rawList sig

/-! ## WebAuthn: ASN.1 DER `Ecdsa-Sig-Value` (RFC 3279 §2.2.3) -/

/-- The DER content octets of a positive INTEGER (X.690 §8.3): its minimal
big-endian form, with a `00` in front when the top bit is set (otherwise it
would read as negative). For `k < 256³²`. -/
def derInt (k : Nat) : List UInt8 :=
  let t := (toBytes 32 k).dropWhile (· == 0)
  if t.head?.any (fun o => decide (0x80 ≤ o)) then 0 :: t else t

/-- A short-form TLV: tag, length octet, content (X.690 §8.1.3.4 — every
content here is below 128 octets, so short form is the only DER form). -/
def derTlv (tag : UInt8) (c : List UInt8) : List UInt8 := tag :: UInt8.ofNat c.length :: c

/-- **The** DER encoding of a signature: `SEQUENCE { INTEGER r, INTEGER s }`. -/
def derList (sig : Signature) : List UInt8 :=
  derTlv 0x30 (derTlv 0x02 (derInt sig.r.val) ++ derTlv 0x02 (derInt sig.s.val))

theorem ofBytes_derInt (k : Nat) : ofBytes (derInt k) = k % 256 ^ 32 := by
  unfold derInt
  simp only
  split <;> simp [ofBytes_dropWhile_zero, ofBytes_toBytes]

theorem length_derInt_le (k : Nat) : (derInt k).length ≤ 33 := by
  unfold derInt
  have := length_dropWhile_le (toBytes 32 k) (· == 0)
  rw [length_toBytes] at this
  dsimp only
  split <;> (try simp only [List.length_cons]) <;> omega

/-- At most 72 octets: `30 L 02 Lr (≤ 33) 02 Ls (≤ 33)`. -/
theorem length_derList_le (sig : Signature) : (derList sig).length ≤ 72 := by
  have := length_derInt_le sig.r.val
  have := length_derInt_le sig.s.val
  simp only [derList, derTlv, List.length_cons, List.length_append]
  omega

/-- Why a WebAuthn signature was refused. -/
inductive DerError where
  /-- The first octet is not `30` (SEQUENCE), or there is no length octet. -/
  | notSequence
  /-- The SEQUENCE's length octet does not count exactly the octets after it. -/
  | badLength
  /-- An element is not tagged `02` (INTEGER), or is cut short of its tag and length. -/
  | notInteger
  /-- An INTEGER's length runs past the end of the SEQUENCE. -/
  | truncated
  /-- Octets after `s`, inside the SEQUENCE. -/
  | trailing
  /-- `r` or `s` is `0`, negative-as-read, or at least `n` (FIPS 186-5 §6.4.2 step 1). -/
  | outOfRange
  /-- The octets read as `(r, s)` but are not *the* DER encoding of it: a
  BER spelling — a non-minimal integer, a negative integer, a long-form or
  padded length (X.690 §10.1, §8.3.2). -/
  | notCanonical
  deriving @[expose] DecidableEq, Repr

/-- One INTEGER's content and what follows it. -/
def takeInt : List UInt8 → Except DerError (List UInt8 × List UInt8)
  | t :: len :: rest =>
    if t = 0x02 then
      if len.toNat ≤ rest.length then .ok (rest.take len.toNat, rest.drop len.toNat)
      else .error .truncated
    else .error .notInteger
  | _ => .error .notInteger

/-- The DER reader. Total; strict by its last line (see the module header). -/
def decodeDer (b : List UInt8) : Except DerError Signature :=
  match b with
  | t :: len :: body =>
    if t ≠ 0x30 then .error .notSequence
    else if len.toNat ≠ body.length then .error .badLength
    else match takeInt body with
      | .error e => .error e
      | .ok (rc, rest) =>
        match takeInt rest with
        | .error e => .error e
        | .ok (sc, rest') =>
          if !rest'.isEmpty then .error .trailing
          else match Signature.ofNats? (ofBytes rc) (ofBytes sc) with
            | none => .error .outOfRange
            | some sig => if derList sig = b then .ok sig else .error .notCanonical
  | _ => .error .notSequence

theorem toNat_ofNat_small {k : Nat} (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt h

theorem takeInt_derTlv (c rest : List UInt8) (h : c.length < 256) :
    takeInt (derTlv 0x02 c ++ rest) = .ok (c, rest) := by
  simp only [derTlv, List.cons_append, takeInt, ite_true, toNat_ofNat_small h,
    List.length_append]
  rw [ite_eq_left (by omega), List.take_left' rfl, List.drop_left' rfl]

theorem takeInt_derTlv_nil (c : List UInt8) (h : c.length < 256) :
    takeInt (derTlv 0x02 c) = .ok (c, []) := by
  rw [← List.append_nil (derTlv 0x02 c)]; exact takeInt_derTlv c [] h

/-- What the reader does with a well-shaped SEQUENCE of two INTEGERs, for any
contents: it reads them, range-checks them, and compares. Stated over
variables so that no proof has to compute an encoding. -/
theorem decodeDer_tlv (rc sc : List UInt8) (hr : rc.length ≤ 33) (hs : sc.length ≤ 33) :
    decodeDer (derTlv 0x30 (derTlv 0x02 rc ++ derTlv 0x02 sc)) =
      match Signature.ofNats? (ofBytes rc) (ofBytes sc) with
      | none => .error .outOfRange
      | some sig =>
        if derList sig = derTlv 0x30 (derTlv 0x02 rc ++ derTlv 0x02 sc) then .ok sig
        else .error .notCanonical := by
  have hbody : (derTlv 0x02 rc ++ derTlv 0x02 sc).length < 256 := by
    simp only [derTlv, List.length_append, List.length_cons]; omega
  conv => lhs; rw [derTlv]
  rw [decodeDer.eq_1, ite_eq_right (fun h => h rfl), toNat_ofNat_small hbody, ite_eq_right (fun h => h rfl),
    takeInt_derTlv _ _ (by omega)]
  simp only
  rw [takeInt_derTlv_nil _ (by omega)]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-- **The DER reader is exactly the encoding.** It accepts `b` and returns
`sig` iff `b` is `sig`'s DER encoding — so it accepts nothing that is not
DER, and refuses no DER signature. -/
theorem decodeDer_iff (b : List UInt8) (sig : Signature) :
    decodeDer b = .ok sig ↔ b = derList sig := by
  constructor
  · intro h
    unfold decodeDer at h
    split at h
    · split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hc; cases h; exact hc.symm
      · cases h
    · cases h
  · intro h; subst h
    have hr := length_derInt_le sig.r.val
    have hs := length_derInt_le sig.s.val
    rw [show derList sig = derTlv 0x30 (derTlv 0x02 (derInt sig.r.val) ++
        derTlv 0x02 (derInt sig.s.val)) from rfl, decodeDer_tlv _ _ hr hs, ofBytes_derInt,
      ofBytes_derInt, Nat.mod_eq_of_lt sig.r.val_lt_pow, Nat.mod_eq_of_lt sig.s.val_lt_pow,
      (Signature.ofNats?_eq_some (sig := sig)).mpr ⟨rfl, rfl⟩]
    exact ite_eq_left rfl

/-! ## The wire types -/

namespace Sig

/-- A signature as JOSE and COSE write it: `R ‖ S`, 64 octets (RFC 7518 §3.4,
RFC 9053 §2.1). -/
structure Raw where
  signature : Signature
  deriving @[expose] DecidableEq

/-- A signature as WebAuthn writes it: a DER `Ecdsa-Sig-Value` (WebAuthn L3
§6.5.5, RFC 3279 §2.2.3). -/
structure Der where
  signature : Signature
  deriving @[expose] DecidableEq

theorem byteArray_eq_iff {l : List UInt8} {b : ByteArray} :
    (⟨l.toArray⟩ : ByteArray) = b ↔ l = b.data.toList := by
  cases b with
  | mk d =>
    constructor
    · intro h; cases h; simp
    · intro h; subst h; simp

def Raw.bytes (r : Raw) : ByteArray := ⟨(rawList r.signature).toArray⟩
def Der.bytes (d : Der) : ByteArray := ⟨(derList d.signature).toArray⟩

def Raw.parse (b : ByteArray) : Except RawError Raw := (decodeRaw b.data.toList).map Raw.mk
def Der.parse (b : ByteArray) : Except DerError Der := (decodeDer b.data.toList).map Der.mk

theorem Raw.parse_iff (b : ByteArray) (r : Raw) : Raw.parse b = .ok r ↔ r.bytes = b := by
  rw [Raw.bytes, byteArray_eq_iff, @eq_comm _ (rawList _), ← decodeRaw_iff]
  cases r with
  | mk sig =>
    unfold Raw.parse
    cases decodeRaw b.data.toList <;> simp [Except.map]

theorem Der.parse_iff (b : ByteArray) (d : Der) : Der.parse b = .ok d ↔ d.bytes = b := by
  rw [Der.bytes, byteArray_eq_iff, @eq_comm _ (derList _), ← decodeDer_iff]
  cases d with
  | mk sig =>
    unfold Der.parse
    cases decodeDer b.data.toList <;> simp [Except.map]

/-- Round trip: what is printed parses back. -/
theorem Raw.parse_bytes (r : Raw) : Raw.parse r.bytes = .ok r := (Raw.parse_iff _ _).mpr rfl
theorem Der.parse_bytes (d : Der) : Der.parse d.bytes = .ok d := (Der.parse_iff _ _).mpr rfl

/-- Round trip: what parses is what is printed — so a parsed signature has
one spelling, and re-emitting it reproduces the input byte for byte. -/
theorem Raw.bytes_of_parse {b : ByteArray} {r : Raw} (h : Raw.parse b = .ok r) : r.bytes = b :=
  (Raw.parse_iff _ _).mp h
theorem Der.bytes_of_parse {b : ByteArray} {d : Der} (h : Der.parse b = .ok d) : d.bytes = b :=
  (Der.parse_iff _ _).mp h

/-- RFC 7518 §3.4: a JOSE signature is 64 octets, `R` and `S` never shortened. -/
theorem Raw.size_bytes (r : Raw) : r.bytes.size = 64 := by
  simp [Raw.bytes, ByteArray.size, length_rawList]

theorem Raw.parse_size {b : ByteArray} {r : Raw} (h : Raw.parse b = .ok r) : b.size = 64 := by
  rw [← Raw.bytes_of_parse h]; exact Raw.size_bytes r

/-- WebAuthn's DER signatures are at most 72 octets. -/
theorem Der.size_bytes_le (d : Der) : d.bytes.size ≤ 72 := by
  simp only [Der.bytes, ByteArray.size, List.size_toArray]; exact length_derList_le _

/-- The total conversions. Both encodings write every `Signature`, so neither
direction can fail. `@[expose]`: a re-wrapping of one `Signature`, no algorithm
behind it — clients rely on the two being one value. -/
@[expose] def Der.toRaw (d : Der) : Raw := ⟨d.signature⟩
@[expose] def Raw.toDer (r : Raw) : Der := ⟨r.signature⟩

theorem Der.toRaw_toDer (d : Der) : d.toRaw.toDer = d := (rfl)
theorem Raw.toDer_toRaw (r : Raw) : r.toDer.toRaw = r := (rfl)

/-- The converters at the level of bytes: a DER signature re-encoded as
`R ‖ S` and back is the DER signature it was, octet for octet. -/
theorem Der.reencode {b : ByteArray} {d : Der} (h : Der.parse b = .ok d) :
    Raw.parse d.toRaw.bytes = .ok d.toRaw ∧ d.toRaw.toDer.bytes = b :=
  ⟨Raw.parse_bytes _, Der.bytes_of_parse h⟩

theorem Raw.reencode {b : ByteArray} {r : Raw} (h : Raw.parse b = .ok r) :
    Der.parse r.toDer.bytes = .ok r.toDer ∧ r.toDer.toRaw.bytes = b :=
  ⟨Der.parse_bytes _, Raw.bytes_of_parse h⟩

end Sig

/-! ## The DER reader has teeth

One property over DER decoders, three wrong decoders a person would really
write. -/

/-- A decoder is **exact** for an encoding: it accepts `b` and returns `sig`
iff `b` is `sig`'s encoding. Soundness (nothing but encodings is accepted,
and what is returned is what was encoded) and completeness (every encoding is
accepted) in one statement. -/
@[expose] def Exact {ε : Type} (enc : Signature → List UInt8) (dec : List UInt8 → Except ε Signature) :
    Prop :=
  ∀ b sig, dec b = .ok sig ↔ b = enc sig

/-- The reader as it would be written straight from the ASN.1 grammar,
without DER's minimality rules: everything `decodeDer` does but its last
check. -/
def decodeBer (b : List UInt8) : Except DerError Signature :=
  match b with
  | t :: len :: body =>
    if t ≠ 0x30 then .error .notSequence
    else if len.toNat ≠ body.length then .error .badLength
    else match takeInt body with
      | .error e => .error e
      | .ok (rc, rest) =>
        match takeInt rest with
        | .error e => .error e
        | .ok (sc, rest') =>
          if !rest'.isEmpty then .error .trailing
          else match Signature.ofNats? (ofBytes rc) (ofBytes sc) with
            | none => .error .outOfRange
            | some sig => .ok sig
  | _ => .error .notSequence

/-- An `Except` is `ok a` when its `Option` view is `some a` — so a `Spec`'s
witness can be found by `decide` (`Except` has no `DecidableEq`). -/
theorem eq_ok_of_toOption {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  cases e <;> simp_all [Except.toOption]

/-- `(1, 1)`, the smallest signature. -/
def sigOne : Signature := ⟨⟨1, by decide, by decide⟩, ⟨1, by decide, by decide⟩⟩

/-- `(1, n − 1)`: a high-S signature. -/
def sigHighS : Signature := ⟨⟨1, by decide, by decide⟩, ⟨P256.n - 1, by decide, by decide⟩⟩

/-- **BER is refused.** Counter: `decodeBer`, which reads `r = 1` written in
two octets (`02 02 00 01`, a non-minimal integer: X.690 §8.3.2) as `1` —
the leniency behind CVE-2020-14966, CVE-2020-13822, CVE-2019-14859 and
CVE-2016-1000342 (Wycheproof's `BerEncodedSignature` note). With it, one
signature has many spellings, so "these bytes were signed" stops meaning
"this signature was produced". -/
def derExactSpec : Formality.Spec (List UInt8 → Except DerError Signature) where
  prop := Exact derList
  impl := decodeDer
  satisfies := decodeDer_iff
  counter := decodeBer
  rejects := by
    intro h
    have hb : decodeBer [0x30, 7, 2, 2, 0, 1, 2, 1, 1] = .ok sigOne :=
      eq_ok_of_toOption (by decide)
    have := (h _ _).mp hb
    revert this
    decide

/-- The decoder that "helps" a caller holding the wrong encoding: DER first,
else `R ‖ S`. -/
def decodeDerOrRaw (b : List UInt8) : Except DerError Signature :=
  match decodeDer b with
  | .ok sig => .ok sig
  | .error e =>
    match decodeRaw b with
    | .ok sig => .ok sig
    | .error _ => .error e

/-- **A raw signature is not accepted as DER.** Counter: the fallback
decoder, which accepts `R ‖ S` where WebAuthn requires DER (§6.5.5's
"MUST"). It doubles every signature's spellings, and it is the decoder a
library serving both JOSE and WebAuthn is tempted to share. -/
def derNotRawSpec : Formality.Spec (List UInt8 → Except DerError Signature) where
  prop := Exact derList
  impl := decodeDer
  satisfies := decodeDer_iff
  counter := decodeDerOrRaw
  rejects := by
    intro h
    have hb : decodeDerOrRaw (rawList sigOne) = .ok sigOne := eq_ok_of_toOption (by decide)
    have := (h _ _).mp hb
    revert this
    decide

/-- Bitcoin's rule (BIP 62/146), as a DER decoder: refuse `s > n/2`. -/
def decodeDerLowS (b : List UInt8) : Except DerError Signature :=
  match decodeDer b with
  | .ok sig => if sig.s.val ≤ P256.n / 2 then .ok sig else .error .notCanonical
  | .error e => .error e

/-- **High S is accepted.** Counter: the low-S-only decoder, which refuses
`(1, n − 1)` — and with it RFC 6979 A.2.5's SHA-256 "sample" signature and
Wycheproof's valid high-S cases. See the module header for why requiring low
S would refuse conforming authenticators for no attack these protocols have. -/
def derHighSSpec : Formality.Spec (List UInt8 → Except DerError Signature) where
  prop := Exact derList
  impl := decodeDer
  satisfies := decodeDer_iff
  counter := decodeDerLowS
  rejects := by
    intro h
    have := congrArg Except.toOption ((h (derList sigHighS) sigHighS).mpr rfl)
    revert this
    decide

/-- The raw reader is exact for `R ‖ S` (`decodeRaw_iff`, as the same property). -/
theorem decodeRaw_exact : Exact rawList decodeRaw := decodeRaw_iff

end Crypto.Es256
