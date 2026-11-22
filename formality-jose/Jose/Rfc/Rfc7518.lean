-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.RsaKey
import KernelDecide
public import Crypto.Es256Key
public import Rfc4648.Encoding

public section

/-!
# JSON Web Algorithms (RFC 7518): the algorithms a verification key is bound to

This module names the two JWS algorithms the package verifies — RS256 (§3.3)
and ES256 (§3.4) — and defines what a **verification key** is: key material
*together with the one algorithm it is used with*. The cryptography is
`formality-crypto`'s — specified here by its constants (`Crypto.Rs256.verifySpec`,
`Crypto.Es256.verifySpec`, which link nothing) and evaluated natively by OpenSSL
(`Jose.Rfc.Rfc7518.Openssl`); what is decided here is which primitive a key
reaches.

## The algorithm belongs to the key, not to the token

RFC 8725 (JWT BCP) §3.1: "Each key MUST be used with exactly one algorithm,
and this MUST be checked when the cryptographic operation is performed." And
§2.1, the attack it is written against: a verifier that lets the token's `alg`
pick the primitive can be made to run HMAC with an RSA public key as the
secret (CVE-2015-9235 and its many siblings), or `none`.

So `VerificationKey` has **one constructor per (algorithm, key type) pair**.
An RSA key is `.rs256 k` and nothing else; a P-256 key is `.es256 k`. The
constructor *is* the binding: there is no `alg` field that could disagree with
the material, no RSA key that a header can talk into ES256, and no HMAC
constructor at all. `VerificationKey.verify` dispatches on the key — never on a
string from the token — and `Jose.Rfc7515` admits a token only when its header
names the algorithm its key is bound to.

A future algorithm over an existing key type (PS256 over an RSA key, say) is a
new constructor, `.ps256 (k : Crypto.Rs256.PublicKey)`: the same material, a
different binding, and still one algorithm per key.

## ES256 signatures are `R ‖ S`, and the conversion is formality-crypto's

RFC 7518 §3.4: the JWS Signature is "a 64-octet sequence", `R` then `S`, each
a 32-octet big-endian integer — **not** the ASN.1 DER that WebAuthn and
OpenSSL's CLI write. `Crypto.Es256.Sig.Raw` is exactly that encoding: its
reader is proved exact (`Sig.Raw.parse_iff`: it accepts a byte string iff it is
the printing of the signature it returns), it refuses a wrong length
(`RawError.length`) and an `R` or `S` outside `[1, n − 1]`
(`RawError.outOfRange`), and the conversion to the DER type `verifyDer` takes
is a bijection (`Sig.Raw.toDer_toRaw`, `Sig.Der.toRaw_toDer`, both `rfl`).
None of that is re-derived here: `verify_es256_iff` and `verify_es256_der`
below state what it gives a JWS.

**High S is accepted.** ECDSA signatures are malleable (`(r, s)` and
`(r, n − s)` both verify, `Crypto.Es256.verify_malleable`), and neither RFC 7518
nor RFC 7515 requires the low form; refusing it would refuse conforming
signers. The decision and its `Formality.Spec` are formality-crypto's
(`Crypto.Es256.derHighSSpec`, `Crypto/Es256/Sig.lean`). What a JWS caller must
know: **a signature does not identify a token** — never deduplicate or cache a
JWS by its signature segment.
-/

/-! ## What is exposed here, and why (spelling is interface; readers are hidden behind their laws)

* **Spelling** — `Alg.wire`, `VerificationKey.kty`, `base64urlUInt`,
  `base64urlCoord`: the exact strings a JWS header and a JWK carry; every
  publisher's law is stated over them.
* **Tables** — `Alg.all` (the list metadata is rendered from) and
  `VerificationKey.alg` (the algorithm a key's constructor *is*: the binding
  rule of RFC 8725 §3.1, which a client decides of literal keys).
* **Specifications** — `VerificationKey.Fit` (a Prop) and
  `VerificationKey.verify` (the noncomputable dispatch to the standard's
  verification: what "the signature verified" means).
* **Derived decidable equality** — a function of the type.
* **Hidden** — the readers `Alg.ofWire?` (through `ofWire?_eq_some`,
  `ofWire?_wire`, `ofWire?_none`) and `p256Coord?`; `VerificationKey.canonical`
  (through `canonical_alg`); the projections `rsa?`, `ec?`, which only run-time
  code and this package's own proofs use. -/

namespace Jose

/-- **The JWS algorithms this package verifies** (RFC 7518 §3.1's registry,
restricted). Not `none`, not `HS256`: there is no constructor for them, so no
path from a header value to them. -/
inductive Alg where
  /-- RSASSA-PKCS1-v1_5 using SHA-256 (RFC 7518 §3.3). -/
  | rs256
  /-- ECDSA using P-256 and SHA-256 (RFC 7518 §3.4). -/
  | es256
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- The `alg` Header Parameter value (RFC 7518 §3.1). -/
@[expose] def Alg.wire : Alg → String
  | .rs256 => "RS256"
  | .es256 => "ES256"

instance : ToString Alg := ⟨Alg.wire⟩

/-- Every algorithm, once. The list metadata documents are rendered from
(`token_endpoint_auth_signing_alg_values_supported`, RFC 8414 §2). -/
@[expose] def Alg.all : List Alg := [.rs256, .es256]

theorem Alg.mem_all (a : Alg) : a ∈ Alg.all := by cases a <;> simp [Alg.all]

/-- Read an `alg` value: exactly the strings `wire` writes, case-sensitively
(RFC 7515 §4.1.1: "a case-sensitive ASCII string"). -/
def Alg.ofWire? (s : String) : Option Alg := Alg.all.find? (·.wire == s)

theorem Alg.wire_injective {a b : Alg} (h : a.wire = b.wire) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem Alg.ofWire?_wire (a : Alg) : Alg.ofWire? a.wire = some a := by
  cases a <;> rfl

/-- **What `ofWire?` reads is what `wire` writes**: the round trip, in the
direction a verifier needs — an accepted header value *is* the algorithm's name. -/
theorem Alg.ofWire?_eq_some {s : String} {a : Alg} : Alg.ofWire? s = some a ↔ a.wire = s := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · rintro rfl; exact Alg.ofWire?_wire a

theorem Alg.ofWire?_none {s : String} (h : ∀ a : Alg, a.wire ≠ s) : Alg.ofWire? s = none := by
  cases hs : Alg.ofWire? s with
  | none => rfl
  | some a => exact absurd (Alg.ofWire?_eq_some.mp hs) (h a)

/-- `none` is not an algorithm here (RFC 7518 §3.6). -/
theorem Alg.ofWire?_none_alg : Alg.ofWire? "none" = none := (rfl)

/-- `HS256` is not an algorithm here: the classic confusion has nothing to be
confused with. -/
theorem Alg.ofWire?_hs256 : Alg.ofWire? "HS256" = none := (rfl)

/-! ### Nothing signals `none` (RFC 7518 §3.6)

"In order to mitigate downgrade attacks, applications MUST NOT signal
acceptance of Unsecured JWSs at a global level." This stack does not signal it
per object either, because it does not accept them at all
(`Jose.Theory.alg_none_always_rejected`); the remaining risk is a document that
*says* it does — an algorithm list in metadata, or a JWK's `alg` member — and a
peer that believes it. Every such list this stack renders is a list of `Alg`
values, so it is a theorem about the type that no entry reads `none`: there is
no constructor whose name it is. -/

/-- **No algorithm here is named `none`.** -/
theorem Alg.wire_ne_none (a : Alg) : a.wire ≠ "none" := by
  cases a <;> decide

/-- **A rendered algorithm list never advertises `none`** — whichever
algorithms it holds. What a metadata document renders from `Alg` values
(`token_endpoint_auth_signing_alg_values_supported` from `Alg.all`,
an authorization server's `asMetadata_signing_algs`) inherits it. -/
theorem Alg.none_not_mem_wires (l : List Alg) : "none" ∉ l.map Alg.wire := by
  simp only [List.mem_map, not_exists, not_and]
  intro a _ h
  exact a.wire_ne_none h

/-! ## Verification keys -/

/-- **A verification key: key material bound to its one algorithm.**

The constructor is the algorithm (RFC 8725 §3.1). Each key type carries its
own fitness by type, so an unfit key has no inhabitant:

* `rs256` — a `Crypto.Rs256.PublicKey`: at least 2048 bits (RFC 7518 §3.3) and
  an odd `e ≥ 3` (RFC 8017 §3.1);
* `es256` — a `Crypto.Es256.PublicKey`: a point of P-256, proved on the curve
  (`onCurve`; from a JWK, by deciding `P256.OnCurve` — `Crypto.Es256.PublicKey.ofPoint?`).
  An invalid-curve key is not a value of this type. -/
inductive VerificationKey where
  | rs256 (key : Crypto.Rs256.PublicKey)
  | es256 (key : Crypto.Es256.PublicKey)
  deriving @[expose] DecidableEq

/-- The one algorithm this key is used with. A function of the constructor,
not a field: it cannot disagree with the material. -/
@[expose] def VerificationKey.alg : VerificationKey → Alg
  | .rs256 _ => .rs256
  | .es256 _ => .es256

/-- **What it means for a JWS signature to verify under this key, with this
key's algorithm** — the specification, not an implementation.

`signingInput` is RFC 7515 §5.2 step 8's ASCII bytes; `signature` the decoded
third segment. The algorithm is the key's constructor; nothing here reads a
header.

* RS256 — RFC 8017 §8.2.2's RSASSA-PKCS1-v1_5 / SHA-256 verification
  (`Crypto.Rs256.verifySpec`).
* ES256 — RFC 7518 §3.4's validation: the signature must be a 64-octet `R ‖ S`
  with both halves in `[1, n − 1]` (`Sig.Raw.parse`, exact), then FIPS 186-5
  §6.4.2's ECDSA P-256 / SHA-256 over the signing input
  (`Crypto.Es256.verifySpec`). "If it is not a 64-octet sequence, the
  validation has failed": `false`.

**Stated over formality-crypto's specification constants, which link no
OpenSSL**. Until then this function WAS OpenSSL
(`Crypto.rs256Verify`, `Crypto.Es256.verifyRaw`, `@[extern]`s), so every module
that stated what a valid signature is — `VerifiedJwt`'s `certified` field
among them — linked OpenSSL, and a Worker could not name a certificate.
Now each host evaluates it through its own implementation and one named
axiom: natively `VerificationKey.verifyOpenssl` and `verifyOpenssl_eq`
(`Jose.Rfc.Rfc7518.Openssl`), on a Worker the crypto effect's verdict-typed
operations (`Jose.primCheck`).

`noncomputable`: it is a specification. A program that wants a verdict asks
an evaluator (`SigCheck`), whose answer carries the proof it equals this. -/
@[expose] noncomputable def VerificationKey.verify : VerificationKey → (signingInput signature : ByteArray) → Bool
  | .rs256 k, m, s => Crypto.Rs256.verifySpec k m s
  | .es256 k, m, s =>
    match Crypto.Es256.Sig.Raw.parse s with
    | .ok r => Crypto.Es256.verifySpec k.x k.y m r.signature
    | .error _ => false

/-- The JWK `kty` of the key's type (RFC 7518 §6.1): `RSA` or `EC`. A
function of the constructor, as `alg` is. -/
@[expose] def VerificationKey.kty : VerificationKey → String
  | .rs256 _ => "RSA"
  | .es256 _ => "EC"

/-- **The key in its canonical octets**: an RSA key with `n` and `e` minimal
(`Crypto.Rs256.PublicKey.canonical`, RFC 7518 §2) — the octets a published JWK
carries, so the key a publisher's own verifier holds is the one its document
reads back as. A P-256 key has one encoding already (two 32-octet
coordinates), so it is itself. -/
def VerificationKey.canonical : VerificationKey → VerificationKey
  | .rs256 k => .rs256 k.canonical
  | .es256 k => .es256 k

/-- Canonicalising never moves a key to another algorithm. -/
theorem VerificationKey.canonical_alg (k : VerificationKey) : k.canonical.alg = k.alg := by
  cases k <;> rfl

/-- The RSA key of a verification key, if it is one. -/
def VerificationKey.rsa? : VerificationKey → Option Crypto.Rs256.PublicKey
  | .rs256 k => some k
  | .es256 _ => none

/-- The EC key of a verification key, if it is one. -/
def VerificationKey.ec? : VerificationKey → Option Crypto.Es256.PublicKey
  | .es256 k => some k
  | .rs256 _ => none

/-- What a key's type guarantees about it: RS256 fitness, or being a point of
P-256. -/
@[expose] def VerificationKey.Fit : VerificationKey → Prop
  | .rs256 k => Crypto.Rs256.Fit k.n k.e
  | .es256 k => Crypto.P256.OnCurve k.x.val k.y.val

/-- **Every verification key is fit** — by its type, for every value. -/
theorem VerificationKey.fit (k : VerificationKey) : k.Fit := by
  cases k with
  | rs256 k => exact k.fit
  | es256 k => exact k.onCurve

theorem VerificationKey.verify_rs256 (k : Crypto.Rs256.PublicKey) (m s : ByteArray) :
    (VerificationKey.rs256 k).verify m s = Crypto.Rs256.verifySpec k m s := (rfl)

/-- **An ES256 JWS signature verifies iff it is the `R ‖ S` printing of a
signature that verifies.** The exactness is `Sig.Raw.parse_iff`'s: no other
byte string — shortened, padded, DER, out of range — reaches the verifier. -/
theorem VerificationKey.verify_es256_iff (k : Crypto.Es256.PublicKey) (m s : ByteArray) :
    (VerificationKey.es256 k).verify m s = true ↔
      ∃ r : Crypto.Es256.Sig.Raw, r.bytes = s ∧ Crypto.Es256.verifySpec k.x k.y m r.signature = true := by
  simp only [VerificationKey.verify]
  constructor
  · intro h
    split at h
    · rename_i r hp
      exact ⟨r, Crypto.Es256.Sig.Raw.bytes_of_parse hp, h⟩
    · cases h
  · rintro ⟨r, rfl, hv⟩
    rw [Crypto.Es256.Sig.Raw.parse_bytes]
    exact hv

/-- **The same through WebAuthn's encoding**: an ES256 JWS signature verifies
iff some DER signature, converted to `R ‖ S`, prints as it and verifies. The
conversion `Sig.Der.toRaw` is a bijection with inverse `Sig.Raw.toDer`
(`Sig.Der.toRaw_toDer`, `Sig.Raw.toDer_toRaw`), and the two encodings carry one
`Signature` value (`Sig.Der.toRaw` keeps it), so the verdict does not depend on
the encoding. -/
theorem VerificationKey.verify_es256_der (k : Crypto.Es256.PublicKey) (m s : ByteArray) :
    (VerificationKey.es256 k).verify m s = true ↔
      ∃ d : Crypto.Es256.Sig.Der, d.toRaw.bytes = s ∧
        Crypto.Es256.verifySpec k.x k.y m d.signature = true := by
  rw [VerificationKey.verify_es256_iff]
  constructor
  · rintro ⟨r, hb, hv⟩
    exact ⟨r.toDer, by rw [Crypto.Es256.Sig.Raw.toDer_toRaw]; exact hb, hv⟩
  · rintro ⟨d, hb, hv⟩
    exact ⟨d.toRaw, hb, hv⟩

/-- RFC 7518 §3.4: "If it is not a 64-octet sequence, the validation has
failed." Every ES256 signature that verifies is 64 octets. -/
theorem VerificationKey.verify_es256_size {k : Crypto.Es256.PublicKey} {m s : ByteArray}
    (h : (VerificationKey.es256 k).verify m s = true) : s.size = 64 := by
  obtain ⟨r, rfl, -⟩ := (VerificationKey.verify_es256_iff k m s).mp h
  exact Crypto.Es256.Sig.Raw.size_bytes r

/-! ## EC public key coordinates (RFC 7518 §6.2.1) -/

/-- A P-256 coordinate from a JWK's decoded `x` or `y`: exactly 32 octets.

RFC 7518 §6.2.1.2: "The length of this octet string MUST be the full size of a
coordinate for the curve specified in the "crv" parameter" (and §6.2.1.3 the
same for `y`). For P-256 that is 32; a shortened or zero-padded coordinate is
refused, not re-padded — a lenient reader would give one key two spellings. -/
def p256Coord? (b : ByteArray) : Option Crypto.P256.Coord := Crypto.P256.Coord.ofBytes? b

theorem p256Coord?_length {b : ByteArray} {c : Crypto.P256.Coord} (h : p256Coord? b = some c) :
    b.size = 32 :=
  Crypto.P256.Coord.size_of_ofBytes? h

/-- **The coordinate as a JWK publishes it** (RFC 7518 §6.2.1.2 `x`,
§6.2.1.3 `y`): the unpadded base64url of its **full 32 octets**, leading zero
octets kept (`Crypto.P256.Coord.bytes`). *Not* Base64urlUInt (§2, below):
"The length of this octet string MUST be the full size of a coordinate for the
curve specified in the "crv" parameter", so where `n` and `e` drop leading
zeros, a coordinate keeps them. A coordinate is a `Crypto.P256.Coord`, a list
of exactly 32 octets by type, so there is no wrong length to write; what could
still go wrong is the encoder, and `Jose.Theory.coordinateSpec` pins it
against the plausible one — Base64urlUInt reused for `x` and `y` because they
are big integers too, which drops the leading zero octet one key in 256 has.
Our reader refuses that key (`p256Coord?`, `JwkRefusal.coordinateLength`). -/
@[expose] def base64urlCoord (c : Crypto.P256.Coord) : String :=
  Rfc4648.encodeString .base64urlUnpadded c.bytes

/-- What `base64urlCoord` writes decodes to the coordinate's 32 octets. -/
theorem decode_base64urlCoord (c : Crypto.P256.Coord) :
    Rfc4648.decode .base64urlUnpadded (base64urlCoord c) = some c.bytes :=
  Rfc4648.decode_encodeString _ _

/-- …and the reader takes them back to the coordinate. -/
theorem p256Coord?_bytes (c : Crypto.P256.Coord) : p256Coord? c.bytes = some c :=
  Crypto.P256.Coord.ofBytes?_bytes c

/-! ## Base64urlUInt (RFC 7518 §2)

"The representation of a positive or zero integer value as the base64url
encoding of the value's unsigned big-endian representation as an octet
sequence. The octet sequence MUST utilize the minimum number of octets needed
to represent the value. Zero is represented as BASE64URL(single zero-valued
octet), which is "AA"." A JWK's `n` and `e` are Base64urlUInt (§6.3.1.1,
§6.3.1.2).

**Writing.** `base64urlUInt` encodes the value's *minimal* octets
(`Crypto.BigEndian.minimalBytes`), whatever octets it is handed — so a
publisher built on it is minimal by construction, not by the contract of
whoever produced the bytes (OpenSSL's `BN_bn2bin`, for our own keys).
`Jose.Theory.base64urlUIntSpec` pins it against the classic wrong encoder, a
two's-complement serializer that keeps a sign octet.

**Reading: not a strengthening we adopt.** `readRsaKey` accepts a non-minimal
`n` or `e` (a leading zero octet) and reads its value. The rule is a MUST on
the *producer*; refusing what a non-conforming producer sends would be our
choice, and there is no attack to name for it: every rule `Crypto.Rs256.Fit`
checks is on the value (a padded short modulus is still short,
`Jose.Theory.Jwk.modulus_floor`), and OpenSSL reads the octets as the same
integer. The bug it would catch is real and common (Java's
`BigInteger.toByteArray`), so refusing it costs interoperability with real
issuers for nothing. Wycheproof grades the analogous laxity in ECDSA's DER
integers "LEGACY … typically leads to no vulnerability" (`MissingZero`); its
concern there is signature malleability, which a *key* encoding does not have.
Declared here, as the decision not to strengthen the standard. -/

/-- **RFC 7518 §2's Base64urlUInt** of the value `b` holds: the unpadded
base64url of its minimal octets. -/
@[expose] def base64urlUInt (b : ByteArray) : String :=
  Rfc4648.encodeString .base64urlUnpadded (Crypto.BigEndian.minimalBytes b)

/-- What `base64urlUInt` writes decodes to the minimal octets of the value. -/
theorem decode_base64urlUInt (b : ByteArray) :
    Rfc4648.decode .base64urlUnpadded (base64urlUInt b) = some (Crypto.BigEndian.minimalBytes b) :=
  Rfc4648.decode_encodeString _ _

/-- **Base64urlUInt is a function of the value**: two octet strings holding
one integer are written the same, leading zero octets or not. -/
theorem base64urlUInt_congr {a b : ByteArray}
    (h : Crypto.BigEndian.ofBytes a.data.toList = Crypto.BigEndian.ofBytes b.data.toList) :
    base64urlUInt a = base64urlUInt b := by
  unfold base64urlUInt
  rw [Crypto.BigEndian.minimalBytes_congr h]

/-! The three examples below are CITED, not computed: the
base64url codec's bodies are not interface, so the kernel is not asked to
run `Rfc4648.encodeString`. Each reads its octets through RFC 4648 §4 as
theorems — `Rfc4648.Scheme.encode_bits6_cons3` (a 24-bit group) and
`Rfc4648.Scheme.encode_bits6_one` (a final single octet), with no `=`
(`Rfc4648.Scheme.padding_of_padded_false`) — and only the table lookups are decided. The minimal-octets step cites
`Crypto.BigEndian.minimalBytes_eq_iff` (minimal, and the same value) rather
than running `minimalBytes`. -/

/-- **RFC 7518 §6.3.1.2's example, kernel-checked:** 65537 is `AQAB`. -/
theorem base64urlUInt_65537 : base64urlUInt ⟨#[1, 0, 1]⟩ = "AQAB" := by
  have hm : Crypto.BigEndian.minimalBytes ⟨#[1, 0, 1]⟩ = ⟨#[1, 0, 1]⟩ :=
    Crypto.BigEndian.minimalBytes_eq_iff.mpr ⟨by decide, rfl⟩
  rw [base64urlUInt, hm, Rfc4648.encodeString_eq_ofList]
  show String.ofList ((Rfc4648.Encoding.base64urlUnpadded.scheme.encode [1, 0, 1]).map _) = _
  rw [Rfc4648.Scheme.encode_bits6_cons3 _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q, Rfc4648.Scheme.encode_nil]
  kernel_decide

/-- …and zero is `AA` (§2). -/
theorem base64urlUInt_zero : base64urlUInt ⟨#[0]⟩ = "AA" := by
  have hm : Crypto.BigEndian.minimalBytes ⟨#[0]⟩ = ⟨#[0]⟩ :=
    Crypto.BigEndian.minimalBytes_eq_iff.mpr ⟨by decide, rfl⟩
  rw [base64urlUInt, hm, Rfc4648.encodeString_eq_ofList]
  show String.ofList ((Rfc4648.Encoding.base64urlUnpadded.scheme.encode [0]).map _) = _
  rw [Rfc4648.Scheme.encode_bits6_one _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q, Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded]
  kernel_decide

/-- …and the leading zero octet a two's-complement writer would keep is gone:
`[0x00, 0x80]` (128, signed) is written as `[0x80]`, `gA`. -/
theorem base64urlUInt_drops_sign_octet : base64urlUInt ⟨#[0, 0x80]⟩ = "gA" := by
  have hm : Crypto.BigEndian.minimalBytes ⟨#[0, 0x80]⟩ = ⟨#[0x80]⟩ :=
    Crypto.BigEndian.minimalBytes_eq_iff.mpr
      ⟨by decide, by simp [Crypto.BigEndian.ofBytes_cons]⟩
  rw [base64urlUInt, hm, Rfc4648.encodeString_eq_ofList]
  show String.ofList ((Rfc4648.Encoding.base64urlUnpadded.scheme.encode [0x80]).map _) = _
  rw [Rfc4648.Scheme.encode_bits6_one _ Rfc4648.base64urlUnpadded_bits Rfc4648.base64urlUnpadded_q, Rfc4648.Scheme.padding_of_padded_false _ Rfc4648.base64urlUnpadded_padded]
  kernel_decide

end Jose
