-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.BigEndian
public import Spec
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.BigEndian

public section

/-!
# `Crypto.RsaKey` — an RS256 public key, with no verifier in it

The key half of `Crypto.Rsa`: `Rs256.PublicKey` and its fitness rules
(RFC 7518 §3.3's 2048-bit floor, RFC 8017 §3.1's odd modulus and odd
`e ≥ 3`), `ofBytes`, `canonical` and `oddModulusSpec`. Split out on 2026-11-12
for the reason `Crypto.Aead.Core` was: the crypto primitive
interface (`Crypto.Prim.Core`) takes an RS256 key as an operation's argument,
and a module that names one must not link `lean_rs256_verify` (a Worker's
module links no OpenSSL). Named `RsaKey`, not `Rsa.Key`: a closure pin that
forbids the verifier (`#forbid_runtime_imports … : Crypto.Rsa`) compares name
prefixes, so a key module under `Crypto.Rsa` would be forbidden with it.
Every name is unchanged; `Crypto.Rsa` imports this. The design is
`Crypto.Rsa`'s module docstring.
-/

namespace Crypto

/-! ## The key: RFC 7518 §3.3's floor and RFC 8017 §3.1's exponent, by type

**`rs256Verify` takes an `Rs256.PublicKey`, and a `PublicKey` carries a proof
that it is fit for RS256**. Before 2026-11-07 it took two raw
byte arrays and OpenSSL verified under whatever it was given — and OpenSSL is
not the guard one might assume:

* **A 1024-bit modulus verifies.** `EVP_DigestVerify` applies no key-size
  policy (security levels are libssl's, not libcrypto's). RFC 7518 §3.3: "A key
  of size 2048 bits or larger MUST be used with these algorithms." The floor
  was checked where the stack *signs* (`SigningKey.load`) and nowhere it
  verifies, so an issuer publishing a short key had its tokens accepted by
  every relying party on the stack.
* **`e = 1` makes verification a no-op.** OpenSSL does not validate an RSA
  public key on import or use — RFC 8017 §6 leaves that to the application,
  and `EVP_PKEY_public_check` is OpenSSL's validator — so `EVP_PKEY_fromdata`
  accepts `e = 1`, and `EVP_DigestVerify` then accepts the PKCS#1 v1.5
  encoding of the message's hash *as its own signature* (`s¹ = s`): anyone can
  sign anything under that key. Measured against OpenSSL 3.6.2, and re-measured
  by every gate run: `runRs256E1Differential` in `test/CryptoTest.lean` drives
  the C binding itself with `e = 1` and fails, saying so, the day OpenSSL
  starts refusing it. RFC 8017 §3.1 makes `e` an integer in `[3, n − 1]`
  coprime to `λ(n)`; `λ(n)` is even, so `e` is odd.
* **`n` is odd.** RFC 8017 §3.1: "the RSA modulus n is a product of u distinct
  odd primes". OpenSSL refuses an even modulus at use, but only because its
  Montgomery arithmetic needs an odd one ("no inverse"), not as a key check;
  the rule is stated here so it does not rest on that accident.

All three are **correctness** (a standard's MUST, CLAUDE.md's first kind), so
they are fields rather than checks: there is no `PublicKey` a short, even or
`e = 1` key inhabits, and so no call of `rs256Verify` that verifies under one. The two
size bounds are the C binding's (`lean_rs256_verify` refuses `n` over 2048
octets and `e` over 8 before touching OpenSSL); stating them here means a key
this type admits is one the binding will actually try, rather than one it
silently refuses at every call.

**Not adopted, deliberately:** FIPS 186-5 §A.1.1's `2¹⁶ < e < 2²⁵⁶`. It is a
key-*generation* rule; RFC 8017 permits `e = 3`, a conforming issuer may hold
such a key, and the attack it guards against (Bleichenbacher 2006 signature
forgery) needs a verifier that parses PKCS#1 padding laxly, which OpenSSL's
does not. Refusing `e = 3` would refuse a conforming peer with no attack to
name — "careful in what we refuse". Our own keys are `e = 65537`
(`EVP_RSA_gen`). -/

namespace Rs256

/-- RFC 7518 §3.3: "A key of size 2048 bits or larger MUST be used".
`@[expose]`, like the two bounds below: a standard's (or the binding's) constant,
which `Fit` is decided against at call sites. -/
@[expose] def minModulusBits : Nat := 2048

/-- The binding's bound on `n`, in octets (16384 bits): `lean_rs256_verify`
returns false above it without asking OpenSSL. -/
@[expose] def maxModulusOctets : Nat := 2048

/-- The binding's bound on `e`, in octets (64 bits); OpenSSL itself refuses a
public exponent over 64 bits for a modulus over 3072 bits. -/
@[expose] def maxExponentOctets : Nat := 8

/-- **What makes `(n, e)` an RS256 verification key.** A structure of
propositions, so each rule is named where a proof uses it. -/
structure Fit (n e : ByteArray) : Prop where
  /-- RFC 7518 §3.3: `n` has at least 2048 bits, i.e. `n ≥ 2²⁰⁴⁷`. Stated on
  the value, so leading zero octets cannot pad a short modulus past it. -/
  modulusBits : 2 ^ (minModulusBits - 1) ≤ BigEndian.ofBytes n.data.toList
  /-- RFC 8017 §3.1: `n` is a product of distinct odd primes, so odd. -/
  modulusOdd : BigEndian.ofBytes n.data.toList % 2 = 1
  /-- The binding's bound (`maxModulusOctets`). -/
  modulusOctets : n.size ≤ maxModulusOctets
  /-- The binding's bound (`maxExponentOctets`). -/
  exponentOctets : e.size ≤ maxExponentOctets
  /-- RFC 8017 §3.1: `e` is coprime to the even `λ(n)`, so odd. -/
  exponentOdd : BigEndian.ofBytes e.data.toList % 2 = 1
  /-- RFC 8017 §3.1: `e ≥ 3`. With `exponentOdd` this excludes exactly `e = 1`,
  the key under which every hash encoding is its own signature. -/
  exponentMin : 3 ≤ BigEndian.ofBytes e.data.toList

instance (n e : ByteArray) : Decidable (Fit n e) :=
  decidable_of_iff
    (2 ^ (minModulusBits - 1) ≤ BigEndian.ofBytes n.data.toList ∧
      BigEndian.ofBytes n.data.toList % 2 = 1 ∧ n.size ≤ maxModulusOctets ∧
      e.size ≤ maxExponentOctets ∧ BigEndian.ofBytes e.data.toList % 2 = 1 ∧
      3 ≤ BigEndian.ofBytes e.data.toList)
    ⟨fun ⟨a, g, b, c, d, f⟩ => ⟨a, g, b, c, d, f⟩, fun ⟨a, g, b, c, d, f⟩ => ⟨a, g, b, c, d, f⟩⟩

/-- **An RSA public key fit for RS256.** `fit` is a field, so a key below
RFC 7518 §3.3's floor, or with a modulus or exponent RFC 8017 §3.1 does not
allow, has no inhabitant. Built from untrusted bytes by `ofBytes`. -/
structure PublicKey where
  /-- Modulus, big-endian unsigned (a JWK's `n`, base64url-decoded). -/
  n : ByteArray
  /-- Public exponent, big-endian unsigned (a JWK's `e`; usually `AQAB`). -/
  e : ByteArray
  fit : Fit n e
  -- Equality is the key's: same modulus, same exponent (`fit` is a proof).
  -- Needed so a registration holding a key (a confidential client's JWKS,
  -- in the authorization server) can be compared.
  deriving @[expose] DecidableEq

/-- Bits in a big-endian unsigned integer, leading zero octets not counted:
what `Defect.modulusTooShort` reports. (A report, not the rule: the rule is
`Fit.modulusBits`, on the value.) -/
def bitLength (b : ByteArray) : Nat :=
  match b.data.toList.dropWhile (· == 0) with
  | [] => 0
  | x :: rest => rest.length * 8 + (Nat.log2 x.toNat + 1)

/-- Why `(n, e)` is not an RS256 key. Carries sizes and small numbers, never
the key. -/
inductive Defect where
  /-- `n` is over `maxModulusOctets` octets: the binding would refuse it. -/
  | modulusTooLong (octets : Nat)
  /-- `e` is over `maxExponentOctets` octets: the binding would refuse it. -/
  | exponentTooLong (octets : Nat)
  /-- RFC 7518 §3.3: under 2048 bits. -/
  | modulusTooShort (bits : Nat)
  /-- RFC 8017 §3.1: `n` even, so not a product of odd primes. -/
  | modulusEven
  /-- RFC 8017 §3.1: `e` even (including `e = 0`). -/
  | exponentEven
  /-- RFC 8017 §3.1: `e < 3`, which for an odd `e` is `e = 1`. -/
  | exponentTooSmall (e : Nat)
  deriving Repr, @[expose] DecidableEq, Inhabited

def Defect.toString : Defect → String
  | .modulusTooLong o => s!"RSA modulus is {o} octets; the RS256 binding accepts at most {maxModulusOctets}"
  | .exponentTooLong o => s!"RSA exponent is {o} octets; the RS256 binding accepts at most {maxExponentOctets}"
  | .modulusTooShort b => s!"RSA modulus is {b} bits; RFC 7518 §3.3 requires at least {minModulusBits}"
  | .modulusEven => "RSA modulus is even; RFC 8017 §3.1 requires a product of odd primes"
  | .exponentEven => "RSA exponent is even; RFC 8017 §3.1 requires an odd e"
  | .exponentTooSmall e => s!"RSA exponent is {e}; RFC 8017 §3.1 requires e ≥ 3 (e = 1 makes every hash its own signature)"

instance : ToString Defect := ⟨Defect.toString⟩

/-- **The key at `(n, e)`, or the first rule it breaks.** The size bounds are
checked first, so no arithmetic is done on an over-long attacker-supplied
array. -/
def PublicKey.ofBytes (n e : ByteArray) : Except Defect PublicKey :=
  if hn : n.size ≤ maxModulusOctets then
  if he : e.size ≤ maxExponentOctets then
  if hb : 2 ^ (minModulusBits - 1) ≤ BigEndian.ofBytes n.data.toList then
  if hno : BigEndian.ofBytes n.data.toList % 2 = 1 then
  if ho : BigEndian.ofBytes e.data.toList % 2 = 1 then
  if hm : 3 ≤ BigEndian.ofBytes e.data.toList then
    .ok ⟨n, e, hb, hno, hn, he, ho, hm⟩
  else .error (.exponentTooSmall (BigEndian.ofBytes e.data.toList))
  else .error .exponentEven
  else .error .modulusEven
  else .error (.modulusTooShort (bitLength n))
  else .error (.exponentTooLong e.size)
  else .error (.modulusTooLong n.size)

/-- `ofBytes` keeps the bytes it was given. -/
theorem PublicKey.ofBytes_bytes {n e : ByteArray} {k : PublicKey}
    (h : PublicKey.ofBytes n e = .ok k) : k.n = n ∧ k.e = e := by
  unfold PublicKey.ofBytes at h
  by_cases hn : n.size ≤ maxModulusOctets <;> simp only [hn, dite_true, dite_false, reduceCtorEq] at h
  by_cases he : e.size ≤ maxExponentOctets <;> simp only [he, dite_true, dite_false, reduceCtorEq] at h
  by_cases hb : 2 ^ (minModulusBits - 1) ≤ BigEndian.ofBytes n.data.toList <;>
    simp only [hb, dite_true, dite_false, reduceCtorEq] at h
  by_cases hno : BigEndian.ofBytes n.data.toList % 2 = 1 <;>
    simp only [hno, dite_true, dite_false, reduceCtorEq] at h
  by_cases ho : BigEndian.ofBytes e.data.toList % 2 = 1 <;> simp only [ho, dite_true, dite_false, reduceCtorEq] at h
  by_cases hm : 3 ≤ BigEndian.ofBytes e.data.toList <;> simp only [hm, dite_true, dite_false, reduceCtorEq] at h
  cases h; exact ⟨rfl, rfl⟩

/-- **`ofBytes` refuses exactly the unfit keys** — completeness as well as
soundness, so the floor refuses nothing RFC 7518 §3.3 and RFC 8017 §3.1 allow
(the "careful in what we refuse" half). -/
theorem PublicKey.ofBytes_ok_iff (n e : ByteArray) :
    (∃ k, PublicKey.ofBytes n e = .ok k) ↔ Fit n e := by
  constructor
  · rintro ⟨k, h⟩
    have ⟨hn, he⟩ := PublicKey.ofBytes_bytes h
    subst hn; subst he; exact k.fit
  · intro ⟨hb, hno, hn, he, ho, hm⟩
    refine ⟨⟨n, e, hb, hno, hn, he, ho, hm⟩, ?_⟩
    simp only [PublicKey.ofBytes, hn, he, hb, hno, ho, hm, dite_true]

/-- **RFC 8017 §3.1's `e ≤ n − 1` is a consequence, not a check.** An exponent
of at most 64 bits is below a modulus of at least 2048. -/
theorem Fit.exponent_lt_modulus {n e : ByteArray} (h : Fit n e) :
    BigEndian.ofBytes e.data.toList < BigEndian.ofBytes n.data.toList := by
  have hl := BigEndian.ofBytes_lt e.data.toList
  have hs : e.data.toList.length ≤ 8 := by
    have := h.exponentOctets
    simp only [Array.length_toList, maxExponentOctets] at *
    exact this
  have h64 : 256 ^ e.data.toList.length ≤ 2 ^ 2047 :=
    calc 256 ^ e.data.toList.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hs
      _ = 2 ^ 64 := by rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      _ ≤ 2 ^ 2047 := Nat.pow_le_pow_right (by decide) (by decide)
  have := h.modulusBits
  simp only [minModulusBits] at this
  omega

/-! ### The canonical octets of a key (RFC 7518 §2, §6.3.1)

A `PublicKey` holds the octets it was built from: `ofBytes` keeps them
(`ofBytes_bytes`), and every rule of `Fit` but the two binding bounds is on
the *value*, so a modulus with leading zero octets is the same key as without
them. RFC 7518 §2 requires a *publisher* to write the minimal octets — "the
minimum number of octets needed to represent the value", 65537 as `AQAB`
(§6.3.1.2) — and `canonical` is the key written that way. It is what
`Jose.PublicJwk` publishes and verifies with, so the published document and
the trusted key are one octet string, minimal by construction rather than by
OpenSSL's `BN_bn2bin` contract (which is where our keys' octets come from,
`Crypto.publicBytesOfPem`, and which does happen to be minimal).

A reader is not made to refuse a non-minimal key: see `Jose.readRsaKey`. -/

/-- **The key with its canonical octets**: `n` and `e` minimal. Fit, because
`Fit` is a property of the values (and of sizes no larger than before).

Specified by `canonical_n` and `canonical_e` (its octets are `BigEndian.minimalBytes`
of the key's); hidden. -/
def PublicKey.canonical (k : PublicKey) : PublicKey where
  n := BigEndian.minimalBytes k.n
  e := BigEndian.minimalBytes k.e
  fit :=
    { modulusBits := by rw [BigEndian.ofBytes_minimalBytes]; exact k.fit.modulusBits
      modulusOdd := by rw [BigEndian.ofBytes_minimalBytes]; exact k.fit.modulusOdd
      modulusOctets := BigEndian.size_minimalBytes_le (by decide) k.fit.modulusOctets
      exponentOctets := BigEndian.size_minimalBytes_le (by decide) k.fit.exponentOctets
      exponentOdd := by rw [BigEndian.ofBytes_minimalBytes]; exact k.fit.exponentOdd
      exponentMin := by rw [BigEndian.ofBytes_minimalBytes]; exact k.fit.exponentMin }

@[simp] theorem PublicKey.canonical_n (k : PublicKey) : k.canonical.n = BigEndian.minimalBytes k.n := (rfl)
@[simp] theorem PublicKey.canonical_e (k : PublicKey) : k.canonical.e = BigEndian.minimalBytes k.e := (rfl)

/-- The canonical key's octets are minimal (RFC 7518 §2). -/
theorem PublicKey.canonical_isMinimal (k : PublicKey) :
    BigEndian.IsMinimal k.canonical.n.data.toList ∧ BigEndian.IsMinimal k.canonical.e.data.toList := by
  simp [PublicKey.canonical, BigEndian.minimize_isMinimal]

/-- …and they are the key's values: the same modulus and exponent. -/
theorem PublicKey.canonical_values (k : PublicKey) :
    BigEndian.ofBytes k.canonical.n.data.toList = BigEndian.ofBytes k.n.data.toList ∧
      BigEndian.ofBytes k.canonical.e.data.toList = BigEndian.ofBytes k.e.data.toList :=
  ⟨BigEndian.ofBytes_minimalBytes k.n, BigEndian.ofBytes_minimalBytes k.e⟩

/-- **Keys of equal value have equal canonical forms** — the canonical key is a
function of the modulus and exponent, not of how they were written. -/
theorem PublicKey.canonical_eq_of_values {k k' : PublicKey}
    (hn : BigEndian.ofBytes k.n.data.toList = BigEndian.ofBytes k'.n.data.toList)
    (he : BigEndian.ofBytes k.e.data.toList = BigEndian.ofBytes k'.e.data.toList) :
    k.canonical = k'.canonical := by
  have hn' := BigEndian.minimize_eq_of_ofBytes_eq hn
  have he' := BigEndian.minimize_eq_of_ofBytes_eq he
  simp only [PublicKey.canonical, BigEndian.minimalBytes, hn', he']

/-- **A key's own octets are read back as that key**: `ofBytes` is total on
what a `PublicKey` holds. -/
theorem PublicKey.ofBytes_self (k : PublicKey) : PublicKey.ofBytes k.n k.e = .ok k := by
  obtain ⟨k', h⟩ := (PublicKey.ofBytes_ok_iff k.n k.e).mpr k.fit
  have ⟨hn, he⟩ := PublicKey.ofBytes_bytes h
  rw [h]
  cases k; cases k'
  simp only at hn he
  subst hn; subst he; rfl

/-- Canonicalising twice is canonicalising once. -/
theorem PublicKey.canonical_canonical (k : PublicKey) : k.canonical.canonical = k.canonical :=
  PublicKey.canonical_eq_of_values (BigEndian.ofBytes_minimalBytes _) (BigEndian.ofBytes_minimalBytes _)

/-- **RFC 7518 §6.3.1.2: 65537 is `[1, 0, 1]`** — for every key whose exponent
is 65537, however its octets were written. (The exponent `Fit` admits is odd
and at least 3, `Fit.exponentMin` since 2026-11-07, so `e = 1` is no key.) -/
theorem PublicKey.canonical_e_65537 (k : PublicKey) (h : BigEndian.ofBytes k.e.data.toList = 65537) :
    k.canonical.e.data.toList = [1, 0, 1] :=
  BigEndian.isMinimal_65537 k.canonical_isMinimal.2 (by rw [k.canonical_values.2, h])

/-! ### `n` odd, with a counter

RFC 8017 §3.1's odd modulus was added to `Fit` on 2026-11-09, after the
`e = 1` investigation found the type admitted even moduli. A property with a
plausible wrong version, so it is stated as a `Formality.Spec` over key checks:
the counter is `ofBytes` as it stood before, which a reverted `Fit` would make
the implementation again. -/

/-- A key check: does it admit `(n, e)` as an RS256 verification key? -/
abbrev KeyCheck := ByteArray → ByteArray → Bool

/-- **RFC 8017 §3.1, on the modulus:** a check admits only odd `n`. -/
@[expose] def AdmitsOnlyOddModuli (check : KeyCheck) : Prop :=
  ∀ n e, check n e = true → BigEndian.ofBytes n.data.toList % 2 = 1

/-- The check `ofBytes` performs. -/
def ofBytesAdmits : KeyCheck := fun n e =>
  match PublicKey.ofBytes n e with | .ok _ => true | .error _ => false

/-- The rules before 2026-11-09: every field of `Fit` but `modulusOdd`. -/
def parityBlindAdmits : KeyCheck := fun n e =>
  decide (2 ^ (minModulusBits - 1) ≤ BigEndian.ofBytes n.data.toList ∧ n.size ≤ maxModulusOctets ∧
    e.size ≤ maxExponentOctets ∧ BigEndian.ofBytes e.data.toList % 2 = 1 ∧
    3 ≤ BigEndian.ofBytes e.data.toList)

/-- The witness: `2²⁰⁴⁷` in 256 octets — 2048 bits, every other rule met, even. -/
def evenModulus : ByteArray := ⟨(BigEndian.toBytes 256 (2 ^ 2047)).toArray⟩

-- The threshold lets the elaborator normalise `2²⁰⁴⁷` when it compares terms
-- (a 2048-bit number is cheap); without it, every such comparison warns.
set_option exponentiation.threshold 2048 in
/-- **The odd-modulus Spec.** `ofBytes` admits only odd moduli; the parity-blind
check admits `evenModulus` with `e = 65537`. -/
def oddModulusSpec : Formality.Spec KeyCheck where
  prop := AdmitsOnlyOddModuli
  impl := ofBytesAdmits
  satisfies := by
    intro n e h
    unfold ofBytesAdmits at h
    split at h
    · rename_i k hk
      have hf := (PublicKey.ofBytes_ok_iff n e).mp ⟨k, hk⟩
      exact hf.modulusOdd
    · cases h
  counter := parityBlindAdmits
  rejects := by
    intro h
    have hv : BigEndian.ofBytes evenModulus.data.toList = 2 ^ 2047 := by
      simp [evenModulus, BigEndian.ofBytes_toBytes]
    have hsize : evenModulus.size = 256 := by
      simp [evenModulus, ByteArray.size, BigEndian.length_toBytes]
    have he : BigEndian.ofBytes [1, 0, 1] = 65537 := rfl
    have hodd := h evenModulus ⟨#[1, 0, 1]⟩ (by
      simp only [parityBlindAdmits, decide_eq_true_eq, hv, hsize]
      exact ⟨by decide, by decide, by decide, by rw [he], by rw [he]; decide⟩)
    rw [hv] at hodd
    exact absurd hodd (by decide)

/-! ## The specification of RS256 verification

**`verifySpec` is the function RFC 8017 §8.2.2 defines** — RSASSA-PKCS1-v1_5
verification with SHA-256, under a fit key — *uninterpreted*: an opaque with
no implementation, because implementing RSA here would be the hand-rolled
crypto the project forbids. It is the specification constant of the RS256
primitive, and it lives HERE, beside the key type, so that a module stating
what a valid signature is (formality-jose's `VerificationKey.verify`, the
`certified` field of a `VerifiedJwt`) names no `@[extern]`: a Worker's module
links no OpenSSL.

Every host relates its implementation to it by one named axiom: natively
`Crypto.Prim.Openssl.rs256Verify_standard` (in `Crypto.Rsa`, beside
`lean_rs256_verify`), on a Worker the WebCrypto driver's. It is
`Crypto.Prim.standard.rs256Verify` (`Crypto.Prim.Core`), whose laws
(`Impl.Lawful.rs256_length`) are what `Prim.standard_lawful` assumes of it.

`noncomputable`: a program that tries to *run* the specification does not
compile. (An `opaque` without that keyword compiles to its type's default
value — here, a verifier refusing everything — which would make a program
that evaluated the specification silently refuse every signature.) -/

/-- **RS256 verification, as RFC 8017 §8.2.2 defines it**: `true` iff `sig` is
a valid RSASSA-PKCS1-v1_5 / SHA-256 signature over `msg` under `key`.
Uninterpreted; see the section above. -/
noncomputable opaque verifySpec : PublicKey → (msg sig : ByteArray) → Bool

end Rs256

end Crypto
