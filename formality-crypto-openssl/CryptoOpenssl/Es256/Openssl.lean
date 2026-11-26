-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Es256Key

public section

/-!
# ES256 verification (ECDSA P-256 / SHA-256), natively: OpenSSL

Verify-only, like `Crypto.Rsa`: a relying party — a WebAuthn RP checking an
assertion, a JOSE verifier checking an ES256 JWS — never holds a private key.
The arithmetic is OpenSSL's (`lean_p256_public_check`, `lean_es256_verify` in
`c/crypto.c`): this package writes no point addition, no scalar
multiplication, no modular inverse. CLAUDE.md: hand-rolled crypto is a defect.

* `PublicKey` — a P-256 public key **with a proof that it is on the curve**
  (`onCurve`). Its only constructor that a program reaches with bytes from the
  wire is `PublicKey.ofCoords?`, which asks OpenSSL; the proof it stores comes
  from `OpenSsl.pointCheck_iff`, the axiom saying what OpenSSL's check decides.
* `verify key message sig` — `true` iff `sig` is a valid ECDSA/SHA-256
  signature over `message` under `key`. `sig` is a `Signature`, so its range
  check (FIPS 186-5 §6.4.2 step 1) is already done, by type.
* `verifyDer` / `verifyRaw` — the same, from a WebAuthn (`Sig.Der`) or a JOSE
  (`Sig.Raw`) signature: the encoding is the argument's type.

## What is assumed — three axioms, all checked against OpenSSL by the suite

The third, `Crypto.Prim.Openssl.es256Verify_standard` (end of this module),
says OpenSSL's verifier IS the specification `Es256.verifySpec`
(`Crypto.Es256Key`): what lets a statement made over the specification (a
`VerifiedJwt`'s field) be discharged by running OpenSSL. The two below predate
it and are narrower.

**`OpenSsl.pointCheck_iff`.** OpenSSL accepts `(x, y)` as a P-256 public key
exactly when `P256.OnCurve x y`: both coordinates below `p`, and the curve
equation holds. This is SEC1 §3.2.2.1 / SP 800-56A §5.6.2.3.3 full validation
for a cofactor-1 curve (`Crypto.P256`'s header). It is what makes "is this a
point?" OpenSSL's decision *and* a stated one: `#print axioms` of anything
that uses `PublicKey.onCurve` names it. Tested as a **differential oracle**:
the suite evaluates `OnCurve` (one polynomial identity, Lean's `Nat`) beside
OpenSSL's answer for Wycheproof's 300-odd encoded points, including its
off-curve and out-of-range ones, and for every test key with `y` nudged off the
curve.

**`OpenSsl.verify_negS`.** OpenSSL's verifier gives `(r, s)` and `(r, n − s)`
the same answer. True of ECDSA as FIPS 186-5 §6.4.2 defines it: with
`s' = n − s`, `u₁' = −u₁` and `u₂' = −u₂`, so `R' = −R`, which has the same
x-coordinate (and is the point at infinity iff `R` is). OpenSSL 3 imposes no
low-S rule. Tested on every valid vector the suite runs.

**Not assumed, because it is not a functional statement:** that `verify`
returns `true` only for signatures produced with the private key
(unforgeability). As with `Crypto.Aead`, that is a computational claim with no
adversary in Lean's logic to quantify over, and stated as an axiom it would be
false (forgeries exist; they are infeasible to find). It is the prose
assumption that turns `verify` into authentication.

Both axioms are consistent: the two raw functions are `opaque`, so the kernel
never unfolds them, and a model satisfying both exists (a `pointCheck` that
decides `OnCurve`, a `verify` that ignores `s`).

## What a caller must still do

* **Choose the key.** `verify` checks a signature under the key given. That the
  key belongs to the party (a WebAuthn credential id's stored key, a JWKS
  entry the issuer published) is the caller's problem.
* **Fix the algorithm from configuration.** Never pick ES256 because a token
  says so (`Jose.Rfc7515`'s header: algorithm confusion). In COSE the key
  carries `alg -7` and `Cose.Es256Key` admits only that.
* **Never identify anything by signature bytes** (`verify_malleable`).
-/

namespace Crypto.Es256

open Crypto.BigEndian

/-! ## The raw layer: OpenSSL as Lean sees it -/

/-- Raw FFI. See `OpenSsl.pointCheck`. -/
@[extern "lean_p256_public_check"]
private opaque publicCheckFfi (x y : @& ByteArray) : Bool

/-- Raw FFI. `rs` is `R ‖ S`. See `OpenSsl.verify`. -/
@[extern "lean_es256_verify"]
private opaque verifyFfi (x y message rs : @& ByteArray) : Bool

namespace OpenSsl

/-- The octets of a coordinate, as the FFI takes them (`P256.Coord.bytes`). -/
def coordBytes (c : P256.Coord) : ByteArray := c.bytes

/-- OpenSSL's full public-key validation of the point `(x, y)`
(`EVP_PKEY_fromdata` of `04 ‖ x ‖ y`, then `EVP_PKEY_public_check`). -/
def pointCheck (x y : P256.Coord) : Bool := publicCheckFfi (coordBytes x) (coordBytes y)

/-- OpenSSL's ECDSA/SHA-256 verification of `sig` over `message` under the
point `(x, y)`. The signature crosses the FFI as `rawList sig`: fixed width,
already in range. -/
def verify (x y : P256.Coord) (message : ByteArray) (sig : Signature) : Bool :=
  verifyFfi (coordBytes x) (coordBytes y) message ⟨(rawList sig).toArray⟩

/-- **The first assumption.** OpenSSL's public-key check accepts exactly the
points of P-256.

An assumption about OpenSSL and the binding together: that
`lean_p256_public_check` returns 1 iff `EVP_PKEY_fromdata` and
`EVP_PKEY_public_check` both succeed on `04 ‖ x ‖ y` for the group `P-256`,
and that OpenSSL's check (`ossl_ec_key_public_check`: coordinates in range,
on the curve, not at infinity, `n·Q = O`) decides `P256.OnCurve` — which, P-256
having cofactor 1, is the same set. And that OpenSSL does not fail on a valid
point for any reason but allocation failure. Checked — not proved — by the
suite's differential test against `OnCurve` (Wycheproof
`ecdh_secp256r1_ecpoint_test.json`, the ECDSA test keys and their
perturbations). -/
axiom pointCheck_iff (x y : P256.Coord) :
    pointCheck x y = true ↔ P256.OnCurve x.val y.val

/-- **The second assumption.** OpenSSL's ECDSA verifier does not distinguish
`(r, s)` from `(r, n − s)`: it implements FIPS 186-5 §6.4.2, under which they
are equally valid, and adds no low-S rule. Checked by the suite on every valid
RFC 6979 and Wycheproof vector. Says nothing about unforgeability. -/
axiom verify_negS (x y : P256.Coord) (message : ByteArray) (sig : Signature) :
    verify x y message sig.negS = verify x y message sig

end OpenSsl

/-! ## Keys, through OpenSSL's point check

The key type and its OpenSSL-free constructor `ofPoint?` are `Crypto.Es256Key`. -/

/-- The key at `(x, y)` — if OpenSSL accepts it as a point of P-256. -/
def PublicKey.ofCoords? (x y : P256.Coord) : Option PublicKey :=
  if h : OpenSsl.pointCheck x y = true then some ⟨x, y, (OpenSsl.pointCheck_iff x y).mp h⟩
  else none

/-- `ofCoords?` refuses exactly the coordinates that are not a point — the
point check is OpenSSL's, and this is what it is assumed to decide. -/
theorem PublicKey.ofCoords?_isSome (x y : P256.Coord) :
    (PublicKey.ofCoords? x y).isSome ↔ P256.OnCurve x.val y.val := by
  unfold PublicKey.ofCoords?
  split
  · rename_i h; simp only [Option.isSome_some, true_iff]; exact (OpenSsl.pointCheck_iff x y).mp h
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun hc => h ((OpenSsl.pointCheck_iff x y).mpr hc)

theorem PublicKey.ofCoords?_coords {x y : P256.Coord} {k : PublicKey}
    (h : PublicKey.ofCoords? x y = some k) : k.x = x ∧ k.y = y := by
  unfold PublicKey.ofCoords? at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- **The two constructors are one function**, given that OpenSSL's check
decides `OnCurve` (`OpenSsl.pointCheck_iff`): OpenSSL accepts a point exactly
when the specification does. -/
theorem PublicKey.ofCoords?_eq_ofPoint? (x y : P256.Coord) :
    PublicKey.ofCoords? x y = PublicKey.ofPoint? x y := by
  unfold PublicKey.ofCoords?
  by_cases h : P256.OnCurve x.val y.val
  · simp [(OpenSsl.pointCheck_iff x y).mpr h, PublicKey.ofPoint?_of_onCurve h]
  · have hc : OpenSsl.pointCheck x y ≠ true := fun hc => h ((OpenSsl.pointCheck_iff x y).mp hc)
    simp [hc, PublicKey.ofPoint?_of_not_onCurve h]

/-! ## Verification -/

/-- **ES256 verification**: `true` iff `sig` is a valid ECDSA P-256 /
SHA-256 signature over `message` under `key`.

`message` is what was signed, *before* hashing — SHA-256 is applied inside
(for WebAuthn, `authenticatorData ‖ SHA-256(clientDataJSON)`, L3 §7.2 step
20; for a JWS, the ASCII signing input, RFC 7515 §5.2). Every failure is
`false`. Pure and total; ECDSA verification reads only public values.

`@[expose]`d with `verifyDer` and `verifyRaw`: each is a name for the FFI
verifier at one encoding, and a WebAuthn verifier layered above this package
relies on the three being one term. The FFI beneath stays opaque. -/
@[expose] def verify (key : PublicKey) (message : ByteArray) (sig : Signature) : Bool :=
  OpenSsl.verify key.x key.y message sig

/-- Verify a WebAuthn signature (ASN.1 DER, `Sig.Der.parse`). -/
@[expose] def verifyDer (key : PublicKey) (message : ByteArray) (sig : Sig.Der) : Bool :=
  verify key message sig.signature

/-- Verify a JOSE/COSE signature (`R ‖ S`, `Sig.Raw.parse`). -/
@[expose] def verifyRaw (key : PublicKey) (message : ByteArray) (sig : Sig.Raw) : Bool :=
  verify key message sig.signature

/-- The encoding a signature arrived in does not change the verdict: the two
wire types are two spellings of one value. -/
theorem verifyDer_toRaw (key : PublicKey) (message : ByteArray) (d : Sig.Der) :
    verifyRaw key message d.toRaw = verifyDer key message d := (rfl)

/-- `(r, s)` and `(r, n − s)` get the same verdict. -/
theorem verify_negS (key : PublicKey) (message : ByteArray) (sig : Signature) :
    verify key message sig.negS = verify key message sig := by
  unfold verify; exact OpenSsl.verify_negS _ _ _ _

/-- **ECDSA signatures are malleable.** Whenever `sig` verifies, a *different*
signature verifies over the same message under the same key — so a signature
does not identify what was signed, and a byte-for-byte different signature is
not evidence of a second signing. Never deduplicate, index or cache by
signature bytes. (Why this package does not refuse high S anyway:
`Crypto.Es256.Sig`'s header, `derHighSSpec`.) -/
theorem verify_malleable {key : PublicKey} {message : ByteArray} {sig : Signature}
    (h : verify key message sig = true) :
    verify key message sig.negS = true ∧ sig.negS ≠ sig :=
  ⟨(verify_negS key message sig).trans h, Signature.negS_ne sig⟩

/-- The same, for the bytes WebAuthn sends: a valid DER signature has a second,
different DER spelling that also verifies. -/
theorem verifyDer_malleable {key : PublicKey} {message : ByteArray} {d : Sig.Der}
    (h : verifyDer key message d = true) :
    verifyDer key message ⟨d.signature.negS⟩ = true ∧
      (Sig.Der.mk d.signature.negS).bytes ≠ d.bytes := by
  refine ⟨(verify_malleable h).1, fun he => (verify_malleable h).2 ?_⟩
  have h1 := Sig.Der.parse_bytes ⟨d.signature.negS⟩
  rw [he, Sig.Der.parse_bytes] at h1
  exact (congrArg Sig.Der.signature (Except.ok.inj h1)).symm

end Crypto.Es256

/-! ## The native verifier is the specification -/

namespace Crypto.Prim.Openssl

/-- **OpenSSL's ES256 verification is FIPS 186-5 §6.4.2's** (`Es256.verifySpec`),
at every valid key. The native host's axiom for this primitive, beside the
`@[extern]` it is about. Checked by Wycheproof's 484 DER and
262 P1363 cases and RFC 6979 (`test/CryptoTest.lean`). -/
axiom es256Verify_standard (k : Es256.PublicKey) (m : ByteArray) (s : Es256.Signature) :
    Es256.verify k m s = Es256.verifySpec k.x k.y m s

end Crypto.Prim.Openssl
