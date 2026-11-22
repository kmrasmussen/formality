-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.P256
public import Crypto.Es256Sig
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Crypto.P256
import all Crypto.Es256Sig

public section

/-!
# `Crypto.Es256Key` — a P-256 public key and the ES256 specification, with no verifier in it

The FFI-free half of ES256: the key type
(`Es256.PublicKey`, a point of P-256 by a proof field), its OpenSSL-free
constructor `ofPoint?` (deciding `P256.OnCurve` in Lean), and **the
specification constant `Es256.verifySpec`** — FIPS 186-5 §6.4.2's ECDSA P-256 /
SHA-256 verification, uninterpreted. The `@[extern]`s (OpenSSL's point check
and verifier) and the axioms about them are `Crypto.Es256.Openssl`;
`Crypto.Es256` gathers both halves, every name unchanged.

**Named `Es256Key`, not `Es256.Key`** — the reason `Crypto.RsaKey` is: a
closure pin compares module-name *prefixes*, so a key module under
`Crypto.Es256` would be forbidden by every pin that forbids the verifier
(`#forbid_runtime_imports … : Crypto.Es256`, an MCP server's among them). For
the same reason the signature encodings moved from `Crypto.Es256.Sig` to
`Crypto.Es256Sig` in the same change (namespaces unchanged). Before it,
`Crypto.Prim.Core`'s closure held `Crypto.Es256.Sig`, so no pin could forbid
`Crypto.Es256` from a module that names a crypto operation.

**Why the specification is here.** formality-jose states what a valid ES256
JWS signature is (`VerificationKey.verify`, and through it the `certified`
field of every `VerifiedJwt`). Stated over OpenSSL's `Es256.verify`, that
statement linked OpenSSL — a Worker could not even *name* the certificate.
Stated over `verifySpec`, it links nothing; each host then relates its own
implementation to the specification by one named axiom (natively
`Crypto.Prim.Openssl.es256Verify_standard`, in `Crypto.Es256.Openssl`).
-/

namespace Crypto.Es256

/-! ## Keys -/

/-- A P-256 public key: two coordinates and the proof they are a point of the
curve. The proof is a field, so a `PublicKey` that is not a point has no
inhabitant; from the wire, the proof comes from OpenSSL's check via
`OpenSsl.pointCheck_iff` (`ofCoords?`). -/
structure PublicKey where
  x : P256.Coord
  y : P256.Coord
  onCurve : P256.OnCurve x.val y.val
  -- Equality is the point's (`onCurve` is a proof): a registered client key
  -- set must be comparable (a registration holding a key).
  deriving @[expose] DecidableEq

/-- **The key at `(x, y)` — if it is a point of P-256, decided in Lean against
`P256.OnCurve` itself.** No axiom: the proof stored is the decision of the
definition, so `#print axioms` of anything built on this constructor does not
name `OpenSsl.pointCheck_iff`.

Why a second constructor (2026-11-09, formality-jose's ES256 JWKs). `OnCurve`
is one polynomial identity modulo `p` — three multiplications and a
reduction over public 256-bit integers, which `Nat` evaluates with GMP — not
point arithmetic, so evaluating it is not the hand-rolled cryptography this
package refuses to write. Deciding it here makes "this key is a point" the
specification's own verdict rather than an assumption about OpenSSL, and
keeps the axiom out of every definition that merely *reads* keys:
`ofCoords?`'s proof term is data inside the key, so any function that calls
it — a JWK Set parser, and through it every relying party's routes — carries
`pointCheck_iff` in its axiom closure, whatever its theorems are about
(measured: an authorization server's audit pins on `Auth.requireSession_admitted`
and six more, and an MCP server's census, all picked it up). The two
constructors agree wherever the axiom holds (`ofCoords?_eq_ofPoint?`), and the
suite's point differential checks that agreement against OpenSSL on 575
points. Whether `ofCoords?` should be retired in its favour is a proposal
(a WebAuthn library reads keys through it). -/
def PublicKey.ofPoint? (x y : P256.Coord) : Option PublicKey :=
  if h : P256.OnCurve x.val y.val then some ⟨x, y, h⟩ else none

/-- `ofPoint?` refuses exactly the coordinates that are not a point. No axiom. -/
theorem PublicKey.ofPoint?_isSome (x y : P256.Coord) :
    (PublicKey.ofPoint? x y).isSome ↔ P256.OnCurve x.val y.val := by
  unfold PublicKey.ofPoint?
  split <;> simp_all

/-- **A key is read back from its own coordinates**: `ofPoint?` of a key's
`(x, y)` is that key. What lets a publisher of keys (formality-jose's EC
`PublicJwk`) prove its document reads back as the key it holds. -/
theorem PublicKey.ofPoint?_self (k : PublicKey) : PublicKey.ofPoint? k.x k.y = some k := by
  simp [PublicKey.ofPoint?, k.onCurve]

/-- **`ofPoint?` on a point is that point**: with `ofPoint?_of_not_onCurve`,
the two cases of the definition — the laws a client cites in place of the
hidden body (a native host relating its own constructor to this one reads
them here). -/
theorem PublicKey.ofPoint?_of_onCurve {x y : P256.Coord} (h : P256.OnCurve x.val y.val) :
    PublicKey.ofPoint? x y = some ⟨x, y, h⟩ := by
  simp [PublicKey.ofPoint?, h]

/-- **`ofPoint?` refuses what is not a point.** -/
theorem PublicKey.ofPoint?_of_not_onCurve {x y : P256.Coord} (h : ¬ P256.OnCurve x.val y.val) :
    PublicKey.ofPoint? x y = none := by
  simp [PublicKey.ofPoint?, h]

theorem PublicKey.ofPoint?_coords {x y : P256.Coord} {k : PublicKey}
    (h : PublicKey.ofPoint? x y = some k) : k.x = x ∧ k.y = y := by
  unfold PublicKey.ofPoint? at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-! ## The specification of ES256 verification -/

/-- **ECDSA P-256 / SHA-256 verification, as FIPS 186-5 §6.4.2 defines it**,
at the point `(x, y)`: `true` iff `sig` is a valid signature over `msg`
(hashed inside, SHA-256) under the public key `(x, y)`. At coordinates rather
than a `PublicKey` because a host is asked at coordinates
(`Crypto.Prim.Op.es256Verify`); off the curve FIPS 186-5 has no valid public
key, and the law `Prim.Impl.Lawful.es256_offCurve` says the answer is then
`false`.

**Uninterpreted** — implementing ECDSA here would be the hand-rolled crypto the
project forbids — and `noncomputable`, so a program that tries to run the
specification does not compile (an `opaque` without the keyword compiles to
its default, a verifier refusing everything). Its laws are assumed once, in
`Crypto.Prim.standard_lawful`; each host's implementation is related to it by
one axiom. -/
noncomputable opaque verifySpec : (x y : P256.Coord) → (msg : ByteArray) → Signature → Bool

end Crypto.Es256
