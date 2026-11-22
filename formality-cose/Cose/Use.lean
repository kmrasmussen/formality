-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Cose.Rfc9053.Ec2

/-!
# `Cose.Use` — admitting a key for ES256 verification

> alg: This parameter is used to restrict the algorithm that is used with the
> key. If this parameter is present in the key structure, the application
> MUST verify that this algorithm matches the algorithm for which the key is
> being used. If the algorithms do not match, then this key object MUST NOT
> be used to perform the cryptographic operation. (RFC 9052 §7.1)

> When using a COSE key for this algorithm, the following checks are made:
> The "kty" field MUST be present, and it MUST be "EC2". If the "alg" field
> is present, it MUST match the ECDSA signature algorithm being used. … If the
> "key_ops" field is present, it MUST include "verify" when verifying an
> ECDSA signature. (RFC 9053 §2.1)

`Es256Key` is a P-256 key *admitted* for ES256 verification; it cannot be
built without the proof that the checks passed (`admits` is a field), so the
ES256 verifier layered above this package takes an `Es256Key` and a key whose `alg` says
EdDSA, or whose `key_ops` omit `verify`, never reaches it — there is no check
left for a caller to forget.

* `kty` EC2 is the type: an `Es256Key` holds a `P256Key`, which only
  `Ec2.ofValue` makes, and only from `kty` 2 (`Ec2.ofValue_kty_crv`).
* The curve is the type too, and that is a declared strengthening
  (`es256-p256-only`, README.md, "Declared strengthenings"): RFC 9053 §2.1
  defines ECDSA over P-256, P-384 and P-521 and only *suggests* "SHA-256 be
  used only with curve P-256"; we admit ES256 only over P-256. The attack it closes is §2.1.1's
  own: "Changing the curve used to validate the signature … We currently do
  not have any way to deal with this version of the attack except to
  restrict the overall set of curves that can be used." WebAuthn's ES256 is
  P-256.
* `alg` absent, or ES256 (−7).
* `key_ops` absent, or containing `verify` (2). **formality-jose states the
  same rule for JWKs** since 2026-11-19 (`Jose.Rfc.Rfc7517`'s
  `JwkRefusal.keyOpsWithoutVerify`, `Jose.Theory.keyOpsSpec`), under this
  constructor's name: one concept, two key formats.

What is not here: WebAuthn's stricter rule that a credential public key
"MUST contain the "alg" parameter and MUST NOT contain any other OPTIONAL
parameters" (WebAuthn L3 §6.5.1.1) belongs to the WebAuthn layer, which reads its own
specification; this layer implements COSE's.
-/

public section

namespace Cose

open Ec2

/-- RFC 9052 §7.1 and RFC 9053 §2.1, for verifying an ES256 signature. -/
def Ec2.P256Key.admitsEs256 (k : P256Key) : Bool :=
  k.common.alg.all (· == Alg.es256.label) &&
    (k.common.keyOps.isEmpty || k.common.keyOps.contains KeyOp.verify)

/-- Why a key is not admitted. -/
inductive UseError where
  /-- `alg` names another algorithm (RFC 9052 §7.1: "MUST NOT be used"). -/
  | algMismatch (alg : Label)
  /-- `key_ops` is present and does not include `verify` (RFC 9053 §2.1). -/
  | keyOpsWithoutVerify
  deriving DecidableEq, Repr

/-- A P-256 key admitted for ES256 verification. -/
structure Es256Key where
  key : P256Key
  admits : key.admitsEs256 = true
  deriving DecidableEq

/-- Admit a key, or say why not. -/
def Es256Key.ofKey (k : P256Key) : Except UseError Es256Key :=
  if h : k.admitsEs256 = true then .ok ⟨k, h⟩
  else
    match k.common.alg with
    | some a => if a = Alg.es256.label then .error .keyOpsWithoutVerify else .error (.algMismatch a)
    | none => .error .keyOpsWithoutVerify

theorem Es256Key.ofKey_ok_iff (k : P256Key) :
    (∃ e, Es256Key.ofKey k = .ok e) ↔ k.admitsEs256 = true := by
  unfold ofKey
  constructor
  · rintro ⟨e, he⟩
    split at he
    · assumption
    · split at he <;> (try split at he) <;> cases he
  · intro h; exact ⟨⟨k, h⟩, by simp [h]⟩

theorem Es256Key.ofKey_key {k : P256Key} {e : Es256Key} (h : Es256Key.ofKey k = .ok e) : e.key = k := by
  unfold ofKey at h
  split at h
  · cases h; rfl
  · split at h <;> (try split at h) <;> cases h

/-- **An admitted key's `alg`, if present, is ES256** (RFC 9052 §7.1, RFC
9053 §2.1). -/
theorem Es256Key.alg (e : Es256Key) : e.key.common.alg = none ∨ e.key.common.alg = some Alg.es256.label := by
  have := e.admits
  simp only [P256Key.admitsEs256, Bool.and_eq_true] at this
  cases h : e.key.common.alg with
  | none => exact .inl rfl
  | some a => rw [h] at this; simp at this; exact .inr (by rw [this.1])

/-- **An admitted key's `key_ops`, if present, include `verify`** (RFC 9053
§2.1). -/
theorem Es256Key.keyOps (e : Es256Key) :
    e.key.common.keyOps = [] ∨ KeyOp.verify ∈ e.key.common.keyOps := by
  have := e.admits
  simp only [P256Key.admitsEs256, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff,
    List.contains_iff_mem] at this
  exact this.2

/-- A key whose `alg` is another algorithm is never admitted. -/
theorem Es256Key.refuses_alg {k : P256Key} {a : Label} (ha : k.common.alg = some a)
    (hne : a ≠ Alg.es256.label) (e : Es256Key) : Es256Key.ofKey k ≠ .ok e := by
  intro h
  have := e.alg
  rw [Es256Key.ofKey_key h, ha] at this
  simp only [reduceCtorEq, Option.some.injEq, false_or] at this
  exact hne this

/-- A key whose `key_ops` omit `verify` is never admitted. -/
theorem Es256Key.refuses_keyOps {k : P256Key} (hn : k.common.keyOps ≠ [])
    (hv : KeyOp.verify ∉ k.common.keyOps) (e : Es256Key) : Es256Key.ofKey k ≠ .ok e := by
  intro h
  have := e.keyOps
  rw [Es256Key.ofKey_key h] at this
  rcases this with h' | h'
  · exact hn h'
  · exact hv h'

/-- ES256 keys are EC2 keys (RFC 9053 §2.1), and the P-256 curve is an EC2
curve (Table 18): the consistency an `Es256Key` has by type. -/
theorem es256_ec2 : Alg.es256.keyType = .ec2 ∧ Curve.p256.keyType = .ec2 := ⟨rfl, rfl⟩

end Cose
