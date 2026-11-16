-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Cose.Rfc9052.Key

/-!
# `Cose.Registry` — the IANA COSE registry rows this library reads

Algorithms, key types and curves are integers in COSE, assigned by IANA's
"COSE Algorithms", "COSE Key Types" and "COSE Elliptic Curves" registries.
The rows here are the ones WebAuthn L3 names (§5.8.5, `COSEAlgorithmIdentifier`;
§6.5.1.1's examples) and their sources:

| row | value | source |
|---|---|---|
| ES256 (ECDSA w/ SHA-256) | −7 | RFC 9053 §2.1, Table 1 |
| EdDSA | −8 | RFC 9053 §2.2, Table 2 |
| RS256 (RSASSA-PKCS1-v1_5 w/ SHA-256) | −257 | RFC 8812 §2, Table 2 |
| key type OKP / EC2 / Symmetric | 1 / 2 / 4 | RFC 9053 §7, Table 17 |
| key type RSA | 3 | RFC 8230 §4 |
| curves P-256 … Ed448 | 1 … 7 | RFC 9053 §7.1, Table 18 |

Only ES256 over EC2/P-256 is *read* by this library (`Cose.Rfc9053.Ec2`,
`Cose.Use`); EdDSA (OKP/Ed25519) and RS256 (RSA, RFC 8230) are named so that
a caller can refuse them by identifier rather than by accident, and so that
the key type each needs is a function, not a convention
(`Alg.keyType`). RFC 8812 and RFC 8230 are not catalogued requirement by
requirement: the project's requirement matrices cover RFC 9052 and RFC 9053
only.
-/

public section

namespace Cose

/-- The signature algorithms WebAuthn names. -/
inductive Alg where
  /-- ECDSA with SHA-256 (RFC 9053 Table 1). -/
  | es256
  /-- Pure EdDSA (RFC 9053 Table 2). -/
  | edDSA
  /-- RSASSA-PKCS1-v1_5 with SHA-256 (RFC 8812 Table 2). -/
  | rs256
  deriving DecidableEq, Repr, Inhabited

/-- The COSE Algorithms registry value.
`@[expose]`d: registry data — the IANA COSE Algorithms values (RFC 9053 Tables 1–2, RFC 8812). -/
@[expose] def Alg.id : Alg → Int
  | .es256 => -7
  | .edDSA => -8
  | .rs256 => -257

/-- The algorithm a registry value names, if it is one of these. -/
def Alg.ofId? (i : Int) : Option Alg :=
  if i = -7 then some .es256 else if i = -8 then some .edDSA else if i = -257 then some .rs256
  else none

theorem Alg.ofId?_id (a : Alg) : Alg.ofId? a.id = some a := by
  cases a <;> decide

theorem Alg.ofId?_eq_some {i : Int} {a : Alg} : Alg.ofId? i = some a ↔ i = a.id := by
  constructor
  · intro h; unfold ofId? at h; cases a <;> (repeat' split at h) <;> simp_all [id]
  · rintro rfl; exact ofId?_id a

/-- The algorithm as a COSE_Key `"alg"` value (RFC 9052 Table 4: `tstr / int`).
`@[expose]`d: registry data — the algorithm's registry value as that label. -/
@[expose] def Alg.label (a : Alg) : Label := .int a.id

/-- The key types (RFC 9053 Table 17; RSA from RFC 8230 §4). `0` is reserved. -/
inductive KeyType where
  | okp
  | ec2
  | rsa
  | symmetric
  deriving DecidableEq, Repr, Inhabited

/-- `@[expose]`d: registry data — the IANA COSE Key Types values (RFC 9053 Table 17). -/
@[expose] def KeyType.id : KeyType → Int
  | .okp => 1
  | .ec2 => 2
  | .rsa => 3
  | .symmetric => 4

/-- The elliptic curves of RFC 9053 Table 18. -/
inductive Curve where
  | p256
  | p384
  | p521
  | x25519
  | x448
  | ed25519
  | ed448
  deriving DecidableEq, Repr, Inhabited

/-- `@[expose]`d: registry data — the IANA COSE Elliptic Curves values (RFC 9053 Table 18). -/
@[expose] def Curve.id : Curve → Int
  | .p256 => 1
  | .p384 => 2
  | .p521 => 3
  | .x25519 => 4
  | .x448 => 5
  | .ed25519 => 6
  | .ed448 => 7

/-- Table 18's "Key Type" column: the key type a curve's keys are written in.
RFC 9053 §7.1: "Applications MUST check that the curve and the key type are
consistent and reject a key if they are not."
`@[expose]`d: registry data — Table 18's "Key Type" column. -/
@[expose] def Curve.keyType : Curve → KeyType
  | .p256 | .p384 | .p521 => .ec2
  | .x25519 | .x448 | .ed25519 | .ed448 => .okp

/-- The key type each algorithm's keys have: ECDSA "requires that the curves
be encoded using the "EC2" … key type" (RFC 9053 §2.1); EdDSA's "kty" "MUST
be "OKP"" (§2.2); RS256's is RSA (RFC 8812 §2 → RFC 8230).
`@[expose]`d: registry data — each algorithm's key type, as the RFCs cited assign it. -/
@[expose] def Alg.keyType : Alg → KeyType
  | .es256 => .ec2
  | .edDSA => .okp
  | .rs256 => .rsa

theorem p256_ec2 : Curve.p256.keyType = .ec2 := rfl

end Cose
