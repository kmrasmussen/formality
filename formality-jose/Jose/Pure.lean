-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
public import Jose.Emit
public import Jose.Rfc.Rfc7519
public import Jose.Rfc.Rfc7519.Claims
public import Jose.Rfc.Rfc7518
public import Jose.Rfc.Rfc7517
public import Jose.Rfc.Rfc7515.Core
public import Jose.Rfc.Rfc7515.Prim
public import Jose.Rfc.Rfc7638
public import Jose.Theory
public import Jose.Theory.Time
public import Jose.Theory.Thumbprint
-- No `Lean*` module at run time, as the native umbrella's.
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section

/-!
# `Jose.Pure` — formality-jose, the part that links no C

The whole of JOSE's decision procedure and its theory, over a signature
evaluator it is handed:

| module | what it does |
|---|---|
| `Jose.Rfc.Rfc7519` | JWT Compact Serialization: `UnverifiedJwt` (no claims accessor), duplicate members **at every depth**, `crit` and a non-string `kid` refused, `checkTime`. |
| `Jose.Rfc.Rfc7519.Claims` | The claims set **as a value** (`JwtClaims`, RFC 7519 §4): the text, the object it reads as, and the proofs — a producer's payload is a type, not bytes to be checked. |
| `Jose.Rfc.Rfc7518` | `Alg` (RS256, ES256 — no `none`, no HMAC) and `VerificationKey`, key material bound to its one algorithm. |
| `Jose.Rfc.Rfc7517` | JWK Sets: parsing that drops and reports defective keys (one whose `key_ops` omits `verify` or repeats a value, whose `use` and `key_ops` disagree, or whose `kid` or `use` is not a string included) and refuses private material; `PublishedJwks`. |
| `Jose.Rfc.Rfc7515.Core` | RFC 7515 §5.2 as `verifyBy`, **the one mint of `VerifiedJwt`**, over a `SigCheck m` — an evaluator whose answers carry the proof they are the specification's. |
| `Jose.Rfc.Rfc7515.Prim` | `verifyByPrim`: the evaluator over any crypto host (`Crypto.Prim.Core`) — a Worker's WebCrypto, or the native one. |
| `Jose.Rfc.Rfc7638` | JWK thumbprints. |
| `Jose.Theory` and `Theory.{Time,Thumbprint}` | What is proved: `alg_none_always_rejected`, key selection, the time window, the thumbprint. |

**What is not here, and why it is not an omission.** `Jose.verify` (OpenSSL
answering the evaluator), `Jose.verifyWithHeaderJwk` (DPoP's header key, which
verifies natively) and the umbrella `Jose` are the native JOSE host package's: they
name C. Nothing in this package states an axiom about a host; every theorem here
is stated over the evaluator's *type*, so the host's trust is the host's own.
`Jose.Rfc.Rfc7515.Sign` (the producer's half) is not imported here either, so a
relying party has no signer in scope.
-/
