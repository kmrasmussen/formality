-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
public import Crypto.Prim.Core

public section

/-!
# Minting a `VerifiedJwt` through the crypto effect

`Jose.verifyBy` is RFC 7515 §5.2's check with one thing left open: who
evaluates the signature primitive (a `SigCheck m`, whose answers carry the
proof that they are `VerificationKey.verify`'s). Natively that is OpenSSL
(`opensslCheck`). **This module is the other host**: any monad that can ask a
crypto host for formality-crypto's verification operations — on a Cloudflare
Worker, a program whose `Effect.Op.crypto` operations WebCrypto answers.

It needs no constructor and no trust beyond the host's: an operation
`Crypto.Prim.Op.rs256Verify k m s` answers a `Verdict (Rs256.verifySpec k m s)`
— a `Bool` *with the proof* that it is the specification's — and
`VerificationKey.verify` is stated over exactly those specification
constants. So `primCheck`'s answer carries its law by type: a host that
answered "verified" for a bad signature would have had to produce a proof of
`true = Rs256.verifySpec k m s`, which exists only as the host's named axiom
about the implementation it ran (natively `rs256Verify_standard`; on a Worker
the WebCrypto driver's). Seen refusing: J47 (`tool/mutations.sh`), an
evaluator that answers `true` without asking.

**Links no OpenSSL**: its closure is the certificate's and
`Crypto.Prim.Core`'s (pinned in `Jose.All`). Not in the `Jose` umbrella: a
relying party that only verifies natively does not need the interface's AEAD
types in its closure.
-/

namespace Jose

universe u

variable {M : Type → Type u} [Monad M]

/-- **A signature evaluator from a crypto host.** `ask` performs a
verification operation (`Crypto.Prim.Op.IsVerify`); the verdict it answers
carries its proof, which is turned into `VerificationKey.verify`'s:

* RS256 — one `rs256Verify k m s`;
* ES256 — RFC 7518 §3.4's exact `R ‖ S` parse first (pure: a signature that is
  not 64 octets in range is refused without asking the host), then one
  `es256Verify` at the key's coordinates. -/
def primCheck (ask : (o : Crypto.Prim.Op) → o.IsVerify → M o.Ret) : SigCheck M
  | .rs256 k, m, s => do
    let v ← ask (.rs256Verify k m s) trivial
    pure ⟨v.val, v.property⟩
  | .es256 k, m, s =>
    match h : Crypto.Es256.Sig.Raw.parse s with
    | .ok r => do
      let v ← ask (.es256Verify k.x k.y m r.signature) trivial
      pure ⟨v.val, by rw [v.property]; simp only [VerificationKey.verify, h]⟩
    | .error _ => pure ⟨false, by simp only [VerificationKey.verify, h]⟩

/-- **Verify a compact token into the certificate, the primitive answered by a
crypto host** — `verifyBy` at `primCheck ask`. Not itself a mint (`#mints` in
`Jose.All` lists `verifyBy` only); `#uses Jose.verifyBy` lists this. Every
theorem about `verifyBy` holds of it (`verifyBy_claims` in `Id`;
`VerifiedJwt.verify_token` of whatever certificate it returns). -/
def verifyByPrim (ask : (o : Crypto.Prim.Op) → o.IsVerify → M o.Ret)
    (jwks : JwkSet) (token : String) : M (Except JwtError (VerifiedJwt jwks)) :=
  verifyBy (primCheck ask) jwks token

/-- **`verifyByPrim` is `verifyBy` at `primCheck`** — its equation, exported
so the body stays unexposed and every theorem about `verifyBy` (in
particular `verifyBy_eq_bind`, at any monad) applies to it. -/
theorem verifyByPrim_eq (ask : (o : Crypto.Prim.Op) → o.IsVerify → M o.Ret) (jwks : JwkSet)
    (token : String) : verifyByPrim ask jwks token = verifyBy (primCheck ask) jwks token := by
  unfold verifyByPrim; rfl

/-- **Through the crypto effect, the outcome**: whatever the host does, the
program performs `verifyCompactBy (primCheck ask)`'s operations and then
returns the outcome RFC 7515 §5.2 decides — `verifyBy_eq_bind` at
`primCheck`. Every host answer is a verdict carrying its law, so no
hypothesis on the host is needed. -/
theorem verifyByPrim_eq_bind (ask : (o : Crypto.Prim.Op) → o.IsVerify → M o.Ret) {jwks : JwkSet}
    {token : String} {r : Except JwtError (VerifiedJwt jwks)} (hr : CompactVerdict jwks token r) :
    verifyByPrim ask jwks token
      = (verifyCompactBy (primCheck ask) jwks token >>= fun _ => pure r) := by
  rw [verifyByPrim_eq, verifyBy_eq_bind _ hr]

end Jose
