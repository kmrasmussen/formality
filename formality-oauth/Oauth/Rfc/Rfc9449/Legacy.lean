-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Resource
public import Oauth.Rfc.Rfc7662.Core

public section
@[expose] section

/-!
# `Oauth.DPoP.Legacy` — DPoP at the resource server as it was written before the sender-constraint interface

RFC 9449's resource-server decisions moved onto `Oauth.SenderConstraint` and
the `cnf` codec onto `Oauth.Cnf.Method`. The requirement: behaviour identical
for existing callers. A test of that would check some inputs; this module
checks all of them. It holds the decisions **as they were before the move,
copied verbatim** — `bearerWith`, `boundWith`,
their refusal type, its description and challenge mapping, the `cnf` reader,
introspection's `token_type` — and proves each refactored function equal to
its old self, for every input:

| old (here) | new | theorem |
|---|---|---|
| `bearerWith` | `Oauth.DPoP.bearerWith` = `SenderConstraint.unconstrained` | `bearerWith_eq` |
| `boundWith` | `Oauth.DPoP.boundWith` = `senderConstraint.constrained` | `boundWith_eq` (refusals mapped by `ResourceError.ofLegacy`, a bijection) |
| `ResourceError.describe`, `.challengeError` | the same on `SenderConstraint.Refusal DPoPError` | `describe_ofLegacy`, `challengeError_ofLegacy` |
| `cnfRead` | `Oauth.Cnf.read` = `Cnf.jkt.read` | `cnfRead_eq` |
| `Introspection.tokenTypeOf` | `senderConstraint.tokenTypeOf` | `tokenTypeOf_eq` |
| `AccessToken.claimsOfJson`, `validate`, `accessOf` | the generic reader/policy at `Cnf.jkt` | `claimsOfJson_eq`, `validate_eq`, `accessOf_eq`, `certified_eq` |
| `Introspection.decodeMembers` | `decodeMembersOf` at `Cnf.jkt` | **not kernel-checked** — see the note at the end |

So the refactor accepts exactly what the old code accepted, refuses exactly
what it refused, with the same refusal and the same words.

**A regression theorem in both directions.** A later change to the generic
layer that alters DPoP's behaviour must delete one of these — which is the
point: such a change is then a visible decision, not a side effect. When one
is made on purpose, this module is where it is recorded.
-/

namespace Oauth.DPoP.Legacy

open Jose Oauth.AccessToken Oauth.DPoP

/-! ## The old code, verbatim -/

/-- `Oauth.DPoP.bearerWith` before the sender-constraint interface. -/
def bearerWith (check : TokenCheck) (tok : String) (now : Nat) : Except AccessTokenError AccessClaims :=
  match check tok now with
  | .error e => .error e
  | .ok c => match c.cnf with
    | some _ => .error .boundToKey
    | none => .ok c

/-- `Oauth.DPoP.ResourceError` before the sender-constraint interface: its own inductive. -/
inductive ResourceError where
  | token (e : AccessTokenError)
  | unbound
  | proof (e : DPoPError)
  | keyMismatch
  deriving Repr, DecidableEq

def ResourceError.describe : ResourceError → String
  | .token e => e.describe
  | .unbound => "Invalid DPoP key binding: the access token is not DPoP-bound (RFC 9449 §7.1)"
  | .proof e => e.toString
  | .keyMismatch => "Invalid DPoP key binding: the proof's key is not the key the token is bound to (RFC 9449 §7.1)"

def ResourceError.challengeError : ResourceError → ChallengeError
  | .token _ | .unbound | .keyMismatch => .invalidToken
  | .proof .nonce => .useDPoPNonce
  | .proof _ => .invalidDPoPProof

/-- `Oauth.DPoP.boundWith` before the sender-constraint interface. -/
def boundWith [Crypto.Sha256.Backend] (check : TokenCheck) (pc : ProofCheck) (method : String) (target : Rfc3986.AbsoluteUri)
    (now : Nat) (log : ReplayLog) (tok proof : String) :
    Except ResourceError (AccessClaims × JwkThumbprint × ReplayLog) :=
  match check tok now with
  | .error e => .error (.token e)
  | .ok c => match c.cnf with
    | none => .error .unbound
    | some k => match pc (.presenting method target tok) now log proof with
      | .error e => .error (.proof e)
      | .ok (j, log') => if j = k then .ok (c, j, log') else .error .keyMismatch

/-- `Oauth.Cnf.read` before the sender-constraint interface. -/
def cnfRead : JsonValue → Except Cnf.CnfError JwkThumbprint
  | .obj [("jkt", .str s)] =>
    match JwkThumbprint.ofWire? s with
    | some t => .ok t
    | none => .error .badThumbprint
  | .obj _ => .error .unsupportedMethod
  | _ => .error .notObject

/-! ## The refusals correspond one to one -/

/-- An old refusal as the new type: constructor for constructor. -/
def _root_.Oauth.DPoP.ResourceError.ofLegacy : ResourceError → Oauth.DPoP.ResourceError
  | .token e => .token e
  | .unbound => .unbound
  | .proof e => .proof e
  | .keyMismatch => .keyMismatch

/-- …and back. -/
def ResourceError.ofNew : Oauth.DPoP.ResourceError → ResourceError
  | .token e => .token e
  | .unbound => .unbound
  | .proof e => .proof e
  | .keyMismatch => .keyMismatch

theorem ofNew_ofLegacy (e : ResourceError) : ResourceError.ofNew (Oauth.DPoP.ResourceError.ofLegacy e) = e := by
  cases e <;> rfl

theorem ofLegacy_ofNew (e : Oauth.DPoP.ResourceError) : Oauth.DPoP.ResourceError.ofLegacy (ResourceError.ofNew e) = e := by
  cases e <;> rfl

theorem describe_ofLegacy (e : ResourceError) : (Oauth.DPoP.ResourceError.ofLegacy e).describe = e.describe := by
  cases e <;> rfl

theorem challengeError_ofLegacy (e : ResourceError) :
    (Oauth.DPoP.ResourceError.ofLegacy e).challengeError = e.challengeError := by
  cases e with
  | proof d => cases d <;> rfl
  | _ => rfl

/-! ## Same functions -/

/-- **The bearer path is the function it was.** -/
theorem bearerWith_eq : Oauth.DPoP.bearerWith = bearerWith := by
  funext check tok now
  unfold Oauth.DPoP.bearerWith SenderConstraint.unconstrained SenderConstraint.refuseBound bearerWith
  cases check tok now with
  | error e => rfl
  | ok c => dsimp only; cases c.cnf <;> rfl

/-- **The `DPoP` path is the function it was**, its refusals renamed into the
generic type and nothing else. -/
theorem boundWith_eq [Crypto.Sha256.Backend] (check : TokenCheck) (pc : ProofCheck) (m : String)
    (u : Rfc3986.AbsoluteUri) (now : Nat) (log : ReplayLog) (tok proof : String) :
    Oauth.DPoP.boundWith check pc m u now log tok proof =
      (boundWith check pc m u now log tok proof).mapError Oauth.DPoP.ResourceError.ofLegacy := by
  simp only [Oauth.DPoP.boundWith, SenderConstraint.constrained, SenderConstraint.matchBinding, liftCheck,
    boundWith]
  cases check tok now with
  | error e => rfl
  | ok c =>
    simp only
    cases c.cnf with
    | none => rfl
    | some k =>
      simp only
      cases pc (.presenting m u tok) now log proof with
      | error e => rfl
      | ok x =>
        obtain ⟨j, log'⟩ := x
        simp only
        by_cases h : j = k <;> simp [h, Except.mapError, Oauth.DPoP.ResourceError.ofLegacy]

/-- **The `cnf` reader is the function it was.** -/
theorem cnfRead_eq : Cnf.read = cnfRead := by
  funext v
  match v with
  | .obj [] => rfl
  | .obj [(n, x)] =>
    by_cases hn : n = "jkt"
    · subst hn
      cases x <;> simp [Cnf.read, Cnf.Method.read, Cnf.jkt, Cnf.jktValue, cnfRead] <;> (split <;> simp_all)
    · simp [Cnf.read, Cnf.Method.read, Cnf.jkt, cnfRead, hn]
  | .obj ((n, x) :: b :: t) =>
    by_cases hn : n = "jkt"
    · subst hn
      cases x <;> simp [Cnf.read, Cnf.Method.read, cnfRead]
    · simp [Cnf.read, Cnf.Method.read, cnfRead]
  | .null => rfl
  | .bool _ => rfl
  | .num _ => rfl
  | .str _ => rfl
  | .arr _ => rfl

/-- **Introspection's `token_type` is DPoP's constraint's.** -/
theorem tokenTypeOf_eq : Oauth.Introspection.tokenTypeOf = senderConstraint.tokenTypeOf := by
  funext c; cases c <;> rfl


/-! ## The reading pipeline, generic in the binding

The resource server's reading of a token and of an
introspection answer generic in the confirmation method (`claimsOfJsonWith`,
`accessOfWith`, `VerifiedAccessOf`, `decodeMembersOf`, `checkVerifiedOf`,
`IntrospectedAccessOf`) is generic in the confirmation method, with the `jkt`
names kept as instances. Below, each `jkt` function as it was before, verbatim, and the theorem
that the instance IS it — for every input, by the kernel's definitional
unfolding: the generalisation changed no verdict, no error and no word. -/

/-- `Oauth.AccessToken.claimsOfJson` before the generalisation. -/
def claimsOfJson (typ : Option String) (c : JsonValue) : Except AccessTokenError Decoded := do
  noDuplicates c
  let (exp, iat, nbf) ← timeOf c
  let body ← bodyOf c
  let cnf ← cnfClaim c
  return ⟨typ, body.claims exp iat cnf, nbf⟩

/-- `Oauth.AccessToken.validateWith` before the generalisation (at `Decoded`). -/
def validateWith (audOk : AudienceCheck) (x : Expected) (d : Decoded) (now : Nat) :
    Except AccessTokenError AccessClaims :=
  if TypHeader.is atJwtTyp d.typ = false then .error (.wrongType d.typ)
  else if d.claims.iss ≠ x.issuer then .error .wrongIssuer
  else if audOk x d.claims.aud = false then .error .wrongAudience
  else match d.time.check x.timePolicy now with
    | .error e => .error (.time e)
    | .ok () => .ok d.claims

/-- `Oauth.AccessToken.accessOf` before the generalisation (`claimsOf vj` was
`claimsOfJson vj.header.typ vj.claims`, written out here); the pipeline
`verifyWith` is the one function both use (its text unchanged but for the
implicit `B`). -/
def accessOf {jwks : JwkSet} (x : Expected) (vj : VerifiedJwt jwks) (now : Nat) :
    Except AccessTokenError AccessClaims :=
  verifyWith audienceContains (fun _ => claimsOfJson vj.header.typ vj.claims) x vj.token now

theorem claimsOfJson_eq : Oauth.AccessToken.claimsOfJson = claimsOfJson := rfl

theorem validate_eq : (Oauth.AccessToken.validate : Expected → Decoded → Nat → _) = validateWith audienceContains :=
  rfl

/-- **The token check is the function it was**, so the certificate's field
`VerifiedAccess.certified` states what it stated. -/
theorem accessOf_eq {jwks : JwkSet} : (Oauth.AccessToken.accessOf : Expected → VerifiedJwt jwks → Nat → _) = accessOf := by
  funext x vj now
  simp only [AccessToken.accessOf, accessOfWith, claimsOfWith, accessOf, ← claimsOfJson_eq, AccessToken.claimsOfJson]

/-- **`VerifiedAccess` certifies what it certified**: its field, at `jkt`, is
the old statement over the old check. -/
theorem certified_eq {jwks : JwkSet} {x : Expected} (v : VerifiedAccess jwks x) :
    (∃ vj : VerifiedJwt jwks, accessOfWith Cnf.jkt x vj v.verifiedAt = .ok v.claims) =
      (∃ vj : VerifiedJwt jwks, accessOf x vj v.verifiedAt = .ok v.claims) := by
  rw [← accessOf_eq]; rfl

/-! **Not here: the introspection reader.** `decodeMembers` is
`decodeMembersOf Cnf.jkt`, and the generic body is the old one with the one
token `Cnf.read` replaced by `m.read` (`Cnf.read` is `Cnf.jkt.read` by
definition, and `cnfRead_eq` above is that reader's behaviour). A verbatim
copy of the old body was written here and `rfl` (also under
`with_unfolding_all`, unbounded heartbeats) did NOT close the equation,
although the two texts differ only in that token — cause not found (the
do-block's nested matchers; the same proof works for `claimsOfJson`). So the
introspection reader's behaviour-preservation is argued from the text, not
kernel-checked; an open item. -/


end Oauth.DPoP.Legacy
