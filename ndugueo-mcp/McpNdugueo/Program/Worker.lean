-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Program.Route
public import Jose.Rfc.Rfc7515.Prim
public import Oauth.AsKeys.Core

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Worker` — the admission a Worker runs: local verification through the crypto effect

`McpProgram.guardedRoute` takes its admission as a parameter. This module is
the argument a host with no OpenSSL passes:
**local verification of the bearer JWT, the signature evaluated by the
host's crypto operations**.

* **Trust**: `.verifying x k.keys` for `k : AsKeys x.issuer` — the keys the
  authorization server's RFC 8414 metadata publishes (RFC 9068 §4), by type,
  exactly the trust of the native `Oauth.ResourceServer.Admission.localGrant k`
  (`McpHttp.verifyingAdmission_trust`). So the certificate a Worker admits and the
  one the native route admits are one type, and one server function serves
  both.
* **Pure stage** (`provide`): the request's one well-formed bearer credential
  at the dispatcher's reading — `Oauth.ResourceServer.admitAt` with the identity check,
  so a missing, repeated, malformed, other-scheme or unstamped credential is
  refused with exactly the native guard's challenge
  (`verifyingAdmission_provide`).
* **Program stage** (`establish`): `Jose.verifyByPrim ask` — RFC 7515 §5.2
  with every signature check an `ask` of a verification operation whose answer
  is **verdict-typed** (`Crypto.Prim.Verdict`: a `Bool` with the proof that it
  is the specification's, so a host answering "verified" for a bad signature
  does not elaborate); then the clock, once; then
  `Oauth.ResourceServer.judgeBearer` — the native bearer policy itself
  (`Oauth.ResourceServer.verifyPublishedBearer_judge`), not a copy. A refusal is
  `McpHttp.challengeReply` of `Endpoint.judgedChallenge` — `admit`'s words.

**`ask` is a parameter**, typed as `Jose.verifyByPrim` takes it:
`(o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret`. On a Worker it
is `hostAsk`: the operation `Effect.Op.crypto`, answered by
the host — WebCrypto on a Worker, OpenSSL natively (`Caps.crypto`). The
drive (`McpProgramDriveChecks`) serves exactly that program natively, beside
the native `localGrant` route, and compares the bytes.

**What this makes ready for guards as programs.** `provide` here is pure and
`establish` holds the only effectful step (the verification), so when Ndugueo's
guard becomes a program the two fuse into `provide >>= establish` as the
guard, and the route's handler loses its admission prefix
(`McpProgram.answer_refused` becomes a statement about the guard). Nothing in
`Admission`'s type or `Certified` changes.
-/

open Ndugueo Oauth Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Certified Trust)
open McpHttp (reads)

namespace McpProgram

variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}

/-- `Authorization` is declared by the bearer route's reads. -/
theorem bearerReads_authorization : (reads ++ bearerExtra).declaresAuthorization = true := by decide

/-- A verdict function: the expected resource, the keys, the endpoint, the
signature check's result and the instant, to the certificate or the reply
that refuses. -/
abbrev Verdict : Type :=
  (x : Expected) → (keys : Jose.JwkSet) → Oauth.ResourceServer.Endpoint →
    Except Jose.JwtError (Jose.VerifiedJwt keys) → Nat → Except McpHttp.Reply (VerifiedAccess keys x)

/-- **The Worker's verdict on a presented token**: the native bearer policy
(`Oauth.ResourceServer.judgeBearer`), its refusals as the native guard words them
(`Endpoint.judgedChallenge`, `admit`'s), sent as the endpoint's challenge
reply. -/
def verdict : Verdict := fun x _ e r now =>
  (Oauth.ResourceServer.judgeBearer x r now).mapError fun err => McpHttp.challengeReply (e.judgedChallenge err)

/-- What a verdict must be: the native judge, exactly — its certificate when it
admits, and when it refuses, the RFC 6750 challenge `admit` sends for that
error (`401 invalid_token`, `WWW-Authenticate` with `resource_metadata`). -/
def JudgesAsNative (V : Verdict) : Prop :=
  ∀ x keys e r now,
    (∀ v, Oauth.ResourceServer.judgeBearer x r now = .ok v → V x keys e r now = .ok v) ∧
    (∀ err, Oauth.ResourceServer.judgeBearer x r now = .error err →
      V x keys e r now = .error (McpHttp.challengeReply (e.judgedChallenge err)))

/-- **The refusal a Worker might send instead**: a plain `401` with a
JSON-RPC error and no challenge — what a route that verifies outside the
bearer guard is tempted to write, and what leaves a client with no
`resource_metadata` to discover where to get a token (RFC 9728 §5.1, MCP
authorization's discovery). -/
def bareRefusal : Verdict := fun x _ _ r now =>
  (Oauth.ResourceServer.judgeBearer x r now).mapError fun err =>
    .message 401 (Mcp.encodeError none (.invalidRequest err.describe))

/-- **The Worker's verdict judges as the native guard, with teeth**: the
counter refuses with a bare `401`, and an unparseable token separates them. -/
def verdictSpec : Formality.Spec Verdict where
  prop := JudgesAsNative
  impl := verdict
  satisfies := fun x keys e r now => by
    refine ⟨fun v h => ?_, fun err h => ?_⟩
    · simp [verdict, h, Except.mapError]
    · simp [verdict, h, Except.mapError]
  counter := bareRefusal
  rejects := by
    intro h
    have := (h Oauth.AccessToken.sampleExpected default (.ofLiteral "https://rs.example/mcp") (.error default) 0).2
      (AccessTokenError.ofJwt default) (by simp [Oauth.ResourceServer.judgeBearer])
    simp [bareRefusal, Oauth.ResourceServer.judgeBearer, Except.mapError, McpHttp.challengeReply] at this

/-- The Worker admission's answer: `verdict`, as a certificate. -/
def verdictReply (x : Expected) (k : AsKeys x.issuer) (e : Oauth.ResourceServer.Endpoint)
    (r : Except Jose.JwtError (Jose.VerifiedJwt k.keys)) (now : Nat) :
    Except McpHttp.Reply (Certified (dec := dec) (.verifying x k.keys)) :=
  (verdict x k.keys e r now).map .verified

/-- **The host's crypto operations, as the admission asks them**: a
verification operation is `Effect.compute` — the Ndugueo operation
`Effect.Op.crypto` (the crypto effect), of kind
`compute` because it draws nothing — answered by WebCrypto on a Worker and by
OpenSSL natively (`Caps.crypto`, `Crypto.Prim.Openssl.interp`), its answer a
verdict carrying its proof either way. -/
def hostAsk (hk : Effect.Kind.compute ∈ ε) : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret :=
  fun o h => Effect.compute o (Crypto.Prim.Op.draws_of_isVerify h) hk

/-- **Local verification through the crypto effect** — the admission a
Worker's guarded MCP route takes. `x`, `k`, `e`: what each environment
expects, the AS's published keys for its issuer, and the endpoint; `ask`
answers verification operations, verdict-typed; `hc`: the footprint reads the
clock. -/
def verifyingAdmission (x : Env → Expected) (k : (env : Env) → AsKeys (x env).issuer)
    (e : Env → Oauth.ResourceServer.Endpoint)
    (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
    (hc : Effect.Kind.clock ∈ ε) : Admission Env (reads ++ bearerExtra) ε dec where
  trust env := .verifying (x env) (k env).keys
  Pending _ := String
  provide env ctx :=
    (Oauth.ResourceServer.admitAt (fun t _ => .ok t) (e env) ctx.time? (ctx.authorization bearerReads_authorization)).mapError
      Oauth.ResourceServer.challengeRefusal
  establish env tok := do
    let r ← Jose.verifyByPrim ask (k env).keys tok
    let now ← Effect.now hc
    pure (verdictReply (x env) (k env) (e env) r now)

section
variable (x : Env → Expected) (k : (env : Env) → AsKeys (x env).issuer) (e : Env → Oauth.ResourceServer.Endpoint)
  (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret) (hc : Effect.Kind.clock ∈ ε)

/-- **The pure stage is the native guard's, with the token check deferred**:
`admitAt` at the request's reading, so every refusal that does not depend on
the signature — absent, other scheme, malformed, repeated, unstamped — is the
native guard's refusal, the same function of the same field. -/
theorem verifyingAdmission_provide (env : Env) (ctx : RequestContext (reads ++ bearerExtra)) :
    (verifyingAdmission (dec := dec) x k e ask hc).provide env ctx
      = (Oauth.ResourceServer.admitAt (fun t _ => .ok t) (e env) ctx.time?
          (ctx.authorization bearerReads_authorization)).mapError Oauth.ResourceServer.challengeRefusal := rfl


end

end McpProgram
