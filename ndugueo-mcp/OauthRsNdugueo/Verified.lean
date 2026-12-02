-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRsNdugueo.Guard
public import OauthRsOpenssl.Verified
public import Oauth.AsKeys
public import Oauth.Rfc.Rfc9449.Resource

public section
@[expose] section

/-!
# `OauthRsNdugueo.Verified` — the token guard that verifies here, natively

`verified`: `admitAt` (`OauthRsNdugueo.Guard`) over
`VerifiedAccess.verifyPublishedBearer` — formality-jose's OpenSSL check
under the authorization server's published keys (`Oauth.AsKeys`). The rest
of the resource-server role — the endpoint, its challenges, the pure stage,
the RFC 6750 table, the metadata — is `OauthRs.Bearer`, which links no
OpenSSL, no TLS and no relying-party flow (pinned in `OauthRs.All`). Separate
for the reason `Crypto.Aead.Core`,
`Jose.Rfc.Rfc7515.Core` and `Oauth.AsKeys.Core` are: a resource server on a
Cloudflare Worker verifies through the crypto effect (`Jose.verifyByPrim`)
and needs every type here but this one function. `OauthRs` gathers them all.

`verified` is an Ndugueo guard over the native check, so it lives with the
Ndugueo binding; the regression theorem that ties the native check to the pure
judge, `verifyPublishedBearer_judge`, is `OauthRsOpenssl.Verified`'s.
-/

open Lean Ndugueo
open Oauth Oauth.AccessToken

namespace Oauth.ResourceServer

/-- **The token guard** — the program-caller counterpart of a session guard.
For any route whose reads declare `Authorization`: the
caller's token, verified for this endpoint's resource, or the challenge.
The instant is the dispatcher's reading for this request (`ctx.time?`), and a
context without one is refused (`verified_unstamped`); the environment is not
consulted for time at all. The guard stays pure, and Ndugueo's
`run_refuses_before_handler` applies to it unchanged.

**The keys are the authorization server's** (RFC 9068 §4):
`k : AsKeys x.issuer` — a JWK Set with the RFC 8414 metadata that publishes
it, bound to the issuer this endpoint expects — and the token is verified by
`VerifiedAccess.verifyPublished`. A bare `Jose.JwkSet` would admit a set from
anywhere — another issuer's, a guessed `/jwks` path — and verify the tokens of
this one; keys published by another issuer do not elaborate
(pinned under `#guard_msgs` in `OauthRs.All`).

**A DPoP-bound token is refused** (RFC 9449 §7.2): the
check is `VerifiedAccess.verifyPublishedBearer`, which refuses a token
carrying `cnf` with `invalid_token` — "such a protected resource MUST reject
a DPoP-bound access token received as a bearer token". A guard that ignored
`cnf` would conform only while no authorization server binds a token; the check
holds before the first one does
(`verified_unbound`, `Oauth.DPoP.ResourceSpecs.downgradeSpec`). A route that
takes the bound token too is `Oauth.ResourceServer.dpopRoute`. -/
def verified {Env : Type} {rs : Reads} (x : Expected) (k : AsKeys x.issuer) (e : Endpoint)
    (h : rs.declaresAuthorization = true) :
    Env → RequestContext rs → Except Ndugueo.Refusal (VerifiedAccess k.keys x) :=
  fun _ ctx => (admitAt (VerifiedAccess.verifyPublishedBearer x k) e ctx.time? (ctx.authorization h)).mapError challengeRefusal

/-- **A request with no credential is refused by the token guard with the
challenge that points at the metadata**, whatever else it carries — with or
without a time. Stated on the guard's output, so with
`Ndugueo.run_refuses_before_handler` it is a statement about every route
`verified` guards. -/
theorem verified_absent {Env : Type} {rs : Reads} {x : Expected} {k : AsKeys x.issuer}
    {e : Endpoint} {h : rs.declaresAuthorization = true}
    (env : Env) (ctx : RequestContext rs) (ha : ctx.authorization h = .absent) :
    verified x k e h env ctx = .error (challengeRefusal (e.challenge none none)) := by
  unfold verified admitAt
  cases ctx.time? <;> simp [ha, admit, Endpoint.unstamped, presented, Except.bind, Except.mapError]

/-- **What the token guard admits, it verified at the dispatcher's reading for
this request** — the reading the handler's context carries too
(`Ndugueo.TimeTheory.prepare_time`). -/
theorem verified_ok {Env : Type} {rs : Reads} {x : Expected} {k : AsKeys x.issuer}
    {e : Endpoint} {h : rs.declaresAuthorization = true}
    {env : Env} {ctx : RequestContext rs} {v : VerifiedAccess k.keys x}
    (hv : verified x k e h env ctx = .ok v) :
    ∃ t, ctx.time? = some t ∧ ∃ tok, ctx.authorization h = .present (.bearer tok) ∧
      VerifiedAccess.verifyPublishedBearer x k tok.value t.now = .ok v := by
  unfold verified at hv
  cases ha : admitAt (VerifiedAccess.verifyPublishedBearer x k) e ctx.time? (ctx.authorization h) with
  | error c => rw [ha] at hv; cases hv
  | ok a =>
    rw [ha] at hv; cases hv
    exact admitAt_ok ha

/-- **RFC 9449 §7.2: what the token guard admits is bound to no key** — a
DPoP-bound token is never admitted as a bearer token, whatever else the
request carries. Stated on `verified`'s own output, so a guard reverted to
`verifyPublished` (the check that ignores `cnf`) breaks it.
TheoDD-comment-required: regression theorem added — `verified_unbound`
(and `downgradeSpec` in formality-oauth); mutation B2 in `tool/mutations.sh`
reverts the guard's check and is killed by `verified_ok`, whose
statement names the check (checked). -/
theorem verified_unbound {Env : Type} {rs : Reads} {x : Expected} {k : AsKeys x.issuer}
    {e : Endpoint} {h : rs.declaresAuthorization = true}
    {env : Env} {ctx : RequestContext rs} {v : VerifiedAccess k.keys x}
    (hv : verified x k e h env ctx = .ok v) : v.claims.cnf = none := by
  obtain ⟨_, _, _, _, hb⟩ := verified_ok hv
  exact (VerifiedAccess.verifyBearer_unbound hb).1

/-- **A request the dispatcher did not stamp is never admitted by the token
guard**, whatever it presents and whatever the environment holds — stated on
`verified`'s own output, so reverting the guard to an environment clock breaks
it (the regression theorem for the default-zero clock). -/
theorem verified_unstamped {Env : Type} {rs : Reads} {x : Expected} {k : AsKeys x.issuer}
    {e : Endpoint} {h : rs.declaresAuthorization = true}
    (env : Env) (ctx : RequestContext rs) (ht : ctx.time? = none) (v : VerifiedAccess k.keys x) :
    verified x k e h env ctx ≠ .ok v := by
  intro hv
  obtain ⟨_, ht', _⟩ := verified_ok hv
  rw [ht] at ht'
  cases ht'

end Oauth.ResourceServer
