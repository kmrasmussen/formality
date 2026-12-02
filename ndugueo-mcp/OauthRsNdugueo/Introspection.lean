-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRsNdugueo.Guard
public import OauthRsOpenssl.Introspection

public section
@[expose] section

/-!
# `OauthRsNdugueo.Introspection` — the admission, as an Ndugueo guard

`OauthRsOpenssl.Introspection` is the admission itself: the configuration
(`Admission`), its pure stage (`Admission.guard`) and its effectful one
(`Pending.establish`, which asks the authorization server). This module is
what Ndugueo adds: the stage at the dispatcher's reading of the clock
(`guardAt`, over `Ndugueo.RequestTime`), the guard in the shape
`anyRouteGuarded` takes (`provide`), and a plain route under the admission
(`admitThen`), in the namespace `Oauth.ResourceServer`.
-/

open Lean Ndugueo Oauth Oauth.AccessToken Oauth.Introspection

namespace Oauth.ResourceServer

/-- **The pure stage at the request's time** (`admitAt`): the
dispatcher's reading `t`, or — with none — `Endpoint.unstamped`, a refusal,
under either admission. Introspection's own pure stage does not consult the
time, but a request the dispatcher did not stamp is a wiring defect, and it is
refused the same way whichever admission the deployment configured. -/
def Admission.guardAt {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x)
    (e : Endpoint) : Option RequestTime → AuthHeaders.Authorization.Presentation → Except BearerChallenge (Pending adm)
  | some t, f => adm.guard e t.now f
  | none, f => e.unstamped f

/-- **Nothing is admitted without the dispatcher's reading**, under either
admission; under local verification, the token verified at it. -/
theorem Admission.guardAt_ok {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    {e : Endpoint} {time? : Option RequestTime} {f : AuthHeaders.Authorization.Presentation} {p : Pending adm}
    (h : adm.guardAt e time? f = .ok p) : ∃ t, time? = some t ∧ adm.guard e t.now f = .ok p := by
  cases time? with
  | none => exact absurd h (e.unstamped_ne_ok f p)
  | some t => exact ⟨t, rfl, h⟩

/-- Every refusal of the pure stage points at the metadata, with or without a
time. -/
theorem Admission.guardAt_challenge_points {D : Type} {dec : DetailsDecoder D} {x : Expected}
    {adm : Admission dec x} {e : Endpoint} {time? : Option RequestTime} {f : AuthHeaders.Authorization.Presentation}
    {c : BearerChallenge} (h : adm.guardAt e time? f = .error c) : c.resourceMetadata = some e.metadataUrl := by
  cases time? with
  | none => exact Endpoint.unstamped_points h
  | some _ => exact Admission.guard_challenge_points h

/-- The pure guard, in the shape `anyRouteGuarded` takes. Its instant is the
request's (`ctx.time?`); the environment is not consulted for time. -/
def Admission.provide {Env D : Type} {dec : DetailsDecoder D} {x : Expected} {rs : Reads}
    (adm : Admission dec x) (e : Endpoint) (h : rs.declaresAuthorization = true) :
    Env → RequestContext rs → Except Ndugueo.Refusal (Pending adm) :=
  fun _ ctx => (adm.guardAt e ctx.time? (ctx.authorization h)).mapError challengeRefusal

/-- **A request the dispatcher did not stamp passes neither admission's
guard** — stated on `provide`'s own output. -/
theorem Admission.provide_unstamped {Env D : Type} {dec : DetailsDecoder D} {x : Expected} {rs : Reads}
    {adm : Admission dec x} {e : Endpoint} {h : rs.declaresAuthorization = true}
    (env : Env) (ctx : RequestContext rs) (ht : ctx.time? = none) (p : Pending adm) :
    adm.provide e h env ctx ≠ .ok p := by
  intro hp
  unfold Admission.provide at hp
  cases hg : adm.guardAt e ctx.time? (ctx.authorization h) with
  | error c => rw [hg] at hp; cases hp
  | ok q =>
    obtain ⟨_, ht', _⟩ := Admission.guardAt_ok hg
    rw [ht] at ht'; cases ht'

/-- **A plain route under the deployment's admission.** The handler `k`
receives `Admitted adm` or is never called; a refusal from the effectful stage
is the route's `TokenRefusal`, rendered by the same `challengeResponse` as the
guard's. `Err` stays the route's own: an application error is `.inr`. -/
def admitThen {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    {In Out Err : Type} (e : Endpoint)
    (k : Admitted adm → In → Std.Async.ContextAsync (Except Err Out)) :
    Pending adm → In → Std.Async.ContextAsync (Except (TokenRefusal ⊕ Err) Out) :=
  fun p i => do
    match ← liftM (m := IO) (p.establish e) with
    | .error c => pure (.error (.inl ⟨c⟩))
    | .ok a => return (← k a i).mapError .inr

instance {Err : Type} [ApiErrorLike Err] : ApiErrorLike (TokenRefusal ⊕ Err) where
  toHttpErrorResponse
    | .inl r => ApiErrorLike.toHttpErrorResponse r
    | .inr e => ApiErrorLike.toHttpErrorResponse e

end Oauth.ResourceServer
