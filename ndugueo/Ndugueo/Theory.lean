-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Link
public import Ndugueo.Diagnostics
import KernelDecide
public meta import KernelDecide
import Rfc3986.IpValue
import all Ndugueo.Route
import all Ndugueo.Link
import all Ndugueo.Diagnostics
import all Init.Prelude
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
import all Ndugueo.Error
import all Ndugueo.OpenApi
import all Ndugueo.Reads
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream

public section
@[expose] section

/-!
# What is proved about the response envelope

Facts that would otherwise be runtime assertions in the acceptance suite. A
`check` in a test runs once per test run on one input; a theorem holds for every
input and is verified by the kernel at build time, so where a claim is decidable
it belongs here instead.

These are the guarantees the envelope widening rests on: that a handler written
before the envelope existed still behaves identically, and that a redirect
carries the status the RFC requires.
-/

namespace Ndugueo
open Std.Http
open Rfc6265

/-- The default envelope overrides nothing, so a route that does not mention it
behaves exactly as it did before `run`'s success type was widened. This is the
backwards-compatibility claim, stated rather than assumed. -/
theorem plain_overrides_nothing :
    Envelope.plain.status = none ∧ Envelope.plain.location = none ∧
    Envelope.plain.headers = [] ∧ Envelope.plain.cookies = [] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- A `RouteResult` built from a body alone carries the plain envelope. Together
with the above, this is what makes the widening non-breaking. -/
theorem routeResult_default_is_plain (b : String) :
    ({ body := b } : RouteResult).envelope = Envelope.plain := rfl

/-- **A redirect is 303, not 302.** RFC 9110 §15.4.4: 303 (See Other) always
directs the client to `GET` the other resource, while 302 (Found) historically
let clients rewrite the method — so a 302 after a `POST` is ambiguous in a way
that has produced real interoperability bugs. The OAuth callback is a redirect
after a form POST, which is exactly the case that matters. -/
theorem redirect_is_see_other (to : String) :
    (Envelope.redirect to).status = some Status.seeOther := rfl

/-- The redirect target is carried verbatim. -/
theorem redirect_sets_location (to : String) :
    (Envelope.redirect to).location = some to := rfl

/-- The default is a default, not a constraint: a caller who needs 302 or 307
can say so. -/
theorem redirect_status_overridable (to : String) (s : RedirectStatus) :
    (Envelope.redirect to s).status = some s.toStatus := rfl

/-- A redirect envelope adds no headers of its own beyond `Location`; anything
else present was put there deliberately. -/
theorem redirect_adds_no_headers (to : String) :
    (Envelope.redirect to).headers = [] ∧ (Envelope.redirect to).cookies = [] :=
  ⟨rfl, rfl⟩

/-- **A redirect's first header on the wire is `Location`** (RFC 9110 §15.4.2,
§15.4.3, §15.4.8, §15.4.9: the server SHOULD generate a `Location` for a 301,
302, 307 or 308), whatever status it is sent with: `responseHeaders`, the list
`applyEnvelope` folds onto the response, begins with the target. What this does
not exclude: an envelope with `status := some .movedPermanently` and no
`location` is still representable (the SHOULD then rests on the route author). -/
theorem redirect_location_header (to : String) (s : RedirectStatus) :
    (responseHeaders (Envelope.redirect to s)).head? = some (locationFieldName, to) := by
  simp [responseHeaders, Envelope.otherHeaders, Envelope.redirect]


/-- `anyRoute` gives every route the plain envelope, so a route registered the
ordinary way behaves exactly as it did before envelopes existed. The
compatibility claim for the `envelopeOf` field, stated rather than assumed. -/
theorem anyRoute_envelope_is_plain {Env Deps In Out Err : Type}
    [ApiType In] [ApiType Out] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In Out Err) (out : Out) :
    (anyRoute provide r).envelopeOf out = Envelope.plain := rfl

/-- `anyRouteWith` uses the envelope the caller supplied — the dual, so the
field is not merely present but load-bearing. -/
theorem anyRouteWith_uses_envelope {Env Deps In Out Err : Type}
    [ApiType In] [ApiType Out] [ApiErrorLike Err]
    (provide : Env → Deps) (f : Out → Envelope) (r : Route Deps In Out Err) (out : Out) :
    (anyRouteWith provide f r).envelopeOf out = f out := rfl

/-! ## Guarded routes: authentication the elaborator checks

The property that makes `provide` fallible worth having. Without it,
authentication is something each protected route remembers to do — the
`Depends(get_current_user)` shape, where forgetting compiles and serves data to
anonymous callers. With it, a protected route's `Deps` can be a type only a
successful verification produces, and the framework guarantees the rest. -/

/-- The context `run` builds for a request — one name for the expression the
dispatcher theorems below are about. -/
def ctxOf {Env : Type} (route : AnyRoute Env) (req : RawRequest) : RequestContext route.reads :=
  req.context route.reads

/-- **The context the checks before the body see** — the required reads and the
guard (`RawRequest.guardContext`): `ctxOf` without the body. -/
def guardCtxOf {Env : Type} (route : AnyRoute Env) (req : RawRequest) : RequestContext route.reads :=
  req.guardContext route.reads

/-! Each theorem below is about a request the route's screen (`Route.screen`,
the first check) lets through, which is every request for a route that sets no
screen: the hypothesis `hs` is discharged by `rfl` there, and stated where the
screen is not the default. What a screen refusal does is `prepare_screened`
(`Ndugueo.Observable`) and `run_screened` below. -/

/-- **A refused request never reaches the handler.**

The framework half of the guarantee. The caller's types say a handler holding a
`Session` is one whose provider succeeded; this says the dispatcher honours
that — when `provide` refuses, `run` returns that refusal, in the form the
route's output type calls for, and the handler is not called at any body, any
input, any context.

What makes this provable rather than merely tested: `run` matches on the
provider's result *before* it touches the handler, so the error branch mentions
no handler at all. -/
theorem run_refuses_before_handler {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (f : Refusal)
    (hm : (guardCtxOf route req).missingRequired route.kind = none)
    (h : route.provide env (guardCtxOf route req) = Except.error f)
    (hs : route.screen (req.headContext route.reads) = none := by
      first | rfl | fail "this route has a screen (`Route.screen`): show it lets this request's head through") :
    AnyRoute.run route env caps req = pure (Except.error (f.pick route.kind)) := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.run, guardCtxOf, AnyRoute.reads, AnyRoute.screen] at *
    rw [hs]
    simp only
    rw [hm]
    simp only
    rw [h]

/-- **A request the route's screen refuses gets the screen's refusal**, for
every environment, provider, required read and body: the first check
(`Route.screen`) answers before any of them is consulted. The counterpart of
`AnyRoute.prepare_screened` over the dispatcher as written (`run`). -/
theorem run_screened {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (f : Refusal) (hs : route.screen (req.headContext route.reads) = some f) :
    AnyRoute.run route env caps req = pure (Except.error (f.pick route.kind)) := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.run, AnyRoute.reads, AnyRoute.screen] at *
    rw [hs]

/-- **A request missing a `required` read never reaches the provider or the
handler, and gets the READ's refusal** — for every route, request, environment
and provider, with no hypothesis about what the required-read check returns.
"The read's refusal, whatever the provider would have said" is what pins the
ORDER: a dispatcher that consulted the provider first would answer with the
provider's refusal instead.

This is what makes `required: true` in the OpenAPI document — and the absence
of the anonymous `{}` alternative from `security` — a fact about the dispatcher.
Composed from `missingRequired_complete` (the check reports every absent
required read) and `run` consulting it first; dropping either breaks it. -/
theorem run_refuses_required_absent {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (r : Read) (hr : r ∈ route.reads) (f : Refusal)
    (hreq : r.need? = some (.required f)) (habs : (guardCtxOf route req).hasRead r = false)
    (hs : route.screen (req.headContext route.reads) = none := by
      first | rfl | fail "this route has a screen (`Route.screen`): show it lets this request's head through") :
    ∃ e, (guardCtxOf route req).missingRequired route.kind = some e
      ∧ AnyRoute.run route env caps req = pure (Except.error e) := by
  have hsome := missingRequired_complete route.kind (guardCtxOf route req) r hr f hreq habs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨e, he, ?_⟩
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind rt provide envOf =>
    simp only [AnyRoute.run, guardCtxOf, AnyRoute.reads, AnyRoute.screen] at *
    rw [hs]
    simp only
    rw [he]

/-- **rfc9110-11.4-1 at the dispatcher: a request missing its credential gets
a `401` with a challenge that fits** — before the provider and the handler,
for every route whose required reads are credential reads (every protected
route in the tree: `Auth.sessionRead true`) and is not a page, every request,
environment and provider. `Ndugueo.CredentialTheory.credential_response` then
says what that refusal is on the wire. -/
theorem run_refuses_missing_credential {Env : Type} (route : AnyRoute Env) (env : Env)
    (caps : Effect.Caps) (req : RawRequest) (hk : route.kind ≠ .page)
    (hcred : ∀ r ∈ route.reads, ∀ f, r.need? = some (.required f) → r.credentialKind?.isSome = true)
    (r : Read) (hr : r ∈ route.reads) (f : Refusal)
    (hreq : r.need? = some (.required f)) (habs : (guardCtxOf route req).hasRead r = false)
    (hs : route.screen (req.headContext route.reads) = none := by
      first | rfl | fail "this route has a screen (`Route.screen`): show it lets this request's head through") :
    ∃ e, AnyRoute.run route env caps req = pure (Except.error e) ∧
      e.status = .unauthorized ∧ e.challenges ≠ [] ∧
      ∃ r' ∈ route.reads, ∃ k, r'.credentialKind? = some k ∧ ∃ ch ∈ e.challenges, k.fits ch = true := by
  obtain ⟨e, he, hrun⟩ := run_refuses_required_absent route env caps req r hr f hreq habs hs
  exact ⟨e, hrun, missingRequired_credential route.kind hk (guardCtxOf route req) hcred e he⟩

/-- **The input is decoded as the ROUTE says, and an input that does not decode
never reaches the handler.** For every route, request and environment: once the
reads and the provider have passed, if `decodeInput` — at this route's own
method and `bodyFormat` — refuses, `run` answers with exactly that refusal. For
a bodyless method that is the query (`decodeInput_bodyless`); for every
other, the body at its format.

Stated over `run` and not over `decodeBody`, because "the dispatcher consults
`bodyFormat`" is a fact about the dispatcher: a theorem about the helper would
keep passing if `run` stopped calling it. The mutation this pins is the one the
boolean it replaced invited — `run` parsing `if json then body else "{}"` —
under which a malformed form body decodes as `{}`, the handler runs, and this
theorem does not hold (checked 2026-10-11 by reverting `run`'s decode line:
the proof fails at the final `rw`). -/
theorem run_refuses_undecodable_input {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (deps : route.Deps) (e : FrameworkError)
    (hm : (guardCtxOf route req).missingRequired route.kind = none)
    (hp : route.provide env (guardCtxOf route req) = Except.ok deps)
    (hd : @AnyRoute.decodeInput route.In route.instIn route.method route.bodyFormat
        route.formTyped req = .error e)
    (hs : route.screen (req.headContext route.reads) = none := by
      first | rfl | fail "this route has a screen (`Route.screen`): show it lets this request's head through") :
    AnyRoute.run route env caps req = pure (Except.error (ApiErrorLike.toHttpErrorResponse e)) := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.run, guardCtxOf, AnyRoute.reads, AnyRoute.bodyFormat, AnyRoute.method,
      AnyRoute.screen] at *
    rw [hs]
    simp only
    rw [hm]
    simp only
    rw [hp]
    simp only
    rw [hd]

/-- **Non-interference at the dispatcher.** Two requests that agree on every
header field the route declares, and on the `Cookie:` pieces that claim a
declared name, get the same response from `run` — whatever else they carry:
undeclared headers, undeclared cookies, malformed undeclared cookie pairs.

The hypotheses are stated against `declaresField` and `claims`, the predicates
the accessors' membership proofs use, not against the list `capture` iterates
— so a `capture` that consulted one more field (the review's `accept` mutation)
breaks this rather than satisfying it vacuously. -/
theorem run_congr_undeclared {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (g : Std.Http.Header.Name → List String)
    (hfields : ∀ n, route.reads.declaresField n = true → req.fieldLines n = g n)
    (hcookies : relevantSegments route.reads (cookieSegments (req.fieldLines cookieFieldName))
      = relevantSegments route.reads (cookieSegments (g cookieFieldName))) :
    AnyRoute.run route env caps req = AnyRoute.run route env caps { req with fieldLines := g } := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.run, AnyRoute.reads] at *
    simp only [RawRequest.headContext, RawRequest.context, RawRequest.guardContext]
    rw [capture_congr req.time r.reads req.query req.body req.fieldLines g hfields hcookies,
      capture_congr req.time r.reads req.query "" req.fieldLines g hfields hcookies]
    -- The input is read from `req.query`/`req.body`, never from the fields.
    rfl

/-- **An extra `Cookie:` line of undeclared junk — malformed or not — does not
change the response.** The cookie counterpart of `run_congr_undeclared`, in the
concrete form an attacker's extra cookie takes. -/
theorem run_ignores_undeclared_cookies {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (junk : String)
    (hj : ∀ p ∈ Rfc6265.splitSemis junk.toUTF8.data.toList,
      route.reads.claims (Rfc6265.claimedName p) = false) :
    AnyRoute.run route env caps
      { req with fieldLines := fun n =>
          if n == cookieFieldName then req.fieldLines n ++ [junk] else req.fieldLines n }
      = AnyRoute.run route env caps req := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [AnyRoute.run, AnyRoute.reads] at *
    simp only [RawRequest.headContext, RawRequest.context, RawRequest.guardContext]
    rw [capture_ignores_undeclared req.time r.reads req.query req.body req.fieldLines junk hj,
      capture_ignores_undeclared req.time r.reads req.query "" req.fieldLines junk hj]
    -- The input is read from `req.query`/`req.body`, never from the fields.
    rfl

/-- **No route declares a reserved header** other than through its typed read:
a plain `.header` read carries `plainHeaderOk`, which excludes every name in
`reservedRequestHeaders`, and the `authorization` disjunct of `declaresField`
names only `Authorization`. -/
theorem declaresField_reserved (rs : Reads) (n : Header.Name)
    (hn : reservedRequestHeaders.any (·.value == n.value) = true)
    (hna : n.value ≠ authorizationFieldName.value) :
    rs.declaresField n = false := by
  simp only [Reads.declaresField, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, Or.inl hna⟩
  simp only [Reads.declaresHeader, List.any_eq_false]
  intro r _
  cases r with
  | header m _ _ _ hp =>
    intro hmn
    simp only [plainHeaderOk, Bool.not_eq_true', List.any_eq_false] at hp
    obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hn
    exact hp x hx (by rw [beq_iff_eq.mp hxn, beq_iff_eq.mp hmn]; exact beq_self_eq_true _)
  | _ => simp

/-- **A reserved request header never changes a route's response** — the
connection-control and framing fields (`Upgrade`, `TE`, `Expect`, `Connection`,
`Trailer`, `Keep-Alive`, `Content-Length`, `Transfer-Encoding`, `Host`) and the
negotiation fields (`Accept`, `Content-Type`): replace every line of one, and
`run` gives the same answer. With `Upgrade` this is RFC 9110 §7.8's "a server
MAY ignore a received Upgrade header field" taken, and "a server that receives
an Upgrade header field in an HTTP/1.0 request MUST ignore that Upgrade field"
met for every version (rfc9110-7.8-2, -11). The cookie channel is excluded
(it has its own theorem, `run_ignores_undeclared_cookies`). -/
theorem run_ignores_reserved {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (n : Header.Name)
    (hn : reservedRequestHeaders.any (·.value == n.value) = true)
    (hna : n.value ≠ authorizationFieldName.value) (hnc : n.value ≠ cookieFieldName.value)
    (ls : List String) :
    AnyRoute.run route env caps req =
      AnyRoute.run route env caps
        { req with fieldLines := fun m => if m.value = n.value then ls else req.fieldLines m } := by
  apply run_congr_undeclared
  · intro m hm
    by_cases h : m.value = n.value
    · have hm' : route.reads.declaresField n = true := by
        have : m = n := by cases m; cases n; simp only at h; subst h; rfl
        rw [← this]; exact hm
      rw [declaresField_reserved route.reads n hn hna] at hm'; cases hm'
    · simp [h]
  · have : cookieFieldName.value ≠ n.value := fun h => hnc h.symm
    simp [this]

/-- **`Upgrade` is ignored by every route** (rfc9110-7.8-2, -11): the instance
of `run_ignores_reserved` that pins `upgrade`'s place in
`reservedRequestHeaders` — removing it from the list breaks this proof, not
only a comment. `Std.Http` implements no upgrade either (no `upgrade` handling
in `Std/Http` but the trailer deny-list, v4.35.0). -/
theorem run_ignores_upgrade {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (ls : List String) :
    AnyRoute.run route env caps req =
      AnyRoute.run route env caps
        { req with fieldLines := fun m =>
            if m.value = "upgrade" then ls else req.fieldLines m } :=
  run_ignores_reserved route env caps req ⟨"upgrade", by decide, by decide⟩ (by decide)
    (by decide) (by decide) ls

/-- **`From` is ignored by every route** (rfc9110-10.1.2-3: "A server SHOULD NOT
use the From header field for access control or authentication"): replacing
every `From` line — adding one, removing it, forging it — leaves every route's
response unchanged, so no route can grant or refuse anything on it. The
instance of `run_ignores_reserved` that pins `from`'s place in
`reservedRequestHeaders`; seen to fail with `fromFieldName` removed from it. -/
theorem run_ignores_from {Env : Type} (route : AnyRoute Env) (env : Env) (caps : Effect.Caps)
    (req : RawRequest) (ls : List String) :
    AnyRoute.run route env caps req =
      AnyRoute.run route env caps
        { req with fieldLines := fun m =>
            if m.value = "from" then ls else req.fieldLines m } :=
  run_ignores_reserved route env caps req fromFieldName (by decide)
    (by decide) (by decide) ls

/-- A guarded route's provider is the one supplied — the field is load-bearing
rather than decorative. -/
theorem anyRouteGuarded_uses_provider {Env Deps In Out Err : Type}
    [ApiType In] [ApiType Out] [ApiErrorLike Err]
    (r : Route Deps In Out Err)
    (provide : Env → RequestContext r.reads → Except Refusal Deps)
    (f : Out → Envelope) (env : Env) (ctx : RequestContext r.reads) :
    (anyRouteGuarded r provide f).provide env ctx = provide env ctx := rfl

/-- An ordinary route never refuses: `anyRoute` lifts a total provider, so
registering a route the old way cannot start rejecting requests. The
compatibility claim, stated rather than assumed. -/
theorem anyRoute_never_refuses {Env Deps In Out Err : Type}
    [ApiType In] [ApiType Out] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In Out Err)
    (env : Env) (ctx : RequestContext r.reads) :
    (anyRoute provide r).provide env ctx = Except.ok (provide env) := rfl

/-! ## Specs with teeth: proving a property excludes the wrong implementations

A theorem can be true, kernel-checked, and constrain nothing — `x = x` says
nothing about any dispatcher. So "this theorem is load-bearing" needs its own
evidence, and the tempting form of that evidence is a mutation test: edit the
code, watch the build break. That is a claim about the *elaborator* processing a
counterfactual file, which Lean cannot state.

But the mutation test is only a proxy. What is actually wanted — *this property
excludes the wrong implementations* — is an ordinary Lean statement, once the
property is phrased as a predicate over implementations rather than as a fact
about one. Three parts:

* a **spec**, a predicate on implementations;
* a **positive**: the real implementation satisfies it;
* a **negative**: a plausible wrong implementation provably does not.

The negative is the part that makes it honest. Anyone can write a true theorem;
being made to exhibit a specific rejected implementation is what shows the spec
has teeth.

One practical note, learned the hard way. The property below is stated over the
**refusal value** rather than over the `ContextAsync` computation. Contradicting
two `pure`s inside `ReaderT CancellationContext (EAsync ..)` means unfolding the
monad's plumbing, and there is no `Inhabited CancellationContext` to instantiate
the reader with — friction with nothing to do with the security property. State
properties at the least monadic layer that still says the thing. -/

/-- The same property, phrased so the conclusion is an equation between *values*
rather than between monadic computations.

Reaching inside `ContextAsync` (a `ReaderT CancellationContext (EAsync ..)`) to
contradict two `pure`s means unfolding `ReaderT.pure` and `EAsync.pure`, and
there is no `Inhabited CancellationContext` to instantiate the reader with. That
is friction from the monad, not from the security property.

So the property is stated over the *refusal value* the dispatcher must produce.
`AnyRoute.run` returning `pure (.error e)` is what the real theorem says; this
predicate captures the same obligation in a form where disagreement is
`decide`-able. -/
def RefusalValue {Env : Type}
    (g : AnyRoute Env → Env → RawRequest → Except HttpErrorResponse RouteResult)
    : Prop :=
  ∀ (route : AnyRoute Env) (env : Env) (req : RawRequest) (f : Refusal),
    (guardCtxOf route req).missingRequired route.kind = none →
    route.provide env (guardCtxOf route req) = Except.error f →
    g route env req = Except.error (f.pick route.kind)

/-- **The positive half**: the real dispatcher's refusal behaviour satisfies the
spec.

Without this the spec is unanchored — a predicate no real code is claimed to
meet. `run_refuses_before_handler` above is the same fact about
`AnyRoute.run` itself; this restates it as "the implementation meets the
specification", which is what makes the negative below meaningful. -/
theorem run_satisfies_refusalValue {Env : Type} :
    RefusalValue (Env := Env)
      (fun route env req =>
        match (guardCtxOf route req).missingRequired route.kind with
        | some e => Except.error e
        | none =>
        match route.provide env (guardCtxOf route req) with
        | Except.error f => Except.error (f.pick route.kind)
        | Except.ok _ => Except.error { status := Status.internalServerError
                                      , body := Rfc8259.JsonValue.null }) := by
  intro route env req f hm h
  simp only [hm, h]

/-- The broken dispatcher's pure core: always the same 400. -/
def brokenValue {Env : Type} (_r : AnyRoute Env) (_e : Env) (_req : RawRequest)
    : Except HttpErrorResponse RouteResult :=
  Except.error { status := Status.badRequest, body := Rfc8259.JsonValue.null }

/-- **The broken dispatcher provably violates the property.**

No metatheory, no reference to the elaborator: an ordinary Lean proof that a
particular implementation fails a particular specification. This is the honest
form of "the theorem is load-bearing" -- not "editing the file breaks the
build", which is a claim about compilation, but "implementations that skip the
refusal are excluded by the spec", which is a claim about functions. -/
theorem broken_violates : ¬ RefusalValue (Env := Unit) brokenValue := by
  intro h
  let e401 : HttpErrorResponse := .unauthorized (challenge "Bearer" "x") Rfc8259.JsonValue.null
  let r : AnyRoute Unit :=
    ⟨NoBody, NoBody, NoBody, Ndugueo.FrameworkError, inferInstance, inferInstance,
     inferInstance, .api,
     { method := .get, path := "/x", handler := fun _ _ => pure (.ok NoBody.mk) },
     fun _ _ => Except.error (.uniform e401),
     fun _ => Envelope.plain, .undeclared, fun _ _ _ _ => trivial⟩
  have hbad := h r () {} (.uniform e401) rfl rfl
  have hs := congrArg (fun x => match x with | Except.error e => e.status | Except.ok _ => .ok) hbad
  simp [brokenValue, e401, HttpErrorResponse.unauthorized, Refusal.pick, Refusal.uniform, r] at hs


/-- **The spec, bundled.**

`Formality.Spec` requires both witnesses as *fields*, so this cannot be
constructed without exhibiting an implementation the property rejects. That is
the difference between "here is a true theorem about dispatch" and "here is a
property that rules something out" — and it is checked by the elaborator rather
than asserted in prose.

The counterexample is deliberately plausible: `brokenValue` is the "normalise
our error responses to 400" refactor, not a strawman. A `counter` nobody would
write proves the spec rejects nothing anybody would do. -/
def refusalSpec : Formality.Spec
    (AnyRoute Unit → Unit → RawRequest → Except HttpErrorResponse RouteResult) :=
  { prop := RefusalValue
  , impl := fun route env req =>
      match (guardCtxOf route req).missingRequired route.kind with
      | some e => Except.error e
      | none =>
      match route.provide env (guardCtxOf route req) with
      | Except.error f => Except.error (f.pick route.kind)
      | Except.ok _ => Except.error { status := Status.internalServerError
                                    , body := Rfc8259.JsonValue.null }
  , satisfies := by intro route env req f hm h; simp only [hm, h]
  , counter := brokenValue
  , rejects := broken_violates }

/-! ## Body override

A route may send a page instead of its serialised `Out`. The theorems below
pin what that does and does not change. -/

/-- The default envelope sends no override, so every route written before this
existed still serialises its `Out` as JSON. The compatibility claim. -/
theorem plain_body_is_none : Envelope.plain.body = none := rfl

/-- A redirect carries no override either -- a `Location` response has no body
worth sending, and adding one here would put a page behind a 303 where no
client looks for it. -/
theorem redirect_body_is_none (to : String) : (Envelope.redirect to).body = none := rfl

/-- **Regression, 2026-09-09.** The body override was `Option (String × String)`
for about an hour, and in that hour an HTML page shipped as `text/plain`:
`.text` set its own content-type and overrode the hand-written header, and
nothing complained, because a string pair cannot disagree with itself.

The field is now a `Rfc9110.MediaType`. This theorem pins what that buys:
an HTML body renders the charset, so a page cannot go out as bare `text/html`
for a browser to sniff an encoding from — the UTF-7 XSS route. Reverting the
field to a `String` deletes it, because there would be nothing to case on. -/
theorem html_envelope_declares_charset (html : String) :
    ({ Envelope.plain with body := some (.bytes Rfc9110.MediaType.html html) } : Envelope).body
      = some (.bytes Rfc9110.MediaType.html html) ∧
    Rfc9110.MediaType.html.render = "text/html; charset=utf-8" := ⟨rfl, rfl⟩

/-- And the two text types cannot be confused: rendering distinguishes them, so
a route that means `plain` cannot accidentally serve `html` — the direction that
turns escaped text back into markup. -/
theorem html_and_plain_differ :
    Rfc9110.MediaType.html.render ≠ Rfc9110.MediaType.plain.render :=
  Rfc9110.render_injective_html_plain

/-- **`Out` still types the schema.** Setting a body override does not change
what the route claims to return, so the OpenAPI document stays accurate: the
override widens the transport, not the contract.

Stated on `anyRouteWith`, where the envelope is chosen, because that is where
someone might expect the two to interact. -/
theorem body_override_preserves_schema {Env Deps In Out Err : Type}
    [ApiType In] [i : ApiType Out] [ApiErrorLike Err]
    (provide : Env → Deps) (f : Out → Envelope) (r : Route Deps In Out Err) :
    (anyRouteWith provide f r).instOut = i := by exact rfl

/-! ## The request context

Every `RequestContext` is built by `capture` (its constructor is private), so
these are stated about `capture` — which makes them facts about every context a
handler can ever hold. -/

/-- The empty context yields nothing, so a route that reads a parameter the
framework did not supply gets `none` rather than a stale or defaulted value. -/
theorem empty_context_has_no_params (rs : Reads) (key : String) :
    (RequestContext.empty rs).param? key = none := by exact rfl

/-- A parameter absent from the context is absent from the lookup — the
counterpart, so `param?` is not merely total but honest. -/
theorem paramCount_empty (rs : Reads) (key : String) :
    (RequestContext.empty rs).paramCount key = 0 := by exact rfl

/-- `param?` finds a parameter that is present. -/
theorem param_found (rs : Reads) (f : Std.Http.Header.Name → List String) (b k v : String) :
    (capture rs #[(k, v)] f b).param? k = some v := by
  simp [RequestContext.param?, capture]

/-- **A repeated parameter is visible.** `param?` returns the first, but
`paramCount` reports two — so a route handling `?code=good&code=evil` can reject
it rather than silently taking one. This is the same attack shape as a duplicate
JSON claim, and the same answer: make it observable, then refuse. -/
theorem duplicate_param_is_visible (rs : Reads) (f : Std.Http.Header.Name → List String)
    (b k v w : String) :
    (capture rs #[(k, v), (k, w)] f b).paramCount k = 2 := by
  simp [RequestContext.paramCount, capture]

/-! ### Cookies

`Ndugueo.cookies_capture` says a declared cookie's reading is exactly
`readingOf name (cookieSegments lines)`. What remains to state is what
`readingOf` does with repeats and with a malformed copy — the part that decides
which of several same-named cookies a guard believes. Stated over arbitrary
pieces, not sample strings. -/

/-- A request with no `Cookie:` line carries no value for any declared cookie —
a session lookup on it fails closed, for the stated reason. -/
theorem empty_context_has_no_cookies (rs : Reads) (n : CookieName)
    (h : rs.declaresCookie n = true) :
    (RequestContext.empty rs).cookies n h = some [] := by
  rw [RequestContext.empty, cookies_capture]; rfl

/-- Two well-formed pieces claiming one name: **every value, in the order
sent** — the first value is the first one sent, stated rather than inherited
from a fold's direction. -/
theorem cookie_values_in_order (nm p q : List UInt8) (vp vq : String)
    (hp : Rfc6265.claimedName p = nm) (hq : Rfc6265.claimedName q = nm)
    (hvp : okValue p = some vp) (hvq : okValue q = some vq) :
    readingOf nm [p, q] = some [vp, vq] := by
  simp [readingOf, ownSegments, hp, hq, hvp, hvq]

/-- **A shadowing attempt is visible, and is not resolved.** `Cookie: sid=a;
sid=b` reads as `repeated 2`, never as either value. -/
theorem duplicate_cookie_is_repeated (nm p q : List UInt8) (vp vq : String)
    (hp : Rfc6265.claimedName p = nm) (hq : Rfc6265.claimedName q = nm)
    (hvp : okValue p = some vp) (hvq : okValue q = some vq) :
    (readingOf nm [p, q]).map Single.ofList = some (.repeated 2) := by
  rw [cookie_values_in_order nm p q vp vq hp hq hvp hvq]; rfl

/-- One well-formed piece is `one`. Stated so the theorem above is not satisfied
by a classifier that says `repeated` for everything. -/
theorem single_cookie_is_one (nm p : List UInt8) (v : String)
    (hp : Rfc6265.claimedName p = nm) (hv : okValue p = some v) :
    (readingOf nm [p]).map Single.ofList = some (.one v) := by
  simp [readingOf, ownSegments, hp, hv, Single.ofList]

/-- **A malformed copy poisons the name**: a valid piece and a rejected piece
claiming the same name read as `none` (the context's `malformed`), never as the
valid one — whichever comes first. -/
theorem malformed_copy_poisons (nm p q : List UInt8) (vp : String)
    (hp : Rfc6265.claimedName p = nm) (hq : Rfc6265.claimedName q = nm)
    (hvp : okValue p = some vp) (hbad : okValue q = none) :
    readingOf nm [p, q] = none ∧ readingOf nm [q, p] = none := by
  constructor <;> simp [readingOf, ownSegments, hp, hq, hvp, hbad]

/-- An empty context has an empty body, so `formParams` is empty — a handler
reading a form field from a request that carried no body gets nothing rather
than something left over. Stated on the parameter array, which holds for every
key, rather than on one lookup. -/
theorem empty_context_no_form :
    (RequestContext.empty []).formParams = #[] := by
  simp [RequestContext.formParams, RequestContext.empty, capture_rawBody, Url.parseFormBody_empty]

/- `form_decodes_plus_as_space` lives in the plain `Ndugueo.KernelChecked`
: it evaluates formality-url's parser in the kernel, which needs
bodies that package does not expose. -/

/-! ### The document is the declaration

`Ndugueo.Reads` proves, construct by construct, what `Reads.parameters`,
`Reads.security` and `Reads.cookieFamilies` contain. These close the loop to the
document: the operation `buildDoc` publishes for a route carries *exactly* those
— not a copy that could drift. -/

theorem toOperation_parameters {Env : Type} (r : AnyRoute Env) :
    r.toOperation.parameters = r.reads.parameters ++ r.queryInputParams ++ r.queryParams := rfl

/-- **What OpenAPI publishes under `x-formality-effects` is `Effects.Doc.ofFootprint`**
of the route's footprint, classified by Ndugueo's table — the same function an
MCP listing publishes a tool's effects with, so the two protocols cannot say
different things about one footprint. -/
theorem toOperation_effects {Env : Type} (r : AnyRoute Env) (h : r.isProgram = true) :
    r.toOperation.effects =
      some (Effects.Doc.ofFootprint Effect.classified r.footprint
        (r.exemption.map Effect.Exemption.citation)) := by
  simp [AnyRoute.toOperation, h]

/-- **`x-formality-effects`, member for member** (2026-11-29, a deliberate
change to the published document): `footprint` (the kinds' names), then
`exemption` when the route has one, then `classes` (each kind with its class,
`observe | sink | mutate`) and `reachesOut` (some kind talks beyond the host).
Until 2026-11-29 the document stopped after `exemption`; a regression to that
shape, or any other drift of the bytes, stops this being provable. -/
theorem toOperation_effects_json {Env : Type} (r : AnyRoute Env) (h : r.isProgram = true) :
    r.toOperation.effects.map Effects.Doc.toJson =
      some (Rfc8259.JsonValue.obj
        ([("footprint", .arr ((r.footprint.map Effect.Kind.name).map .str))] ++
          (match r.exemption.map Effect.Exemption.citation with
           | some c => [("exemption", .str c)]
           | none => []) ++
          [("classes", .obj (r.footprint.map fun k =>
              (Effect.Kind.name k, .str (Effect.safety k).spelling)))] ++
          [("reachesOut", .bool (r.footprint.any Effect.classified.reachesOut))])) := by
  rw [toOperation_effects r h]
  generalize r.exemption.map Effect.Exemption.citation = x
  generalize r.footprint = fp
  cases x <;>
    simp [Effects.Doc.toJson, Effects.Doc.ofFootprint,
      Effect.classified_safety, Effect.classified_name, List.map_map, Function.comp_def] <;>
    and_intros <;>
    first
    | rfl
    -- Element by element: the footprint's elements are typed at
    -- `Effect.classified.sig.Kind`, which `List.map_map` does not see through.
    | (induction fp with
       | nil => rfl
       | cons k ks ih => exact congrArg (List.cons _) ih)

/-- **A bodyless route's document lists its typed input as `in: query`
parameters** — derived from the same `In` the dispatcher decodes the query
into (`decodeInput_bodyless`), so the two cannot name different types. -/
theorem toOperation_query_input {Env : Type} (r : AnyRoute Env) (h : r.method.bodyless = true) :
    r.toOperation.parameters = r.reads.parameters ++ @queryParamsOf r.In r.instIn ++ r.queryParams := by
  simp [AnyRoute.toOperation, AnyRoute.queryInputParams, h]

/-- ...and no request body. -/
theorem toOperation_bodyless_no_body {Env : Type} (r : AnyRoute Env) (h : r.method.bodyless = true) :
    r.toOperation.requestBody = none := by
  simp [AnyRoute.toOperation, h]

theorem toOperation_security {Env : Type} (r : AnyRoute Env) :
    r.toOperation.security = r.reads.security := rfl

theorem toOperation_cookieFamilies {Env : Type} (r : AnyRoute Env) :
    r.toOperation.cookieFamilies = r.reads.cookieFamilies := rfl

/-- **No dangling security reference.** Every scheme key any route's operation
names is defined in the document's `components.securitySchemes`. -/
theorem buildDoc_security_defined {Env : Type} (info : Info) (routes : List (AnyRoute Env))
    (r : AnyRoute Env) (hr : r ∈ routes) (alts : List (List String))
    (hs : r.toOperation.security = some alts) :
    ∀ alt ∈ alts, ∀ k ∈ alt, ∃ s ∈ (buildDoc info routes).securitySchemes, s.key = k := by
  intro alt halt k hk
  obtain ⟨s, hs', hkey⟩ := security_keys_defined r.reads alts hs alt halt k hk
  exact ⟨s, List.mem_flatMap.mpr ⟨r, hr, hs'⟩, hkey⟩

/-! ## Bind address -/

/-- Loopback parses. -/
theorem parseIPv4_loopback : (parseIPv4 "127.0.0.1").isSome = true := by kernel_decide

/-- All-interfaces parses — the case that silently did not work before, because
`run` ignored its `host` argument and always bound loopback. -/
theorem parseIPv4_any : (parseIPv4 "0.0.0.0").isSome = true := by kernel_decide

/-- **Malformed input is refused, not coerced.** An octet over 255, a missing
octet, a hostname: each returns `none`, so `run` throws rather than falling back
to some default interface. Falling back is how a service meant for localhost
ends up reachable from the network. -/
theorem parseIPv4_rejects_bad :
    (parseIPv4 "256.0.0.1").isNone = true ∧
    (parseIPv4 "1.2.3").isNone = true ∧
    (parseIPv4 "localhost").isNone = true ∧
    (parseIPv4 "").isNone = true := by
  refine ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide⟩

/-- **`parseIPv4` accepts exactly RFC 3986's `IPv4address`**, for every string:
the grammar is the specification and the parser is decided against it, so a
spelling the RFC does not admit (`192.0.2._7`, `0192.0.2.7`) cannot reach a
listener. The quantified statement the three spot checks above sample. -/
theorem parseIPv4_isSome_iff (s : String) :
    (parseIPv4 s).isSome = true ↔ Rfc3986.Abnf.Lang Rfc3986.Grammar.IPv4address s.toList := by
  rw [← Rfc3986.Abnf.accepts_iff Rfc3986.Grammar.IPv4address_wf]
  unfold parseIPv4
  by_cases h : Rfc3986.Abnf.accepts Rfc3986.Grammar.IPv4address s.toList = true
  · simp only [h, ite_true, iff_true]
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hj⟩ :=
      Rfc3986.IpValue.ipv4_join ((Rfc3986.Abnf.accepts_iff Rfc3986.Grammar.IPv4address_wf).mp h)
    have hdot : ∀ {x}, Rfc3986.Abnf.Lang Rfc3986.Grammar.decOctet x → '.' ∉ x :=
      Rfc3986.IpValue.decOctet_no_dot
    rw [hj, Rfc3986.IpValue.splitAll_join (by simp)
      (by intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact hdot ha
          · exact hdot hb
          · exact hdot hc
          · exact hdot hd)]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]

/-- **Regression: the two spellings the `toNat?` reader accepted.** A digit
separator, and a leading zero (`inet_aton` reads `0192` as octal 194, the old
reader as decimal 192). -/
theorem parseIPv4_rejects_separator_and_zeros :
    (parseIPv4 "192.0.2._7").isNone = true ∧
    (parseIPv4 "0192.0.2.7").isNone = true ∧
    (parseIPv4 "192.0.2.07").isNone = true := by
  kernel_decide

/-- The octets are the written ones, in order — not merely "some address". -/
theorem parseIPv4_value :
    parseIPv4 "192.0.2.7" = some (Std.Net.IPv4Addr.ofParts 192 0 2 7) := by
  kernel_decide

/-! ## Composition across the stack: `Set-Cookie`

`Envelope.cookies : List Rfc6265.SetCookie.Checked` (since 2026-10-18;
before, `List String`). A `Checked` carries the proof that it renders, so the
guarantees of `Rfc6265` are properties of the field's *type* and need no
discipline at any call site:

* `envelope_cookies_safe` — every cookie on every envelope renders to a header
  free of CR, LF and NUL. Its proof term is `Rfc6265`'s
  `Checked.header_safe`, **applied**, not restated.
* `responseHeaders_setCookies` — the dispatcher side: the `set-cookie` headers
  in `responseHeaders env`, the list `applyEnvelope` folds onto the response,
  are *exactly* the envelope's cookies' headers, in order. Nothing added,
  nothing dropped.
* `setCookieSpec` — the same property over implementations, rejecting a server
  that appends a raw string.

What replaced what. `Envelope.withCookie : Envelope → SetCookie → Option
Envelope` and `withCookie_safe` existed with **zero callers**, as their own
docstring admitted, because the field they guarded stayed directly writable as
a `String`. The theorem was true and protected nothing. Now the field is the
guarantee, so `withCookie` is total and a convenience, not a gate.

**What is not proved, and why.** `applyEnvelope` itself runs in `ContextAsync`
and folds `responseHeaders` onto a `Std.Http` builder; the theorems pin the
list, not the builder. A mutation *inside* `applyEnvelope` that appended a
header after `responseHeaders` would not be caught by them (the "you cannot
prove a function is called" limit). It is one `let`, and it is
the only place `set-cookie` reaches the builder. Separately, `applyEnvelope`
fails the response with a 500 if `Std.Http.Header.Value.ofString?` would refuse
or trim a checked cookie, rather than letting its fold drop it.

TheoDD-comment-required: made unrepresentable — `Envelope.cookies` is a list
  of `SetCookie.Checked`, so a raw or unrenderable `Set-Cookie` string has no
  inhabitant; `responseHeaders_setCookies` / `setCookieSpec` pin the dispatcher,
  and replacing `responseHeaders` with `appendsRawCookie` fails them (checked).
-/

/-- Append a cookie. Total: the cookie was checked when it was built. -/
def Envelope.withCookie (e : Envelope) (c : SetCookie.Checked) : Envelope :=
  { e with cookies := e.cookies ++ [c] }

/-- **Every cookie on every envelope is injection-free.** No hypothesis about
how the envelope was built: there is no other way to build one. -/
theorem envelope_cookies_safe (e : Envelope) :
    ∀ c ∈ e.cookies, headerSafe c.header = true :=
  fun c _ => c.header_safe

/-- Is this response header a `Set-Cookie`? Case-insensitive, as header names
are — a property stated with `==` on the exact spelling would let `Set-Cookie`
through as "not a cookie". -/
def isSetCookie (h : String × String) : Bool := h.1.toLower == setCookieFieldName

/-- A reserved name is never let through by `safeHeaders`, so in particular no
handler header is a `Set-Cookie` after it. -/
theorem safeHeaders_no_setCookie (hs : List (String × String)) :
    (safeHeaders hs).filter isSetCookie = [] := by
  unfold safeHeaders
  rw [List.filter_filter, List.filter_eq_nil_iff]
  intro ⟨n, v⟩ _
  by_cases h : n.toLower = setCookieFieldName
  · have hr : isReservedHeader n = true := by
      unfold isReservedHeader reservedHeaderNames; rw [h]; simp
    simp [hr]
  · simp [isSetCookie, h]

/-- The security headers (`Envelope.securityHeaders`) are never a `Set-Cookie`. -/
theorem securityHeaders_no_setCookie (env : Envelope) :
    env.securityHeaders.filter isSetCookie = [] := by
  apply ResponseSecurity.filter_lines
  intro n hn v
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  simp only [isSetCookie]
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The `WWW-Authenticate` field (`Envelope.challengeHeaders`) is never a `Set-Cookie`. -/
theorem challengeHeaders_no_setCookie (env : Envelope) :
    env.challengeHeaders.filter isSetCookie = [] := by
  have hw : (wwwAuthenticateHeader.toLower == setCookieFieldName) = false := by decide +kernel
  unfold Envelope.challengeHeaders
  split <;> simp [isSetCookie, hw]

/-- **The `set-cookie` headers the dispatcher emits are exactly the envelope's
checked cookies, rendered, in order.** For every envelope.

Stated on `responseHeaders`, the list `applyEnvelope` folds onto the response —
so it covers the handler's untyped `headers` too: they contribute nothing. -/
theorem responseHeaders_setCookies (env : Envelope) :
    (responseHeaders env).filter isSetCookie
      = env.cookies.map (fun c => (setCookieFieldName, c.header)) := by
  have hloc : isSetCookie (locationFieldName, "") = false := by decide +kernel
  have hsc : setCookieFieldName.toLower == setCookieFieldName := by decide +kernel
  unfold responseHeaders Envelope.otherHeaders
  simp only [List.filter_append, safeHeaders_no_setCookie, securityHeaders_no_setCookie,
    challengeHeaders_no_setCookie, List.append_nil]
  have hcookies : (env.cookies.map (fun c => (setCookieFieldName, c.header))).filter isSetCookie
      = env.cookies.map (fun c => (setCookieFieldName, c.header)) := by
    rw [List.filter_eq_self]
    intro h hm
    simp only [List.mem_map] at hm
    obtain ⟨c, _, rfl⟩ := hm
    exact hsc
  rw [hcookies]
  cases env.location with
  | none => simp
  | some loc =>
    have : isSetCookie (locationFieldName, loc) = false := hloc
    simp [List.filter, this]

/-- The corollary a reader wants: every `set-cookie` value the dispatcher emits
is what `Rfc6265.SetCookie.render?` (and `renderChecked`) produced for a
cookie on the envelope. -/
theorem responseHeaders_setCookie_rendered (env : Envelope) (n v : String)
    (hm : (n, v) ∈ responseHeaders env) (hn : n.toLower = setCookieFieldName) :
    ∃ c ∈ env.cookies, c.cookie.render? = some v ∧ headerSafe v = true := by
  have hf : (n, v) ∈ (responseHeaders env).filter isSetCookie :=
    List.mem_filter.mpr ⟨hm, by simp [isSetCookie, hn]⟩
  rw [responseHeaders_setCookies, List.mem_map] at hf
  obtain ⟨c, hc, heq⟩ := hf
  injection heq with _ hv
  subst hv
  exact ⟨c, hc, c.render?_eq, c.header_safe⟩

/-- The property, over implementations of "the headers an envelope produces". -/
def EmitsExactlyCookies (f : Envelope → List (String × String)) : Prop :=
  ∀ env, (f env).filter isSetCookie
    = env.cookies.map (fun c => (setCookieFieldName, c.header))

/-- The plausible wrong server: the real one, plus one cookie written as a
string — the shape of every "just add the header" shortcut, and what
`Envelope.cookies : List String` allowed until 2026-10-18. -/
def appendsRawCookie (env : Envelope) : List (String × String) :=
  responseHeaders env ++ [(setCookieFieldName, "sid=evil; SameSite=None")]

/-- **The spec.** The counter's raw cookie is a `set-cookie` header that no
cookie on the envelope accounts for. -/
def setCookieSpec : Formality.Spec (Envelope → List (String × String)) :=
  { prop := EmitsExactlyCookies
  , impl := responseHeaders
  , satisfies := responseHeaders_setCookies
  , counter := appendsRawCookie
  , rejects := fun h => by
      have := h Envelope.plain
      have hraw : isSetCookie (setCookieFieldName, "sid=evil; SameSite=None") = true := by
        decide +kernel
      simp [appendsRawCookie, List.filter_append, responseHeaders_setCookies, hraw,
        Envelope.plain] at this }

/-! ## The same treatment for `location`

`cookies` got `withCookie` because a cookie value is attacker-influenced. So is
a redirect target -- `?next=`, a stored `return_to`, an IdP's `state` -- and it
reached `Header.Value.ofString!` unchecked, which **panics** on CR or LF rather
than returning an error. A handler choosing a bad `location` therefore killed
the request, and the value that did it was a value the handler chose.

Demonstrated before the fix: `Header.Value.ofString! "/ok\r\nX-Injected: yes"`
panics with `invalid header value`. The panic is the *good* case; the reason it
is worth closing is that a `location` is exactly where a response-splitting
payload arrives, and `panic!` is not a security boundary.

`redirectChecked` is the shape `withCookie` had before cookies became typed: `Option`, not a panic, and a
theorem covering every output rather than the vectors a test samples. -/

/-- A redirect envelope whose `Location` is checked. `none` -- rather than a
panic, and rather than a header carrying CR, LF or NUL -- when the target is
not a safe header value. -/
def Envelope.redirectChecked (to : String) (status : RedirectStatus := .seeOther) :
    Option Envelope :=
  if headerSafe to then some (Envelope.redirect to status)
  else none

/-- **Every `location` this constructor emits is injection-free**, for all
inputs. The counterpart of `envelope_cookies_safe` for the redirect channel. -/
theorem redirectChecked_safe (to : String) (status : RedirectStatus)
    (e : Envelope) (h : Envelope.redirectChecked to status = some e) :
    ∀ l ∈ e.location, headerSafe l = true := by
  unfold Envelope.redirectChecked at h
  by_cases hs : headerSafe to
  · rw [ite_eq_left hs] at h
    have : e = Envelope.redirect to status := by
      injection h with h'; exact h'.symm
    subst this
    intro l hl
    simp only [Envelope.redirect, Option.mem_def, Option.some.injEq] at hl
    subst hl
    exact hs
  · rw [ite_eq_right hs] at h
    exact absurd h (by simp)

/-- A rejected target yields no envelope at all, so there is no "it fell back to
the unchecked path" branch for a caller to take by accident. -/
theorem redirectChecked_rejects_crlf :
    (Envelope.redirectChecked "/ok\r\nX-Injected: yes").isNone = true := by
  kernel_decide

/-- And an ordinary target is still accepted -- a gate that rejected everything
would satisfy the theorem above while breaking every redirect. -/
theorem redirectChecked_accepts_plain :
    (Envelope.redirectChecked "/timeline").isSome = true := by
  kernel_decide

/-! ## Closing the untyped-header bypass

The two constructors above are worth exactly as much as the *least*-checked path
to the same header, and until 2026-09-10 there was a completely unchecked one.

`Envelope.headers : List (String × String)` is directly writable, and
`applyEnvelope` folded it onto the response as-is. So

```lean
{ Envelope.plain with headers := [("set-cookie", "sid=evil; SameSite=None")] }
```

reached the wire without passing `SetCookie.renderChecked` — no `cookie-octet`
check, no attribute check, no "`SameSite=None` implies `Secure`" rule.

Three things make this worse than it first looks:

1. **It appends rather than overrides.** `Std.Http.Headers.insert` is
   `IndexMultiMap.insert`, which is `entries.push`. The forged cookie therefore
   arrived *alongside* the checked ones and the browser chose between them.
   (Read out of Lean 4.33's source, not assumed.)
2. **The existing filter does not catch it.** `Header.Value.ofString?` rejects
   CR, LF and NUL, so it stops response *splitting* — but a forged cookie
   contains none of those. It is perfectly well-formed. That is the point of it.
3. **`withCookie_safe` had zero callers**, as the note above admits, so the
   unchecked path was not the exception but the only path in use.

The note above says `applyEnvelope` "re-checks on the way out, which contains
the damage without preventing it". That was accurate for a *malformed* value and
optimistic for a well-formed forged one, where there was no containment at all.

The fix is `safeHeaders`, which drops the two reserved names before the fold.
With it, `location` and `set-cookie` each have exactly one source, so "every
`Set-Cookie` this process emits went through `renderChecked`" is established by
reading `applyEnvelope` — one function — rather than by auditing every handler
in every downstream package.

TheoDD-comment-required: regression theorem added — `safeHeaders_drops_reserved`
  (quantified over every input header list) plus `reservedHeaderSpec`, whose
  `counter` is the identity filter that shipped. It fails under mutation:
  replacing `safeHeaders` with `id` makes `rejects` unprovable, and reverting
  `applyEnvelope` to fold `env.headers` directly is caught by the acceptance
  regression that asserts the drop. -/

/-- Case does not matter. A block that caught `set-cookie` and missed
`Set-Cookie` would be one shift key from useless, and header names are
case-insensitive by RFC 9110 §5.1. -/
theorem reservedHeader_case_insensitive :
    isReservedHeader "set-cookie" = true ∧
    isReservedHeader "Set-Cookie" = true ∧
    isReservedHeader "SET-COOKIE" = true ∧
    isReservedHeader "sEt-CoOkIe" = true ∧
    isReservedHeader "location" = true ∧
    isReservedHeader "Location" = true := by
  -- Kernel-reduced. Until 2026-11-15 these were `native_decide`, with the
  -- note that `decide` gets stuck because `String.toLower` goes through
  -- `String.map` over UTF-8 internals the kernel does not reduce. Under the
  -- module system the obstacle was visibility, not reduction: with the
  -- `String` bodies imported (`import all Init.Data.String.*` above) the
  -- kernel evaluates them, as `WireFieldsTheory.reservedHeader_framework`
  -- already did. So these six rest on the kernel alone, and the
  -- spot check no longer leans on the compiler beside the universal
  -- `safeHeaders_drops_reserved`.
  refine ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide,
          by kernel_decide, by kernel_decide⟩

/-- The block is not so broad it eats ordinary headers. A gate that rejected
everything would "pass" this file while breaking every real response — the
vacuous-gate failure mode the project names.

(`content-type` was the third conjunct until 2026-11-10, when it became a
framework-owned field: `Ndugueo.WireFieldsTheory.reservedHeader_framework`
pins the new verdict, by kernel reduction. `cache-control` was the first until
later that day, when it was reserved to its typed field:
`Ndugueo.WireFieldsTheory.reservedHeader_typed`. `vary` replaces it: a field a
route legitimately states, with no typed channel.) -/
theorem reservedHeader_allows_ordinary :
    isReservedHeader "vary" = false ∧
    isReservedHeader "x-request-id" = false := by
  refine ⟨by kernel_decide, by kernel_decide⟩

/-- **No reserved header survives `safeHeaders`, for any input.**

This is the property, quantified over every possible handler-supplied header
list rather than over the spellings a test happens to sample. It is what makes
the single-source claim about `set-cookie` checkable. -/
theorem safeHeaders_drops_reserved (hs : List (String × String)) :
    ∀ nv ∈ safeHeaders hs, isReservedHeader nv.1 = false := by
  intro nv hmem
  -- `safeHeaders` is a `filter`, so membership in the result carries the
  -- predicate with it. That is the whole proof: the property is not checked
  -- again here, it is *extracted* from the way the list was built.
  have hpred := (List.mem_filter.mp hmem).2
  simpa using hpred

/-- And the dual: nothing else is dropped. Together with the above, `safeHeaders`
removes exactly the reserved names — no more, no less. -/
theorem safeHeaders_keeps_ordinary (hs : List (String × String)) (nv : String × String)
    (hmem : nv ∈ hs) (hok : isReservedHeader nv.1 = false) :
    nv ∈ safeHeaders hs :=
  List.mem_filter.mpr ⟨hmem, by simp [hok]⟩

/-! ### The spec, with the shipped code as the counterexample

A `Formality.Spec` is warranted here by the project's own test: this is a property
about behaviour that has a *plausible wrong version*, and the wrong version is
not hypothetical — it is what `applyEnvelope` did until 2026-09-10.

`counter` is the identity filter. That is not a strawman: passing the header
list straight through is what the code did, and it is what a reasonable person
would write if they did not know about the bypass. -/

/-- The property, over header *filters* — implementations, not values, which is
what lets a `Spec` about it reject one. -/
def DropsReserved (f : List (String × String) → List (String × String)) : Prop :=
  ∀ hs, ∀ nv ∈ f hs, isReservedHeader nv.1 = false

/-- The real filter satisfies it. -/
theorem safeHeaders_dropsReserved : DropsReserved safeHeaders :=
  fun hs => safeHeaders_drops_reserved hs

/-- **The filter that shipped provably violates it.** Passing the list through
untouched lets a `set-cookie` pair reach the response. -/
theorem id_violates_dropsReserved : ¬ DropsReserved id := by
  intro h
  -- The witness is a header list a handler could actually write.
  have hbad := h [("set-cookie", "sid=evil")] ("set-cookie", "sid=evil") (by simp)
  -- `id` returned it, so the property would have to say it is not reserved.
  have hres : isReservedHeader "set-cookie" = true := by kernel_decide
  rw [hres] at hbad
  exact Bool.noConfusion hbad

/-- **The spec, bundled.** `Formality.Spec` takes both witnesses as fields, so
this cannot be constructed without exhibiting an implementation the property
rejects — and the one it rejects here is the code this commit replaced. -/
def reservedHeaderSpec : Formality.Spec (List (String × String) → List (String × String)) :=
  { prop := DropsReserved
  , impl := safeHeaders
  , satisfies := safeHeaders_dropsReserved
  , counter := id
  , rejects := id_violates_dropsReserved }

/-! ## What is *not* proved here, and why

Cookie rendering. The natural statements —

```lean
SetCookie.renderChecked (sessionCookie "sid" "abc")
  = some "sid=abc; Max-Age=3600; Path=/; Secure; HttpOnly; SameSite=Lax"
(SetCookie.renderChecked { name := "sid", value := "a\rb" }).isNone
```

— are true and are checked by `#guard` in `Rfc6265`, but they cannot be
proved by `rfl` or `decide`. The rendering path goes through `String.toUTF8`,
which is `@[extern]` and therefore has no kernel reduction; `decide` gets stuck
on the `Decidable` instance rather than on anything about cookies.

That is not a gap in the guarantee, because the *general* property is proved
where it belongs: `Rfc6265.renderChecked_safe` shows every header
`renderChecked` emits is free of CR, LF and NUL — for all inputs, not for the
handful a test or a `#guard` samples. The specific vectors are illustrations of
a theorem that is already stronger than they are.
-/


/-! ## Dead links, made unrepresentable

The 404 this section exists because of: a blog app's views rendered
`<a href="/login">Sign in</a>`, nothing served `/login`, everything compiled,
and a *human clicking the link* was the detection mechanism.

TheoDD-comment-required: made unrepresentable — `Ndugueo.Mounted routes`
  carries a proof that the route list serves the pair, so a link to an unmounted
  route has no inhabitant. The specs below are the belt to that braces: they pin
  that the property actually rejects the omitting table, and that link evidence
  agrees with the dispatcher's own lookup.

The three properties worth stating separately, because they fail independently:

1. **The evidence means what it says** — a `Mounted` implies `findRoute` finds
   something. Without this, a link could be provably mounted and still 404,
   which would be the original defect wearing a proof.
2. **The property has teeth** — it rejects the table that omits the route. This
   is the `Spec`, and its `counter` is the motivating bug verbatim.
3. **Composition preserves it** — proved in `Ndugueo.Link`, because the route
   that caused the bug lives in another package.
-/

/-- A route list holding exactly a blog app's timeline route, and *not*
`/login` — the table as the app really had it. Built with `NoBody` so it needs
no application types. -/
def timelineOnly : List (AnyRoute Unit) :=
  [⟨Unit, NoBody, NoBody, Empty, inferInstance, inferInstance, inferInstance, .api,
    { method := .get, path := "/", handler := fun _ _ => pure (.ok NoBody.mk) },
    fun _ _ => .ok (),
    fun _ => Envelope.plain, .undeclared, fun _ _ _ _ => trivial⟩]

/-- The same table with `/login` actually served — the app after the fix. -/
def timelineAndLogin : List (AnyRoute Unit) :=
  timelineOnly ++
  [⟨Unit, NoBody, NoBody, Empty, inferInstance, inferInstance, inferInstance, .api,
    { method := .get, path := "/login", handler := fun _ _ => pure (.ok NoBody.mk) },
    fun _ _ => .ok (),
    fun _ => Envelope.plain, .undeclared, fun _ _ _ _ => trivial⟩]

/-- **The bug, as a decidable fact.** The table the app shipped does not
serve `/login`, which is why clicking "Sign in" returned 404.

This is the proposition `mkLink` would have had to discharge, and could not. -/
theorem timelineOnly_does_not_serve_login :
    servesRoute timelineOnly .get "/login" = false := by decide +kernel

/-- And the fixed table does. Stated so the negative above is not vacuous —
a predicate that says `false` for everything would satisfy it too. -/
theorem timelineAndLogin_serves_login :
    servesRoute timelineAndLogin .get "/login" = true := by decide +kernel

/-- **Link evidence agrees with the dispatcher.**

The load-bearing bridge. `Mounted` proves membership under `servesRoute`, but
what the user experiences is `findRoute`: if those two used different
comparisons, a link could be provably mounted and still 404 — the original
defect, now with a proof attached to reassure everyone.

Stated over *all* route lists, methods and paths, so it is not an observation
about the tables above. -/
theorem link_agrees_with_findRoute {Env : Type} (routes : List (AnyRoute Env))
    (m : Mounted routes) :
    (findRoute routes m.method m.path).isSome = true := by
  have h := m.mounted
  simp only [servesRoute, List.any_eq_true] at h
  obtain ⟨r, hr, hmatch⟩ := h
  simp only [findRoute]
  cases hf : routes.find? (fun r => r.method == m.method && dispatchPath r.path == dispatchPath m.path) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hmatch (by simpa using hf r hr)
  | some _ => rfl

/-- The property, over route *tables*: does this table serve the link the views
render? Phrased over implementations — here, over candidate route lists — which
is what makes a `Spec` about it able to reject one. -/
def ServesLogin (routes : List (AnyRoute Unit)) : Prop :=
  servesRoute routes .get "/login" = true

/-- **The spec, with the motivating bug as the counterexample.**

`Formality.Spec` requires the rejected implementation as a *field*, so this
cannot be constructed without exhibiting a table the property refuses. The
`counter` here is not a strawman invented to be rejected — it is
`timelineOnly`, a blog app's actual route table on 2026-09-09, the one whose
"Sign in" link 404'd.

That is the strongest form of the project's rule "if you cannot write down an
implementation your property rejects, your property is not yet saying
anything": the implementation it rejects is the one that shipped. -/
def linkMountedSpec : Formality.Spec (List (AnyRoute Unit)) :=
  { prop := ServesLogin
  , impl := timelineAndLogin
  , satisfies := timelineAndLogin_serves_login
  , counter := timelineOnly
  , rejects := by
      intro h
      have : (false : Bool) = true :=
        timelineOnly_does_not_serve_login ▸ (h : ServesLogin timelineOnly)
      exact Bool.noConfusion this }


/-! ## The last-resort boundary

**Regression, 2026-09-10.** `/token` on a site built with this framework
answered `500 Internal Server Error` with `Content-Length: 0`, closed the
connection, and logged nothing. The application's fault was real (it shelled out
to an `openssl` that was not on its `PATH`), but the *shape* of the failure was
the framework's:

`AnyRoute.run` is typed `Except HttpErrorResponse RouteResult`, which reads as a
promise that every outcome is a response. It runs in `ContextAsync`, so a
handler that **throws** bypasses that channel entirely — out of `handle`, into
`Std.Http`, whose `Handler.onFailure` defaults to `fun _ => pure ()` and
discards the error before `closeWithError .internalServerError`.

So the typed error channel was total in its *type* and partial in *fact*, and
the gap was invisible from the application side: no site on Ndugueo could close
it, because the catch has to be outside the handler.

The property below is stated over the **response value** rather than the
`ContextAsync` computation, for the reason `refusalSpec` records above:
contradicting `pure`s inside `ReaderT CancellationContext (EAsync ..)` means
unfolding the monad with no `Inhabited CancellationContext` to hand. State the
property at the least monadic layer that still says the thing. -/

/-- What the dispatcher does with a handler that threw: `none` models "let it
escape", which is the pre-fix behaviour and what `Std.Http` turns into a
bodyless 500. -/
abbrev FailureRecovery := IO.Error → Option HttpErrorResponse

/-- **The rule: a thrown handler still yields a typed response.**

Quantified over every `IO.Error`, so it is not a claim about one failure — the
key deleted mid-flight, a killed child, a full disk are all covered. `some` with
a 500 status is the obligation; the *body* being non-null is the half that was
actually wrong in the field, since `Content-Length: 0` is what a browser showed
the operator. -/
def RecoversToTypedResponse (f : FailureRecovery) : Prop :=
  ∀ e : IO.Error, ∃ r : HttpErrorResponse,
    f e = some r ∧ r.status = Status.internalServerError ∧ r.body ≠ Rfc8259.JsonValue.null

/-- The real recovery: the value `handle` now answers with. -/
def realRecovery : FailureRecovery := fun _ => some handlerFailureResponse

theorem realRecovery_satisfies : RecoversToTypedResponse realRecovery := by
  intro e
  refine ⟨handlerFailureResponse, rfl, rfl, ?_⟩
  -- `.obj [...] ≠ null` is a disagreement between two constructors of
  -- `JsonValue`, so it closes by injection rather than by unfolding.
  intro hnull
  exact Rfc8259.JsonValue.noConfusion hnull

/-- **The pre-fix implementation**: let the exception escape.

Not a strawman — it is what this framework did until 2026-09-10, and it is what
any framework does by default when it wraps a handler and forgets that the
handler can throw. -/
def escapingRecovery : FailureRecovery := fun _ => Option.none

theorem escapingRecovery_violates : ¬ RecoversToTypedResponse escapingRecovery := by
  intro h
  have hx := h (IO.userError "openssl sign failed")
  obtain ⟨_, hEq, _, _⟩ := hx
  -- `escapingRecovery _` is definitionally `none`, so this is `none = some _`.
  simp [escapingRecovery] at hEq

/-- **The spec, bundled.** The `counter` is the actual historical bug, which is
the strongest form the `counter` field can take: not a plausible mistake someone
might make, but the one that was made and shipped.

## What this spec does NOT pin, verified by mutation rather than assumed

Three mutations were run against this file on 2026-09-10. Two broke the build
and one did not, and the one that did not is the important one:

| mutation | build |
|---|---|
| `handlerFailureResponse.body := Lean.Json.null` (restore the empty body; now `JsonValue.null`) | **fails** |
| `.status := badRequest` ("normalise our errors to 400") | **fails** |
| **delete the `try`/`catch` in `handle` — the original bug** | **passes** |

The third is exactly the project's warning: *you cannot prove that a function is
called.* This spec constrains the recovery **value**; it cannot constrain the
dispatcher's **use** of that value, because a dispatcher that ignores
`handlerFailureResponse` entirely produces no term for a property to look at —
the exception escapes into `Std.Http` and the observable difference happens
outside Lean.

Recording it rather than quietly shipping a spec that looks stronger than it is,
because this tree has already found three checks passing vacuously and two
theorems that survived reverting the code they claimed to pin. **A check you
have never seen fail is not yet a check**; this one has been seen to fail twice
and seen NOT to fail once, and all three facts are load-bearing.

What covers the third case is therefore not this spec but a **runtime check**:
the acceptance journey exercises `/token`, and the boundary was verified by
deleting the signing key mid-flight and observing a typed 500 with a logged
reason where the pre-fix build produced `Content-Length: 0` and an empty log.
That is the honest division — the value is proved, the wiring is tested.

**Since 2026-11-11 (the dispatcher as a value) the third row is
split in two.** The pipeline asking its host to `protect` the route core is
part of the value `Ndugueo.Dispatch.respond`, and
`Ndugueo.PipelineTheory.model_threw` states its consequence at the pure host:
dropping the `protect` now BREAKS the build (`tool/mutations.sh` X2). What
still builds is the native host's `protect` not being a catch (X6) — one line
of `nativeHost`, covered by the key-deletion test as before.

TheoDD-comment-required: regression theorem added — `recoverySpec`, which fails
  under mutation of the response value (checked, twice). The remaining gap —
  that the dispatcher must actually *call* it — is **not provable** (a property
  of a result cannot distinguish an implementation that skipped a hook), and is
  covered by the mid-flight key-deletion test instead. -/
def recoverySpec : Formality.Spec FailureRecovery :=
  { prop := RecoversToTypedResponse
  , impl := realRecovery
  , satisfies := realRecovery_satisfies
  , counter := escapingRecovery
  , rejects := escapingRecovery_violates }

/- `handlerFailureLog_names_path` lived here: the failure LINE named the path.
Since 2026-10-15 the failure is a typed event, `Event.handlerThrew id target
error`, whose `target` is the dispatcher's own `classify` result — the route's
declared PATTERN, by `RoutePattern.minted`, rather than the request's raw path
(which a client chooses). The property it pinned is now the event's type. -/

end Ndugueo
