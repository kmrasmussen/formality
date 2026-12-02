-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Ndugueo.PipelineTheory
public import Ndugueo.ResponseTheory
import all Ndugueo.Deployment
import all Ndugueo.Diagnostics
import all Ndugueo.Error
import all Ndugueo.Event
import all Ndugueo.Link
import all Ndugueo.Observable
import all Ndugueo.OpenApi
import all Ndugueo.Origin
import all Ndugueo.Reads
import all Ndugueo.Ready
import all Ndugueo.Route
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Dispatch
import all Ndugueo.Stream
import all Ndugueo.Theory
import all Ndugueo.WireFields
import all Ndugueo.ResponseDate
import all Ndugueo.PipelineTheory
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

public section
@[expose] section

/-!
# What is proved about the security headers

## Over every response the dispatcher plans (2026-11-14)

Until 2026-11-14 the security headers were stated over `responseHeaders` — the
list a ROUTED response's envelope contributes — and every response the
dispatcher planned without a route went out with none: a static file, `/docs`,
`/openapi.json`, the `404`/`405`/`501`, the `400` refusals, the handler-threw
`500`, a stream's `503`. And no response carried
`X-Content-Type-Options: nosniff`. The theorems were true and the
wall had holes: they constrained a helper, not the dispatcher's output — the
failure the project's "You cannot prove that a function is called" rule
records.

Now a response's security is a field of `WireResponse` (`ResponseSecurity`),
rendered by `WireResponse.lines` whatever it is, so a response without the
headers has no inhabitant; and the statements are over the dispatcher's OUTPUT
at the pure host (`Ndugueo.PipelineTheory.simulateGated`, which is
`respondGated` — what `handle` runs natively and the Workers host runs on
Cloudflare):

* `model_secured` — **every response the dispatcher sends**, for every script,
  app, admission and head — routed, refused, fixed answer, static file, `404`,
  handler-threw — carries exactly one `X-Frame-Options`, exactly one
  `Content-Security-Policy`, exactly one `X-Content-Type-Options: nosniff`,
  and the `Referrer-Policy` its security names, each as `ResponseSecurity.lines`
  renders the response's `security` (`WireResponse.Secured`).
* `model_static_security` — **a static file is sent under the app's declared
  policy** (`App.staticSecurity`), whatever the file.
* `staticPolicySpec` — the `Formality.Spec` of the second: the counter is the
  dispatcher planning the static file without the app's policy
  (`respondStaticUnpolicied`), as it did until 2026-11-14 — now, since a
  response without headers is unrepresentable, under the bare
  `withoutContentPolicy`, the nearest the type admits.
* `nosniffSpec` — the `Formality.Spec` of the first, over the renderer both
  hosts fold (`WireResponse.lines`; `WireResponse.head` natively,
  the Worker host's `sentLines`): the counter is the renderer until
  2026-11-14 (`legacyLines`, the fields and the `Content-Type`), rejected on
  an error response — the `501` — which went out without `nosniff` and without
  any framing protection.

## Over an envelope (2026-10-22), still true

Stated on `responseHeaders`, the list a routed response's envelope
contributes (its security headers are its end since 2026-11-14,
`Envelope.securityHeaders` = its `security`'s lines):

* `responseHeaders_framing` — exactly one `X-Frame-Options`, the envelope's
  `framing`; `responseHeaders_csp` — exactly one `Content-Security-Policy`;
  `responseHeaders_referrer`; `responseHeaders_nosniff` (2026-11-14).
* `responseHeaders_no_cors` — **no** header of any response is a CORS header.
* `framing_never_cross_origin` — cross-origin framing has no constructor.

`framingSpec` and `corsSpec` give the first and fourth teeth: the counter is
the renderer this framework had until 2026-10-22, `legacyResponseHeaders`.

## The honest wall

* **That a host folds `lines`** is read, not proved: natively
  `WireResponse.send` folds it in `ContextAsync`; on Workers `sentLines` is
  the same fold as data (the Worker host). One function each.
* **What `Std.Http` sends without asking the dispatcher** — a `400`/`414`/`431`
  for a request it cannot parse, the bodyless `500` when a handler escapes
  `protect` natively — carries none of this. They are `Std.Http`'s responses,
  before or after `respond`; stated in the standards catalogue's FETCH matrix.
* **Proxies and fronts** (Cloudflare) may add or strip headers after us.
* **The browser.** These are statements about what is sent. That a user agent
  enforces `frame-ancestors` (CSP level 2), `X-Frame-Options` (RFC 7034) or
  `nosniff` (Fetch) is outside any server's logic.

TheoDD-comment-required: made unrepresentable — a `WireResponse` has a
  `security` field that `lines` always renders, so a planned response without
  `X-Frame-Options`, `Content-Security-Policy` and `nosniff` has no inhabitant
  ; regression theorems `model_secured` and
  `model_static_security` over the dispatcher's output, pinned by `nosniffSpec`
  (counter: the pre-2026-11-14 renderer) and `staticPolicySpec` (counter: the
  static path planned without the app's policy), each rejected in the kernel.
-/

universe v

namespace Ndugueo
namespace SecurityTheory

/-- The headers named `n` (`n` lower-case), compared case-insensitively. -/
def named (n : String) (hs : List (String × String)) : List (String × String) :=
  hs.filter (·.1.toLower == n)

theorem named_append (n : String) (a b : List (String × String)) :
    named n (a ++ b) = named n a ++ named n b := List.filter_append ..

/-! ## A response's security, rendered -/

private theorem lower_xfo : xFrameOptionsFieldName.toLower = xFrameOptionsFieldName := by decide +kernel
private theorem lower_csp : contentSecurityPolicyFieldName.toLower = contentSecurityPolicyFieldName := by
  decide +kernel
private theorem lower_rp : referrerPolicyFieldName.toLower = referrerPolicyFieldName := by decide +kernel
private theorem lower_xcto : xContentTypeOptionsFieldName.toLower = xContentTypeOptionsFieldName := by
  decide +kernel

/-- The four security names are pairwise distinct, compared as `named` does. -/
private theorem sec_ne :
    (xFrameOptionsFieldName == contentSecurityPolicyFieldName) = false ∧
    (xFrameOptionsFieldName == referrerPolicyFieldName) = false ∧
    (xFrameOptionsFieldName == xContentTypeOptionsFieldName) = false ∧
    (contentSecurityPolicyFieldName == xFrameOptionsFieldName) = false ∧
    (contentSecurityPolicyFieldName == referrerPolicyFieldName) = false ∧
    (contentSecurityPolicyFieldName == xContentTypeOptionsFieldName) = false ∧
    (referrerPolicyFieldName == xFrameOptionsFieldName) = false ∧
    (referrerPolicyFieldName == contentSecurityPolicyFieldName) = false ∧
    (referrerPolicyFieldName == xContentTypeOptionsFieldName) = false ∧
    (xContentTypeOptionsFieldName == xFrameOptionsFieldName) = false ∧
    (xContentTypeOptionsFieldName == contentSecurityPolicyFieldName) = false ∧
    (xContentTypeOptionsFieldName == referrerPolicyFieldName) = false := by
  decide +kernel

/-- **A security renders exactly one `X-Frame-Options`, its framing's.** -/
theorem named_lines_framing (s : ResponseSecurity) :
    named xFrameOptionsFieldName s.lines = [(xFrameOptionsFieldName, s.framing.xFrameOptions)] := by
  obtain ⟨-, -, -, h1, -, -, h2, -, -, h3, -, -⟩ := sec_ne
  cases h : s.referrer <;>
    simp [ResponseSecurity.lines, named, h, lower_xfo, lower_csp, lower_rp, lower_xcto, h1, h2, h3]

/-- **Exactly one `Content-Security-Policy`, its policy and framing's.** -/
theorem named_lines_csp (s : ResponseSecurity) :
    named contentSecurityPolicyFieldName s.lines = [(contentSecurityPolicyFieldName, s.cspValue)] := by
  obtain ⟨h1, -, -, -, -, -, -, h2, -, -, h3, -⟩ := sec_ne
  cases h : s.referrer <;>
    simp [ResponseSecurity.lines, named, h, lower_xfo, lower_csp, lower_rp, lower_xcto, h1, h2, h3]

/-- **The `Referrer-Policy` lines are exactly its referrer's.** -/
theorem named_lines_referrer (s : ResponseSecurity) :
    named referrerPolicyFieldName s.lines
      = (s.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList := by
  obtain ⟨-, h1, -, -, h2, -, -, -, -, -, -, h3⟩ := sec_ne
  cases h : s.referrer <;>
    simp [ResponseSecurity.lines, named, h, lower_xfo, lower_csp, lower_rp, lower_xcto, h1, h2, h3]

/-- **Exactly one `X-Content-Type-Options: nosniff`**, whatever the security. -/
theorem named_lines_nosniff (s : ResponseSecurity) :
    named xContentTypeOptionsFieldName s.lines = [(xContentTypeOptionsFieldName, nosniffValue)] := by
  obtain ⟨-, -, h1, -, -, h2, -, -, h3, -, -, -⟩ := sec_ne
  cases h : s.referrer <;>
    simp [ResponseSecurity.lines, named, h, lower_xfo, lower_csp, lower_rp, lower_xcto, h1, h2, h3]

/-! ## Every planned response -/

/-- **What a response's security headers are on the wire**: exactly one
`X-Frame-Options`, one `Content-Security-Policy` and one
`X-Content-Type-Options: nosniff`, and the `Referrer-Policy` lines of its
security — each as its `security` renders it. -/
structure _root_.Ndugueo.WireResponse.Secured (w : WireResponse) : Prop where
  framing : named xFrameOptionsFieldName w.lines
    = [(xFrameOptionsFieldName, w.security.framing.xFrameOptions)]
  csp : named contentSecurityPolicyFieldName w.lines
    = [(contentSecurityPolicyFieldName, w.security.cspValue)]
  referrer : named referrerPolicyFieldName w.lines
    = (w.security.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList
  nosniff : named xContentTypeOptionsFieldName w.lines
    = [(xContentTypeOptionsFieldName, nosniffValue)]

/-- A field list with no security name contributes no line under one. -/
private theorem named_clear {fs : List (String × String)}
    (h : ∀ f ∈ fs, securityFieldNames.contains f.1.toLower = false) {n : String}
    (hn : n ∈ securityFieldNames) : named n fs = [] := by
  rw [named, List.filter_eq_nil_iff]
  intro f hf he
  have h1 := h f hf
  have he' : f.1.toLower = n := by simpa using he
  rw [he'] at h1
  have : securityFieldNames.contains n = true := by simpa using hn
  rw [this] at h1
  cases h1

private theorem named_ct {n : String} (hn : n ∈ securityFieldNames) (c : BodyPlan) :
    named n [contentTypeField c] = [] := by
  simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [named, contentTypeField, List.filter_cons, List.filter_nil] <;>
    rw [show (contentTypeFieldName.value.toLower == _) = false by decide +kernel] <;> rfl

/-- **A disciplined response is secured**: its other fields carry no security
name (`Disciplined.securityOnce`), so the four are its `security`'s alone. -/
theorem _root_.Ndugueo.WireResponse.Disciplined.secured {w : WireResponse} (h : w.Disciplined) :
    w.Secured := by
  have hc := fun {n} (hn : n ∈ securityFieldNames) => named_clear h.securityOnce hn
  have hm : ∀ n, n ∈ securityFieldNames → named n w.lines = named n w.security.lines := by
    intro n hn
    rw [WireResponse.lines, named_append, named_append, hc hn, named_ct hn, List.nil_append,
      List.append_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm _ (by simp [securityFieldNames]), named_lines_framing]
  · rw [hm _ (by simp [securityFieldNames]), named_lines_csp]
  · rw [hm _ (by simp [securityFieldNames]), named_lines_referrer]
  · rw [hm _ (by simp [securityFieldNames]), named_lines_nosniff]

open PipelineTheory in
/-- **Every response the dispatcher sends is secured** — for every script,
app, admission and head: a refusal of the origin gate, a fixed answer, a static
file, the `404`, a route refused by its checks, a handler's result, a handler
that threw. Derived from the discipline every one of them keeps
(`PipelineTheory.model_dated`), whose `securityOnce` field is the one this
needs. -/
theorem model_secured {Env : Type} (s : Script Env) (app : App Env) (a : Admission)
    (head : RequestHead) :
    ∃ w, (simulateGated s app a head).1 = .ok w ∧ w.Secured := by
  obtain ⟨w, hw, -, hd, -⟩ := model_dated s app a head
  exact ⟨w, hw, hd.secured⟩

open PipelineTheory in
/-- **No response the dispatcher sends carries `Strict-Transport-Security`**
(RFC 6797), for every script, app, admission and head: it is the TLS front's
field (`frontFieldNames`), written after the plan, and every planned response
keeps `Disciplined.noLater`. So RFC 6797 §7.2's "MUST NOT include the STS
header field in HTTP responses conveyed over non-secure transport" holds of
every Ndugueo deployment that is reached over plain HTTP, and §7.1's "only
one" is the front's to keep. -/
theorem model_no_hsts {Env : Type} (s : Script Env) (app : App Env) (a : Admission)
    (head : RequestHead) :
    ∃ w, (simulateGated s app a head).1 = .ok w ∧
      ∀ f ∈ w.lines, frontFieldNames.contains f.1.toLower = false := by
  obtain ⟨w, hw, -, hd, -⟩ := model_dated s app a head
  refine ⟨w, hw, fun f hf => ?_⟩
  have := hd.noLater f hf
  simp only [laterFieldNames, List.contains_append, Bool.or_eq_false_iff] at this
  exact this.2

open PipelineTheory in
/-- **A static file is sent under the app's declared policy**
(`App.staticSecurity`), whatever the file — and so with exactly
the `Content-Security-Policy` that policy renders: by default
`default-src 'self'; base-uri 'self'; form-action 'self'; frame-ancestors 'none'`. -/
theorem model_static_security {Env : Type} (s : Script Env) (app : App Env) (head : RequestHead)
    (f : StaticFile) (h : plan app head = .static) (hs : s.static = some f) :
    ∃ w, (simulate s app head).1 = .ok w ∧ w.security = app.staticSecurity ∧ w.Secured := by
  rw [model_static_found s app head f h hs]
  refine ⟨_, rfl, rfl, ?_⟩
  exact (datedAt_disciplined _ (staticResponse_disciplined _ _ _) (staticResponse_undated _ _ _)).secured

/-- The default policy of static files renders the policy its docstring
states: kernel-checked against the literal header. -/
theorem staticFiles_csp :
    ResponseSecurity.staticFiles.cspValue
      = "default-src 'self'; base-uri 'self'; form-action 'self'; frame-ancestors 'none'" := by
  decide +kernel

/-- The default policy of static files sends
`Referrer-Policy: strict-origin-when-cross-origin` (W3C Referrer Policy §3.7),
rather than leaving the browser's default in place. -/
theorem staticFiles_referrer :
    ResponseSecurity.staticFiles.referrer = some .strictOriginWhenCrossOrigin := rfl

/-- **Every `Referrer-Policy` this framework can send is one `policy-token`
that leaks no more than the default** (W3C Referrer Policy §4.1, §10.1): the
four values `ReferrerPolicy` has constructors for. `unsafe-url`, `origin`,
`origin-when-cross-origin` and `no-referrer-when-downgrade` have none. -/
theorem referrer_render_tokens (r : ReferrerPolicy) :
    r.render ∈ ["no-referrer", "same-origin", "strict-origin", "strict-origin-when-cross-origin"] := by
  cases r <;> simp [ReferrerPolicy.render]

/-- The framework's own answers' policy loads nothing. -/
theorem locked_csp :
    ResponseSecurity.locked.cspValue = "default-src 'none'; frame-ancestors 'none'" := by
  decide +kernel

/-! ### The `Spec`s -/

open PipelineTheory

/-- **The dispatcher with the static path planned without the app's policy**:
`respondGated`, except that a static file is sent under
`withoutContentPolicy` — what a static file got until 2026-11-14 once the
type forces framing and `nosniff` (before it, nothing at all). The plausible
mistake: a `staticResponse` written without its `security`, or an
`App.staticSecurity` nobody reads. -/
def respondStaticUnpolicied {m : Type → Type v} [Monad m] {R : Type} {Env : Type}
    (host : Host Env m R) (app : App Env) (a : Admission) (head : RequestHead) : m R :=
  gate a (fun a => sendDated host (envelopeResponse (refusalResult a))) (do
    let d := classify app head.method? head.path
    host.target d.target
    match planFor app head d with
    | .answer w => sendDated host w
    | .static =>
        match ← host.static with
        | some f => do
            host.target .static
            sendDated host (staticResponse .withoutContentPolicy f.path f.bytes)
        | none => sendDated host notFoundResponse
    | .route r => routed host head d.target r)

/-- **The property, over dispatchers**: whenever a request is answered from
the static files, the response is sent under the app's `staticSecurity`. -/
def StaticUnderPolicy (dispatch : Dispatcher) : Prop :=
  ∀ (s : Script Unit) (app : App Unit) head f, plan app head = .static → s.static = some f →
    ∃ w, ((dispatch (modelHost s) app .serve head).run.run []).1 = .ok w ∧
      w.security = app.staticSecurity

/-- An app with no routes that serves static files under the default policy. -/
def staticApp : App Unit := { emptyApp with staticDir := some "public" }

/-- `GET /x` — no route, so the static files. -/
def getHead : RequestHead := { unsupportedHead with method? := some .get }

theorem getHead_plan : plan staticApp getHead = .static := by
  have h1 : pathNonNormal "/x" = false := by decide +kernel
  have h2 : (dispatchPath "/x" == "/openapi.json") = false := by decide +kernel
  have h3 : (dispatchPath "/x" == "/docs") = false := by decide +kernel
  simp only [plan, planFor, Bool.false_eq_true, ite_false, classify, getHead, unsupportedHead,
    h1, h2, h3, routeFor]
  rfl

/-- A file the script finds. -/
def aFile : StaticFile := { path := "index.html", bytes := ByteArray.empty }

/-- **`staticPolicySpec`: a static file is sent under the app's policy, with
teeth** — for each reading of the clocks `t` (this module mints none, as
`PipelineTheory.answersDatedSpec`). The implementation is `respondGated`; the
counter plans the static
file under `withoutContentPolicy` and is rejected on `GET /x` to an app with
the default `staticSecurity` — `withoutContentPolicy` has no content policy,
`staticFiles` has one. -/
def staticPolicySpec (t : RequestTime) : Formality.Spec Dispatcher where
  prop := StaticUnderPolicy
  impl := fun host app a head => respondGated host app a head
  satisfies := fun s app head f hp hs => by
    obtain ⟨w, hw, hsec, -⟩ := model_static_security s app head f hp hs
    exact ⟨w, hw, hsec⟩
  counter := fun host app a head => respondStaticUnpolicied host app a head
  rejects := by
    intro h
    let s : Script Unit := { scriptAt t with static := some aFile }
    obtain ⟨w, hw, hsec⟩ := h s staticApp getHead aFile getHead_plan rfl
    have hp := getHead_plan
    simp only [plan] at hp
    simp only [respondStaticUnpolicied, gate, hp] at hw
    have : w.security = ResponseSecurity.withoutContentPolicy := by
      revert hw; simp only [modelHost, s]; intro hw; cases hw; rfl
    rw [this] at hsec
    have := congrArg ResponseSecurity.csp hsec
    simp [ResponseSecurity.withoutContentPolicy, staticApp, emptyApp,
      ResponseSecurity.staticFiles] at this

/-- **The renderer until 2026-11-14**: a response's fields and its
`Content-Type` — no security of its own. A routed response's envelope put its
`X-Frame-Options` and CSP among the fields; every other response had none,
and none had `nosniff`. -/
def legacyLines (w : WireResponse) : List (String × String) :=
  w.fields ++ [contentTypeField w.content]

/-- **The property, over renderers**: every response the dispatcher sends,
rendered, carries exactly one `X-Content-Type-Options: nosniff`, one
`X-Frame-Options` and one `Content-Security-Policy`. -/
def EveryResponseProtected (render : WireResponse → List (String × String)) : Prop :=
  ∀ (s : Script Unit) app a head, ∃ w, (simulateGated s app a head).1 = .ok w ∧
    named xContentTypeOptionsFieldName (render w) = [(xContentTypeOptionsFieldName, nosniffValue)] ∧
    named xFrameOptionsFieldName (render w) = [(xFrameOptionsFieldName, w.security.framing.xFrameOptions)] ∧
    named contentSecurityPolicyFieldName (render w) = [(contentSecurityPolicyFieldName, w.security.cspValue)]

/-- **`nosniffSpec`: every response protected, with teeth** — for each reading
`t`. The
implementation is `WireResponse.lines`, the list both hosts fold; the counter
is the renderer before 2026-11-14, rejected on an error response — the `501`
for a method Ndugueo does not implement — which it sends with neither
`nosniff` nor framing protection. -/
def nosniffSpec (t : RequestTime) : Formality.Spec (WireResponse → List (String × String)) where
  prop := EveryResponseProtected
  impl := WireResponse.lines
  satisfies := fun s app a head => by
    obtain ⟨w, hw, hs⟩ := model_secured s app a head
    exact ⟨w, hw, hs.nosniff, hs.framing, hs.csp⟩
  counter := legacyLines
  rejects := by
    intro h
    obtain ⟨w, hw, hn, -, -⟩ := h (scriptAt t) emptyApp .serve unsupportedHead
    have hplan : plan emptyApp unsupportedHead = .answer MethodRefusal.notImplemented.response :=
      unsupported_plan
    have := model_answer (scriptAt t) emptyApp unsupportedHead _ hplan
    simp only [simulateGated, respondGated, gate] at hw
    rw [show (respond (modelHost (scriptAt t)) emptyApp unsupportedHead).run.run [] =
      simulate (scriptAt t) emptyApp unsupportedHead from rfl, this] at hw
    cases hw
    have hd : named xContentTypeOptionsFieldName (dateLines (scriptAt t).time.now) = [] := by
      unfold dateLines
      split
      · simp only [named, List.filter_cons, List.filter_nil]
        rw [show (dateFieldName.toLower == xContentTypeOptionsFieldName) = false by decide +kernel]
        rfl
      · rfl
    have hc : named xContentTypeOptionsFieldName (MethodRefusal.notImplemented.response.fields
        ++ [contentTypeField MethodRefusal.notImplemented.response.content]) = [] := by
      decide +kernel
    simp only [legacyLines, WireResponse.datedAt, List.append_assoc, named_append, hd,
      List.nil_append] at hn
    rw [← named_append, hc] at hn
    cases hn

/-! ## Over an envelope -/

theorem responseHeaders_eq (env : Envelope) :
    responseHeaders env = env.otherHeaders ++ env.security.lines := rfl

/-- **The untyped channel contributes nothing under a reserved name.** -/
theorem named_safeHeaders {n : String} (hn : reservedHeaderNames.contains n = true)
    (hs : List (String × String)) : named n (safeHeaders hs) = [] := by
  unfold named safeHeaders
  rw [List.filter_filter, List.filter_eq_nil_iff]
  intro ⟨m, v⟩ _
  by_cases h : m.toLower = n
  · have hr : isReservedHeader m = true := by
      unfold isReservedHeader; rw [h, hn]; rfl
    simp [hr]
  · simp [h]

/-- **An envelope's other headers carry no security name**: `Location`,
`Set-Cookie`, `WWW-Authenticate`, and the untyped channel, which refuses all
four. -/
theorem named_otherHeaders {n : String} (hn : n ∈ securityFieldNames) (env : Envelope) :
    named n env.otherHeaders = [] := by
  apply named_clear _ hn
  intro f hf
  exact Envelope.fields_noSecurity env "" f (List.mem_append_right _ hf)

private theorem responseHeaders_named {n : String} (hn : n ∈ securityFieldNames) (env : Envelope) :
    named n (responseHeaders env) = named n env.security.lines := by
  rw [responseHeaders_eq, named_append, named_otherHeaders hn, List.nil_append]

/-- **Every routed response carries exactly one `X-Frame-Options`, and it is
the envelope's `framing`.** -/
theorem responseHeaders_framing (env : Envelope) :
    named xFrameOptionsFieldName (responseHeaders env)
      = [(xFrameOptionsFieldName, env.framing.xFrameOptions)] := by
  rw [responseHeaders_named (by simp [securityFieldNames]), named_lines_framing]; rfl

/-- **Exactly one `Content-Security-Policy`**: the envelope's page policy,
then `frame-ancestors` from its framing. -/
theorem responseHeaders_csp (env : Envelope) :
    named contentSecurityPolicyFieldName (responseHeaders env)
      = [(contentSecurityPolicyFieldName, env.cspValue)] := by
  rw [responseHeaders_named (by simp [securityFieldNames]), named_lines_csp]; rfl

/-- **The `Referrer-Policy` headers are exactly the envelope's `referrer`.** -/
theorem responseHeaders_referrer (env : Envelope) :
    named referrerPolicyFieldName (responseHeaders env)
      = (env.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList := by
  rw [responseHeaders_named (by simp [securityFieldNames]), named_lines_referrer]; rfl

/-- **Exactly one `X-Content-Type-Options: nosniff`** (2026-11-14). -/
theorem responseHeaders_nosniff (env : Envelope) :
    named xContentTypeOptionsFieldName (responseHeaders env)
      = [(xContentTypeOptionsFieldName, nosniffValue)] := by
  rw [responseHeaders_named (by simp [securityFieldNames]), named_lines_nosniff]

/-- **No response Ndugueo writes carries a validator** (`ETag`,
`Last-Modified`): RFC 9110 §9.3.4 holds by construction, and no response
promises conditional-request semantics Ndugueo does not implement. -/
theorem responseHeaders_no_validator (env : Envelope) :
    ∀ p ∈ responseHeaders env, isValidatorHeader p.1 = false := by
  intro p hp
  rw [responseHeaders_eq, List.mem_append] at hp
  rcases hp with hp | hp
  · have hs := Envelope.fields_noSecurity env "" p (List.mem_append_right _ hp)
    unfold Envelope.otherHeaders at hp
    simp only [List.mem_append] at hp
    rcases hp with ((hl | hh) | hc) | hw
    · cases h : env.location <;> simp [h] at hl
      subst hl; exact (by decide +kernel : isValidatorHeader locationFieldName = false)
    · unfold safeHeaders at hh
      simp only [List.mem_filter, isReservedHeader, Bool.not_eq_true', Bool.or_eq_false_iff] at hh
      exact hh.2.1.1.2
    · simp only [List.mem_map] at hc
      obtain ⟨c, _, rfl⟩ := hc
      exact (by decide +kernel : isValidatorHeader setCookieFieldName = false)
    · unfold Envelope.challengeHeaders at hw
      split at hw
      · simp at hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        exact (by decide +kernel : isValidatorHeader wwwAuthenticateHeader = false)
  · have := env.security.lines_names p hp
    simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h <;> rw [h] <;> decide +kernel

/-- **Cross-origin framing cannot be expressed.** -/
theorem framing_never_cross_origin (f : Framing) :
    (f.xFrameOptions = "DENY" ∧ f.ancestors = [.none_])
    ∨ (f.xFrameOptions = "SAMEORIGIN" ∧ f.ancestors = [.self_]) := by
  cases f
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The default envelope, and so every response that does not mention
framing, is not framable by anyone. -/
theorem default_framing_denies : ({} : Envelope).framing = .deny := rfl

/-- **A refusal is not framable either**. -/
theorem errorResult_framing (e : HttpErrorResponse) : (errorResult e).envelope.framing = .deny :=
  rfl

/-- **No response header this dispatcher builds is a CORS header**, for every
envelope — whatever its handler put in `headers`. -/
theorem responseHeaders_no_cors (env : Envelope) :
    ∀ h ∈ responseHeaders env, isCorsHeader h.1 = false := by
  intro ⟨n, v⟩ hm
  rw [responseHeaders_eq, List.mem_append] at hm
  rcases hm with hm | hm
  · unfold Envelope.otherHeaders at hm
    simp only [List.mem_append] at hm
    rcases hm with ((hl | hh) | hc) | hw
    · cases hloc : env.location <;> simp [hloc] at hl
      obtain ⟨rfl, rfl⟩ := hl
      show isCorsHeader locationFieldName = false
      decide +kernel
    · unfold safeHeaders at hh
      have := (List.mem_filter.mp hh).2
      simp only [isReservedHeader, Bool.not_eq_true'] at this ⊢
      cases hcors : isCorsHeader n <;> simp_all
    · simp only [List.mem_map] at hc
      obtain ⟨_, _, he⟩ := hc
      injection he with hn
      subst hn
      show isCorsHeader setCookieFieldName = false
      decide +kernel
    · unfold Envelope.challengeHeaders at hw
      split at hw
      · simp at hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
        obtain ⟨rfl, -⟩ := hw
        show isCorsHeader wwwAuthenticateHeader = false
        decide +kernel
  · have := env.security.lines_names (n, v) hm
    simp only [securityFieldNames, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h <;> (subst h; first | (dsimp only; decide +kernel) | decide +kernel)

/-! ## Teeth -/

/-- The untyped-channel filter as it was until 2026-10-22: `Set-Cookie` and
`Location` only. -/
def legacySafeHeaders (hs : List (String × String)) : List (String × String) :=
  hs.filter fun (n, _) => !([setCookieFieldName, locationFieldName].contains n.toLower)

/-- **The renderer this framework had until 2026-10-22**: `Location`, the
handler's headers, the cookies. -/
def legacyResponseHeaders (env : Envelope) : List (String × String) :=
  (match env.location with
    | some loc => [(locationFieldName, loc)]
    | none => [])
  ++ legacySafeHeaders env.headers
  ++ env.cookies.map (fun c => (setCookieFieldName, c.header))

/-- The property: every response carries exactly the envelope's framing, as
`X-Frame-Options` and as CSP `frame-ancestors`. -/
def FramingAsDeclared (f : Envelope → List (String × String)) : Prop :=
  ∀ env, named xFrameOptionsFieldName (f env) = [(xFrameOptionsFieldName, env.framing.xFrameOptions)]
    ∧ named contentSecurityPolicyFieldName (f env) = [(contentSecurityPolicyFieldName, env.cspValue)]

/-- **The anti-framing `Spec`.** The counter sends a plain page with no
framing header at all. -/
def framingSpec : Formality.Spec (Envelope → List (String × String)) where
  prop := FramingAsDeclared
  impl := responseHeaders
  satisfies := fun env => ⟨responseHeaders_framing env, responseHeaders_csp env⟩
  counter := legacyResponseHeaders
  rejects := by
    intro h
    have := (h {}).1
    simp [legacyResponseHeaders, legacySafeHeaders, named] at this

/-- The property: no response header is a CORS header. -/
def NoCors (f : Envelope → List (String × String)) : Prop :=
  ∀ env, ∀ h ∈ f env, isCorsHeader h.1 = false

/-- **The no-CORS `Spec`.** The counter passes a handler's
`Access-Control-Allow-Origin: *` through. -/
def corsSpec : Formality.Spec (Envelope → List (String × String)) where
  prop := NoCors
  impl := responseHeaders
  satisfies := responseHeaders_no_cors
  counter := legacyResponseHeaders
  rejects := by
    intro h
    have := h { headers := [("access-control-allow-origin", "*")] }
      ("access-control-allow-origin", "*")
      (by simp [legacyResponseHeaders, legacySafeHeaders]; decide +kernel)
    revert this
    decide +kernel

end SecurityTheory
end Ndugueo
