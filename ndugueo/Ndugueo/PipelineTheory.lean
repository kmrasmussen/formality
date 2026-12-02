-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
import Ndugueo.DateTheory
public import Spec
import all Ndugueo.Dispatch
import all Ndugueo.Observable
import all Ndugueo.Route
import all Ndugueo.Reads
import all Ndugueo.Error
public import Ndugueo.ResponseTheory

public section
@[expose] section

/-!
# `Ndugueo.PipelineTheory` — the dispatcher's order, at a second host

`Ndugueo.Dispatch.respond` is the dispatcher as a value: a program generic over a
`Host` (2026-11-11). The native server is one interpretation of it
(`handleAdmitted = respond (nativeHost …)`, by definition). This module is the
second: **a pure, scripted host** — no `IO`, no `Std.Http` — whose operations
answer from a `Script` and write what they were asked into a trace. It is what
makes "a host inherits the theorems" concrete:

* every theorem below is derived from the SAME generic equations the native
  corollaries are (`respond_answer`, `respond_route`, `AnyRoute.runVia_refused`,
  `AnyRoute.runVia_admitted`); none re-derives the order for this host;
* and because this host's effects are values, the order becomes a statement
  about a trace — "no `invoke` in it", "the `handlerThrew` event in it" —
  rather than about one `ContextAsync` term.

## What the model observes, and what it does not

`Obs` records each host operation the pipeline asked for, in order. That is
the ordering-relevant observation: which effects happen, and in which order.
What the model does NOT observe is what the native operations do — that
`WireResponse.send` writes the planned bytes, that `try`/`catch` catches. Those
stay the native interpreter's, listed at `Ndugueo.nativeHost`, ndugueo-native. So the
division is: **the pipeline's order is proved (here, for every host); each
native operation's meaning is read (there).**

This module imports `Ndugueo.Dispatch`, not the native server (ndugueo-native's
`NdugueoNative.Server`, which this package cannot import): a second host
needs the value, not the native server, and its run-time closure has none of
`Std.Http`'s server, protocol or transport modules (`#forbid_runtime_imports`
in `Ndugueo.All`). It still reaches `Std.Async` through the value's own
dependencies — `Ndugueo.Dispatch`'s header says by which three routes.

## The check order, as a `Formality.Spec`

`checkOrderSpec` states the property the dispatcher's check order
(`AnyRoute.checks`) must have — the guard before the decoder — over orders,
with the plausible wrong refactor as its `counter`: `[requiredReads, decode,
guard]`, the pipeline that parses the body before it authenticates. The guard
sees no difference (it reads the same context); what differs is that
attacker-controlled bytes are parsed for an unidentified caller, and that a
parse error answers before the guard's `401` does, telling the caller whether
its payload was well-formed.
-/

universe v

namespace Ndugueo.PipelineTheory

open Ndugueo AnyRoute

/-! ## The pure host -/

/-- **One host operation the pipeline asked for.** -/
inductive Obs where
  | target (t : Target)
  | mark (p : Phase)
  | emit (e : Event)
  | send (w : WireResponse)
  | static
  | body
  | clock
  | environment
  | invoke

/-- Is this the clocks being read? -/
def Obs.isClock : Obs → Bool
  | .clock => true
  | _ => false

/-- **How many times the clocks were read.** A routed request reads them once:
every consumer is pinned to one reading (`Ndugueo.RequestTime`). -/
def clockReadings (trace : List Obs) : Nat := (trace.filter Obs.isClock).length

/-- The model's monad: a trace of operations, and a handler that may throw. -/
abbrev Sim := ExceptT String (StateM (List Obs))

/-- Write one operation into the trace. -/
def note (o : Obs) : Sim Unit := modify (· ++ [o])

/-- **What the world answers**, scripted: the static file, the body, the
clocks' reading, the environment, and each handler's outcome — `.error msg` is
a handler that throws. -/
structure Script (Env : Type) : Type 1 where
  id : RequestId
  static : Option StaticFile
  /-- The content, as the host reads it: text, or why it is not
  (`BodyRefusal`). -/
  body : Except BodyRefusal String
  time : RequestTime
  env : Env
  handler : (r : AnyRoute Env) → r.Deps → r.In → RequestContext r.reads →
    Except String (Except r.Err r.Out)

variable {Env : Type}

/-- **The pure host**: each operation is noted, then answered from the script.
`protect` is `tryCatch` — a throw from the handler reaches the recovery. -/
def modelHost (s : Script Env) : Host Env Sim WireResponse where
  id := s.id
  target t := note (.target t)
  mark p := note (.mark p)
  emit e := note (.emit e)
  send w := do note (.send w); pure w
  static := do note .static; pure s.static
  body := do note .body; pure s.body
  clock := do note .clock; pure s.time
  environment _ := do note .environment; pure s.env
  invoke r _ _ deps input ctx := do
    note .invoke
    match s.handler r deps input ctx with
    | .ok o => pure o
    | .error msg => throw msg
  protect b k := tryCatch b k

/-- **The dispatcher, run at the pure host**: what it answered (or the text of
an escape), and every operation it asked for, in order. -/
def simulate (s : Script Env) (app : App Env) (head : RequestHead) :
    Except String WireResponse × List Obs :=
  (respond (modelHost s) app head).run.run []

/-- **The `RawRequest` the head checks see**: the head's query and fields,
stamped with the script's reading — and no body, which is not read yet
(`routed`). -/
def Script.head (s : Script Env) (head : RequestHead) : RawRequest :=
  RawRequest.stamp s.time { query := head.query, fieldLines := head.fieldLines }

/-- **The `RawRequest` the decoder and the handler see**: the head's, with the
body `b` the host read. -/
def Script.raw (s : Script Env) (head : RequestHead) (b : String) : RawRequest :=
  { s.head head with body := b }

/-- **The content route `r` is handed**: none for a bodyless method, whose
content is not read (`AnyRoute.contentVia`), else what the host read. -/
def Script.content (s : Script Env) (r : AnyRoute Env) : Except BodyRefusal String :=
  if r.method.bodyless then .ok "" else s.body

/-- The two interpretations are the same program: `simulate` is `respond` at
this host, as `handleAdmitted` is at the native one (`handleAdmitted_eq_respond`). -/
theorem simulate_is_respond (s : Script Env) (app : App Env) (head : RequestHead) :
    simulate s app head = ((respond (modelHost s) app head).run.run []) := rfl

/-! ### Running the model, one operation at a time

The model's monad, unfolded at the shapes the pipeline produces. Each is
definitional; stated so that `simp` can walk a trace operation by operation. -/

section run
variable {α β : Type}

theorem run_note_bind (o : Obs) (f : Unit → Sim α) (l : List Obs) :
    ((note o >>= f).run.run l) = (f ()).run.run (l ++ [o]) := rfl

theorem run_pure (a : α) (l : List Obs) : ((pure a : Sim α).run.run l) = (.ok a, l) := rfl

theorem run_throw_bind (msg : String) (f : α → Sim β) (l : List Obs) :
    (((throw msg : Sim α) >>= f).run.run l) = (.error msg, l) := rfl

theorem run_tryCatch (b : Sim α) (k : String → Sim α) (l : List Obs) :
    ((tryCatch b k : Sim α).run.run l) =
      match b.run.run l with
      | (.ok a, l') => (.ok a, l')
      | (.error e, l') => (k e).run.run l' := by
  show (ExceptT.tryCatch b k).run.run l = _
  simp only [ExceptT.tryCatch, ExceptT.run, ExceptT.mk, bind, StateT.bind, StateT.run]
  rcases h : b l with ⟨r, l'⟩
  cases r <;> rfl

theorem run_ite (c : Prop) [Decidable c] (x y : Sim α) (l : List Obs) :
    ((if c then x else y).run.run l) = if c then x.run.run l else y.run.run l := by
  split <;> rfl

end run

/-! ## The order, as traces -/

/-- **An answer from the head: three operations — the target, the one reading
of the clocks, the answer dated at it.** No body read, no handler: the coding,
method, path and partial-`PUT` refusals (`plan_*`) are decided before anything
of the request is consumed. From `respond_answer`, the theorem
`handleAdmitted_unsupportedCoding` and its siblings are corollaries of. Until
2026-11-11 two operations: the answer went undated, and `Std.Http` dated it. -/
theorem model_answer (s : Script Env) (app : App Env) (head : RequestHead) (w : WireResponse)
    (h : plan app head = .answer w) :
    simulate s app head =
      (.ok (w.datedAt s.time.now),
        [.target (classify app head.method? head.path).target, .clock, .send (w.datedAt s.time.now)]) := by
  simp only [simulate, respond_answer _ _ _ _ h]
  rfl

/-- **A static file: the target, the look-up, the static target, the reading,
the file dated.** -/
theorem model_static_found (s : Script Env) (app : App Env) (head : RequestHead) (f : StaticFile)
    (h : plan app head = .static) (hs : s.static = some f) :
    simulate s app head =
      (.ok ((staticResponse app.staticSecurity f.path f.bytes).datedAt s.time.now),
        [.target (classify app head.method? head.path).target, .static, .target .static, .clock,
         .send ((staticResponse app.staticSecurity f.path f.bytes).datedAt s.time.now)]) := by
  simp only [simulate, respond_static _ _ _ h]
  simp only [modelHost, hs]
  rfl

/-- **No route and no file: the `404`, dated.** -/
theorem model_static_missing (s : Script Env) (app : App Env) (head : RequestHead)
    (h : plan app head = .static) (hs : s.static = none) :
    simulate s app head =
      (.ok (notFoundResponse.datedAt s.time.now),
        [.target (classify app head.method? head.path).target, .static, .clock,
         .send (notFoundResponse.datedAt s.time.now)]) := by
  simp only [simulate, respond_static _ _ _ h]
  simp only [modelHost, hs]
  rfl

/-- **A request the head checks refuse: its body is never read, no handler is
called, and the checks' refusal answers it**, sent through `errorResult` with
the way back and dated at the reading. From `respond_route` and
`AnyRoute.runStaged_refused`: the trace holds no
`body` — the observable the before-the-body property is stated over
(`guardBeforeBodySpec`). -/
theorem model_refused (s : Script Env) (app : App Env) (head : RequestHead) (r : AnyRoute Env)
    (e : HttpErrorResponse) (h : plan app head = .route r)
    (ha : r.admit s.env (s.head head) = .error e) :
    (simulate s app head).1 = .ok (routedResponse s.time (errorResult (withReturn e r.method head.target)))
    ∧ Obs.body ∉ (simulate s app head).2
    ∧ Obs.invoke ∉ (simulate s app head).2
    ∧ clockReadings (simulate s app head).2 = 1 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .error e := ha
  simp only [simulate, respond_route _ _ _ _ h, routed, modelHost, bind_assoc, pure_bind,
    run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_refused _ _ _ _ _ _ e ha', bind_assoc, pure_bind]
  simp only [run_ite, run_note_bind, run_pure, run_tryCatch]
  by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
  by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
    = true <;>
  simp [h1, h2, clockReadings] <;> rfl

/-- **A refused request of an unsafe method is answered with the refusal
exactly as the route made it — no way back** (at the dispatcher's
own output): a signed-out `POST` to a guarded route is sent to `/login`, never
to `/login?next=<a path whose GET is 405>`. `model_refused` with
`withReturn_safe_only`; since `model_refused` states what `answerRoute` sends,
a dispatcher that gave `withReturn` any method but the route's breaks it. -/
theorem model_refused_unsafe (s : Script Env) (app : App Env) (head : RequestHead)
    (r : AnyRoute Env) (e : HttpErrorResponse) (h : plan app head = .route r)
    (ha : r.admit s.env (s.head head) = .error e) (hm : r.method.returnable = false) :
    (simulate s app head).1 = .ok (routedResponse s.time (errorResult e)) := by
  rw [← withReturn_safe_only e r.method head.target hm]
  exact (model_refused s app head r e h ha).1

/-- **What an admitted request's content, then its decoder, are answered with,
when either refuses**: the refusal — a `BodyRefusal`'s `413`/`400`, or the
decoder's — dated at the reading, and no handler called. The content IS read
(the request was admitted, and its method carries content): the other half of
`model_refused`. -/
theorem model_bodyStage_refused (s : Script Env) (app : App Env) (head : RequestHead)
    (r : AnyRoute Env) (deps : r.Deps) (e : HttpErrorResponse) (h : plan app head = .route r)
    (ha : r.admit s.env (s.head head) = .ok deps)
    (he : (s.content r).mapError BodyRefusal.response = .error e ∨
      ∃ b, s.content r = .ok b ∧ r.decode s.env (s.raw head b) = .error e) :
    (simulate s app head).1 = .ok (routedResponse s.time (errorResult (withReturn e r.method head.target)))
    ∧ Obs.invoke ∉ (simulate s app head).2
    ∧ clockReadings (simulate s app head).2 = 1 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .ok deps := ha
  simp only [simulate, respond_route _ _ _ _ h, routed, modelHost, bind_assoc, pure_bind,
    run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_admitted _ _ _ _ _ _ deps ha', bind_assoc]
  unfold Script.content at he
  unfold AnyRoute.contentVia
  rcases he with hb | ⟨b, hb, hd⟩
  · cases hbl : r.method.bodyless
    · simp only [hbl, Bool.false_eq_true, ite_false] at hb ⊢
      cases hs : s.body with
      | ok b => rw [hs] at hb; cases hb
      | error br =>
        rw [hs] at hb
        simp only [Except.mapError] at hb
        cases hb
        simp only [readBody, Except.mapError, map_eq_pure_bind, run_note_bind, run_pure,
          run_ite, run_tryCatch, bind_assoc, pure_bind]
        by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
        by_cases h2 : (untypedFieldNames
            (errorResult (withReturn (BodyRefusal.response br) r.method head.target)).envelope).isEmpty
          = true <;>
        simp [h1, h2, clockReadings] <;> rfl
    · simp only [hbl, ite_true, Except.mapError] at hb; cases hb
  · have hd' : r.decode s.env { RawRequest.stamp s.time
        { query := head.query, fieldLines := head.fieldLines } with body := b } = .error e := hd
    cases hbl : r.method.bodyless
    · simp only [hbl, Bool.false_eq_true, ite_false] at hb ⊢
      simp only [readBody, hb, Except.mapError, map_eq_pure_bind, run_note_bind, run_pure,
        run_ite, run_tryCatch, bind_assoc, pure_bind, hd']
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
        = true <;>
      simp [h1, h2, clockReadings] <;> rfl
    · simp only [hbl, ite_true] at hb ⊢
      cases hb
      simp only [run_note_bind, run_pure, run_ite, run_tryCatch, bind_assoc, pure_bind, hd']
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
        = true <;>
      simp [h1, h2, clockReadings] <;> rfl

/-- **A handler that throws is answered `500`, through the pipeline's own
recovery**: the `handlerThrew` event, then `handlerThrewResponse` dated at the
reading — not an escape. This is the half of `Ndugueo.Theory.recoverySpec`'s
third row ("delete the `try`/`catch`") that the value now carries: a pipeline
that does not ask its host to `protect` the route core answers this request
with `.error msg`, and this theorem fails (mutation-checked, X2 in
`tool/mutations.sh`). That the native `protect` IS a catch stays read
(`nativeHost`). -/
theorem model_threw (s : Script Env) (app : App Env) (head : RequestHead) (r : AnyRoute Env)
    (deps : r.Deps) (b : String) (input : r.In) (msg : String)
    (h : plan app head = .route r)
    (ha : r.admit s.env (s.head head) = .ok deps) (hb : s.content r = .ok b)
    (hd : r.decode s.env (s.raw head b) = .ok input)
    (hh : s.handler r deps input ((s.raw head b).context r.reads) = .error msg) :
    (simulate s app head).1 = .ok (handlerThrewResponse.datedAt s.time.now)
    ∧ Obs.invoke ∈ (simulate s app head).2
    ∧ Obs.emit (.handlerThrew s.id (classify app head.method? head.path).target msg)
        ∈ (simulate s app head).2
    ∧ clockReadings (simulate s app head).2 = 1 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .ok deps := ha
  have hd' : r.decode s.env { RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines } with body := b } = .ok input := hd
  have hh' : s.handler r deps input (({ RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines } with body := b } : RawRequest).context
        r.reads) = .error msg := hh
  simp only [simulate, respond_route _ _ _ _ h, routed, modelHost, bind_assoc, pure_bind,
    run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_admitted _ _ _ _ _ _ deps ha', bind_assoc]
  unfold Script.content at hb
  unfold AnyRoute.contentVia
  cases hbl : r.method.bodyless
  · simp only [hbl, Bool.false_eq_true, ite_false] at hb ⊢
    simp only [readBody, hb, Except.mapError, map_eq_pure_bind, hd', hh', bind_assoc, pure_bind]
    simp only [recover, run_ite, run_note_bind, run_pure, run_throw_bind, run_tryCatch]
    by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
    simp [h1, clockReadings] <;> rfl
  · simp only [hbl, ite_true] at hb ⊢
    cases hb
    simp only [hd', hh', bind_assoc, pure_bind]
    simp only [recover, run_ite, run_note_bind, run_pure, run_throw_bind, run_tryCatch]
    by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
    simp [h1, clockReadings] <;> rfl

/-- **What a routed request is answered, when its handler returns**: `finish`
of the outcome, a refusal through `errorResult` with the way back, sent dated
at the reading (`routedResponse`). Until 2026-11-11 "the dispatcher sends the
DATED envelope" was a line of `ContextAsync` that only `statustest` could see
(mutation D4, `builds`); it is now this theorem's, and D4 breaks the build. -/
theorem model_ok (s : Script Env) (app : App Env) (head : RequestHead) (r : AnyRoute Env)
    (deps : r.Deps) (b : String) (input : r.In) (o : Except r.Err r.Out)
    (h : plan app head = .route r)
    (ha : r.admit s.env (s.head head) = .ok deps) (hb : s.content r = .ok b)
    (hd : r.decode s.env (s.raw head b) = .ok input)
    (hh : s.handler r deps input ((s.raw head b).context r.reads) = .ok o) :
    (simulate s app head).1 = .ok (routedResponse s.time
      (match r.finish o with
       | .ok res => res
       | .error e => errorResult (withReturn e r.method head.target)))
    ∧ clockReadings (simulate s app head).2 = 1 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .ok deps := ha
  have hd' : r.decode s.env { RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines } with body := b } = .ok input := hd
  have hh' : s.handler r deps input (({ RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines } with body := b } : RawRequest).context
        r.reads) = .ok o := hh
  simp only [simulate, respond_route _ _ _ _ h, routed, modelHost, bind_assoc, pure_bind,
    run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_admitted _ _ _ _ _ _ deps ha', bind_assoc]
  unfold Script.content at hb
  unfold AnyRoute.contentVia
  cases hbl : r.method.bodyless
  · simp only [hbl, Bool.false_eq_true, ite_false] at hb ⊢
    simp only [readBody, hb, Except.mapError, map_eq_pure_bind, hd', hh', bind_assoc, pure_bind]
    simp only [run_ite, run_note_bind, run_pure, run_tryCatch]
    cases hf : r.finish o with
    | ok res =>
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames res.envelope).isEmpty = true <;>
      simp [h1, h2, clockReadings] <;> rfl
    | error e =>
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
        = true <;>
      simp [h1, h2, clockReadings] <;> rfl
  · simp only [hbl, ite_true] at hb ⊢
    cases hb
    simp only [hd', hh', bind_assoc, pure_bind]
    simp only [run_ite, run_note_bind, run_pure, run_tryCatch]
    cases hf : r.finish o with
    | ok res =>
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames res.envelope).isEmpty = true <;>
      simp [h1, h2, clockReadings] <;> rfl
    | error e =>
      by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
      by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
        = true <;>
      simp [h1, h2, clockReadings] <;> rfl

/-! ## Every response dated, at the request's one reading (2026-11-11)

RFC 9110 §6.6.1 (rfc9110-6.6.1-2): an origin server with a clock MUST send
`Date` in every 2xx, 3xx and 4xx; §5.6.7 (rfc9110-5.6.7-2): in IMF-fixdate.
Until 2026-11-11 the dispatcher dated only a routed response; every other one
it planned — the `404`/`405`/`501`, the `400` refusals, `/openapi.json`,
`/docs`, a static file, the gate's redirects and refusals — went out with
`Std.Http`'s `Date`, in `+0000`. Now every branch of `respondGated` sends
dated, at one reading of the clocks, and the statement is over the
dispatcher's OUTPUT at the pure host — so a branch that skipped `sendDated`
changes the value and breaks it (mutations DF1–DF4). -/

/-- **What a run answered, if it was answered right**: a response whose `Date`
lines are exactly the reading's (one, its IMF-fixdate, below year 10000:
`DateTheory.dateLines_some`), that keeps every discipline of a planned
response, and the clocks read exactly once. -/
def AnsweredDated (t : RequestTime) (r : Except String WireResponse × List Obs) : Prop :=
  ∃ w, r.1 = .ok w ∧ w.lines.filter isDateLine = dateLines t.now ∧ w.Disciplined ∧
    clockReadings r.2 = 1

private theorem answered_of {t : RequestTime} {w : WireResponse} {trace : List Obs}
    (hu : w.Undated) (hd : w.Disciplined) (hc : clockReadings trace = 1) :
    AnsweredDated t (.ok (w.datedAt t.now), trace) :=
  ⟨_, rfl, datedAt_dateLines _ hu, datedAt_disciplined _ hd hu, hc⟩

/-- **Every admitted request is answered dated, at one reading**, whatever the
plan: a fixed answer, a static file or the `404`, a route refused by its checks,
a handler's result, a handler that threw. For every script, app and head. -/
theorem model_respond_dated (s : Script Env) (app : App Env) (head : RequestHead) :
    AnsweredDated s.time (simulate s app head) := by
  cases hp : plan app head with
  | answer w =>
    have hw := planFor_answer_undated app head _ w hp
    rw [model_answer s app head w hp]
    exact answered_of hw.1 hw.2 rfl
  | static =>
    cases hs : s.static with
    | some f =>
      rw [model_static_found s app head f hp hs]
      exact answered_of (staticResponse_undated _ _ _) (staticResponse_disciplined _ _ _)
        (by rfl)
    | none =>
      rw [model_static_missing s app head hp hs]
      exact answered_of (text_undated _ _) notFoundResponse_disciplined
        (by rfl)
  | route r =>
    have refused : ∀ e, (simulate s app head).1 =
        .ok (routedResponse s.time (errorResult (withReturn e r.method head.target))) →
        clockReadings (simulate s app head).2 = 1 → AnsweredDated s.time (simulate s app head) :=
      fun e h1 h3 => ⟨_, h1, datedAt_dateLines _ (envelopeResponse_undated _),
        routedResponse_disciplined _ _, h3⟩
    cases ha : r.admit s.env (s.head head) with
    | error e =>
      obtain ⟨h1, -, -, h3⟩ := model_refused s app head r e hp ha
      exact refused e h1 h3
    | ok deps =>
      cases hb : s.content r with
      | error br =>
        obtain ⟨h1, -, h3⟩ := model_bodyStage_refused s app head r deps _ hp ha
          (.inl (by rw [hb]; rfl))
        exact refused _ h1 h3
      | ok b =>
        cases hd : r.decode s.env (s.raw head b) with
        | error e =>
          obtain ⟨h1, -, h3⟩ := model_bodyStage_refused s app head r deps e hp ha (.inr ⟨b, hb, hd⟩)
          exact refused e h1 h3
        | ok input =>
          cases hh : s.handler r deps input ((s.raw head b).context r.reads) with
          | error msg =>
            obtain ⟨h1, -, -, h4⟩ := model_threw s app head r deps b input msg hp ha hb hd hh
            exact ⟨_, h1, datedAt_dateLines _ handlerThrewResponse_undated,
              datedAt_disciplined _ handlerThrewResponse_disciplined handlerThrewResponse_undated, h4⟩
          | ok o =>
            obtain ⟨h1, h2⟩ := model_ok s app head r deps b input o hp ha hb hd hh
            exact ⟨_, h1, datedAt_dateLines _ (envelopeResponse_undated _),
              routedResponse_disciplined _ _, h2⟩

/-- **The dispatcher behind the gate, run at the pure host.** -/
def simulateGated (s : Script Env) (app : App Env) (a : Admission) (head : RequestHead) :
    Except String WireResponse × List Obs :=
  (respondGated (modelHost s) app a head).run.run []

/-- **A request the gate refuses: the reading, the refusal dated.** No target,
no plan, no body, no handler. -/
theorem model_gate_refused (s : Script Env) (app : App Env) (a : Admission) (head : RequestHead)
    (h : a ≠ .serve) :
    simulateGated s app a head =
      (.ok ((envelopeResponse (refusalResult a)).datedAt s.time.now),
        [.clock, .send ((envelopeResponse (refusalResult a)).datedAt s.time.now)]) := by
  simp only [simulateGated, respondGated_refused _ _ _ _ h]
  rfl

/-- **Every request is answered dated, at one reading** — the gate's refusals
included. -/
theorem model_dated (s : Script Env) (app : App Env) (a : Admission) (head : RequestHead) :
    AnsweredDated s.time (simulateGated s app a head) := by
  by_cases h : a = .serve
  · subst h
    exact model_respond_dated s app head
  · rw [model_gate_refused s app a head h]
    exact answered_of (envelopeResponse_undated _) (envelopeResponse_disciplined _)
      (by rfl)

/-! ### The `Spec`: the counter is the dispatcher before 2026-11-11 -/

/-- A dispatcher behind the gate, over the pure host (at `Env := Unit`, which
is enough to separate dispatchers: the branches that differ read no
environment). -/
abbrev Dispatcher : Type 1 :=
  Host Unit Sim WireResponse → App Unit → Admission → RequestHead → Sim WireResponse

/-- **The property, over dispatchers**: whatever the world answers, for every
app, admission and head, the answer carries exactly the `Date` of the
reading `t` the host's clock gave, keeps every discipline, and the clocks
were read once. -/
def AnswersDated (t : RequestTime) (dispatch : Dispatcher) : Prop :=
  ∀ (s : Script Unit) app a head, s.time = t →
    AnsweredDated t ((dispatch (modelHost s) app a head).run.run [])

/-- **The dispatcher before 2026-11-11**, kept as the counter: the route branch
reads the clocks and dates (`routed`, unchanged), and every other branch sends
its plan as it is — undated, left to `Std.Http`'s `+0000`. Plausible: it is what
ran, and it was written by someone who had just dated the routed responses. -/
def respondUndated {m : Type → Type v} [Monad m] {R : Type} (host : Host Env m R) (app : App Env)
    (head : RequestHead) : m R := do
  let d := classify app head.method? head.path
  host.target d.target
  match planFor app head d with
  | .answer w => host.send w
  | .static =>
      match ← host.static with
      | some f => do host.target .static; host.send (staticResponse app.staticSecurity f.path f.bytes)
      | none => host.send notFoundResponse
  | .route r => routed host head d.target r

/-- The counter, behind the gate: a refusal sent undated, as `applyEnvelope`
sent it. -/
def respondGatedUndated {m : Type → Type v} [Monad m] {R : Type} (host : Host Env m R)
    (app : App Env) (a : Admission) (head : RequestHead) : m R :=
  gate a (fun a => host.send (envelopeResponse (refusalResult a))) (respondUndated host app head)

/-- An app with no routes and no static directory: every admitted request is
a fixed answer. -/
def emptyApp : App Unit where
  info := { title := "a model, never served", version := "0" }
  env := ()
  deployment := .anyHost "a model, never served"
  routes := []
  staticDir := none

/-- A script at reading `t`: no file, an empty body, a handler that throws. -/
def scriptAt (t : RequestTime) : Script Unit where
  id := ⟨0⟩
  static := none
  body := .ok ""
  time := t
  env := ()
  handler := fun _ _ _ _ => .error "a model, never run"

/-- A head with a method Ndugueo does not implement, at `/x`. -/
def unsupportedHead : RequestHead where
  method? := none
  path := "/x"
  fieldLines := fun _ => []
  query := #[]
  target := "/x"

theorem unsupported_plan :
    planFor emptyApp unsupportedHead (classify emptyApp unsupportedHead.method? unsupportedHead.path)
      = .answer MethodRefusal.notImplemented.response := by
  have h1 : pathNonNormal "/x" = false := by decide +kernel
  have h2 : (dispatchPath "/x" == "/openapi.json") = false := by decide +kernel
  have h3 : (dispatchPath "/x" == "/docs") = false := by decide +kernel
  have hc : classify emptyApp unsupportedHead.method? unsupportedHead.path = .unsupportedMethod := by
    simp only [classify, unsupportedHead, h1, h2, h3, Bool.false_eq_true, ite_false]
  rw [hc]
  have hte : unsupportedCoding (unsupportedHead.fieldLines transferEncodingFieldName) = false := by
    decide +kernel
  simp only [planFor, hte, Bool.false_eq_true, ite_false]

/-- **The counter answers a `501` undated**: an admitted request with a method
Ndugueo does not implement gets `MethodRefusal.notImplemented.response` as
planned — no `Date` of its own, and no reading of the clocks. -/
theorem undated_501 (t : RequestTime) :
    ((respondGatedUndated (modelHost (scriptAt t)) emptyApp .serve unsupportedHead).run.run []).1
      = .ok MethodRefusal.notImplemented.response := by
  simp only [respondGatedUndated, gate, respondUndated, unsupported_plan]
  rfl

/-- **`answersDatedSpec t`: every response dated at the request's reading, with
teeth** — for each reading `t` below year 10000 (the dispatcher's own
`RequestTime`; this module mints none, so the `Spec` is stated for each). The
implementation is `respondGated`, what `handle` runs at the native host; the
counter is the dispatcher before 2026-11-11, rejected on the `501` it sent
undated. -/
def answersDatedSpec (t : RequestTime) (ht : t.now < unixLimit) : Formality.Spec Dispatcher where
  prop := AnswersDated t
  impl := fun host app a head => respondGated host app a head
  satisfies := fun s app a head hs => hs ▸ model_dated s app a head
  counter := fun host app a head => respondGatedUndated host app a head
  rejects := by
    intro h
    obtain ⟨w, hw, hdate, -, -⟩ := h (scriptAt t) emptyApp .serve unsupportedHead rfl
    rw [undated_501 t] at hw
    cases hw
    rw [methodRefusal_undated] at hdate
    obtain ⟨d, hd, -⟩ := dateLines_some ht
    rw [hd] at hdate
    cases hdate

/-! ## The check order, as a `Formality.Spec` -/

/-- **The guard comes before the decoder, and its refusal is the answer.** For
an order of the checks: whenever the guard refuses a request, (1) the decoder
is never run on it — no attacker-controlled bytes parsed for an unidentified
caller — and (2) if the required reads are present, the guard's refusal is
what `prepareBy` answers, whatever the body: a malformed one cannot make the
answer a parse error and so leak, before authentication, whether the payload
was well-formed. Over `AnyRoute Unit`, which is enough to separate orders. -/
def GuardBeforeParse (order : List Check) : Prop :=
  ∀ (route : AnyRoute Unit) (env : Unit) (req : RawRequest) (e : HttpErrorResponse),
    Check.run route env req .guard = .error e →
    Check.decode ∉ consulted order route env req
    ∧ (∀ u v, Check.run route env req .screen = .ok u →
        Check.run route env req .requiredReads = .ok v → prepareBy order route env req = .error e)

/-- **The dispatcher's order has it.** -/
theorem checks_guardBeforeParse : GuardBeforeParse checks := by
  intro route env req e hg
  cases hs : Check.run route env req .screen with
  | error e' =>
    refine ⟨?_, fun u _ hu => by cases hu⟩
    simp [consulted, checks, hs]
  | ok w =>
  cases hr : Check.run route env req .requiredReads with
  | error e' =>
    refine ⟨?_, fun _ v _ hv => by cases hv⟩
    simp [consulted, checks, hs, hr]
  | ok u =>
    refine ⟨?_, fun _ _ _ _ => ?_⟩
    · simp [consulted, checks, hs, hr, hg]
    · simp only [prepareBy, checks, List.foldlM_cons, List.foldlM_nil, hs, hr, hg]
      rfl

/-- **The wrong refactor: decode the input, then ask the guard.** Plausible —
"validate the request, then authorise it" is a common shape, and the guard
reads the same context either way, so nothing in its own type objects. -/
def parseFirst : List Check := [.screen, .requiredReads, .decode, .guard]

/-- A guarded route that refuses every request: a `GET` with no reads, whose
guard answers `401`. -/
def refusingRoute : AnyRoute Unit :=
  ⟨NoBody, NoBody, NoBody, Ndugueo.FrameworkError, inferInstance, inferInstance,
   inferInstance, .api,
   { method := .get, path := "/x", handler := fun _ _ => pure (.ok NoBody.mk) },
   fun _ _ => Except.error (.uniform (.unauthorized (challenge "Bearer" "x") Rfc8259.JsonValue.null)),
   fun _ => Envelope.plain, .undeclared, fun _ _ _ _ => trivial⟩

/-- **Parsing first is rejected**: on `refusingRoute`, whose guard refuses, the
order runs the decoder. -/
theorem parseFirst_violates : ¬ GuardBeforeParse parseFirst := by
  intro h
  have hs : Check.run refusingRoute () {} .screen = .ok () := by
    simp only [Check.run]
    rfl
  have hr : Check.run refusingRoute () {} .requiredReads = .ok () := by
    simp only [Check.run]
    rfl
  obtain ⟨hd, _⟩ := h refusingRoute () {} _ rfl
  apply hd
  simp [consulted, parseFirst, hs, hr]

/-- **The spec, bundled.** Its `impl` is `checks` — the value `prepare` runs
(`prepare` is `prepareBy checks`, by definition) — and its `counter` the
pipeline that parses the body before the guard. Mutation-checked: reordering
`checks` to `parseFirst` breaks `checks_guardBeforeParse` (X1 in
`tool/mutations.sh`). -/
def checkOrderSpec : Formality.Spec (List Check) where
  prop := GuardBeforeParse
  impl := checks
  satisfies := checks_guardBeforeParse
  counter := parseFirst
  rejects := parseFirst_violates

/-! ## The screen first, as a `Formality.Spec` (2026-11-11)

A pre-authentication screen (`Route.screen`) is the check whose refusal must
not wait on anything that identifies the caller. MCP's `Origin` rule is the
case that forced it: "If the `Origin` header is present and invalid, servers
MUST respond with HTTP 403 Forbidden" — whatever the request's token. Before
the screen existed, the protocol layer put its `Origin` check at the front of the
GUARD; but Ndugueo checks a route's required reads before its guard, so a
route that declared its credential `required` answered a cross-origin request
`401` before the `Origin` was read. The protocol layer therefore needed a side
condition, "every extra read is optional", on every guarded route.

`ScreenFirst` is the property that removes it, over orders of the checks: the
screen's refusal is the answer, and no other check is evaluated. Its counter
is the order that composition amounted to — the screen after the required
reads — and `screenAfterReads_answers_read` shows the request on which it
answers differently: a required credential absent, a refused head. -/

/-- **The screen comes first, alone, and its refusal is the answer.** For an
order of the checks: whenever the screen refuses a request, (1) no other check
is evaluated on it — not the required reads, not the guard, not the decoder —
and (2) the screen's refusal is what `prepareBy` answers, whatever the
credentials and the body. -/
def ScreenFirst (order : List Check) : Prop :=
  ∀ (route : AnyRoute Unit) (env : Unit) (req : RawRequest) (e : HttpErrorResponse),
    Check.run route env req .screen = .error e →
    consulted order route env req = [.screen] ∧ prepareBy order route env req = .error e

/-- **The dispatcher's order has it.** -/
theorem checks_screenFirst : ScreenFirst checks := by
  intro route env req e hs
  refine ⟨by simp [consulted, checks, hs], ?_⟩
  simp only [prepareBy, checks, List.foldlM_cons, List.foldlM_nil, hs]
  rfl

/-- **The wrong order: the required reads, then the screen.** Plausible — it is
what composing the screen into the guard amounts to, and what this tree did
until 2026-11-11 — and it looks harmless, since the required reads are a check
"cheaper than the guard". -/
def screenAfterReads : List Check := [.requiredReads, .screen, .guard, .decode]

/-- A header the witness below requires. -/
def keyHeader : Std.Http.Header.Name := ⟨"x-key", by decide, by decide⟩

/-- What the witness's screen refuses with: `403`. -/
def screenRefusal : Refusal := .uniform { status := .forbidden, body := Rfc8259.JsonValue.null }

/-- **A route with a required credential and a screen that refuses every
head** — MCP's guarded endpoint in miniature: a cross-origin request, with its
token absent. -/
def screenedRoute : AnyRoute Unit :=
  ⟨NoBody, NoBody, NoBody, Ndugueo.FrameworkError, inferInstance, inferInstance,
   inferInstance, .api,
   { method := .get, path := "/x"
     reads := [.plainHeader keyHeader (need := .required (.badRequest "x-key"))]
     screen := fun _ => some screenRefusal
     screenRefusals := [screenRefusal.shape]
     screenDeclared := fun _ _ h => by cases h; exact List.mem_singleton_self _
     handler := fun _ _ => pure (.ok NoBody.mk) },
   fun _ _ => Except.ok NoBody.mk, fun _ => Envelope.plain, .declared [], fun _ _ _ h => by cases h⟩

/-- **The counter answers the READ's refusal**: on `screenedRoute`, with no
`x-key`, the screen-after-reads order answers `400` — not the screen's `403`.
The defect the order has, as an answer, not only as a trace. -/
theorem screenAfterReads_answers_read :
    prepareBy screenAfterReads screenedRoute () {} = .error (Refusal.badRequest "x-key").api := by
  rfl

/-- **Screening after the required reads is rejected**: on `screenedRoute`, the
required reads are evaluated before the screen. -/
theorem screenAfterReads_violates : ¬ ScreenFirst screenAfterReads := by
  intro h
  obtain ⟨hc, _⟩ := h screenedRoute () {} _ rfl
  simp [consulted, screenAfterReads] at hc

/-- **The spec, bundled.** Its `impl` is `checks` — what `prepare` runs — and
its `counter` the order that screens after the required reads. Mutation-
checked: moving `.screen` after `.requiredReads` in `checks` breaks
`checks_screenFirst` (S1 in `tool/mutations.sh`). -/
def screenFirstSpec : Formality.Spec (List Check) where
  prop := ScreenFirst
  impl := checks
  satisfies := checks_screenFirst
  counter := screenAfterReads
  rejects := screenAfterReads_violates

/-! ### At the pure host -/

/-- **A screened request, at the pure host: the screen's refusal answers it,
dated at the one reading; its body is not read and no handler is called** —
whatever the script's body, environment and handlers. The verdict is the
screen's on the request's head (`RawRequest.headContext`), which is the head's
query and field lines alone (`RawRequest.headContext_eq`). -/
theorem model_screened (s : Script Env) (app : App Env) (head : RequestHead) (r : AnyRoute Env)
    (f : Refusal) (h : plan app head = .route r)
    (hs : r.screen (({ query := head.query, fieldLines := head.fieldLines } : RawRequest).headContext
      r.reads) = some f) :
    (simulate s app head).1 =
      .ok (routedResponse s.time (errorResult (withReturn (f.pick r.kind) r.method head.target)))
    ∧ Obs.body ∉ (simulate s app head).2
    ∧ Obs.invoke ∉ (simulate s app head).2
    ∧ clockReadings (simulate s app head).2 = 1 := by
  have hs' : r.screen ((s.head head).headContext r.reads) = some f := by
    rw [RawRequest.headContext_congr r.reads (req := s.head head)
      (req' := { query := head.query, fieldLines := head.fieldLines }) rfl rfl]
    exact hs
  exact model_refused s app head r _ h (by simp [AnyRoute.admit, AnyRoute.Check.run, hs']; rfl)

/-! ## The way back, as a `Formality.Spec`

The property is over the rewrite the dispatcher applies to every refusal
(`answerRoute`: `errorResult (withReturn e r.method head.target)`): a refusal of
a method a `GET` does not repeat leaves unchanged. The counter is the rewrite
as it was until 2026-11-11 — `next=` for whatever method was refused — which
sent a signed-out `POST /conversations` to `/login?next=%2Fconversations`, and
the browser, signed in, to that path's `405`. -/

/-- The rewrite before: the method is ignored. -/
def withReturnAnyMethod (e : HttpErrorResponse) (_ : Method) (target : String) : HttpErrorResponse :=
  if e.returnHere then
    match e.location.bind Url.LocalPath.parse?, Url.LocalPath.parse? target with
    | some loc, some t => { e with location := some (loc.addParam "next" (by decide) t.value).value }
    | _, _ => e
  else e

/-- **A way back only for a request its `GET` repeats.** -/
def ReturnsOnlyByGet (f : HttpErrorResponse → Method → String → HttpErrorResponse) : Prop :=
  ∀ e m target, m.returnable = false → f e m target = e

/-- A sign-in refusal, as `Ndugueo.Credential`'s `signIn` builds one. -/
def signInSample : HttpErrorResponse :=
  { status := .seeOther, body := .null, location := some "/login", returnHere := true }

theorem anyMethod_post_location :
    (withReturnAnyMethod signInSample .post "/conversations").location
      = some "/login?next=%2Fconversations" := by
  simp only [withReturnAnyMethod, signInSample, Option.bind,
    Url.LocalPath.parse?_of_isLocalPath (s := "/login") (by decide),
    Url.LocalPath.parse?_of_isLocalPath (s := "/conversations") (by decide),
    Url.LocalPath.addParam_value, Url.percentEncodeStr_eq]
  decide

theorem anyMethodIsRejected : ¬ ReturnsOnlyByGet withReturnAnyMethod := by
  intro h
  have := congrArg HttpErrorResponse.location (h signInSample .post "/conversations" rfl)
  rw [anyMethod_post_location] at this
  exact absurd this (by decide)

/-- **`withReturn_safe_only`, with teeth.** -/
def withReturnSpec : Formality.Spec (HttpErrorResponse → Method → String → HttpErrorResponse) where
  prop := ReturnsOnlyByGet
  impl := withReturn
  satisfies := fun e m target h => withReturn_safe_only e m target h
  counter := withReturnAnyMethod
  rejects := anyMethodIsRejected

/-- And the way back is still there for a `GET`: the same refusal of
`GET /inbox` goes to `/login?next=%2Finbox` (the property is not satisfied by
dropping `next` altogether). -/
theorem withReturn_get_location :
    (withReturn signInSample .get "/inbox").location = some "/login?next=%2Finbox" := by
  simp only [withReturn, signInSample, Option.bind,
    Url.LocalPath.parse?_of_isLocalPath (s := "/login") (by decide),
    Url.LocalPath.parse?_of_isLocalPath (s := "/inbox") (by decide),
    Url.LocalPath.addParam_value, Url.percentEncodeStr_eq]
  decide


/-! ## The body after the guard, as a `Formality.Spec` (the body-after-the-guard rule)

The rule (2026-11-13): **an unauthorised request is refused before any body byte is
read**, on Workers and natively — one theorem for both. The property is stated
over the routed branch of the dispatcher (`routed`, what `respond` runs for a
route plan, at every host: `respond_route`), observed at the pure host, whose
`body` operation writes `Obs.body` into the trace: whenever the route's head
checks — screen, required reads, guard — refuse, the trace holds no body read.
It is a statement about what the dispatcher DOES (an operation it asks its host
for), not about a helper: a dispatcher that read the body first answers the same
refusal, and is told apart only by the trace. Both hosts are instances: the
native `handleAdmitted` and the Worker's `serveW` are `respond` at their hosts
by definition, so the equation underneath (`answerRoute_refused`, over
`AnyRoute.runStaged_refused`) holds of each — `host.body` does not occur in it.

The counter is the dispatcher as it was until 2026-11-13: read the body, then
run the same pipeline over it (`routedBodyFirst`). Plausible — it is what ran,
and the guard sees the same context either way. -/

/-- The routed branch of a dispatcher, over the pure host. -/
abbrev Routed : Type 1 :=
  Host Unit Sim WireResponse → RequestHead → Target → AnyRoute Unit → Sim WireResponse

/-- **The property**: for every script, head and route, a request the route's
head checks refuse is answered without the body being read. -/
def RefusesBeforeBody (routedBy : Routed) : Prop :=
  ∀ (s : Script Unit) (head : RequestHead) (target : Target) (r : AnyRoute Unit)
    (e : HttpErrorResponse), r.admit s.env (s.head head) = .error e →
    Obs.body ∉ ((routedBy (modelHost s) head target r).run.run []).2

/-- **The dispatcher's routed branch has it**, at the pure host — and with it
the refusal is the head checks' own, dated at the one reading, and no handler
is called (`model_refused`, the same statement through `respond`). -/
theorem routed_refusesBeforeBody (s : Script Env) (head : RequestHead) (target : Target)
    (r : AnyRoute Env) (e : HttpErrorResponse) (ha : r.admit s.env (s.head head) = .error e) :
    Obs.body ∉ ((routed (modelHost s) head target r).run.run []).2
    ∧ Obs.invoke ∉ ((routed (modelHost s) head target r).run.run []).2 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .error e := ha
  simp only [routed, modelHost, bind_assoc, pure_bind, run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_refused _ _ _ _ _ _ e ha', bind_assoc, pure_bind]
  simp only [run_ite, run_note_bind, run_pure, run_tryCatch]
  by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
  by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
    = true <;>
  simp [h1, h2]

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **The routed branch until 2026-11-13, kept as the counter**: the body read
first, then the same pipeline over the body already in hand. -/
def routedBodyFirst (host : Host Env m R) (head : RequestHead) (target : Target)
    (r : AnyRoute Env) : m R := do
  let b ← host.body
  host.mark .body
  routed { host with body := pure b } head target r

/-- **The counter reads the body of a request its guard refuses** — of every
request, before anything else. -/
theorem routedBodyFirst_reads (s : Script Env) (head : RequestHead) (target : Target)
    (r : AnyRoute Env) (e : HttpErrorResponse) (ha : r.admit s.env (s.head head) = .error e) :
    Obs.body ∈ ((routedBodyFirst (modelHost s) head target r).run.run []).2 := by
  have ha' : r.admit s.env (RawRequest.stamp s.time
      { query := head.query, fieldLines := head.fieldLines }) = .error e := ha
  simp only [routedBodyFirst, routed, modelHost, bind_assoc, pure_bind, run_note_bind]
  simp only [answerRoute, AnyRoute.runStaged_refused _ _ _ _ _ _ e ha', bind_assoc, pure_bind]
  simp only [run_ite, run_note_bind, run_pure, run_tryCatch]
  by_cases h1 : (cookieRejections (head.fieldLines cookieFieldName)).isEmpty = true <;>
  by_cases h2 : (untypedFieldNames (errorResult (withReturn e r.method head.target)).envelope).isEmpty
    = true <;>
  simp [h1, h2]

/-- `refusingRoute`'s guard refuses every request, whatever its head. -/
theorem refusingRoute_admit (req : RawRequest) :
    ∃ e, refusingRoute.admit () req = .error e := ⟨_, rfl⟩

/-- **`guardBeforeBodySpec t`: refused before any body byte is read, with teeth**
— for each reading `t` (the dispatcher's own `RequestTime`; this module mints
none, so the `Spec` is stated for each, as `answersDatedSpec` is). The
implementation is `routed`, what `respond` runs for a route at every host; the
counter is the routed branch that read the body first, rejected on
`refusingRoute` (a `GET` whose guard answers `401`): its trace reads the body. -/
def guardBeforeBodySpec (t : RequestTime) : Formality.Spec Routed where
  prop := RefusesBeforeBody
  impl := fun host head target r => routed host head target r
  satisfies := fun s head target r e ha => (routed_refusesBeforeBody s head target r e ha).1
  counter := fun host head target r => routedBodyFirst host head target r
  rejects := by
    intro h
    obtain ⟨e, he⟩ := refusingRoute_admit ((scriptAt t).head unsupportedHead)
    exact h (scriptAt t) unsupportedHead .notFound refusingRoute e he
      (routedBodyFirst_reads (scriptAt t) unsupportedHead .notFound refusingRoute e he)

end Ndugueo.PipelineTheory
