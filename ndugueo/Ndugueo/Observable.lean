-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Event
import all Ndugueo.Diagnostics
import all Ndugueo.Error
import all Ndugueo.Event
import all Ndugueo.OpenApi
import all Ndugueo.Origin
import all Ndugueo.Reads
import all Ndugueo.Ready
import all Ndugueo.Route
import all Ndugueo.Schema
import all Ndugueo.SecurityHeaders
import all Ndugueo.Stream
import all Init.Prelude
import all Std.Async.Basic
import all Std.Async.ContextAsync
import all Init.Control.Except
import all Init.Control.Basic
import all Init.Core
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
# What a route can be seen to do — the observable boundary

A conformance claim about an application ("it never redirects off-site", "every
redirect to an identity provider carries PKCE") has to be a claim about what the
application **sends**. A claim about which helpers it calls is the trap the
project names — *you cannot prove that a function is called* — because an
application
that bypasses the helper produces the same type and the claim cannot see it.

So this module names the boundary. A route's handler is `IO` and opaque to the
logic, but it is not the whole route: everything a response can carry passes
through one of four **pure** components, and the dispatcher composes them in a
fixed way that `run_factors` pins.

| component | what it decides | quantified over |
|---|---|---|
| `envelopeOf` | a success's status, `Location`, cookies, headers | **every** output the handler could return |
| a declared required read's `Refusal` | the answer when a credential is absent | every read the route declares |
| `provide` | the guard's refusal | every environment and request |
| `ApiErrorLike.toHttpErrorResponse` | a handler error's response | every error value |

Quantifying the success case over *every* `Out` is the move that makes this
work: the handler may be any `IO` program, but it can only return an `Out`, so a
property of `envelopeOf` over all outputs is a property of every response the
route sends — whatever the handler does. The handler's freedom is bounded by
its **output type**, and that is where a library hands an application its
guarantees: an output type that cannot hold an off-site URL produces no
off-site redirect, by the type and not by the handler's good behaviour.

## What is pinned and what is stated

`run_factors` is a theorem about the dispatcher **as a program**: `run` is
`prepare`, then the handler, then `finish`, and nothing else touches the
response. Mutate `run` to build its success envelope any other way and the
theorem fails; it is `rfl`-shaped exactly so that it cannot be satisfied by an
implementation that merely agrees on some inputs.

What it cannot say is that the bytes `Std.Http` writes are the `RouteResult`
`run` returned — `handle` (`NdugueoNative.Server`) applies `applyEnvelope`, which can
only *drop* an unsafe `Location` (`Ndugueo.Theory`'s `redirectChecked` family),
never add one. That last hop is the server, and it is stated rather than proved
here.
-/

open Std.Async Std.Http Std

open Rfc8259 (jsonText)

universe v

namespace Ndugueo

namespace AnyRoute

variable {Env : Type}

/-! ## The checks before the handler, as a value

Before a handler runs, four pure checks decide whether it may: the route's
screen (`Route.screen`) lets the request's head through, the reads the route
declared `required` are present, the guard (`provide`) admits the request, and
the input decodes. **Their order is a security property** — the screen first,
so that a refusal needing no secret (a cross-origin `Origin`) is the answer
whatever credential the request carries or lacks, and no guard (which may
verify a token or ask an authorization server) runs for it; the
guard before the decoder, so that an unauthenticated request never reaches the
JSON or form parser: parsing attacker-controlled bytes is work done for someone
who has not been identified, and a parse error would tell a caller with no
business knowing whether its payload was well-formed. And the required reads
before the guard, so that what the OpenAPI document claims (`required`,
`security`) does not wait on a guard (`Ndugueo.Theory.run_refuses_required_absent`).

Until 2026-11-11 that order was the nesting of three `match`es in `prepare`,
and a theorem could only be stated about the function. Now it is **data**,
`checks`, and `prepare` is `prepareBy checks`: the list is what runs. A
reordering is a different value, which `Ndugueo.PipelineTheory.checkOrderSpec`
rejects (its `counter` decodes before the guard), and `screenFirstSpec`
(its `counter` screens after the required reads). -/

/-- **One check `prepare` makes before the handler.** -/
inductive Check where
  /-- The route's screen (`Route.screen`) lets the head through; the refusal
  is the SCREEN's. Reads `RawRequest.headContext` only: no body, no clock, no
  environment. -/
  | screen
  /-- Every read the route declared `required` is present
  (`RequestContext.missingRequired`); the refusal is the READ's. -/
  | requiredReads
  /-- The guard: `provide` builds the handler's `Deps`, or refuses. -/
  | guard
  /-- The typed input decodes (`decodeInput`): from the query for a bodyless
  method, from the body as the route's `bodyFormat` says otherwise. -/
  | decode
  deriving DecidableEq, Repr

/-- **The order the dispatcher checks in** — the value `prepare` runs. -/
def checks : List Check := [.screen, .requiredReads, .guard, .decode]

/-- What a check hands on when it passes: the guard its `Deps`, the decoder the
typed input, the screen and the required-read check nothing but their
passing. -/
@[reducible] def Check.Yield (route : AnyRoute Env) : Check → Type
  | .screen => Unit
  | .requiredReads => Unit
  | .guard => route.Deps
  | .decode => route.In

/-- **One check, run**: its refusal, in the form the route's output type calls
for (`Refusal.pick route.kind`), or what it hands on. Each check reads only the
route, the environment and the request — never another check's result — so
any order of them is a well-typed pipeline, and the order is the only thing
that distinguishes two. -/
def Check.run (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    (c : Check) → Except HttpErrorResponse (c.Yield route)
  | .screen =>
      match route.screen (req.headContext route.reads) with
      | some f => .error (f.pick route.kind)
      | none => .ok ()
  | .requiredReads =>
      match (req.guardContext route.reads).missingRequired route.kind with
      | some e => .error e
      | none => .ok ()
  | .guard =>
      match route.provide env (req.guardContext route.reads) with
      | .error f => .error (f.pick route.kind)
      | .ok deps => .ok deps
  | .decode =>
      match @decodeInput route.In route.instIn route.method route.bodyFormat route.formTyped req with
      | .error e => .error (ApiErrorLike.toHttpErrorResponse e)
      | .ok input => .ok input

/-- What the checks run so far have handed on. -/
structure Passed (route : AnyRoute Env) where
  screened : Bool := false
  reads : Bool := false
  deps : Option route.Deps := none
  input : Option route.In := none

/-- Record what a passing check handed on. -/
def Passed.record {route : AnyRoute Env} (p : Passed route) :
    (c : Check) → c.Yield route → Passed route
  | .screen, _ => { p with screened := true }
  | .requiredReads, _ => { p with reads := true }
  | .guard, deps => { p with deps := some deps }
  | .decode, input => { p with input := some input }

/-- **The refusal of an order that leaves a check out**: `500`. Not reachable
from `checks`, which makes all four (`prepare_eq`); it is what makes an order
that omits the guard — or the screen — *fail closed* — no `Deps`, so no handler — instead of
running the handler unguarded. -/
def incompleteChecks : HttpErrorResponse :=
  { status := .internalServerError
  , body := strObj [("status", "internal")] }

/-- **Run the checks in `order`**, stopping at the first refusal (`Except`'s
bind calls no later check after an `.error`), and hand the handler what they
built — only if every check ran and passed. -/
def prepareBy (order : List Check) (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    Except HttpErrorResponse (route.Deps × route.In × RequestContext route.reads) := do
  let p ← order.foldlM (fun (p : Passed route) c => p.record c <$> c.run route env req) {}
  match p.screened, p.reads, p.deps, p.input with
  | true, true, some deps, some input => pure (deps, input, req.context route.reads)
  | _, _, _, _ => throw incompleteChecks

/-- What a fold of the checks records, it ran: a flag the fold leaves set was
set at the start or by the check of that name. -/
theorem foldlM_records (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    ∀ (order : List Check) (p p' : Passed route),
    order.foldlM (fun (p : Passed route) c => p.record c <$> c.run route env req) p = .ok p' →
      (p'.screened = true → p.screened = true ∨ Check.screen ∈ order)
      ∧ (p'.reads = true → p.reads = true ∨ Check.requiredReads ∈ order)
      ∧ (p'.deps.isSome = true → p.deps.isSome = true ∨ Check.guard ∈ order)
      ∧ (p'.input.isSome = true → p.input.isSome = true ∨ Check.decode ∈ order)
  | [], p, p', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨Or.inl, Or.inl, Or.inl, Or.inl⟩
  | c :: cs, p, p', h => by
    simp only [List.foldlM_cons] at h
    cases hc : c.run route env req with
    | error e => rw [hc] at h; cases h
    | ok y =>
      rw [hc] at h
      obtain ⟨h1, h2, h3, h4⟩ := foldlM_records route env req cs _ p' h
      refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
      · rcases h1 hp with h | h <;> cases c <;> simp_all [Passed.record]
      · rcases h2 hp with h | h <;> cases c <;> simp_all [Passed.record]
      · rcases h3 hp with h | h <;> cases c <;> simp_all [Passed.record]
      · rcases h4 hp with h | h <;> cases c <;> simp_all [Passed.record]

/-- **An order admits a request only if it contains every check**: the
fail-closed property, as a theorem. An order that leaves out the screen, the
required reads, the guard or the decoder builds no `Deps` and no input for any
request, so it runs no handler — rather than running one unscreened or
unguarded. -/
theorem prepareBy_complete (order : List Check) (route : AnyRoute Env) (env : Env)
    (req : RawRequest) {x : route.Deps × route.In × RequestContext route.reads}
    (h : prepareBy order route env req = .ok x) :
    Check.screen ∈ order ∧ Check.requiredReads ∈ order ∧ Check.guard ∈ order
      ∧ Check.decode ∈ order := by
  unfold prepareBy at h
  cases hf : order.foldlM (fun (p : Passed route) c => p.record c <$> c.run route env req) {} with
  | error e => rw [hf] at h; cases h
  | ok p =>
    rw [hf] at h
    obtain ⟨h1, h2, h3, h4⟩ := foldlM_records route env req order {} p hf
    simp only [bind, Except.bind] at h
    rcases p with ⟨_ | _, _ | _, _ | deps, _ | input⟩ <;> simp at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h1 rfl
    · simpa using h2 rfl
    · simpa using h3 rfl
    · simpa using h4 rfl

/-- **The checks an order actually runs** for a request: each in turn, up to and
including the first that refuses. What `prepareBy` evaluates — `Except`'s bind
does not call the rest of the fold after an `.error` — and so what the
ordering properties (`Ndugueo.PipelineTheory.GuardBeforeParse`) are stated
over. -/
def consulted (order : List Check) (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    List Check :=
  match order with
  | [] => []
  | c :: cs => c :: match c.run route env req with
    | .error _ => []
    | .ok _ => consulted cs route env req

/-- Everything `run` does before the handler: screen the head, capture the
declared reads, refuse a missing required one, run the guard, decode the input — **the checks
in the order `checks` says** (`prepareBy`). `.error` is a response sent without
the handler ever running. -/
def prepare (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    Except HttpErrorResponse (route.Deps × route.In × RequestContext route.reads) :=
  prepareBy checks route env req

/-- **`prepare`, unfolded: the four checks, nested, in `checks`' order.** The
form `run` is written in (`run_factors`) and the dispatcher theorems reason
over. Reordering `checks` breaks it: the nesting fixes which refusal a request
failing two checks receives. -/
theorem prepare_eq (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    route.prepare env req =
      match route.screen (req.headContext route.reads) with
      | some f => .error (f.pick route.kind)
      | none =>
      match (req.guardContext route.reads).missingRequired route.kind with
      | some e => .error e
      | none =>
      match route.provide env (req.guardContext route.reads) with
      | .error f => .error (f.pick route.kind)
      | .ok deps =>
      match @decodeInput route.In route.instIn route.method route.bodyFormat route.formTyped req with
      | .error e => .error (ApiErrorLike.toHttpErrorResponse e)
      | .ok input => .ok (deps, input, req.context route.reads) := by
  simp only [prepare, prepareBy, checks, List.foldlM_cons, List.foldlM_nil]
  cases hs : route.screen (req.headContext route.reads) with
  | some f => simp [Check.run, hs]; rfl
  | none =>
  cases hm : (req.guardContext route.reads).missingRequired route.kind with
  | some e => simp [Check.run, hs, hm]; rfl
  | none =>
    cases hp : route.provide env (req.guardContext route.reads) with
    | error f => simp [Check.run, hs, hm, hp]; rfl
    | ok deps =>
      cases hd : @decodeInput route.In route.instIn route.method route.bodyFormat route.formTyped req with
      | error e => simp [Check.run, hs, hm, hp, hd]; rfl
      | ok input => simp [Check.run, hs, hm, hp, hd, Passed.record]; rfl

/-- `prepare_eq` for a route in constructor form, as the dispatcher theorems
meet it after `cases route`. -/
theorem prepare_mk {Deps In Out Err : Type} (iIn : ApiType In) (iOut : ApiType Out)
    (iErr : ApiErrorLike Err) (kind : Kind) (r : @Route Deps In Out Err iIn iOut iErr)
    (provide : Env → RequestContext r.reads → Except Refusal Deps) (envOf : Out → Envelope)
    (gr : RefusalDecl) (gd : ∀ env ctx f, provide env ctx = .error f → gr.Admits f.shape)
    (env : Env) (req : RawRequest) :
    prepare ⟨Deps, In, Out, Err, iIn, iOut, iErr, kind, r, provide, envOf, gr, gd⟩ env req =
      match r.screen (req.headContext r.reads) with
      | some f => .error (f.pick kind)
      | none =>
      match (req.guardContext r.reads).missingRequired kind with
      | some e => .error e
      | none =>
      match provide env (req.guardContext r.reads) with
      | .error f => .error (f.pick kind)
      | .ok deps =>
      match decodeInput In r.method r.bodyFormat r.formTyped req with
      | .error e => .error (ApiErrorLike.toHttpErrorResponse e)
      | .ok input => .ok (deps, input, req.context r.reads) := by
  simp only [prepare, prepareBy, checks, List.foldlM_cons, List.foldlM_nil]
  cases hs : r.screen (req.headContext r.reads) with
  | some f => simp [Check.run, hs, AnyRoute.reads, AnyRoute.screen]; rfl
  | none =>
  cases hm : (req.guardContext r.reads).missingRequired kind with
  | some e => simp [Check.run, hs, hm, AnyRoute.reads, AnyRoute.screen]; rfl
  | none =>
    cases hp : provide env (req.guardContext r.reads) with
    | error f => simp [Check.run, hs, hm, hp, AnyRoute.reads, AnyRoute.screen]; rfl
    | ok deps =>
      cases hd : decodeInput In r.method r.bodyFormat r.formTyped req with
      | error e => simp [Check.run, hs, hm, hp, hd, AnyRoute.reads, AnyRoute.screen, AnyRoute.method,
          AnyRoute.bodyFormat]; rfl
      | ok input =>
        simp [Check.run, hs, hm, hp, hd, Passed.record, AnyRoute.reads, AnyRoute.screen,
          AnyRoute.method, AnyRoute.bodyFormat]; rfl

/-! ### The checks before the body, and the decoder after it

The body-after-the-guard rule (2026-11-13): **an unauthorised request is refused before
any body byte is read**, on every host. So the four checks split at the body:
the HEAD checks — the screen, the required reads, the guard — read the head and
the reading of the clocks only (`RawRequest.headContext`,
`RawRequest.guardContext`), and the decoder reads the body. `admit` is the
first three, `decode` the fourth; `prepare` is `admit` then `decode`
(`prepare_eq_admit`), and the dispatcher runs them with the body read between
(`runStaged`). -/

/-- **The checks that run before the body is read**: every check but the
decoder, in `checks`' order. -/
def headChecks : List Check := [.screen, .requiredReads, .guard]

/-- `checks` is the head checks, then the decoder. -/
theorem checks_eq_head : checks = headChecks ++ [.decode] := rfl

/-- **The head checks, run**: the screen, the required reads and the guard, in
that order — the guard's `Deps`, or the first refusal. -/
def admit (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    Except HttpErrorResponse route.Deps := do
  let _ ← Check.run route env req .screen
  let _ ← Check.run route env req .requiredReads
  Check.run route env req .guard

/-- **The decoder, run** on a request whose body has been read. -/
def decode (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    Except HttpErrorResponse route.In :=
  Check.run route env req .decode

/-- **A head check reads no body**: two requests that agree on their query,
field lines and reading get the same verdict from each of them, whatever
their bodies. -/
theorem Check.run_head_congr (route : AnyRoute Env) (env : Env) {req req' : RawRequest}
    (hq : req.query = req'.query) (hf : req.fieldLines = req'.fieldLines)
    (ht : req.time = req'.time) {c : Check} (hc : c ∈ headChecks) :
    Check.run route env req c = Check.run route env req' c := by
  have hh := RawRequest.headContext_congr route.reads hq hf
  have hg := RawRequest.guardContext_congr route.reads hq hf ht
  simp only [headChecks, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp only [Check.run, hh, hg]

/-- **`admit` reads no body.** -/
theorem admit_congr (route : AnyRoute Env) (env : Env) {req req' : RawRequest}
    (hq : req.query = req'.query) (hf : req.fieldLines = req'.fieldLines)
    (ht : req.time = req'.time) : route.admit env req = route.admit env req' := by
  unfold admit
  rw [Check.run_head_congr route env hq hf ht (c := .screen) (by decide),
    Check.run_head_congr route env hq hf ht (c := .requiredReads) (by decide),
    Check.run_head_congr route env hq hf ht (c := .guard) (by decide)]

/-- **…in particular, not of the body it is given**: `admit` of a request is
`admit` of the same request with any other body. -/
theorem admit_body (route : AnyRoute Env) (env : Env) (req : RawRequest) (b : String) :
    route.admit env { req with body := b } = route.admit env req :=
  admit_congr route env rfl rfl rfl

/-- **`prepare` is `admit`, then `decode`**: the head checks' `Deps`, then the
input, and the handler's context (with the body). -/
theorem prepare_eq_admit (route : AnyRoute Env) (env : Env) (req : RawRequest) :
    route.prepare env req =
      match route.admit env req with
      | .error e => .error e
      | .ok deps =>
        match route.decode env req with
        | .error e => .error e
        | .ok input => .ok (deps, input, req.context route.reads) := by
  simp only [prepare, prepareBy, checks, List.foldlM_cons, List.foldlM_nil, admit, decode]
  cases hs : Check.run route env req .screen with
  | error e => simp; rfl
  | ok u =>
  cases hm : Check.run route env req .requiredReads with
  | error e => simp; rfl
  | ok v =>
  cases hp : Check.run route env req .guard with
  | error e => simp; rfl
  | ok deps =>
  cases hd : Check.run route env req .decode with
  | error e => simp; rfl
  | ok input => simp [Passed.record]; rfl

/-! ### The screen: first, alone, on the head

`Route.screen` is the first of the checks. Three facts make it a
*pre-authentication* screen rather than one more guard, each stated over
`prepare` — what the dispatcher runs — and not over the screen:

* `prepare_screened` — a request the screen refuses is answered with the
  screen's refusal, for every environment, provider, required read and body:
  nothing after the screen can change the answer.
* `consulted_screened` — and no other check is evaluated for it: not the
  required reads, not the guard (which may verify a token or ask an
  authorization server), not the decoder.
* `Check.run_screen_congr` — the screen's verdict is a function of the query
  and the field lines alone: not of the body, the reading of the clocks, or
  the environment. -/

/-- **A screened request is answered with the screen's refusal**, whatever the
environment, the guard, the required reads and the body. -/
theorem prepare_screened (route : AnyRoute Env) (env : Env) (req : RawRequest) (f : Refusal)
    (h : route.screen (req.headContext route.reads) = some f) :
    route.prepare env req = .error (f.pick route.kind) := by
  rw [prepare_eq, h]

/-- **…and the screen is the only check evaluated for it.** -/
theorem consulted_screened (route : AnyRoute Env) (env : Env) (req : RawRequest) (f : Refusal)
    (h : route.screen (req.headContext route.reads) = some f) :
    consulted checks route env req = [.screen] := by
  simp [consulted, checks, Check.run, h]

/-- **The screen reads the head and nothing else**: two requests that agree on
their query and field lines get the same verdict, in any two environments —
whatever their bodies and readings of the clocks. -/
theorem Check.run_screen_congr (route : AnyRoute Env) (env env' : Env) {req req' : RawRequest}
    (hq : req.query = req'.query) (hf : req.fieldLines = req'.fieldLines) :
    Check.run route env req .screen = Check.run route env' req' .screen := by
  simp only [Check.run, RawRequest.headContext_congr route.reads hq hf]

/-- The handler call — the one effectful step, and the only one. For a route
whose handler is a program, the program interpreted with the app's
capabilities (`Route.runProgram`: the read ones only, on a safe method); for a
legacy route, its ambient handler. -/
def invoke (route : AnyRoute Env) (caps : Effect.Caps) (deps : route.Deps) (input : route.In)
    (ctx : RequestContext route.reads) : ContextAsync (Except route.Err route.Out) :=
  match route with
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ =>
    match r.program with
    | some p => r.runProgram caps.handlers (p deps input ctx)
    | none =>
      match r.handlerWithCtx with
      | some h => h deps input ctx
      | none => r.handler deps input

/-- **A program route's handler is its program, interpreted**: the ambient
`handler`/`handlerWithCtx` are not consulted, whatever they are — which is
what makes `Route.noAmbient` unreachable. -/
theorem invoke_program {Deps In Out Err : Type} [i : ApiType In] [o : ApiType Out]
    [e : ApiErrorLike Err] (kind : Kind) (r : Route Deps In Out Err)
    (provide : Env → RequestContext r.reads → Except Refusal Deps) (envOf : Out → Envelope)
    (gr : RefusalDecl) (gd : ∀ env ctx f, provide env ctx = .error f → gr.Admits f.shape)
    (p : Deps → In → RequestContext r.reads → Effect.Program r.footprint (Except Err Out))
    (hp : r.program = some p) (caps : Effect.Caps) (deps : Deps) (input : In)
    (ctx : RequestContext r.reads) :
    invoke ⟨Deps, In, Out, Err, i, o, e, kind, r, provide, envOf, gr, gd⟩ caps deps input ctx
      = r.runProgram caps.handlers (p deps input ctx) := by
  simp only [invoke, hp]

/-- Everything `run` does after the handler: a pure function of its outcome. -/
def finish (route : AnyRoute Env) (outcome : Except route.Err route.Out) :
    Except HttpErrorResponse RouteResult :=
  match route with
  | ⟨_, _, _, _, _, _, _, _, _, _, envOf, _, _⟩ =>
    match outcome with
    | .error e => .error (ApiErrorLike.toHttpErrorResponse e)
    | .ok out => .ok { body := jsonText (Json.encode out), envelope := envOf out }

/-- **The dispatcher is `prepare`, the handler, `finish` — and nothing else.**

Every response `run` can produce is either an error `prepare` returned (sent
without the handler running) or `finish` applied to the handler's outcome.
Because `finish` is pure, a property of `finish` over every outcome is a
property of every response this route sends after its handler runs, whatever
that handler is.

The mutation this is checked against: building the success envelope in `run`
as anything but `envOf out` (`Envelope.plain`, say, or an envelope with an
extra `Location`). The proof is a definitional unfolding, so any such change
breaks it rather than slipping past a test that happened not to look. -/
theorem run_factors (route : AnyRoute Env) (env : Env) (caps : Effect.Caps) (req : RawRequest) :
    route.run env caps req =
      match route.prepare env req with
      | .error e => pure (.error e)
      | .ok (deps, input, ctx) =>
          route.invoke caps deps input ctx >>= fun o => pure (route.finish o) := by
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
    simp only [run, prepare_mk]
    cases r.screen (req.headContext r.reads) with
    | some f => rfl
    | none =>
    simp only
    cases RequestContext.missingRequired kind (req.guardContext r.reads) with
    | some e => rfl
    | none =>
      simp only
      cases provide env (req.guardContext r.reads) with
      | error f => rfl
      | ok deps =>
        simp only
        cases decodeInput In r.method r.bodyFormat r.formTyped req with
        | error e => rfl
        | ok input =>
          simp only [invoke, finish]
          cases r.program with
          | some p =>
            refine congrArg (fun k => r.runProgram caps.handlers (p deps input _) >>= k) ?_
            funext o; cases o <;> rfl
          | none =>
            cases r.handlerWithCtx with
            | some h =>
              refine congrArg (fun k => h deps input _ >>= k) ?_
              funext o; cases o <;> rfl
            | none =>
              refine congrArg (fun k => r.handler deps input >>= k) ?_
              funext o; cases o <;> rfl

/-! ## The dispatcher, with its seams observable

`runProbed` is `run` in its factored form (`run_factors`) with a `probe` called
at each seam — the end of `prepare`, of the handler, of `finish`. The server
dispatches through it with a probe that stamps a monotonic clock
(`Ndugueo.handle`, ndugueo-native), so the phase timings in a request event are taken
around the REAL dispatcher, not around a helper beside it.

`runProbed_noop` is what makes that a claim rather than a hope: with the probe
erased, `runProbed` IS `run` — so every theorem about `run`'s output
(`run_refuses_before_handler`, `provideOk`, `locationsSatisfy_sound`) is a
theorem about what the timed dispatcher does between its probes. A `runProbed`
that skipped the guard, decoded the body first, or built its envelope another
way breaks this equation. (Mutation-checked: dropping the `prepare` error branch
in favour of always invoking fails the proof.)

What it cannot say, honestly: that the probe's EFFECTS are only clock reads. A
probe is any `ContextAsync Unit`; the server passes one that stamps an
`IO.Ref`. That is the code shape, not a theorem. -/

/-- **The dispatcher's route core, in any monad**: `prepare`, then — only if it
admits — `invoke` and `finish`, with `probe p` at the end of each phase `p`.
The host supplies the monad, the probe and the handler call
(`Ndugueo.Dispatch.Host`); the order is this definition's, for every host
(`runVia_refused`: a refusal calls no `invoke` at all). -/
def runVia {m : Type → Type v} [Monad m] (probe : Phase → m Unit) (route : AnyRoute Env)
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) : m (Except HttpErrorResponse RouteResult) :=
  match route.prepare env req with
  | .error e => do probe .prepare; pure (.error e)
  | .ok (deps, input, ctx) => do
      probe .prepare
      let o ← invoke deps input ctx
      probe .handler
      let r := route.finish o
      probe .finish
      pure r

/-- **A refused request calls no handler, at every host**: when `prepare`
refuses, `runVia` is the probe and the refusal — `invoke` does not occur in
the term. Monad-generic, so the native server (`ContextAsync`) and the pure
model (`Ndugueo.PipelineTheory`) both inherit it. -/
theorem runVia_refused {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env)
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (e : HttpErrorResponse) (h : route.prepare env req = .error e) :
    route.runVia probe invoke env req = (do probe .prepare; pure (.error e)) := by
  unfold runVia; rw [h]

/-- **An admitted request calls the handler once, with what `prepare` built**,
then `finish`, at every host. -/
theorem runVia_admitted {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env)
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (deps : route.Deps) (input : route.In)
    (ctx : RequestContext route.reads) (h : route.prepare env req = .ok (deps, input, ctx)) :
    route.runVia probe invoke env req =
      (do probe .prepare
          let o ← invoke deps input ctx
          probe .handler
          probe .finish
          pure (route.finish o)) := by
  unfold runVia; rw [h]

/-- **A screened request calls no handler, at every host** (`runVia_refused`). -/
theorem runVia_screened {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env)
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (f : Refusal)
    (h : route.screen (req.headContext route.reads) = some f) :
    route.runVia probe invoke env req = (do probe .prepare; pure (.error (f.pick route.kind))) := by
  unfold runVia; rw [prepare_screened route env req f h]

/-! ### The route core, with the body read between the head checks and the decoder

`runVia` takes a request whose body is already in hand. The dispatcher does not
have one: what it holds before the checks is the head and the reading of the
clocks, and the body is an EFFECT of its host (`Ndugueo.Dispatch.Host.body`) —
on the native host, `Std.Http` pulling the content off the socket; on a Worker,
a crossing whose answer the driver reads from `request.body`. `runStaged` is
the route core over that effect: `admit` first, on the head; the body read only
if it admits; then `decode`, the handler, `finish`.

* `runStaged_refused` — a request the head checks refuse is answered without
  the body effect: `readBody` does not occur in the term. Monad-generic, so at
  every host (the body-after-the-guard rule). The trace form, with the order it
  replaced as its counter, is `Ndugueo.PipelineTheory.guardBeforeBodySpec`.
* `runStaged_inHand` — with the body already in hand, `runStaged` IS `runVia`:
  every theorem stated over `runVia`, `run` and `prepare` is a theorem about
  what the staged core answers once the body is read. -/

/-- **The content a route reads, given how the host reads it**: nothing for a
bodyless method (`GET`, `HEAD`, `DELETE`), whose input is its query
(`decodeInput`) and whose content has no defined semantics (RFC 9110 §9.3.1,
§9.3.2, §9.3.5) — so the host is not asked, and the handler's context carries
none; the host's `readBody` for every other. -/
def contentVia {m : Type → Type v} [Monad m] (route : AnyRoute Env)
    (readBody : m (Except HttpErrorResponse String)) : m (Except HttpErrorResponse String) :=
  if route.method.bodyless then pure (.ok "") else readBody

/-- **The route core, the body read between the head checks and the decoder.**
`readBody` is the host's effect: the content as text, or the refusal of it
(`BodyRefusal.response`), never run for a request the head checks refuse, nor
for a bodyless method (`contentVia`). -/
def runStaged {m : Type → Type v} [Monad m] (probe : Phase → m Unit) (route : AnyRoute Env)
    (readBody : m (Except HttpErrorResponse String))
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) : m (Except HttpErrorResponse RouteResult) :=
  match route.admit env req with
  | .error e => do probe .prepare; pure (.error e)
  | .ok deps => do
      let b ← route.contentVia readBody
      probe .body
      match b with
      | .error e => do probe .prepare; pure (.error e)
      | .ok body =>
        let full : RawRequest := { req with body }
        match route.decode env full with
        | .error e => do probe .prepare; pure (.error e)
        | .ok input => do
            probe .prepare
            let o ← invoke deps input (full.context route.reads)
            probe .handler
            let r := route.finish o
            probe .finish
            pure r

/-- **A request the head checks refuse is answered without reading its body, at
every host**: the probe and the refusal — neither `readBody` nor `invoke`
occurs in the term. -/
theorem runStaged_refused {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env) (readBody : m (Except HttpErrorResponse String))
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (e : HttpErrorResponse) (h : route.admit env req = .error e) :
    route.runStaged probe readBody invoke env req = (do probe .prepare; pure (.error e)) := by
  unfold runStaged; rw [h]

/-- **A screened request is answered without reading its body, at every host.** -/
theorem runStaged_screened {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env) (readBody : m (Except HttpErrorResponse String))
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (f : Refusal)
    (h : route.screen (req.headContext route.reads) = some f) :
    route.runStaged probe readBody invoke env req = (do probe .prepare; pure (.error (f.pick route.kind))) :=
  runStaged_refused probe route readBody invoke env req _ (by simp [admit, Check.run, h]; rfl)

/-- **An admitted request reads its body, then decodes**, at every host. -/
theorem runStaged_admitted {m : Type → Type v} [Monad m] (probe : Phase → m Unit)
    (route : AnyRoute Env) (readBody : m (Except HttpErrorResponse String))
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (deps : route.Deps) (h : route.admit env req = .ok deps) :
    route.runStaged probe readBody invoke env req =
      (do let b ← route.contentVia readBody
          probe .body
          match b with
          | .error e => do probe .prepare; pure (.error e)
          | .ok body =>
            match route.decode env { req with body } with
            | .error e => do probe .prepare; pure (.error e)
            | .ok input => do
                probe .prepare
                let o ← invoke deps input (({ req with body } : RawRequest).context route.reads)
                probe .handler
                probe .finish
                pure (route.finish o)) := by
  unfold runStaged; rw [h]

/-- **With the body in hand, the staged core is the route core**: `runStaged`
given `pure (.ok req.body)` answers what `runVia` answers (the probes erased)
— for a bodyless method, of a request that carries no content (it is not
read: `contentVia`). So `runVia`, `run`, `prepare` and every theorem about
them describe what the dispatcher answers once it has read the body — the
staging changes WHEN the body is read, not what any request is answered. -/
theorem runStaged_inHand {m : Type → Type v} [Monad m] [LawfulMonad m] (route : AnyRoute Env)
    (invoke : route.Deps → route.In → RequestContext route.reads → m (Except route.Err route.Out))
    (env : Env) (req : RawRequest) (hb : route.method.bodyless = true → req.body = "") :
    route.runStaged (fun _ => pure ()) (pure (.ok req.body)) invoke env req
      = route.runVia (fun _ => pure ()) invoke env req := by
  have hc : route.contentVia (pure (.ok req.body) : m (Except HttpErrorResponse String))
      = pure (.ok req.body) := by
    unfold contentVia
    split
    · rename_i h; rw [hb h]
    · rfl
  unfold runStaged runVia
  rw [prepare_eq_admit, hc]
  cases route.admit env req with
  | error e => rfl
  | ok deps =>
    simp only [pure_bind]
    cases route.decode env req with
    | error e => rfl
    | ok input => simp

/-- `run`, with `probe p` called at the end of each phase `p`: `runVia` at
`ContextAsync`, the handler called with the app's capabilities. -/
def runProbed (probe : Phase → ContextAsync Unit) (route : AnyRoute Env) (env : Env)
    (caps : Effect.Caps) (req : RawRequest) : ContextAsync (Except HttpErrorResponse RouteResult) :=
  route.runVia probe (route.invoke caps) env req

-- `runProbed_noop` (with the probe erased, this is `run`) lives in the plain
-- `Ndugueo.ObservablePlain`: its `rfl` unfolds `BaseIO`'s monad instance, whose
-- auxiliary bodies (`instMonadBaseIO._aux_*`) a module cannot see even under
-- `import all Init.System.IO`.

/-! ## The four components, as one predicate -/

/-- **Every `Location` a screen's refusals can carry satisfies `P`**, in the
form a route of `kind` sends them. -/
def ScreenOk {rs : Reads} (kind : Kind) (P : String → Prop)
    (screen : RequestContext rs → Option Refusal) : Prop :=
  ∀ ctx f, screen ctx = some f → ∀ l, (f.pick kind).location = some l → P l

/-- A route with no screen — every route that does not set one — has nothing
to answer with. -/
theorem screenOk_none {rs : Reads} (kind : Kind) (P : String → Prop) :
    ScreenOk (rs := rs) kind P (fun _ => none) := by
  intro _ _ h; cases h

/-- **Every `Location` route `r` can send satisfies `P`** — stated over the
pure components (module header), the screen's refusals among them. `locationsSatisfy_sound` is what makes
this a statement about responses rather than about components. -/
structure LocationsSatisfy (route : AnyRoute Env) (P : String → Prop) : Prop where
  /-- Every output the handler could return. -/
  success : ∀ out l, (route.envelopeOf out).location = some l → P l
  /-- Every required read the route declares, refused in the route's form. -/
  declared : ∀ rd ∈ route.reads, ∀ f, rd.need? = some (.required f) →
    ∀ l, (f.pick route.kind).location = some l → P l
  /-- Every refusal the guard can return, for every environment and request. -/
  guard : ∀ env ctx f, route.provide env ctx = .error f →
    ∀ l, (f.pick route.kind).location = some l → P l
  /-- Every error the handler could return. -/
  handler : ∀ e : route.Err, ∀ l,
    (@ApiErrorLike.toHttpErrorResponse route.Err route.instErr e).location = some l → P l
  /-- Every refusal the screen can return, for every head (`Route.screen`). -/
  screen : ScreenOk route.kind P route.screen

/-- A framework error carries no `Location`: a malformed body is answered, not
redirected. -/
theorem frameworkError_no_location (e : FrameworkError) :
    (ApiErrorLike.toHttpErrorResponse e).location = none := by
  cases e <;> rfl

/-- **Soundness: `LocationsSatisfy` covers every response `run` can produce.**

Both halves of `run_factors`: an error from `prepare` (a declared read's
refusal, the guard's, or a framework error — which has none), and a result of
`finish` (the envelope of some output, or the response of some handler error).
With `run_factors`, every `Location` in anything `run` returns satisfies `P`. -/
theorem locationsSatisfy_sound {route : AnyRoute Env} {P : String → Prop}
    (h : route.LocationsSatisfy P) :
    (∀ env req e, route.prepare env req = .error e → ∀ l, e.location = some l → P l)
    ∧ (∀ o res, route.finish o = .ok res → ∀ l, res.envelope.location = some l → P l)
    ∧ (∀ o e, route.finish o = .error e → ∀ l, e.location = some l → P l) := by
  obtain ⟨hs, hd, hg, hh, hsc⟩ := h
  cases route with
  | mk Deps In Out Err iIn iOut iErr kind r provide envOf =>
  refine ⟨?_, ?_, ?_⟩
  · intro env req e hp l hl
    simp only [prepare_mk] at hp
    cases hscr : r.screen (req.headContext r.reads) with
    | some f =>
      rw [hscr] at hp
      cases hp
      exact hsc _ f hscr l hl
    | none =>
    rw [hscr] at hp
    simp only at hp
    generalize hctx : req.guardContext r.reads = ctx at hp
    cases hm : ctx.missingRequired kind with
    | some e' =>
      rw [hm] at hp
      cases hp
      obtain ⟨rd, hrd, f, hneed, _, rfl⟩ := missingRequired_sound kind ctx _ hm
      exact hd rd hrd f hneed l hl
    | none =>
      rw [hm] at hp
      simp only at hp
      cases hf : provide env ctx with
      | error f =>
        rw [hf] at hp
        cases hp
        exact hg env ctx f hf l hl
      | ok deps =>
        rw [hf] at hp
        simp only at hp
        cases hb : decodeInput In r.method r.bodyFormat r.formTyped req with
        | error fe =>
          rw [hb] at hp
          cases hp
          rw [frameworkError_no_location] at hl
          cases hl
        | ok input =>
          rw [hb] at hp
          cases hp
  · intro o res hf l hl
    simp only [finish] at hf
    cases o with
    | error e => cases hf
    | ok out => cases hf; exact hs out l hl
  · intro o e hf l hl
    simp only [finish] at hf
    cases o with
    | error e' => cases hf; exact hh e' l hl
    | ok out => cases hf

/-! ## Building `LocationsSatisfy` route by route

The lemmas an application's conformance proof is assembled from. Each closes
the predicate for one *shape* of route, so a derivation over a route list is a
walk that picks the shape — which is what `Formality.Conformance`'s tactic does
with the ones registered for it. -/

/-- A route that cannot redirect at all: no success `Location`, no declared or
guard refusal with one, no handler error with one. -/
theorem LocationsSatisfy.of_components {route : AnyRoute Env} {P : String → Prop}
    (hs : ∀ out l, (route.envelopeOf out).location = some l → P l)
    (hd : ∀ rd ∈ route.reads, ∀ f, rd.need? = some (.required f) →
      ∀ l, (f.pick route.kind).location = some l → P l)
    (hg : ∀ env ctx f, route.provide env ctx = .error f →
      ∀ l, (f.pick route.kind).location = some l → P l)
    (hh : ∀ e : route.Err, ∀ l,
      (@ApiErrorLike.toHttpErrorResponse route.Err route.instErr e).location = some l → P l)
    (hsc : ScreenOk route.kind P route.screen) :
    route.LocationsSatisfy P := ⟨hs, hd, hg, hh, hsc⟩

end AnyRoute

/-- Every route of a list satisfies `P` at every `Location` it can send. The
predicate a whole application's redirect clauses are stated with. -/
def RoutesLocationsSatisfy {Env : Type} (routes : List (AnyRoute Env)) (P : String → Prop) : Prop :=
  ∀ r ∈ routes, r.LocationsSatisfy P

theorem RoutesLocationsSatisfy.nil {Env : Type} (P : String → Prop) :
    RoutesLocationsSatisfy ([] : List (AnyRoute Env)) P := by
  intro r hr; cases hr

theorem RoutesLocationsSatisfy.cons {Env : Type} {r : AnyRoute Env} {rs : List (AnyRoute Env)}
    {P : String → Prop} (h : r.LocationsSatisfy P) (t : RoutesLocationsSatisfy rs P) :
    RoutesLocationsSatisfy (r :: rs) P := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t x hx

theorem RoutesLocationsSatisfy.append {Env : Type} {rs ss : List (AnyRoute Env)}
    {P : String → Prop} (h₁ : RoutesLocationsSatisfy rs P) (h₂ : RoutesLocationsSatisfy ss P) :
    RoutesLocationsSatisfy (rs ++ ss) P := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h₁ x hx
  · exact h₂ x hx

/-- Weakening: a stronger predicate on every `Location` gives a weaker one.
This is the shape of a **refinement** — a strengthening's predicate implies the
standard's, so a route satisfying the strengthening satisfies the standard. -/
theorem RoutesLocationsSatisfy.mono {Env : Type} {rs : List (AnyRoute Env)}
    {P Q : String → Prop} (hpq : ∀ l, P l → Q l) (h : RoutesLocationsSatisfy rs P) :
    RoutesLocationsSatisfy rs Q := by
  intro r hr
  obtain ⟨hs, hd, hg, hh, hsc⟩ := h r hr
  exact ⟨fun o l e => hpq l (hs o l e), fun rd h f n l e => hpq l (hd rd h f n l e),
    fun en c f e l x => hpq l (hg en c f e l x), fun e l x => hpq l (hh e l x),
    fun c f e l x => hpq l (hsc c f e l x)⟩

end Ndugueo
