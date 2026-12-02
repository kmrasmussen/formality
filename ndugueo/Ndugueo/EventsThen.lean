-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.WireFields

public section
@[expose] section
open Std Std.Async Std.Http

/-!
# Events, then the response — a route that may speak before it answers

`EventStream Ev` is a route whose output IS a sequence of events. Most
work is not that: it is a request with one answer, during which the server has
something to say — a progress bar, a log line, MCP's `notifications/progress`
and `notifications/message`. MCP's Streamable HTTP transport names the shape
exactly (2026-07-28, "Sending Messages" and "Receiving Messages"): the answer
to a request is EITHER `application/json`, the response alone, OR
`text/event-stream`, whose events relate to that request and whose last is the
response, which "SHOULD terminate the stream".

Until 2026-11-21 that rule lived in the MCP host package (`McpHttp.respondLive`),
on a route whose output was "any JSON" and whose envelope picked the media
type; its machine (`Mcp.Cancel`) was MCP's. Neither is MCP's: any route that
reports progress has the same decision to make, and the same ways to get it
wrong. So it is here, as a typed capability of a route.

## The capability is the route's output type

A route declares it by its `Out`: `EventsThen Ev A` — "events of type `Ev`,
then an `A`" — as a stream route declares `EventStream Ev`. So:

* **A route that does not declare it cannot emit.** The only `emit` is the
  argument `EventsThen.Work.work` receives; a handler whose output is any other
  type has no such argument, and no other path to the response.
* **The document says so.** The route is registered through `Route.answering`,
  whose output `Answered Ev A` publishes both media types: `application/json`
  with `A`'s schema, and `text/event-stream` whose items are `Ev` or, last, `A`
  (`ApiType.eventsThen?`, `OpenApi.Response.precededBy`).
* **The decision is a machine, and the driver performs it** (`step`, below):
  JSON unless and until there is an event. If the work's answer comes first,
  the response is the plain one — byte for byte what a route returning that
  `A` sends (`EventsThenTheory.answered_value`). If an event comes first, the
  head commits to `text/event-stream`: that event, every later one as it is
  emitted, then the answer as the last event, and nothing after it. A client
  that leaves cancels the work, and nothing more is sent.
* **The answer's text is one fact.** The last event of a stream carries
  exactly the text the plain response would have carried for the same answer
  (`finalTextOf`: the route's own envelope, planned by `Envelope.bodyPlan`),
  so the two deliveries cannot disagree about a value.

## What the work sees

`work emit` runs in a task of its own, in a `ContextAsync` whose context is
the REQUEST's: cancelled when the machine says `cancelWork` — the client left,
the stream was refused, or (on a deadline) "finish now". `emit ev` hands one
event to the transport and waits until it has been taken (backpressure, as
`EventStream`'s), or until the request is cancelled; after a cancellation it
returns at once and the event goes nowhere. The work's answer is handed over
the same way. `settled` is told, once the work's thread is done, whether the
request was cancelled (MCP's "SHOULD log cancellation reasons").

## The honest wall

* **The driver is `IO`.** That it feeds every observation to `step` and
  performs exactly its actions is by reading (`answer`); the theorems are
  about the decisions (`Ndugueo.EventsThenTheory`). The same split as
  `Ndugueo.Stream`'s driver, and for the same reason.
* **Isolation is by construction, stated over a model.** Each request gets its
  own channel, context and phase, created inside `answer`; the theorem
  (`EventsThenTheory.mux_isolated`) is over a transport model with per-request
  state. A handler that stores its `emit` in shared state and calls it from
  another request can still cross the line: `IO` can do anything, and no type
  here stops it.
* **Cancellation is cooperative.** A Lean task cannot be killed; work that
  never reads its context runs to completion, sending nothing.
* **A route whose handler is a `program` cannot use it.** `Effect.Program`
  has no operation that emits; `Route.answering` requires `program = none`.
  An events route is an ambient (`IO`) handler, counted as one.
-/

open Rfc8259 (jsonText)
open Whatwg.EventStream (EventName)

namespace Ndugueo

/-- **Work that may emit request-scoped events before its answer**: what an
`EventsThen.working` runs. -/
structure EventsThen.Work (Ev A : Type) where
  /-- The concurrency bound and wire policy of the stream, if one is opened
  (`Ndugueo.Stream`): heartbeats while the work is silent, the deadline, the
  `503` over budget. A request answered without an event takes no slot. -/
  budget : StreamBudget
  /-- The SSE `event` field of each `Ev`, or `none` (`message`). -/
  eventName : Option EventName := none
  /-- The SSE `event` field of the last event, the answer. -/
  finalName : Option EventName := none
  /-- The work: emit events, return the answer. Runs in a task of its own,
  its context the request's (cancelled on `cancelWork`). -/
  work : (emit : Ev → IO Unit) → ContextAsync A
  /-- Told once the work's thread is done: was the request cancelled? -/
  settled : (cancelled : Bool) → IO Unit := fun _ => pure ()

/-- **A response that may be preceded by request-scoped events**: the route's
typed answer `A`, and before it any number of `Ev`s — a route's `Out`, as
`EventStream Ev` is for a stream. Register the route with `Route.answering`
(or `anyEventsRoute`). -/
inductive EventsThen (Ev A : Type) where
  /-- The answer, already known: nothing can precede it. No task, no channel,
  no stream — the plain response (an admission's refusal, say). -/
  | now (a : A)
  /-- Work that may emit before it answers. -/
  | working (w : EventsThen.Work Ev A)

/-- `EventsThen` as a route's DECLARED output: never encoded itself (the route
is registered through `Route.answering`, whose output is `Answered`), so its
JSON form is `null` and its schema `null`, which `Conforms` truthfully covers —
`EventStream`'s arrangement. -/
instance {Ev A : Type} : ApiType (EventsThen Ev A) where
  encode _ := .null
  decode _ := .error (.here (.other "work that emits events is not a JSON value"))
  schema := Json.Schema.null

instance {Ev A : Type} : Json.Schema.Conforms (EventsThen Ev A) :=
  ⟨fun _ => Json.Schema.validateJson_null⟩

namespace EventsThen

/-! ## The machine -/

/-- What the work hands the transport, in order. -/
inductive Item (Ev A : Type) where
  /-- An event, scoped to this request. -/
  | event (e : Ev)
  /-- The answer. -/
  | done (a : A)
  /-- The work threw. -/
  | failed (why : String)

/-- What one request's transport observes. -/
inductive Observed (Ev A : Type) where
  | item (i : Item Ev A)
  /-- The client is gone: the connection ended, or the stream was refused or
  cut. Streamable HTTP's cancellation signal. -/
  | closed
  /-- The stream's deadline (`StreamPolicy.maxDurationMs`): the server ends the
  stream, and asks the work to finish; its answer, if it comes within the
  grace, is still the last event (MCP's graceful `subscriptions/listen`
  closure). -/
  | deadline

/-- Where one request's response is. -/
inductive Phase where
  /-- Nothing sent: the answer may still be plain JSON. -/
  | pending
  /-- The head is committed to `text/event-stream`. -/
  | streaming
  /-- The answer was given (plain, or as the last event), or the work failed:
  over. -/
  | finished
  /-- The client left first: cancelled. -/
  | cancelled
  deriving DecidableEq, Repr

/-- What the transport does. -/
inductive Action (Ev A : Type) where
  /-- Answer with the plain response for `a` — what a route returning `a`
  sends. -/
  | respond (a : A)
  /-- Commit the head: `200`, `text/event-stream`. -/
  | commit
  /-- Send this event on the stream. -/
  | send (e : Ev)
  /-- Send the answer as the stream's last event. -/
  | final (a : A)
  /-- Cancel the request's work: its context is cancelled, and nothing it
  hands over afterwards is taken. -/
  | cancelWork
  /-- Ask the work to finish (the deadline): its context is cancelled with
  reason `deadline`, and its answer is still taken. -/
  | finishWork
  /-- The work threw: a `500` before a commit, the stream's end without an
  answer after one. -/
  | fail (why : String)
  deriving DecidableEq, Repr

/-- A transport's decision procedure, so a `Formality.Spec` can name a wrong
one. -/
abbrev Step (Ev A : Type) := Phase → Observed Ev A → Phase × List (Action Ev A)

/-- **The decision.** Pending: an answer is the plain response; an event
commits the stream. Streaming: forward events, end with the answer. A close
before the end cancels the work; a deadline asks it to finish (`finishWork`)
and keeps the stream for its answer. Once finished or cancelled: nothing, whatever arrives. -/
def step {Ev A : Type} : Step Ev A
  | .pending, .item (.done a) => (.finished, [.respond a])
  | .pending, .item (.event e) => (.streaming, [.commit, .send e])
  | .pending, .item (.failed w) => (.finished, [.fail w])
  | .pending, .closed => (.cancelled, [.cancelWork])
  | .pending, .deadline => (.pending, [.finishWork])
  | .streaming, .item (.event e) => (.streaming, [.send e])
  | .streaming, .item (.done a) => (.finished, [.final a])
  | .streaming, .item (.failed w) => (.finished, [.fail w])
  | .streaming, .closed => (.cancelled, [.cancelWork])
  | .streaming, .deadline => (.streaming, [.finishWork])
  | .finished, _ => (.finished, [])
  | .cancelled, _ => (.cancelled, [])

/-- Run a decision procedure over a trace: the final phase and every action,
in order. -/
def runWith {Ev A : Type} (st : Step Ev A) : Phase → List (Observed Ev A) → Phase × List (Action Ev A)
  | p, [] => (p, [])
  | p, o :: os =>
    let r := st p o
    let r' := runWith st r.1 os
    (r'.1, r.2 ++ r'.2)

/-- The machine `answer` runs. -/
def run {Ev A : Type} : Phase → List (Observed Ev A) → Phase × List (Action Ev A) := runWith step

/-! ## The text of the answer -/

/-- **The text the plain response carries for an answer**: the route's
envelope for it, planned as the dispatcher plans every response
(`Envelope.bodyPlan`), with the answer's JSON as the default content. A stream
sends exactly this as its last event, so JSON and SSE carry one text for one
answer. (An envelope whose content is itself a stream, planned or live, or
binary, has no text; the answer's JSON stands in — no events route answers with
either.) -/
def finalTextOf {A : Type} [Json.Encode A] (envelopeOf : A → Envelope) (a : A) : String :=
  match (envelopeOf a).bodyPlan (jsonText (Json.encode a)) with
  | .bytes _ t => t
  | .binary _ _ | .stream _ | .events _ => jsonText (Json.encode a)

end EventsThen

/-! ## What the route answers -/

/-- **What the decision leaves for the dispatcher**: the answer as a plain
value (no event came first), or the stream it committed to. The output of a
route registered with `Route.answering`. -/
inductive Answered (Ev A : Type) where
  | value (a : A)
  | stream (rs : ResponseStream)

/-- A plain answer is its value's JSON; a stream has none (its envelope sends
it). The schema is `{}`, which `Conforms` covers truthfully for both; what the
document publishes is `eventsThen?` — the value's schema for
`application/json`, and the events' beside it. -/
instance {Ev A : Type} [ApiType Ev] [ApiType A] : ApiType (Answered Ev A) where
  encode
    | .value a => Json.encode a
    | .stream _ => .null
  decode v := (Json.decode (α := A) v).map .value
  schema := Json.Schema.any
  eventsThen? := some { value := Json.Schema.schemaOf A, event := Json.Schema.schemaOf Ev }

instance {Ev A : Type} [ApiType Ev] [ApiType A] : Json.Schema.Conforms (Answered Ev A) :=
  ⟨fun _ => Json.Schema.validateJson_any none _⟩

/-- How an answer is sent: a value as the route's own envelope sends it, a
stream as a stream. -/
def Answered.envelope {Ev A : Type} (envelopeOf : A → Envelope) : Answered Ev A → Envelope
  | .value a => envelopeOf a
  | .stream rs => { body := some (.stream rs) }

/-! ## The driver -/

namespace EventsThen

/-- **The work's side of a hand-over**: give `it` to the transport and wait
until it has been taken (backpressure reaches the work) or the request is
cancelled, whichever is first; after a cancellation, nothing is offered. A
send abandoned by a cancellation stays queued in a channel nobody reads again
and goes with it. Not `ch.send` alone: closing a `Std.CloseableChannel` does
not release a sender already waiting on it (measured on 4.35, by the MCP
host's `McpCancelChecks.stdCloseKeepsSender`), so a work inside `emit` when its
client left would block its thread forever — the defect the protocol layer's
live path had until 2026-11-12. -/
def handOverWith {α ε : Type} (send : α → BaseIO (Task ε)) (gone : CancellationToken) (it : α) :
    IO Unit := do
  if ← gone.isCancelled then return
  let sent ← send it
  let left ← gone.wait
  let _ ← IO.waitAny [Task.map (sync := true) (fun _ => ()) sent, Task.map (sync := true) (fun _ => ()) left]

/-- The hand-over onto a channel. -/
def handOver {α : Type} (ch : CloseableChannel α) (gone : CancellationToken) (it : α) : IO Unit :=
  handOverWith ch.send gone it

/-- Receive one item, or `none` if the channel closed or `stop` fired first. -/
def nextItem {α : Type} (ch : CloseableChannel α) (stop : Selector Unit) : Async (Option α) :=
  Selectable.one #[
    .case ch.recvSelector pure,
    .case stop (fun _ => pure none) ]

/-- One item, or `none` if none comes within `ms` (the grace after a
deadline) or the channel closed. -/
def nextItemWithin {α : Type} (ch : CloseableChannel α) (ms : Nat) : Async (Option α) := do
  Selectable.one #[
    .case ch.recvSelector pure,
    .case (← Selector.sleep (.ofNat ms)) (fun _ => pure none) ]

/-- **The transport's side**: hand `text` to the stream, or learn that it has
gone. The stream's `emit` waits while the client is slow and throws once the
stream is closed — but one already waiting when it closes is not released by
the driver (the same `Std` channel semantics), so it is raced against the
stream's own end. `false`: the stream is gone.

After the stream's deadline its context is ALREADY cancelled — that is how
the driver says "deadline" — so racing against it would drop the answer the
grace exists for. Then (`grace := some ms`) the send is raced against the
grace instead: the driver stops reading when it runs out. -/
def offer (emit : Option EventName → String → Async Unit) (name : Option EventName) (text : String)
    (grace : Option Nat := none) : ContextAsync Bool := do
  let send : ContextAsync Bool := fun _ => do try emit name text; pure true catch _ => pure false
  match grace with
  | none => ContextAsync.race send (do ContextAsync.awaitCancellation; pure false)
  | some ms => ContextAsync.race send (fun _ => do
      Selectable.one #[.case (← Selector.sleep (.ofNat ms)) (fun _ => pure false)])

/-- **Answer one request's work**: run it, and do what `step` decides with
what it hands over. Returns `Answered.value a` when the answer came before any
event (the plain response), `Answered.stream` when an event came first (the
stream then carries the rest), and throws when the work threw before any
event (the dispatcher's `500`, as for any handler that throws) or the client
left before anything was decided. -/
def Work.answer {Ev A : Type} [Json.Encode Ev] (finalText : A → String) (x : Work Ev A) :
    ContextAsync (Answered Ev A) := do
  let ch : CloseableChannel (Item Ev A) ← CloseableChannel.new (some 0)
  -- The request's context, which the work runs in: cancelled by
  -- `cancelWork` (reason `cancel`) or `finishWork` (reason `deadline`), and by
  -- nothing else. `gone` is `cancelWork` alone: after it, nothing the work
  -- hands over is taken; after `finishWork`, its answer still is.
  let work ← liftM (m := BaseIO) CancellationContext.new
  let gone ← liftM (m := BaseIO) CancellationToken.new
  let phase ← IO.mkRef Phase.pending
  let _ ← IO.asTask (prio := .dedicated) do
    let it ← try
        pure (Item.done (← Async.block ((x.work (fun e => handOver ch gone (.event e))).runIn work)))
      catch e => pure (Item.failed (toString e))
    handOver ch gone it
    discard <| EIO.toBaseIO ch.close
    try x.settled (← gone.isCancelled) catch _ => pure ()
  -- Feed one observation to the machine; the actions, to be performed.
  let observe (o : Observed Ev A) : BaseIO (List (Action Ev A)) := do
    let (p', acts) := step (← phase.get) o
    phase.set p'
    return acts
  -- Perform actions on a stream (or on none: `emit` a no-op); `false` as
  -- soon as a send finds the stream gone (the rest are not attempted).
  let perform (acts : List (Action Ev A)) (emit : Option EventName → String → Async Unit)
      (grace : Option Nat := none) : ContextAsync Bool := do
    for a in acts do
      match a with
      | .send e => if !(← offer emit x.eventName (jsonText (Json.encode e)) grace) then return false
      | .final a => if !(← offer emit x.finalName (finalText a) grace) then return false
      | .cancelWork => liftM (m := BaseIO) do gone.cancel .cancel; work.cancel .cancel
      | .finishWork => liftM (m := BaseIO) (work.cancel .deadline)
      | .fail why => throw (IO.userError why)
      | .respond _ | .commit => pure ()
    return true
  -- The budget refused the stream: it is closed before it opened.
  let abandon : BaseIO Unit := do
    for a in ← observe .closed do
      if let .cancelWork := a then gone.cancel .cancel; work.cancel .cancel
    discard <| EIO.toBaseIO ch.close
  let conn ← ContextAsync.doneSelector
  let first ← nextItem ch conn
  let acts ← match first with
    | some it => observe (.item it)
    | none => observe .closed
  match acts with
  | [.respond a] => return .value a
  | .commit :: rest =>
    return .stream <| ResponseStream.ofTexts x.budget abandon fun emit => do
      let stop ← ContextAsync.doneSelector
      try
        let mut next : Option (Observed Ev A) := if ← perform rest emit then none else some .closed
        let mut afterDeadline := false
        while (← phase.get) == .streaming do
          let o ← match next with
            | some o => pure o
            | none =>
              if afterDeadline then
                -- The deadline has passed: the work was asked to finish; its
                -- answer is still the last event if it comes within the grace.
                match ← nextItemWithin ch x.budget.policy.graceMs with
                | some it => pure (.item it)
                | none => pure .closed
              else
                match ← nextItem ch stop with
                | some it => pure (.item it)
                | none => match ← ContextAsync.getCancellationReason with
                  | some .deadline => pure .deadline
                  | _ => pure .closed
          if let .deadline := o then afterDeadline := true
          let grace := if afterDeadline then some x.budget.policy.graceMs else none
          next := if ← perform (← observe o) emit grace then none else some .closed
      finally
        -- However the loop ended — the answer sent, the stream closed, a
        -- throw — the stream is over; a close the machine has not seen yet is
        -- fed to it now, so in-flight work is cancelled whatever ended it.
        if (← phase.get) == .streaming then
          discard <| perform (← observe .closed) fun _ _ => pure ()
        discard <| EIO.toBaseIO ch.close
  | _ =>
    -- `[.fail why]` (the work threw first) or `[.cancelWork]` (the client
    -- left first): perform, and the route's handler throws.
    discard <| perform acts fun _ _ => pure ()
    throw (IO.userError "the request ended before its response: the client left")

/-- **Answer one request**: `now a` is the plain response for `a`, at once;
`working w` is `Work.answer`. -/
def answer {Ev A : Type} [Json.Encode Ev] (finalText : A → String) : EventsThen Ev A →
    ContextAsync (Answered Ev A)
  | .now a => pure (.value a)
  | .working w => w.answer finalText

end EventsThen

/-! ## Registering the route -/

/-- **A route that emits events before its answer, as a route the dispatcher
serves**: the handler's `EventsThen` is answered (`EventsThen.answer`), and its
output becomes `Answered Ev A`, sent with `Answered.envelope envelopeOf`. The
declaration — method, path, reads, screen, body format, footprint — is the
route's, unchanged, so a guard written against `r.reads` serves this route
too. `finalText` is the answer's text as the last event: pass
`EventsThen.finalTextOf envelopeOf`, the same envelope the plain answer is sent
with (`anyEventsRoute` does).

`program` must be `none`: a program cannot emit (module docstring). -/
def Route.answering {Deps In Ev A Err : Type} [ApiType In] [ApiType Ev] [ApiType A] [ApiErrorLike Err]
    (finalText : A → String) (r : Route Deps In (EventsThen Ev A) Err)
    (_noProgram : r.program = none := by rfl) : Route Deps In (Answered Ev A) Err :=
  let lift (res : Except Err (EventsThen Ev A)) : ContextAsync (Except Err (Answered Ev A)) :=
    match res with
    | .error e => pure (.error e)
    | .ok x => do return .ok (← x.answer finalText)
  { method := r.method, path := r.path, summary := r.summary, description := r.description
    reads := r.reads, readsOk := r.readsOk
    screen := r.screen, screenRefusals := r.screenRefusals, screenDeclared := r.screenDeclared
    handler := fun d i => do lift (← r.handler d i)
    handlerWithCtx := r.handlerWithCtx.map fun h d i ctx => do lift (← h d i ctx)
    bodyFormat := r.bodyFormat, formTyped := r.formTyped, queryParams := r.queryParams
    footprint := r.footprint, exemption := r.exemption, safeOk := r.safeOk
    program := none }

/-- **Register a route whose answer may be preceded by events**, its answer
sent with `envelopeOf` (plain) or as the stream's last event (the same text,
`EventsThen.finalTextOf`). -/
def anyEventsRoute {Env Deps In Ev A Err : Type}
    [ApiType In] [ApiType Ev] [ApiType A] [ApiErrorLike Err]
    (provide : Env → Deps) (envelopeOf : A → Envelope) (r : Route Deps In (EventsThen Ev A) Err)
    (noProgram : r.program = none := by rfl) : AnyRoute Env :=
  anyRouteWith provide (Answered.envelope envelopeOf)
    (r.answering (EventsThen.finalTextOf envelopeOf) noProgram)

end Ndugueo
