-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Whatwg.EventStream
public import Ndugueo.Reads
public import Std.Http.Data
public import Json.Codec
public import Ndugueo.JsonText

public section
@[expose] section
open Std Std.Async Std.Http

/-!
# Streaming responses — a route whose output is a sequence of typed events

Every Ndugueo response used to be a body the handler had finished building: a
`String`. That is right for a value and wrong for anything that happens over
time — a progress bar, a chat that updates, an MCP `subscriptions/listen`
stream. `Std.Http` (Lean 4.33) can already send a body while it is being
produced (`Response.Builder.stream`, chunked transfer coding); what was
missing is a TYPED way for a route to say "my output is a stream of `Ev`".

## The design

* **`EventStream Ev` is a route's `Out`.** Its schema is `Ev`'s schema — the
  schema of one event — and its `ResponseKind` is `.eventStream`, so the
  OpenAPI document publishes the response as `text/event-stream` with `Ev` as
  the item schema (`Ndugueo.OpenApi`), and a refusal takes the API form (a
  `401`, never a redirect an `EventSource` would follow into HTML).
* **Refusal happens before the stream, values happen in it.** The handler
  returns `Except Err (EventStream Ev)`: a typed error is still a status code,
  because nothing has been sent yet. Once the stream is returned the head
  (`200`, `text/event-stream`) is committed, and from then on the only thing
  the producer can do is emit `Ev`s or stop.
* **Every byte goes through the SSE encoder.** `ResponseStream`, the value the
  envelope carries, has a private constructor; its one public mint is
  `EventStream.toResponse`, which frames each event with
  `Whatwg.EventStream.encodeEvent` — the encoder with the injection
  theorem and the round trip. A producer cannot write raw bytes, so it cannot
  forge an event.
* **The producer is pushed, the wire is pulled.** `emit` hands one event to
  the driver over a rendezvous channel; the driver hands it to the connection
  over `Std.Http`'s zero-buffer body channel. So a producer runs at most one
  event ahead of what the socket has taken — backpressure by construction,
  with no queue to bound.
* **The driver owns the wire.** One task writes the body: events from the
  producer, heartbeats when the stream is idle, nothing else. Two writers on
  one `Body.Stream` is an error in `Std.Http` ("only one blocked producer is
  allowed"), and two writers on one SSE stream could interleave a heartbeat
  inside an event. Neither can happen: there is one writer.

## The limits, measured (2026-10-15, `test/StreamProbe.lean`; the numbers
were taken on a loopback server)

* **`Std.Http` cuts an idle response after 10 s.** While a response body is
  open the connection loop polls the socket with `lingeringTimeout` (10 000 ms
  by default) as its idle timer, re-armed by every chunk. A stream silent for
  10 s is closed with "request header timeout". Hence the heartbeat, and hence
  `StreamPolicy.heartbeatMs < 10000` is a proof obligation, not advice.
* **Each open stream holds one of the server's connection slots** (a
  `Std.Semaphore` of `maxConnections`, 1024 by default) for its whole life. A
  thousand idle streams would refuse every other request. `StreamBudget` caps
  concurrent streams below that (`maxStreamSlots`), and a request over budget
  is answered `503` with `Retry-After` before any stream starts.
* **A client that leaves is noticed by the next write.** The connection loop
  closes the body channel when the socket goes; the driver's next send fails.
  An idle stream writes a heartbeat at least every `heartbeatMs`, so a gone
  client is noticed within one heartbeat. The connection's
  `CancellationContext` is also cancelled when its loop ends, and the driver
  races it.
* **Cleanup is cooperative.** On any ending the driver cancels the producer's
  context, closes the producer's channel (so the next `emit` throws), and
  releases its budget slot — in one `try … finally`. A producer that honours
  its context ends at once; one that ignores it and never emits again runs
  until it returns. Lean tasks cannot be killed; this is the honest wall.
-/

open Rfc8259 (jsonText)

namespace Ndugueo

open Whatwg.EventStream (EventName EventId Frame)

/-! ## Policy -/

/-- `Std.Http`'s idle cut for a request in flight, in milliseconds: the
default `Config.lingeringTimeout`. Ndugueo serves with the default `Config`
but for the start-line limit (`Ndugueo.serverConfig`, which changes nothing
else: `serverConfig_lingeringTimeout`), so this is the bound a stream must
beat. -/
def stdIdleCutMs : Nat := 10000

-- That this is `Std.Http`'s default, not a copy that can drift, is
-- `stdIdleCutMs_is_std`, in `NdugueoNative.Server`: the server's `Config` is the
-- native host's, and the value (`Ndugueo.Dispatch`) does not import it.
/-- `Std.Http`'s default connection limit (`Config.maxConnections`). -/
def stdConnectionSlots : Nat := 1024

-- `stdConnectionSlots_is_std`, in `NdugueoNative.Server`, pins it to `Std.Http`'s.

/-- The most streams one budget may admit: half the server's connection
slots, so streams alone can never refuse the other half of the traffic. -/
def maxStreamSlots : Nat := stdConnectionSlots / 2

/-- How a stream behaves on the wire. Both fields carry their reason as a
proof obligation, discharged by `decide` where the policy is written. -/
structure StreamPolicy where
  /-- Send a heartbeat (an SSE comment) after this many idle milliseconds.
  Must be below `Std.Http`'s 10 s idle cut, or the server itself ends the
  stream; also what bounds how long a departed client goes unnoticed. -/
  heartbeatMs : Nat
  heartbeatOk : 0 < heartbeatMs ∧ heartbeatMs < stdIdleCutMs := by decide
  /-- End the stream after this long. A stream holds a connection slot, so an
  unbounded one lets a few clients hold slots forever; a client that wants
  more reconnects (an MCP client re-listens and refetches). -/
  maxDurationMs : Nat
  maxDurationOk : 0 < maxDurationMs := by decide
  /-- After a deadline, how long the producer may take to send its closing
  events (MCP's final `SubscriptionsListenResult`) before the stream is cut. -/
  graceMs : Nat
  graceOk : graceMs ≤ heartbeatMs := by decide

/-- A heartbeat every 5 s (half the idle cut), streams of at most an hour,
a 1 s grace. Named, so a choice of it is visible at the call site. -/
def StreamPolicy.recommended : StreamPolicy :=
  { heartbeatMs := 5000, maxDurationMs := 3600000, graceMs := 1000 }

/-! ## Budget -/

/-- How a stream ended. -/
inductive StreamEnd where
  /-- The producer returned. -/
  | finished
  /-- The client went away (a write failed, or the connection ended). -/
  | clientGone
  /-- `maxDurationMs` elapsed; the producer was asked to finish. -/
  | deadline
  /-- The producer threw. The stream ends; the error is in the report. -/
  | producerFailed (message : String)
  deriving Repr, BEq

/-- What one stream did, for the operator. **Timing is defined here** so the
request-event layer can adopt it: `firstFrameNs` is time-to-first-event (from
the head being handed to the server to the first event written), `durationNs`
the whole stream. A stream's request event (one per request, emitted when the
head is ready) cannot carry either, because both happen after it. -/
structure StreamReport where
  events : Nat
  heartbeats : Nat
  bytes : Nat
  firstFrameNs : Option Nat
  durationNs : Nat
  ending : StreamEnd
  deriving Repr

/-- **The concurrency bound for streams**, shared by the routes that stream.

A value the operator creates (`StreamBudget.new`) and passes to the routes
that stream, rather than a global: its size is a deployment decision with a
proof attached (`limit ≤ maxStreamSlots`), and two unrelated stream routes may
have separate budgets. `report` receives one `StreamReport` per stream. -/
structure StreamBudget where
  private mk ::
  limit : Nat
  policy : StreamPolicy
  private openNow : Std.Mutex Nat
  report : StreamReport → IO Unit

/-- A budget of `limit` concurrent streams. -/
@[no_expose] def StreamBudget.new (limit : Nat) (policy : StreamPolicy)
    (_ : 0 < limit ∧ limit ≤ maxStreamSlots := by decide)
    (report : StreamReport → IO Unit := fun _ => pure ()) : BaseIO StreamBudget := do
  return { limit, policy, openNow := ← Std.Mutex.new 0, report }

/-! ## Streams that must end by an instant

A stream opened for a caller whose credential expires — an access token's
`exp` — must not outlive it: the stream carries what the credential
authorised, and nothing re-checks the credential once the head is sent.
`StreamPolicy.endingWithin lifetimeMs` is the operator's policy narrowed so
that a stream, its grace included, ends within `lifetimeMs` of its start
(`StreamPolicy.endingWithin_ends`), and never later than the operator's
`maxDurationMs` (`StreamPolicy.endingWithin_le`). The rest of the policy —
heartbeat, grace — is the operator's, unchanged.

A lifetime at or below the grace admits no such stream; the policy then asks
the producer to finish after 1 ms (the shortest deadline a policy can state:
`maxDurationOk`), and the grace is the operator's. -/

/-- **The policy, narrowed to streams that end within `lifetimeMs`, grace
included.** -/
def StreamPolicy.endingWithin (p : StreamPolicy) (lifetimeMs : Nat) : StreamPolicy :=
  { p with
    maxDurationMs := max 1 (min p.maxDurationMs (lifetimeMs - p.graceMs))
    maxDurationOk := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _) }

/-- **A narrowed stream ends within the lifetime, grace included**, whenever
the lifetime exceeds the grace. -/
theorem StreamPolicy.endingWithin_ends (p : StreamPolicy) {lifetimeMs : Nat} (h : p.graceMs < lifetimeMs) :
    (p.endingWithin lifetimeMs).maxDurationMs + (p.endingWithin lifetimeMs).graceMs ≤ lifetimeMs := by
  show max 1 (min p.maxDurationMs (lifetimeMs - p.graceMs)) + p.graceMs ≤ lifetimeMs
  have := p.maxDurationOk
  omega

/-- **Narrowing never lengthens**: the operator's `maxDurationMs` still bounds it. -/
theorem StreamPolicy.endingWithin_le (p : StreamPolicy) (lifetimeMs : Nat) :
    (p.endingWithin lifetimeMs).maxDurationMs ≤ p.maxDurationMs := by
  show max 1 (min p.maxDurationMs (lifetimeMs - p.graceMs)) ≤ p.maxDurationMs
  have := p.maxDurationOk
  omega

/-- **The same budget — the same slots, the same report — whose streams end
within `lifetimeMs`.** A stream it admits counts against `b`'s limit, as every
other stream of `b` does: narrowing a stream's duration is not a second budget. -/
@[no_expose] def StreamBudget.endingWithin (b : StreamBudget) (lifetimeMs : Nat) : StreamBudget :=
  { b with policy := b.policy.endingWithin lifetimeMs }

theorem StreamBudget.endingWithin_policy (b : StreamBudget) (lifetimeMs : Nat) :
    (b.endingWithin lifetimeMs).policy = b.policy.endingWithin lifetimeMs := by
  unfold StreamBudget.endingWithin; rfl

theorem StreamBudget.endingWithin_limit (b : StreamBudget) (lifetimeMs : Nat) :
    (b.endingWithin lifetimeMs).limit = b.limit := by
  unfold StreamBudget.endingWithin; rfl

/-- Streams open right now. -/
@[no_expose] def StreamBudget.current (b : StreamBudget) : BaseIO Nat := b.openNow.atomically get

/-- Take a slot if one is free. -/
private def StreamBudget.tryAcquire (b : StreamBudget) : BaseIO Bool :=
  b.openNow.atomically do
    let n ← get
    if n < b.limit then set (n + 1); return true else return false

private def StreamBudget.release (b : StreamBudget) : BaseIO Unit :=
  b.openNow.atomically (modify (· - 1))

/-! ## The stream a route returns -/

/-- **A response that is a sequence of `Ev`s produced over time** — a route's
`Out`.

`produce emit` runs once the head is committed. `emit ev` blocks until the
connection has taken the event (backpressure) and THROWS once the client is
gone or the stream has ended, so a producer that forgets to check still
stops at its next emit. `produce` runs in `ContextAsync`: its context is
cancelled when the stream ends for any reason, which is how a producer that
waits on something else (a change notification, a timer) learns to stop —
race its wait against `ContextAsync.doneSelector`. -/
structure EventStream (Ev : Type) where
  budget : StreamBudget
  /-- The SSE `event` field of every event, or `none` for the default
  (`message`). -/
  eventName : Option EventName := none
  /-- The SSE `id` of an event, or `none` to send it without one. A client
  that reconnects sends the last id it saw as `Last-Event-ID` (WHATWG HTML
  §9.2.4), so an id is what makes a stream RESUMABLE; what it means is the
  producer's (a cursor into whatever the stream is a view of). -/
  eventId : Ev → Option EventId := fun _ => none
  /-- The reconnection time to announce before the first event (`retry:`,
  milliseconds), or `none` to leave the client's default. -/
  retryMs : Option Nat := none
  produce : (emit : Ev → Async Unit) → ContextAsync Unit

-- A stream's `ApiType` (its JSON form `null`, its schema `null`, and the
-- schema of one EVENT, `ApiType.eventSchema?`) is in `Ndugueo.Route`, beside
-- the class.

/-- A stream is answered in the API form when refused. -/
instance {Ev : Type} : ResponseKind (EventStream Ev) := ⟨.eventStream⟩

/-- What the envelope carries: a stream already rendered to SSE frames.
**Private constructor** — the only mint is `EventStream.toResponse`, so every
event on the wire went through `encodeEvent`. -/
structure ResponseStream where
  private mk ::
  budget : StreamBudget
  run : (Frame → Async Unit) → ContextAsync Unit
  /-- **What to do when the stream is never started**: the budget refused it
  (`ResponseStream.respond`'s `503`), so `run` is never called. A stream whose
  producer is work already under way (`Ndugueo.EventsThen`: a handler that has
  emitted its first event) must be told, or that work runs on, handing its next
  event to a channel nobody will read. Nothing for a stream whose `run` is the
  whole of its work (`EventStream.toResponse`). Added 2026-11-21. -/
  abandon : BaseIO Unit

/-- **One event's frame**: `text` as its data, under `name`, with `id` if it
has one. The framing of every event this stack sends — a live stream's
(`EventStream.toResponse`) and a planned one's (`EventBatch.frames`) — so the
two cannot disagree about the `data:` lines or the blank line that dispatches
an event. The text is the caller's (compact JSON for a typed event); that it
cannot forge an event is `Whatwg.EventStream.encode_lines`. -/
def eventFrame (name : Option EventName) (id : Option EventId) (text : String) : Frame :=
  .event { name, id, data := text.toList }

/-- Render a typed stream: each event's data is its compact JSON, which
`encodeEvent` writes as `data:` lines (JSON's own escaping means one line, but
the encoder does not rely on it). -/
@[no_expose] def EventStream.toResponse {Ev : Type} [Json.Encode Ev] (s : EventStream Ev) : ResponseStream :=
  ⟨s.budget, fun emitFrame => do
    if let some ms := s.retryMs then emitFrame (.retry ms)
    s.produce fun ev =>
      emitFrame (eventFrame s.eventName (s.eventId ev) (jsonText (Json.encode ev))),
   pure ()⟩

/-- **A stream of texts the caller has already rendered**, each sent as one SSE
event under the name given with it — the mint `Ndugueo.EventsThen` streams
through, whose events are a route's typed `Ev`s (`jsonText (Json.encode ev)`)
and whose last event is the text its plain response would have carried
(`EventsThen.finalTextOf`). Every frame still goes through `encodeEvent`
(`data:` lines, the injection theorem); what the caller chooses is the text,
not the bytes. No `id` (MCP 2026-07-28 has no resumption) and no `retry`.
`abandon` is told if the budget refuses the stream (`ResponseStream.abandon`). -/
@[no_expose] def ResponseStream.ofTexts (budget : StreamBudget) (abandon : BaseIO Unit)
    (run : (emit : Option EventName → String → Async Unit) → ContextAsync Unit) : ResponseStream :=
  ⟨budget, fun emitFrame => run fun name text => emitFrame (eventFrame name none text),
   abandon⟩

/-! ## A stream whose frames are known before it starts

A live stream (`EventStream`) is a producer: a host runs it in `IO` while the
client reads. Some hosts have no `IO` to run one — a Worker module is a pure
program stepped by its driver — and some streams have nothing to produce: the
events are a value the handler computed (a snapshot, a batch, a reply). Those
streams are DATA, and `EventBatch` is the type that says so: the route's `Out`,
whose envelope is the SSE document of its frames (`BodyPlan.events`), written
by both hosts with the same bytes (`streamWrites`). -/

/-- **A batch of typed events, sent as one `text/event-stream` document**: a
route's `Out`. Each event is `Ev`'s encoding as its data (`eventFrame`), in
order; there is no `id` and no `retry` (a batch is not resumed). The schema the
document publishes is `Ev`'s, as the schema of one event (`ApiType.eventSchema?`,
beside the class in `Ndugueo.Route`).

Why a type of its own, and not `EventStream Ev` with a producer that emits a
list: a host that cannot run `IO` (a Worker host) can only serve a stream its
program already computed, and a `ResponseStream` is opaque to a host — it holds
a closure. The frames of a batch are a value, so every host can send it, and a
program can build it. -/
structure EventBatch (Ev : Type) where
  /-- The SSE `event` field of every event, or `none` for the default
  (`message`). -/
  eventName : Option EventName := none
  events : List Ev

/-- A batch is answered in the API form when refused (a `401`, never a
redirect an `EventSource` would follow). -/
instance {Ev : Type} : ResponseKind (EventBatch Ev) := ⟨.eventStream⟩

/-- **The frames of a batch**: each event's own (`eventFrame`), in order — the
same framing a live stream gives the same events. -/
def EventBatch.frames {Ev : Type} [Json.Encode Ev] (b : EventBatch Ev) : List Frame :=
  b.events.map fun ev => eventFrame b.eventName none (jsonText (Json.encode ev))

/-- **The writes a planned stream is sent as**: one per frame, each frame's
`encodeFrame` characters, in order. The native host writes them one at a time
on the connection (`WireResponse.send`); the Worker's `Outbound` carries them
as its chunks (the Worker host's `Wire`). One function, so "the two hosts send the
same bytes" is one fact rather than two that must be kept equal, and the
bytes are the format's (`Whatwg.EventStream`). -/
def streamWrites (fs : List Frame) : List (List Char) := fs.map Whatwg.EventStream.encodeFrame

/-! ## The driver -/

/-- One step of the driver's loop. -/
private inductive Step where
  | frame (f : Option Frame)
  | idle
  | gone
  | deadline

/-- The heartbeat frame: an empty comment. -/
def heartbeat : Frame := .comment { chars := [] }

private def nowNs : BaseIO Nat := IO.monoNanosNow

/-- Run the stream: the producer in a task of its own, this loop the only
writer of `out`. Never throws; everything it acquired is released in its
`finally`. -/
@[no_expose] def ResponseStream.drive (rs : ResponseStream) (conn : CancellationContext)
    (out : Body.Stream) : Async Unit := do
  let policy := rs.budget.policy
  let t0 ← nowNs
  let ch : CloseableChannel Frame ← CloseableChannel.new (some 0)
  let prodCtx ← conn.fork
  let events ← IO.mkRef 0
  let beats ← IO.mkRef 0
  let bytes ← IO.mkRef 0
  let first ← IO.mkRef (none : Option Nat)
  let failure ← IO.mkRef (none : Option String)
  let emit : Frame → Async Unit := fun f => do
    match ← await (← ch.send f) with
    | .ok () => pure ()
    | .error _ => throw (IO.userError "event stream closed: the client has gone or the stream ended")
  background do
    try rs.run emit prodCtx
    catch e => failure.set (some (toString e))
    finally discard <| EIO.toBaseIO ch.close
  let write (f : Frame) : Async Unit := do
    let bs := (String.ofList (Whatwg.EventStream.encodeFrame f)).toUTF8
    out.send (Chunk.ofByteArray bs)
    bytes.modify (· + bs.size)
  let deadlineAt := t0 + policy.maxDurationMs * 1000000
  let mut ending : StreamEnd := .finished
  try
    let mut draining := false
    let mut running := true
    while running do
      let now ← nowNs
      let left := if draining then policy.graceMs else (deadlineAt - now) / 1000000
      let wait := if draining then policy.graceMs else min policy.heartbeatMs left
      let step ← Selectable.one #[
        .case ch.recvSelector (fun x => pure (Step.frame x)),
        .case (← Selector.sleep (.ofNat wait)) (fun _ => do
          if draining then pure Step.deadline
          else if (← nowNs) ≥ deadlineAt then pure Step.deadline
          else pure Step.idle),
        .case conn.doneSelector (fun _ => pure Step.gone) ]
      match step with
      | .frame (some f) =>
        write f
        match f with
        | .event _ =>
          events.modify (· + 1)
          if (← first.get).isNone then first.set (some ((← nowNs) - t0))
        | .comment _ | .retry _ => pure ()
      | .frame none =>
        running := false
        if !draining then
          ending := match ← failure.get with
            | some m => .producerFailed m
            | none => .finished
      | .idle =>
        write heartbeat
        beats.modify (· + 1)
      | .gone =>
        ending := .clientGone
        running := false
      | .deadline =>
        if draining then running := false
        else
          ending := .deadline
          draining := true
          prodCtx.cancel .deadline
  catch _ =>
    -- `out.send` throws once the connection has closed the body.
    ending := .clientGone
  finally
    prodCtx.cancel .cancel
    discard <| EIO.toBaseIO ch.close
    rs.budget.release
  let report : StreamReport :=
    { events := ← events.get, heartbeats := ← beats.get, bytes := ← bytes.get
      firstFrameNs := ← first.get, durationNs := (← nowNs) - t0, ending }
  try rs.budget.report report catch _ => pure ()

/-! ## The head -/

/-- The response fields a stream's head carries beyond its media type:
`Cache-Control: no-cache` because an intermediary that caches a stream replays
stale events; `X-Accel-Buffering: no` because nginx otherwise buffers the body
and the client sees the events in a burst at the end — the exact failure
streaming exists to remove. Since 2026-11-10 they are written with the rest of
the head by `applyEnvelope`, from `Envelope.typedFields` (`Ndugueo.WireFields`),
so that the distinct-names check sees them; their names live in
`Ndugueo.ResponseFields`. `Retry-After` on a refusal. -/
def streamCacheControl : CacheControl := .noCache
def streamAccelBuffering : String := "no"
def retryAfterFieldName : Header.Name := ⟨"retry-after", by decide, by decide⟩

/-- The refusal a stream over budget gets: `503` with `Retry-After`. Built
before any stream starts, so it is an ordinary response. -/
def streamBusyStatus : Status := .serviceUnavailable

/-- `Retry-After`, in seconds: one heartbeat, rounded up. -/
def StreamPolicy.retryAfterSecs (p : StreamPolicy) : Nat := (p.heartbeatMs + 999) / 1000

/-- The content of the refusal a stream over budget gets, as JSON. Its head
(status, `Retry-After`, the content type) is `ResponseStream.busyResponse`
(`Ndugueo.WireFields`), planned with every other response. -/
def streamBusyBody : String :=
  jsonText (strObj [("error", "stream_capacity"),
    ("detail", "this server is at its limit of concurrent event streams; retry later")])

/-- **Start a stream, or refuse it.** Called by `WireResponse.send` for a
response whose content is a stream: takes a budget slot, and on success sends
the head and hands the body to `drive`, which releases the slot. Without a slot
it sends `refuse` — the planned `503` (`ResponseStream.busyResponse`), passed
in rather than built here, so the refusal's fields are in a list a theorem
reads (`busyResponse_disciplined`) instead of a chain of `.header` calls no
theorem reaches, which is how it was written until 2026-11-10. -/
@[no_expose] def ResponseStream.respond (rs : ResponseStream) (builder : Response.Builder)
    (refuse : ContextAsync (Std.Http.Response Body.Any)) :
    ContextAsync (Std.Http.Response Body.Any) := do
  if !(← rs.budget.tryAcquire) then
    -- The stream never starts: whatever is producing it is told
    -- (`ResponseStream.abandon`), then the planned `503` is sent.
    rs.abandon
    return ← refuse
  let conn ← ContextAsync.getContext
  -- The head's fields (`Content-Type: text/event-stream`, `Cache-Control`,
  -- `X-Accel-Buffering`) are already on `builder`: `WireResponse.send` folds
  -- them from `WireResponse.lines`, the list the theorems read.
  let resp ← builder
    |>.stream (fun out => rs.drive conn out)
  return resp

end Ndugueo
