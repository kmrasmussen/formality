-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import NdugueoNative.Server
public import Ndugueo.EventsThen
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler)
public import Std.Http.Server

public section
@[expose] section
open Std Std.Async Std.Http Std.Async.TCP Ndugueo

/-!
# `streamtest` — Ndugueo's streaming responses, against a real server

A server on an ephemeral loopback port, driven by a raw TCP client in the same
process. Everything here is a fact about scheduling, sockets and `Std.Http`'s
connection loop, so none of it is a theorem (TheoDD: not provable — the
obstacle is that every property is about the interleaving of tasks and the
kernel's socket buffers). The decoder these checks read the stream with is
the proved one (`Whatwg.EventStream.decode`).

What is checked, each with the policy shrunk so the suite runs in seconds:

1. a finite stream arrives as `text/event-stream`, chunked, and decodes to
   exactly the events the producer emitted, in order;
2. an idle stream carries heartbeats and stays open past several of them;
3. the budget: over-limit requests are `503` with `Retry-After`, before any
   stream starts; a slot comes back when its stream ends. The two streams
   that fill the budget are HELD by a latch the suite releases, so the third
   request provably arrives while two are in flight (below, "No timing
   windows");
4. a client that leaves is noticed: the stream's report says `clientGone`,
   the producer's context is cancelled, and the slot is released;
5. backpressure: a producer whose client does not read is held to a bounded
   number of emits ahead of the socket;
6. the deadline: `maxDurationMs` ends a stream, after the producer's closing
   event (the grace path);
7. the OpenAPI document publishes the stream route as `text/event-stream` with
   the event schema;
8. events, then the answer (`Ndugueo.EventsThen`): a route whose
   work emits nothing is answered byte for byte as the plain route returning
   the same value; one that emits is a stream of its events, then the answer
   as the last event, carrying the plain response's text; two such requests,
   their events interleaved by the suite, each receive exactly their own; a
   stream the budget refuses is `503`, and its work is told (abandoned); at
   the deadline the work is asked to finish and its answer is still the last
   event; the document publishes both media types;
9. a PLANNED stream (`EventBatch`): frames that are a value, so
   no producer, no `IO` and no budget slot — the body is
   `Whatwg.EventStream.encode` of those frames, byte for byte, which is the
   document a Worker's chunks make.

The long measurement (does `Std.Http` really cut an idle body at 10 s?) is
`streamprobe`, not this suite: it costs ten seconds by definition.

## No timing windows

A check's outcome may depend on the order of events the suite itself
controls, never on how fast the machine is. On 2026-11-20, at load ~90, the
budget check's third request was ANSWERED 200: its two "held" streams were
`/idle` streams on the shared policy, whose 1.5 s deadline (there for check
6) had ended one of them while the suite was still reading the first two
under 1 s read windows. So:

* the deadline belongs to check 6 alone: `/deadline` on `deadlineBudget`.
  The shared `budget`'s deadline is an hour, beyond the suite's own Bazel
  timeout, so no stream of checks 1–5 can end by the clock;
* the budget's two streams (`/held`) end only when the suite releases
  `latch`, or when their client leaves. Before the third request is sent the
  suite reads `budget.current = 2` — the server's own count, not an
  inference from elapsed time;
* every read and wait has a `patienceMs` BOUND, which only decides how long a
  failing check takes to say so; a passing run never waits it out. The
  bounds are not windows a slow run can fall out of.

What remains timed, and why it cannot be otherwise: the heartbeat (check 2)
is a timer by definition, though the suite now waits for two of them rather
than counting what a fixed 700 ms caught; backpressure (check 5) claims the
producer has STOPPED, a quiescence that only a pause can observe; the
deadline (check 6) is a clock.
-/

/-- How long a read or a wait may take before its check FAILS. A bound on
failure, not a window on success: every read below has a `done` condition and
every wait a predicate, so a passing run returns as soon as what it waits for
has happened, however slow the machine. -/
def patienceMs : Nat := 30000

structure Tick where
  n : Nat
  deriving ApiType

/-- A large event, so the backpressure check measures kernel buffers in
megabytes rather than in thousands of tiny events. -/
structure Big where
  n : Nat
  pad : String
  deriving ApiType

/-- 16 KiB of padding. -/
def pad16k : String := String.ofList (List.replicate 16384 'x')

structure Env where
  /-- Checks 1–5. Its deadline is beyond the suite's lifetime: no stream of
  theirs ends by the clock. -/
  budget : StreamBudget
  /-- Check 6 alone: the short deadline. -/
  deadlineBudget : StreamBudget
  /-- Released by the suite once the third request has been refused; until
  then the `/held` streams stay open (a sticky, one-shot signal: `Std`'s
  `CancellationToken` is exactly that, whatever its name). -/
  latch : Std.CancellationToken
  cancelled : IO.Ref Nat
  emitted : IO.Ref Nat
  /-- Check 8: a budget of one, for the abandoned-stream check. -/
  eventsBudget : StreamBudget
  /-- Check 8: holds `/heldEvents`' stream (and `eventsBudget`'s one slot). -/
  latch2 : Std.CancellationToken
  /-- Check 8: request `a` has handed over its first event. -/
  aFirst : IO.Ref Bool
  /-- Check 8: request `b` has handed over its first event. -/
  bFirst : IO.Ref Bool
  /-- Check 8: the refused stream's work was told it is over. -/
  abandoned : IO.Ref Bool

/-- Emit `count` ticks and finish. -/
def ticksRoute : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path := "/ticks", summary := some "three ticks"
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := env.budget
           produce := fun emit => do
             for i in [0:3] do emit ⟨i⟩ }) } : Route Env NoBody (EventStream Tick) Empty)

/-- Emit one tick, then wait until the stream is ended; record the
cancellation, and (for the deadline path) emit a closing tick. The same
producer serves `/idle` (on `budget`: it ends when the client leaves) and
`/deadline` (on `deadlineBudget`: it ends by the clock). -/
def idleOn (path : String) (budgetOf : Env → StreamBudget) : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := budgetOf env
           produce := fun emit => do
             emit ⟨0⟩
             ContextAsync.awaitCancellation
             env.cancelled.modify (· + 1)
             -- The closing event: delivered on the deadline path (the
             -- connection is still there), dropped with an exception on the
             -- client-gone path.
             try emit ⟨999⟩ catch _ => pure () }) } : Route Env NoBody (EventStream Tick) Empty)

def idleRoute : AnyRoute Env := idleOn "/idle" (·.budget)
def deadlineRoute : AnyRoute Env := idleOn "/deadline" (·.deadlineBudget)

/-- Emit one tick, then hold the stream (and its budget slot) until the suite
releases `latch` — and then FINISH, so the slot comes back by the stream
ending, not by the client leaving. Also ends if the client leaves. -/
def heldRoute : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path := "/held"
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := env.budget
           produce := fun emit => do
             emit ⟨0⟩
             let gone ← ContextAsync.doneSelector
             Selectable.one #[
               .case env.latch.selector (fun _ => pure ()),
               .case gone (fun _ => pure ()) ] }) } : Route Env NoBody (EventStream Tick) Empty)

/-- Emit large events forever, counting how many `emit` let through. -/
def floodRoute : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path := "/flood"
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := env.budget
           produce := fun emit => do
             let mut i := 0
             while !(← ContextAsync.isCancelled) do
               emit { n := i, pad := pad16k }
               env.emitted.modify (· + 1)
               i := i + 1 }) } : Route Env NoBody (EventStream Big) Empty)

/-- Wait until `flag` is set, failing (returning `false`) after `ms`: the
condition is the fact the suite orders by, not a guess at a duration. -/
def awaitFlag (flag : IO.Ref Bool) (ms : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  while !(← flag.get) do
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 5
  return true

/-! ### Check 8: events, then the answer -/

/-- The query of `/progress`: which of the two interleaved requests. -/
structure Who where
  who : String
  deriving ApiType

/-- The plain route: `{"n":7}`. -/
def plainRoute : AnyRoute Env :=
  anyRoute (fun e => e)
    ({ method := .get, path := "/plain", handler := fun _ (_ : NoBody) => pure (.ok ⟨7⟩) }
      : Route Env NoBody Tick Empty)

/-- The same answer, from an events route whose work emits nothing. -/
def quietRoute : AnyRoute Env :=
  anyEventsRoute (fun e => e) (fun _ => Envelope.plain)
    ({ method := .get, path := "/quiet"
       handler := fun env (_ : NoBody) => pure (.ok (.working
         { budget := env.budget, work := fun _ => pure ⟨7⟩ })) }
      : Route Env NoBody (EventsThen Tick Tick) Empty)

/-- Two requests whose events the suite interleaves: `a` emits 1, then waits
for `b`'s first; `b` waits for `a`'s first, emits 11, then 12; `a` then emits
2. Each answers (100, 200). Ordered by flags each sets after its `emit`
returned (the transport has taken the event), never by the clock. -/
def progressRoute : AnyRoute Env :=
  anyEventsRoute (fun e => e) (fun _ => Envelope.plain)
    ({ method := .get, path := "/progress"
       handler := fun env (w : Who) => pure (.ok (.working
         { budget := env.budget
           work := fun emit => do
             if w.who == "a" then
               emit ⟨1⟩
               env.aFirst.set true
               let _ ← awaitFlag env.bFirst patienceMs
               emit ⟨2⟩
               pure ⟨100⟩
             else
               let _ ← awaitFlag env.aFirst patienceMs
               emit ⟨11⟩
               env.bFirst.set true
               emit ⟨12⟩
               pure ⟨200⟩ })) }
      : Route Env Who (EventsThen Tick Tick) Empty)

/-- Holds `eventsBudget`'s one slot until `latch2`. -/
def heldEventsRoute : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path := "/heldEvents"
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := env.eventsBudget
           produce := fun emit => do
             emit ⟨0⟩
             let gone ← ContextAsync.doneSelector
             Selectable.one #[
               .case env.latch2.selector (fun _ => pure ()),
               .case gone (fun _ => pure ()) ] }) } : Route Env NoBody (EventStream Tick) Empty)

/-- Emits one event on the full `eventsBudget`: the stream is refused (`503`),
and the work, waiting for its request to end, must be told. -/
def refusedRoute : AnyRoute Env :=
  anyEventsRoute (fun e => e) (fun _ => Envelope.plain)
    ({ method := .get, path := "/refused"
       handler := fun env (_ : NoBody) => pure (.ok (.working
         { budget := env.eventsBudget
           work := fun emit => do
             emit ⟨1⟩
             ContextAsync.awaitCancellation
             env.abandoned.set true
             pure ⟨0⟩ })) }
      : Route Env NoBody (EventsThen Tick Tick) Empty)

/-- On the short-deadline budget: one event, then wait for the request to end;
the answer, returned after the deadline asked the work to finish, must still be
the stream's last event (MCP's graceful `subscriptions/listen` closure). -/
def eventsDeadlineRoute : AnyRoute Env :=
  anyEventsRoute (fun e => e) (fun _ => Envelope.plain)
    ({ method := .get, path := "/eventsDeadline"
       handler := fun env (_ : NoBody) => pure (.ok (.working
         { budget := env.deadlineBudget
           work := fun emit => do
             emit ⟨0⟩
             ContextAsync.awaitCancellation
             pure ⟨999⟩ })) }
      : Route Env NoBody (EventsThen Tick Tick) Empty)

/-- **Check 9: a PLANNED stream** — the frames are a value, so
the route needs no producer, no `IO` and no budget slot. This is the shape a
Worker module can send, and the body the native host writes is
`Whatwg.EventStream.encode` of the frames — the document the Worker's chunks
make (ndugueo `Ndugueo.streamWrites_flatten`). -/
def plannedRoute : AnyRoute Env :=
  anyEventBatchRoute (fun e => e)
    ({ method := .get, path := "/planned", summary := some "three ticks, planned"
       handler := fun _ (_ : NoBody) => pure (.ok
         (⟨none, [⟨0⟩, ⟨1⟩, ⟨2⟩]⟩ : EventBatch Tick)) }
      : Route Env NoBody (EventBatch Tick) Empty)

def mkApp (env : Env) : App Env :=
  { info := { title := "streamtest", version := "0" }
    env
    deployment := .anyHost "a loopback test server"
    routes := [ticksRoute, idleRoute, heldRoute, floodRoute, deadlineRoute,
      plainRoute, quietRoute, progressRoute, heldEventsRoute, refusedRoute, eventsDeadlineRoute,
      plannedRoute]
    staticDir := none }

/-! ## A raw client -/

def connect (addr : Net.SocketAddress) (path : String) : Async Socket.Client := do
  let c ← Socket.Client.mk
  c.connect addr
  c.send s!"GET {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nAccept: text/event-stream\r\n\r\n".toUTF8
  return c

/-- Read until `done` holds of what has arrived, or `ms` pass, or EOF. -/
def readFor (c : Socket.Client) (ms : Nat) (done : String → Bool := fun _ => false) :
    Async String := do
  let deadline := (← IO.monoMsNow) + ms
  let mut acc := ByteArray.empty
  let mut open_ := true
  while open_ do
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    let r ← Selectable.one #[
      .case (c.recvSelector 65536) (fun x => pure (some x)),
      .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure none) ]
    match r with
    | some (some bs) =>
      acc := acc ++ bs
      if done (String.fromUTF8! acc) then open_ := false
    | some none => open_ := false
    | none => open_ := false
  return String.fromUTF8! acc

/-- The body of a chunked response, de-chunked (good enough for a test: the
chunks are decimal-free hex lengths followed by CRLF). -/
def dechunk (raw : String) : String :=
  match raw.splitOn "\r\n\r\n" with
  | _ :: rest =>
    let body := "\r\n\r\n".intercalate rest
    -- Drop the chunk-size lines: every line that is a bare hex number.
    let lines := body.splitOn "\r\n"
    let isHex (l : String) := !l.isEmpty && l.all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f') || ('A' ≤ ch && ch ≤ 'F')
    String.join (lines.filter (!isHex ·))
  | [] => ""

def events (raw : String) : List Nat :=
  (Whatwg.EventStream.decodeString (dechunk raw)).filterMap fun w =>
    match Json.decodeText (α := Tick) (String.ofList w.data) with
    | .ok t => some t.n
    | .error _ => none

/-- Wait until `p` holds, failing after `ms`. A stream's report is sent AFTER
its slot is released (`ResponseStream.drive`'s tail), so a report is always
waited for, never read once: "the slot is back" does not order it. -/
def waitUntil (p : IO Bool) (ms : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  while !(← p) do
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 20
  return true

def main : IO UInt32 := do
  -- Checks 1–5: an hour's deadline, beyond the suite's own timeout.
  let policy : StreamPolicy := { heartbeatMs := 200, maxDurationMs := 3600000, graceMs := 150 }
  -- Check 6: the deadline under test.
  let deadlinePolicy : StreamPolicy := { heartbeatMs := 200, maxDurationMs := 1500, graceMs := 150 }
  let reports ← IO.mkRef (#[] : Array StreamReport)
  let budget ← StreamBudget.new 2 policy (report := fun r => reports.modify (·.push r))
  let deadlineBudget ← StreamBudget.new 1 deadlinePolicy (report := fun r => reports.modify (·.push r))
  let eventsBudget ← StreamBudget.new 1 policy
  let env : Env :=
    { budget, deadlineBudget, latch := ← Std.CancellationToken.new
      cancelled := ← IO.mkRef 0, emitted := ← IO.mkRef 0
      eventsBudget, latch2 := ← Std.CancellationToken.new
      aFirst := ← IO.mkRef false, bFirst := ← IO.mkRef false, abandoned := ← IO.mkRef false }
  let app := mkApp env
  let handler : Server.StatelessHandler :=
    { onRequest := handle app .silent, onFailure := fun _ => pure () }
  -- `serverConfig`, as `Ndugueo.run` serves: `Std.Http` writes no `Date`, so
  -- a `Date` on the wire is the dispatcher's.
  let server ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler serverConfig)
  let some addr := server.localAddr | IO.eprintln "no local address"; return 2
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (ok : Bool) : IO Unit := do
    if ok then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else failed.modify (·.push name); IO.println s!"  FAIL {name}"

  -- 1. A finite stream.
  let raw ← Async.block do
    let c ← connect addr "/ticks"
    readFor c patienceMs (fun s => s.endsWith "0\r\n\r\n")
  -- Field names are case-insensitive (RFC 9110 §5.1); Std.Http writes them
  -- capitalised.
  let head := ((raw.splitOn "\r\n\r\n").headD "").toLower
  check "finite stream: 200" (raw.startsWith "HTTP/1.1 200")
  check "finite stream: text/event-stream; charset=utf-8"
    ((head.splitOn "content-type: text/event-stream; charset=utf-8").length == 2)
  check "finite stream: chunked" ((head.splitOn "transfer-encoding: chunked").length == 2)
  check "finite stream: no-cache" ((head.splitOn "cache-control: no-cache").length == 2)
  check "finite stream: decodes to exactly the emitted events" (events raw == [0, 1, 2])
  check "finite stream: the slot came back" (← waitUntil (do return (← budget.current) == 0) patienceMs)
  check "finite stream: reported as finished, 3 events"
    (← waitUntil (do return (← reports.get).any fun r => r.ending == .finished && r.events == 3) patienceMs)

  -- 2 + 4. An idle stream: heartbeats, then the client leaves. The stream
  -- cannot end by the clock (`policy`'s deadline is an hour), so the read
  -- waits for two heartbeats however long they take to arrive.
  let heartbeats (raw : String) : Nat := ((dechunk raw).splitOn ": \n").length - 1
  let raw ← Async.block do
    let c ← connect addr "/idle"
    readFor c patienceMs (fun s => heartbeats s ≥ 2)
    -- `c` goes out of scope here: Lean frees it, libuv closes the socket.
  check "idle stream: the first event arrived" (events raw == [0])
  check "idle stream: heartbeats while idle (≥ 2, at 200 ms)" (heartbeats raw ≥ 2)
  check "client gone: noticed and the slot released"
    (← waitUntil (do return (← budget.current) == 0) patienceMs)
  check "client gone: the producer's context was cancelled"
    (← waitUntil (do return (← env.cancelled.get) ≥ 1) patienceMs)
  check "client gone: reported as clientGone"
    (← waitUntil (do return (← reports.get).any fun r => r.ending == .clientGone) patienceMs)

  -- 3. The budget: two streams held, the third refused, before any stream.
  -- The order is the suite's, not the clock's: `a` and `b` are open (their
  -- first event read) and hold both slots (the server's own count says 2)
  -- BEFORE `c` is sent, and nothing can end them — no deadline in reach, the
  -- clients stay — until the suite releases `latch`. "The third request
  -- arrives while two are in flight" is then a sequence, not a race.
  let finishedBefore := ((← reports.get).filter (·.ending == .finished)).size
  -- `c`'s read is done at a complete refusal, or (a server without the
  -- budget) at an admitted stream's first event, so a failing run fails at
  -- once rather than at the patience bound.
  let answered (s : String) : Bool :=
    (s.splitOn "\r\n\r\n").length ≥ 2 && (s.endsWith "}" || (events s).length ≥ 1)
  let (r1, r2, r3, inFlight, afterRefusal, t1, t2) ← Async.block do
    let a ← connect addr "/held"
    let ha ← readFor a patienceMs (fun s => (events s).length ≥ 1)
    let b ← connect addr "/held"
    let hb ← readFor b patienceMs (fun s => (events s).length ≥ 1)
    let inFlight ← budget.current
    let c ← connect addr "/held"
    let hc ← readFor c patienceMs answered
    let afterRefusal ← budget.current
    -- Release the held streams while their clients still read: each producer
    -- returns, and its stream ENDS (terminating chunk), which is what must
    -- give the slot back.
    env.latch.cancel
    let ta ← readFor a patienceMs (·.endsWith "0\r\n\r\n")
    let tb ← readFor b patienceMs (·.endsWith "0\r\n\r\n")
    return (ha, hb, hc, inFlight, afterRefusal, ta, tb)
  check "budget: the first two streams open" (r1.startsWith "HTTP/1.1 200" && r2.startsWith "HTTP/1.1 200")
  check s!"budget: both slots held when the third request is sent ({inFlight})" (inFlight == 2)
  check "budget: the third is 503" (r3.startsWith "HTTP/1.1 503")
  check "budget: with Retry-After" ((r3.toLower.splitOn "retry-after: 1").length == 2)
  check "budget: and it is not an event stream" ((r3.splitOn "text/event-stream").length == 1)
  -- `Ndugueo.ResponseTheory.busyResponse_disciplined`: the planned 503, sent.
  check "budget: exactly one Content-Type, JSON (the planned 503)"
    ((r3.toLower.splitOn "\r\ncontent-type: ").length == 2
      && (r3.toLower.splitOn "\r\ncontent-type: application/json\r\n").length == 2)
  -- `Ndugueo.DateTheory.routedBusy_date` (2026-11-11): the 503 replaces the
  -- planned stream, so it carries that response's `Date` — the dispatcher's,
  -- in IMF-fixdate, and the only one (`Std.Http` writes none: `serverConfig`).
  let dates (r : String) : List String :=
    (((r.splitOn "\r\n\r\n").headD "").toLower.splitOn "\r\n").filter (·.startsWith "date: ")
  check s!"budget: the 503 is dated by the dispatcher, once, GMT ({dates r3})"
    (match dates r3 with | [d] => d.endsWith " gmt" | _ => false)
  check s!"budget: a stream's head is dated by the dispatcher, once, GMT ({dates r1})"
    (match dates r1 with | [d] => d.endsWith " gmt" | _ => false)
  check "budget: the refusal's JSON body"
    ((r3.splitOn "\"error\":\"stream_capacity\"").length == 2)
  check s!"budget: the refusal took no slot ({afterRefusal})" (afterRefusal == 2)
  check "budget: released, both held streams end (terminating chunk)"
    (t1.endsWith "0\r\n\r\n" && t2.endsWith "0\r\n\r\n")
  check "budget: both slots come back" (← waitUntil (do return (← budget.current) == 0) patienceMs)
  check "budget: both held streams reported as finished, not cut"
    (← waitUntil (do return ((← reports.get).filter (·.ending == .finished)).size == finishedBefore + 2) patienceMs)

  -- 5. Backpressure: connect, never read.
  let before ← env.emitted.get
  -- Sample the producer's progress while the client reads nothing. With
  -- backpressure it fills the socket buffers (kernel send + receive, a few MB
  -- on loopback) and then stops; without, it would grow without bound.
  let samples ← Async.block do
    let c ← connect addr "/flood"
    let mut xs : Array Nat := #[]
    for _ in [0:8] do
      IO.sleep 500
      xs := xs.push ((← env.emitted.get) - before)
    let _ := c
    return xs
  IO.println s!"  backpressure samples (16 KiB events emitted, every 500 ms): {samples}"
  check s!"backpressure: the producer stalls when the client does not read"
    (samples.size == 8 && samples[7]! == samples[5]! && samples[7]! > 0)
  check "backpressure: the stalled stream ends and frees its slot after the client leaves"
    (← waitUntil (do return (← budget.current) == 0) patienceMs)

  -- 6. The deadline, and the producer's closing event within the grace.
  let raw ← Async.block do
    let c ← connect addr "/deadline"
    readFor c patienceMs (fun s => s.endsWith "0\r\n\r\n")
  check "deadline: the stream ends by itself (terminating chunk)" (raw.endsWith "0\r\n\r\n")
  check "deadline: the closing event was delivered" (events raw == [0, 999])
  check "deadline: reported as deadline"
    (← waitUntil (do return (← reports.get).any fun r => r.ending == .deadline && r.events == 2) patienceMs)

  -- 7. The document.
  let doc := (buildDoc app.info app.routes).toJson
  let content := memberD (memberD (memberD (memberD (memberD doc "paths") "/ticks") "get")
    "responses" |> (memberD · "200")) "content"
  check "openapi: the stream route is text/event-stream"
    ((content.lookup "text/event-stream").isSome && (content.lookup "application/json").isNone)
  check "openapi: its x-itemSchema's data carries the event schema"
    ((memberD (memberD (memberD (memberD (memberD content "text/event-stream") "x-itemSchema")
      "properties") "data") "contentSchema") == Json.Schema.toValue (Json.Schema.schemaOf Tick))

  -- 8. Events, then the answer (`Ndugueo.EventsThen`).
  -- The head without its `Date` line (the one field that differs between two
  -- responses a second apart), then the body.
  let undated (r : String) : String :=
    "\r\n".intercalate ((r.splitOn "\r\n").filter fun l => !l.toLower.startsWith "date: ")
  let complete (s : String) : Bool := (s.splitOn "\r\n\r\n").length ≥ 2 && s.endsWith "}"
  let (plain, quiet) ← Async.block do
    let p ← connect addr "/plain"
    let rp ← readFor p patienceMs complete
    let q ← connect addr "/quiet"
    let rq ← readFor q patienceMs complete
    return (rp, rq)
  check "events: a work that emits nothing is answered 200 application/json"
    (quiet.startsWith "HTTP/1.1 200" && (quiet.toLower.splitOn "content-type: application/json").length == 2)
  check "events: …byte for byte as the plain route returning the same value (Date aside)"
    (undated plain == undated quiet && !plain.isEmpty)
  -- Two requests, their events interleaved by the suite (`progressRoute`).
  let finals (raw : String) : List String :=
    (Whatwg.EventStream.decodeString (dechunk raw)).map fun w => String.ofList w.data
  let (ra, rb) ← Async.block do
    let a ← connect addr "/progress?who=a"
    let b ← connect addr "/progress?who=b"
    let ra ← readFor a patienceMs (·.endsWith "0\r\n\r\n")
    let rb ← readFor b patienceMs (·.endsWith "0\r\n\r\n")
    return (ra, rb)
  check "events: an emitting work's answer is a 200 text/event-stream"
    (ra.startsWith "HTTP/1.1 200" && (ra.toLower.splitOn "content-type: text/event-stream").length == 2)
  check s!"events: request a receives its events in order, then its answer, and nothing else ({events ra})"
    (events ra == [1, 2, 100])
  check s!"events: request b likewise — no event of a reached b, none of b reached a ({events rb})"
    (events rb == [11, 12, 200])
  check "events: the last event carries the plain response's text for the answer"
    ((finals ra).getLast? == some "{\"n\":100}" && (finals rb).getLast? == some "{\"n\":200}")
  check "events: both streams released their slots"
    (← waitUntil (do return (← budget.current) == 0) patienceMs)
  -- A stream the budget refuses: `503`, and its work is told.
  let (rh, rr) ← Async.block do
    let h ← connect addr "/heldEvents"
    let hh ← readFor h patienceMs (fun s => (events s).length ≥ 1)
    let r ← connect addr "/refused"
    let rr ← readFor r patienceMs complete
    env.latch2.cancel
    let _ ← readFor h patienceMs (·.endsWith "0\r\n\r\n")
    return (hh, rr)
  check "events, over budget: the holding stream is open" (rh.startsWith "HTTP/1.1 200")
  check "events, over budget: the work's first event finds no slot — 503" (rr.startsWith "HTTP/1.1 503")
  check "events, over budget: the refused stream's work is told (ResponseStream.abandon)"
    (← awaitFlag env.abandoned patienceMs)
  -- The deadline: the work is asked to finish, and its answer is still sent.
  let rd ← Async.block do
    let c ← connect addr "/eventsDeadline"
    readFor c patienceMs (·.endsWith "0\r\n\r\n")
  check s!"events, deadline: the work's answer is the last event within the grace ({events rd})"
    (events rd == [0, 999])
  let pdoc := memberD (memberD (memberD (memberD (memberD doc "paths") "/progress") "get")
    "responses" |> (memberD · "200")) "content"
  check "openapi: an events route publishes application/json with the answer's schema"
    (memberD (memberD pdoc "application/json") "schema" == Json.Schema.toValue (Json.Schema.schemaOf Tick))
  check "openapi: …and text/event-stream whose items are an event or the answer"
    ((memberD (memberD (memberD (memberD (memberD pdoc "text/event-stream") "x-itemSchema")
      "properties") "data") "contentSchema")
      == .obj [("anyOf", .arr [Json.Schema.toValue (Json.Schema.schemaOf Tick),
                              Json.Schema.toValue (Json.Schema.schemaOf Tick)])])

  -- 9. A PLANNED stream: the frames are a value, so no producer,
  -- no budget slot, no `IO`. Its body is `Whatwg.EventStream.encode` of the
  -- frames — the same document the Worker's chunks make, which is what makes
  -- the two hosts' streams one delivery (the differential compares them).
  let frames : List Whatwg.EventStream.Frame :=
    (EventBatch.frames (⟨none, [⟨0⟩, ⟨1⟩, ⟨2⟩]⟩ : EventBatch Tick))
  let raw ← Async.block do
    let c ← connect addr "/planned"
    readFor c patienceMs (·.endsWith "0\r\n\r\n")
  let head := ((raw.splitOn "\r\n\r\n").headD "").toLower
  check "planned stream: 200" (raw.startsWith "HTTP/1.1 200")
  check "planned stream: text/event-stream; charset=utf-8"
    ((head.splitOn "content-type: text/event-stream; charset=utf-8").length == 2)
  check "planned stream: chunked (one write per frame)" ((head.splitOn "transfer-encoding: chunked").length == 2)
  check "planned stream: no-cache, and a proxy told not to buffer"
    ((head.splitOn "cache-control: no-cache").length == 2
      && (head.splitOn "x-accel-buffering: no").length == 2)
  check "planned stream: decodes to exactly its frames' events" (events raw == [0, 1, 2])
  check "planned stream: the body IS the document the frames are (byte for byte)"
    (dechunk raw == String.ofList (Whatwg.EventStream.encode frames))

  -- 10. Every connection ends after `shutdown` (2026-11-18).
  -- About 2% of runs under load, the server-side connection of the FINITE
  -- stream (section 1) is left in CLOSE-WAIT forever: its keep-alive poll is
  -- parked in `Std.Async.TCP.Socket.Client.recvSelector`, which calls
  -- `(s.recv? size).block` — a blocking `Task.get` on a std worker — after
  -- `waitReadable` resolved, and that recv never completes. The worker is
  -- pinned, so Lean's exit (which joins every worker) never returns: until
  -- today the symptom was a 900 s TIMEOUT with an empty log. The core dump
  -- was read: it is a defect of the server (a leaked connection,
  -- its slot and a worker thread), so it stays a FAILURE here — named, and in
  -- seconds rather than at the timeout. Not a workaround: the client is not
  -- changed to avoid the keep-alive poll that meets it.
  Async.block server.shutdown
  let drained ← waitUntil (do return (← server.activeConnections.atomically get) == 0) 5000
  check "shutdown: every connection ended (none parked in Std's recvSelector)" drained
  let fs ← failed.get
  let rc ← Check.reportCounts "ndugueo streaming" (← passed.get) fs.size fs
  unless drained do
    -- A pinned worker would hold the process at exit (the task manager joins
    -- it) until the gate's timeout; the failure is reported, so leave now.
    IO.eprintln "streamtest: a connection did not end after shutdown; exiting without waiting for its worker"
    (← IO.getStdout).flush
    IO.Process.exit rc.toUInt8
  -- Exit now, not when every task has finished: a defect in a stream's
  -- wiring (a refused stream whose work is never told, say) leaves a work's
  -- thread waiting forever, and the runtime would wait for it at the end of
  -- `main`. The checks above have already failed it; this keeps that a
  -- failure of the run, never a hung gate (as `mcpndugueotest` does).
  (← IO.getStdout).flush
  IO.Process.exit rc.toUInt8
