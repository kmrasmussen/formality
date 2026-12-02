-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Deriving -- shake: keep (`deriving Ndugueo.ApiType` runs its handler)
public import Check.Race
public import McpNdugueo.Http
public import NdugueoNative.Server
public import Std.Http.Server
-- A test's reading of the clocks for the in-process `respondLive` (no dispatcher stamps it).
public import NdugueoTesting

public section
@[expose] section

/-!
# Cancellation, observed — what the theorems cannot reach

`Ndugueo.EventsThenTheory` states the transport's decisions (nothing sent
after a close; a close in flight cancels the work; events then the answer,
then nothing), and `Mcp.Cancel` the dispatcher's (a cancelled request's
progress reaches no transport). What no theorem can say is that the live path
is wired to them, that the handler's thread is released, and that a real
socket closing is noticed at all. These checks say it, for `mcptest`.

**The fixture**: `holdTool`, a tool that emits one
progress notification, then meets the test at a `Check.Race.Rendezvous`
(`reached`), then waits — at a second rendezvous (`release`) in process, or
until it is told it is cancelled over a socket — and then does what a tool
that ignored the cancellation would do: emits a second progress and replies.
Every step after the first notification is ordered by a meeting point the test
controls, never by a sleep; a meeting point has a patience, so a broken
implementation fails the check instead of hanging the build.

The one wait that is a poll: over a real socket the test cannot know when the
server has noticed the close, so the fixture waits for `Call.cancelled` to say
so, checking every millisecond, up to the same patience — the condition it
waits for is the fact under test, not a guess at how long something takes.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)
open Std Std.Async Std.Http Std.Async.TCP
open Ndugueo (StreamBudget StreamPolicy)

namespace McpCancelChecks

/-- The fixture's input: `wait` — `release` (in process: wait at the second
meeting point), `quiet` (the same, with no progress before it, so the request
has no stream yet when it is held), or `cancel` (over a socket: wait until
told). -/
structure HoldArgs where
  wait : String
  deriving Ndugueo.ApiType

/-- One run of the fixture: its meeting points, and what it saw. -/
structure Hold where
  reached : Check.Race.Rendezvous
  release : Check.Race.Rendezvous
  sawCancel : IO.Ref (Option Bool)

def Hold.new : IO Hold := do
  return { reached := ← Check.Race.Rendezvous.new 2, release := ← Check.Race.Rendezvous.new 2
           sawCancel := ← IO.mkRef none }

/-- Wait until `call.cancelled` says so, or the patience runs out. -/
def awaitCancelled (cancelled : IO Bool) (patienceMs : Nat := Check.Race.defaultPatienceMs) : IO Bool := do
  let deadline := (← IO.monoMsNow) + patienceMs
  repeat
    if ← cancelled then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 1
  return false

/-- **The cancellation fixture.** -/
def holdTool (h : Hold) : Tool IO :=
  { In := HoldArgs, returns := .content, name := ⟨"hold", by decide⟩, title := none
    description := some "Test fixture: emits progress, then holds until the test (or a cancellation) lets it go."
    annotations := none, objectInput := rfl
    handler := fun a call => do
      if a.wait != "quiet" then call.progress 1 (some 2) (some "started")
      let _ ← h.reached.arrive
      if a.wait == "cancel" then
        let _ ← awaitCancelled call.cancelled
      else
        let _ ← h.release.arrive
      h.sawCancel.set (some (← call.cancelled))
      -- What a tool that ignored the cancellation would do next.
      call.progress 2 (some 2) (some "after the close")
      pure (.complete (.ok [.text "done"])) }

def holdServer (key : Crypto.Aead.Key .aes256Gcm) (h : Hold) : Server IO :=
  { info := { name := "cancel-fixture", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [holdTool h], uniqueNames := by simp
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    stateSeal := aeadSeal key, stateTtl := 60 }

def holdParams (wait : String) : JsonValue :=
  .obj [("name", .str "hold"), ("arguments", .obj [("wait", .str wait)]),
    (MetaKey.field, .obj [(MetaKey.protocolVersion, .str protocolVersion),
      (MetaKey.clientCapabilities, .obj []), (MetaKey.progressToken, Json.encode (9 : Nat))])]

/-- Wait for `t`, at most `ms`. `none`: it did not finish (a hang, reported).
A poll, as `Check.Race.Rendezvous.arrive` is: a timer task would outlive the
check and hold the process open for its whole patience. -/
def within {α : Type} (t : Task α) (ms : Nat := Check.Race.defaultPatienceMs) : IO (Option α) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if ← IO.hasFinished t then return some t.get
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 1
  return none

/-- The progress value of a `notifications/progress` message. -/
def progressOf (j : JsonValue) : Option Nat :=
  if j.lookup "method" == some (.str "notifications/progress") then
    ((j.lookup "params").bind (·.lookup "progress")).bind fun p => (Json.decode p).toOption
  else none

/-- A promise's value as an `Option` task (`none` if it is dropped). -/
def promised {α : Type} [Nonempty α] (p : IO.Promise α) : Task (Option α) := p.result?

/-- One request, answered in process: the endpoint's work for `req`
(`McpHttp.respondLive`), decided by Ndugueo (`EventsThen.answer`) on the
connection `conn`. -/
def answerIn (s : Server IO) (budget : StreamBudget) (req : Request) (conn : CancellationContext)
    (settled : McpHttp.Settled → IO Unit) : IO (Ndugueo.Answered JsonValue McpHttp.Reply) := do
  let et ← McpHttp.respondLive s budget (Ndugueo.Testing.requestTime (← Crypto.unixNow)) req (settled := settled)
  Async.block ((et.answer McpHttp.finalText).runIn conn)

/-- An event's message, as the client reads it: its data, parsed. -/
def messageOf (f : Whatwg.EventStream.Frame) : Option JsonValue :=
  match f with
  | .event ev => (Rfc8259.JsonValue.parse (String.ofList ev.data)).toOption
  | _ => none

/-! ## In process: `respondLive` with a connection the test closes -/

def inProcess (check : String → Bool → String → IO Unit) (key : Crypto.Aead.Key .aes256Gcm) :
    IO Unit := do
  let h ← Hold.new
  let s := holdServer key h
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let settled : IO.Promise McpHttp.Settled ← IO.Promise.new
  let req : Request := { id := .int 1, method := "tools/call", params := some (holdParams "release") }
  let conn ← CancellationContext.new
  let reply ← answerIn s budget req conn (fun x => settled.resolve x)
  match reply with
  | .stream rs =>
    -- Play Ndugueo's driver: the producer runs in a context forked from the
    -- connection's, and every event it hands over is recorded — including
    -- any attempt after the close, which a real connection would drop.
    let wire ← IO.mkRef (#[] : Array JsonValue)
    let firstSeen : IO.Promise Unit ← IO.Promise.new
    let emitFrame : Whatwg.EventStream.Frame → Async Unit := fun f => do
      if let some j := messageOf f then
        wire.modify (·.push j)
        firstSeen.resolve ()
    let prodCtx ← conn.fork
    let produced ← IO.asTask (Async.block ((rs.run emitFrame).runIn prodCtx))
    let seen ← within (promised firstSeen)
    check "cancel (in process): the first progress reaches the stream" seen.isSome ""
    let met ← h.reached.arrive
    check "cancel (in process): the fixture is held after its first progress" met ""
    -- The client closes the stream.
    prodCtx.cancel .cancel
    let ended ← within produced
    check "cancel (in process): the stream's producer ends when the stream closes" ended.isSome ""
    let _ ← h.release.arrive
    let done ← within (promised settled)
    check "cancel (in process): the handler's thread is released and its work settles (no blocked hand-over)"
      done.isSome ""
    check "cancel (in process): the handler is told — Call.cancelled is true after the close"
      ((← h.sawCancel.get) == some true) s!"{← h.sawCancel.get}"
    check "cancel (in process): the request settles as cancelled (reported for the log)"
      (match done with | some (some x) => x.cancelled && x.id == .int 1 | _ => false) ""
    let sent := (← wire.get).toList
    check "cancel (in process): nothing is sent after the close — the stream carried the first progress only"
      (sent.map progressOf == [some 1]) (toString (sent.map jsonText))
  | _ => check "cancel (in process): the call commits to a live stream on its first progress" false ""

/-- And a request answered without a close is not cancelled, and its stream
ends with the response (`Ndugueo.EventsThen.run_events_then_answer`, through
the live path). -/
def inProcessAnswered (check : String → Bool → String → IO Unit) (key : Crypto.Aead.Key .aes256Gcm) :
    IO Unit := do
  let h ← Hold.new
  let s := holdServer key h
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let settled : IO.Promise McpHttp.Settled ← IO.Promise.new
  let req : Request := { id := .int 2, method := "tools/call", params := some (holdParams "release") }
  let conn ← CancellationContext.new
  let reply ← answerIn s budget req conn (fun x => settled.resolve x)
  match reply with
  | .stream rs =>
    let wire ← IO.mkRef (#[] : Array JsonValue)
    let prodCtx ← conn.fork
    let produced ← IO.asTask (Async.block ((rs.run fun f => do
      if let some j := messageOf f then wire.modify (·.push j)).runIn prodCtx))
    let _ ← h.reached.arrive
    let _ ← h.release.arrive
    let ended ← within produced
    let done ← within (promised settled)
    check "answered (in process): the stream ends with the response" ended.isSome ""
    check "answered (in process): not cancelled; Call.cancelled was false"
      ((match done with | some (some x) => !x.cancelled | _ => false) && (← h.sawCancel.get) == some false) ""
    let sent := (← wire.get).toList
    check "answered (in process): both progress notifications, then the response, in order"
      (sent.map progressOf == [some 1, some 2, none] &&
        ((sent.getLast?.bind fun j => j.lookup "result")).isSome)
      (toString (sent.map jsonText))
  | _ => check "answered (in process): the call commits to a live stream on its first progress" false ""

/-- A request whose client leaves before anything was sent — no stream yet,
the handler held before its first notification — is cancelled too: the close
is fed to the machine in the first wait (`EventsThen.answer`, before any
item: `Ndugueo.EventsThen.run_pending_closed`). -/
def inProcessQuiet (check : String → Bool → String → IO Unit) (key : Crypto.Aead.Key .aes256Gcm) :
    IO Unit := do
  let h ← Hold.new
  let s := holdServer key h
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let settled : IO.Promise McpHttp.Settled ← IO.Promise.new
  let req : Request := { id := .int 3, method := "tools/call", params := some (holdParams "quiet") }
  let conn ← CancellationContext.new
  let answered ← IO.asTask (answerIn s budget req conn (fun x => settled.resolve x))
  let met ← h.reached.arrive
  check "cancel before any item (in process): the fixture is held before its first progress" met ""
  conn.cancel .cancel
  let r ← within answered
  check "cancel before any item (in process): the transport stops waiting when the connection ends"
    (r.isSome) ""
  let _ ← h.release.arrive
  let done ← within (promised settled)
  check "cancel before any item (in process): the handler is told, and the request settles as cancelled"
    ((match done with | some (some x) => x.cancelled | _ => false) && (← h.sawCancel.get) == some true)
    s!"{← h.sawCancel.get}"

/-! ## The hand-over, alone -/

/-- The hand-over, caught INSIDE its send: the transport never takes the
item (a send whose task never finishes, which tells the test it has been
entered); the request is cancelled; the hand-over returns. A handler's side
written as `IO.wait (← ch.send it)` never returned when a handler was inside
`progress` and its client left; the
hand-over is Ndugueo's (`Ndugueo.EventsThen.handOverWith`). -/
def handOverReleased (check : String → Bool → String → IO Unit) : IO Unit := do
  let entered : IO.Promise Unit ← IO.Promise.new
  let never : IO.Promise Unit ← IO.Promise.new
  let send : Nat → BaseIO (Task (Option Unit)) := fun _ => do
    entered.resolve ()
    return never.result?
  let gone ← CancellationToken.new
  let t ← IO.asTask (prio := .dedicated) (Ndugueo.EventsThen.handOverWith send gone 1)
  let inSend ← within (promised entered)
  check "hand-over: the send is entered" inSend.isSome ""
  gone.cancel .cancel
  let r ← within t
  check "hand-over: a send the transport never takes is released by the cancellation" r.isSome ""
  -- `never` is kept alive until here, so its task cannot complete by being dropped.
  never.resolve ()

/-- **Dependency finding, pinned** (the reason `handOver` races the token):
`Std.CloseableChannel.close` does not release a sender already waiting on a
zero-capacity channel — `close` is the producer's "no more values", and the
pending value stays receivable. If `Std` changes this, this check fails and
the docstrings that rely on it (`McpHttp`'s live delivery, `Ndugueo.Stream`'s
driver) should be revisited. -/
def stdCloseKeepsSender (check : String → Bool → String → IO Unit) : IO Unit := do
  let ch : CloseableChannel Nat ← CloseableChannel.new (some 0)
  let pending ← ch.send 1
  discard <| EIO.toBaseIO ch.close
  -- Still receivable after the close: so it was still pending, not dropped.
  let got ← ch.tryRecv
  check "std finding: a sender pending at close is not released by it (its value is still received after)"
    (got == some 1) s!"{got}"
  let r ← within pending 1000
  check "std finding: …and is released only by a receiver" (r.isSome) ""

/-! ## Through a real socket: the host notices the client leaving -/

/-- POST `body`, read until the first SSE `data:` line, then close the socket.
`true` when the first event arrived. -/
def postAndHangUp (addr : Net.SocketAddress) (body : String) : Async Bool := do
  let c ← Socket.Client.mk
  c.connect addr
  let req := "POST /mcp HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\n" ++
    "Accept: application/json, text/event-stream\r\n" ++
    s!"MCP-Protocol-Version: {protocolVersion}\r\nMcp-Method: tools/call\r\nMcp-Name: hold\r\n" ++
    s!"Content-Length: {body.utf8ByteSize}\r\n\r\n" ++ body
  c.send req.toUTF8
  let deadline := (← IO.monoMsNow) + Check.Race.defaultPatienceMs
  let mut acc := ByteArray.empty
  let mut seen := false
  while !seen do
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    let r ← Selectable.one #[
      .case (c.recvSelector 65536) (fun x => pure (some x)),
      .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure none) ]
    match r with
    | some (some bs) =>
      acc := acc ++ bs
      seen := (String.fromUTF8? acc).any (·.contains "\"progress\":1")
    | _ => break
  return seen

def overSocket (check : String → Bool → String → IO Unit) (key : Crypto.Aead.Key .aes256Gcm) :
    IO Unit := do
  let h ← Hold.new
  let settled : IO.Promise McpHttp.Settled ← IO.Promise.new
  -- A short heartbeat: the host notices a client that has gone only when a
  -- write fails, and the first write after a peer's close is accepted by
  -- the kernel (the peer answers it with a reset) — measured: the SECOND
  -- heartbeat after the close ends the stream, 10.0 s at the recommended
  -- 5 s heartbeat. 250 ms keeps this check well inside its patience.
  let budget ← StreamBudget.new 4 { heartbeatMs := 250, maxDurationMs := 60000, graceMs := 250 }
  let s := holdServer key h
  let route := Ndugueo.anyEventsRoute (fun _ => ()) McpHttp.Reply.envelope
    ({ method := .post, path := "/mcp", summary := none, reads := McpHttp.reads, bodyFormat := .raw
       handler := fun _ (_ : Ndugueo.NoBody) => pure (.ok (.now .accepted))
       handlerWithCtx := some fun _ _ ctx => do
         let req : Http.HttpRequest :=
           { origin := McpHttp.field (ctx.header McpHttp.originHeader)
             protocolVersion := McpHttp.field (ctx.header McpHttp.protocolVersionHeader)
             mcpMethod := McpHttp.field (ctx.header McpHttp.methodHeader)
             mcpName := McpHttp.field (ctx.header McpHttp.nameHeader)
             body := ctx.rawBody }
         match Http.admit Http.checkHeaders s .loopback req with
         | .answer a => pure (.ok (.now (McpHttp.ofResponse a)))
         | .dispatch r era =>
           match ctx.time? with
           | none => pure (.ok (.now (McpHttp.ofResponse (McpHttp.unstamped r))))
           | some t =>
             pure (.ok (← McpHttp.respondLive s budget t r McpHttp.ofResponse era
               (settled := fun x => settled.resolve x))) } :
      Ndugueo.Route Unit Ndugueo.NoBody (Ndugueo.EventsThen JsonValue McpHttp.Reply) Empty)
  let app : Ndugueo.App Unit :=
    { info := { title := "cancel-fixture", version := "0" }, env := (), routes := [route]
      routesDistinct := by simp, staticDir := none
      deployment := .anyHost "a loopback test fixture with no cookies" }
  let handler : Server.StatelessHandler :=
    { onRequest := Ndugueo.handle app .silent, onFailure := fun _ => pure () }
  let server ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler
    Ndugueo.serverConfig)
  let some addr := server.localAddr
    | check "cancel (socket): the fixture server is listening" false ""; return
  let body := jsonText (.obj [("jsonrpc", .str "2.0"), ("id", Json.encode (5 : Nat)),
    ("method", .str "tools/call"), ("params", holdParams "cancel")])
  let client ← IO.asTask (Async.block (postAndHangUp addr body))
  let met ← h.reached.arrive
  check "cancel (socket): the fixture is held after its first progress" met ""
  let saw ← within client
  check "cancel (socket): the client saw the first progress event, then hung up"
    (match saw with | some (.ok true) => true | _ => false) ""
  let done ← within (promised settled)
  check "cancel (socket): the host noticed the closed socket — the request settled as cancelled"
    (match done with | some (some x) => x.cancelled | _ => false) ""
  check "cancel (socket): the handler was told (Call.cancelled true)"
    ((← h.sawCancel.get) == some true) s!"{← h.sawCancel.get}"
  Async.block server.shutdown

/-- Every cancellation check. -/
def run (check : String → Bool → String → IO Unit) : IO Unit := do
  let key ← Crypto.Aead.Key.generate .aes256Gcm
  inProcess check key
  inProcessAnswered check key
  inProcessQuiet check key
  handOverReleased check
  stdCloseKeepsSender check
  overSocket check key

end McpCancelChecks
