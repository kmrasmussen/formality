-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Http.Introspection
public import Mcp.Channel

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpNdugueo.Http.Push` — server-initiated notifications over Streamable HTTP

The handshake-era revisions (2025-03-26 … 2025-11-25) let a server send
messages its client did not ask for, on a stream the CLIENT opens:

> "The client MAY issue an HTTP GET to the MCP endpoint. This can be used to
> open an SSE stream, allowing the server to communicate to the client,
> without the client first sending data via HTTP POST. […] The server MUST
> either return `Content-Type: text/event-stream` in response to this HTTP GET,
> or else return HTTP 405 Method Not Allowed. […] The server MAY send JSON-RPC
> requests and notifications on the stream." (2025-06-18, Transports,
> "Listening for Messages from the Server")

Claude Code opens that stream once per connection, right after its
`notifications/initialized` POST is answered `202` (`_startOrAuthSse` in
2.1.319's client, on a `202` to the initialized notification). This module is
that stream, as a facility any formality-mcp server can mount: answering the
GET `405` instead leaves a server no way to say anything of its own accord over
HTTP.

## The design: a stream is a VIEW of something the server keeps

A push here is not a message handed from one handler to another connection's
socket. It is the next page of a **feed**: something the server already keeps
and that the caller may already read (an inbox, a change log), read **through
the caller's own authorization**, from a **cursor**. Three consequences, each
the reason for the choice:

* **A dropped push loses nothing.** The feed is the source of truth; the
  stream is a hint that it moved. A stream that dies, a client that was
  asleep, a server restart — the next read from the same cursor returns what
  was missed.
* **Resumption is exact, without a replay buffer.** Each event's SSE `id` is
  its cursor (`Feed.idOf`). A client that reconnects sends the last one as
  `Last-Event-ID`; the stream restarts at that cursor (`Feed.start`). The
  spec's rule "the server MUST NOT replay messages that would have been
  delivered on a different stream" holds because the cursor is per caller (a
  different caller's stream starts from its own cursor), and the ids are
  "globally unique across all streams … with that specific client" because a
  cursor names a position in that caller's own feed.
* **Isolation is the feed's authorization, not the stream's bookkeeping.**
  The stream never decides who may see what: each read is `Feed.next` on the
  caller's evidence, re-established before every read (`reestablish`: under
  introspection the AS is asked again, so a revoked grant stops at its next
  read), and the app's own theorems about that read are the isolation theorems
  of the stream.

**Waking** (`Hub`): a writer that commits something a feed shows calls
`Hub.wake k`; every stream subscribed under `k` re-reads. A wake carries no
content, so waking a stream that has nothing new costs a read and leaks
nothing. It is lossless: a stream subscribes BEFORE its first read, and its
wake slot is a one-place channel (`trySend`), so a wake that arrives while it
is reading is kept for the next wait, and many wakes coalesce into one read.
A floor interval (`Listen.floorMs`) re-reads anyway, so a write the hub never
heard of (another process) is seen within it.

## Lifetime, backpressure, reconnection — decided

* **Lifetime**: Ndugueo's `StreamPolicy` (`maxDurationMs`, an hour by
  default), the stream's budget slot, and the caller's evidence: a stream
  whose re-admission fails, or whose feed says it no longer applies (e.g.
  the grant was rebound), ENDS. The client then reconnects, and a `401`
  starts its OAuth refresh (2.1.319: `onUnauthorized`, then retry).
* **Backpressure**: Ndugueo's rendezvous emit — the producer runs at most one
  event ahead of what the socket took — so a slow client slows only its own
  read loop. Nothing is queued per stream but the one wake slot.
* **Reconnection**: every stream announces `retry: Listen.retryMs` before its
  first event. Claude Code 2.1.319 reconnects a closed GET stream with at
  most TWO attempts (`maxRetries: 2`, no override), each after `retry` ms when
  the server sent one (1 s, then 1.5 s otherwise). So the server's `retry` is
  how long a restart may take before the client gives the stream up for the
  rest of its session: 10 s by default → a 20 s outage is survived. A client
  that gave up still has every tool, and the feed still has every message.
* **Last-Event-ID**: supported (above). The handshake-era revisions all
  define it (2025-03-26 "Resumability and Redelivery" onwards).

## Sessions: none

`Mcp-Session-Id` is not issued (see `Mcp.Http`, "Two eras"): routing is by
the caller's evidence, not by a session. What that costs, stated: "The server
MUST NOT broadcast the same message across multiple streams" is about one
client's streams; without sessions, two GET streams under one credential are
indistinguishable from two clients, and both are served. Claude Code opens
one per connection.

## Framework gaps, stated

* `Accept: text/event-stream` (which the client MUST send on this GET) is not
  checked: `Accept` is reserved in Ndugueo — reading it as a plain string does
  not compile — until it has a typed parser. A GET without it is answered with
  the stream.
-/

open Ndugueo Std.Http Mcp
open Oauth.ResourceServer (Admission Admitted Pending)
open Whatwg.EventStream (EventId)

namespace McpHttp.Push

/-! ## The hub -/

/-- **Where writers wake streams.** Subscriptions are keyed by `K`; a wake
for `k` reaches exactly the subscriptions made under `k` (`Hub.targets`). -/
structure Hub (K : Type) where
  private mk ::
  private state : Std.Mutex (Nat × List (Nat × K × Std.CloseableChannel Unit))

/-- The subscriptions a wake for `k` reaches, as a pure function of the
subscription list — the hub's whole routing decision. -/
def targets {K : Type} [BEq K] {α : Type} (subs : List (Nat × K × α)) (k : K) : List (Nat × K × α) :=
  subs.filter (·.2.1 == k)

theorem targets_key {K : Type} [BEq K] [LawfulBEq K] {α : Type} (subs : List (Nat × K × α)) (k : K) :
    ∀ x ∈ targets subs k, x.2.1 = k := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

theorem targets_complete {K : Type} [BEq K] [LawfulBEq K] {α : Type} (subs : List (Nat × K × α)) (k : K) :
    ∀ x ∈ subs, x.2.1 = k → x ∈ targets subs k := by
  intro x hx he
  exact List.mem_filter.mpr ⟨hx, by simpa using he⟩

@[no_expose] def Hub.new {K : Type} : BaseIO (Hub K) := do
  return ⟨← Std.Mutex.new (0, [])⟩

/-- Subscribe under `k`: an id (for `unsubscribe`) and the one-place wake slot. -/
@[no_expose] def Hub.subscribe {K : Type} (h : Hub K) (k : K) : BaseIO (Nat × Std.CloseableChannel Unit) := do
  let ch ← Std.CloseableChannel.new (some 1)
  h.state.atomically do
    let (n, subs) ← get
    set (n + 1, (n, k, ch) :: subs)
    return (n, ch)

@[no_expose] def Hub.unsubscribe {K : Type} (h : Hub K) (id : Nat) : BaseIO Unit :=
  h.state.atomically do
    let (n, subs) ← get
    set (n, subs.filter (·.1 != id))

/-- **Wake every stream subscribed under `k`.** Never blocks: a slot already
holding a wake keeps it (the wakes coalesce). -/
@[no_expose] def Hub.wake {K : Type} [BEq K] (h : Hub K) (k : K) : BaseIO Unit := do
  let subs ← h.state.atomically do return (← get).2
  for (_, _, ch) in targets subs k do
    discard <| ch.trySend ()

/-- How many streams are subscribed (for tests and diagnostics). -/
@[no_expose] def Hub.size {K : Type} (h : Hub K) : BaseIO Nat :=
  h.state.atomically do return (← get).2.length

/-! ## The feed -/

/-- Why a stream was not opened. -/
inductive Refused where
  /-- The caller's grant does not cover reading the feed: `403
  insufficient_scope` or `401 invalid_token`, with the challenge. -/
  | authz (r : AuthzRefusal)
  /-- The feed does not apply to this caller (e.g. a grant bound to nothing):
  `403` with the reason, no challenge — no scope would help. -/
  | notApplicable (why : String)
  /-- The feed could not be read: `503`. -/
  | unavailable (why : String)

/-- **What a stream is a view of**, for a caller with evidence `P`. -/
structure Feed (P : Type) where
  Cursor : Type
  /-- The SSE `id` a cursor is sent as. -/
  idOf : Cursor → EventId
  /-- Where a stream opened with this `Last-Event-ID` (or none) starts. A
  value that is not one of this caller's cursors starts at the feed's head:
  replaying from a cursor the caller cannot have seen would be a guess. -/
  start : P → Option String → IO (Except Refused Cursor)
  /-- What is new after a cursor, oldest first, each with the cursor it
  advances to, and the cursor after the whole read (which may be past the
  last notification: a feed may skip entries it does not push). An error
  ENDS the stream (the client reconnects, and `start` decides again). -/
  next : P → Cursor → IO (Except String (List (Cursor × Notification) × Cursor))

/-- How a GET stream behaves. -/
structure Listen where
  /-- Re-read at least this often, woken or not (writes the hub never heard of). -/
  floorMs : Nat := 30000
  /-- The `retry:` the stream announces (see the module docstring). -/
  retryMs : Nat := 10000

/-- **The producer**: subscribe, then read, emit, wait, re-admit, read … until
the stream ends. -/
@[no_expose] def produce {P K : Type} [BEq K] (feed : Feed P) (hub : Hub K) (key : K)
    (reestablish : IO (Except String P)) (p0 : P) (c0 : feed.Cursor) (floorMs : Nat)
    (emit : Pushed → Std.Async.Async Unit) : Std.Async.ContextAsync Unit := do
  let (sid, slot) ← liftM (m := BaseIO) (hub.subscribe key)
  try
    let mut p := p0
    let mut c := c0
    let mut go := true
    while go do
      match ← liftM (m := IO) (feed.next p c) with
      | .error _ => go := false
      | .ok (items, after) =>
        for (c', n) in items do
          emit { id := feed.idOf c', message := (encodeNotification n).val }
        c := after
      if go then
        let stop ← Std.Async.ContextAsync.doneSelector
        let woken ← Std.Async.Selectable.one #[
          .case slot.recvSelector (fun _ => pure true),
          .case (← Std.Async.Selector.sleep (.ofNat floorMs)) (fun _ => pure true),
          .case stop (fun _ => pure false) ]
        if !woken then go := false
        else
          match ← liftM (m := IO) reestablish with
          | .ok p' => p := p'
          | .error _ => go := false
  finally
    liftM (m := BaseIO) (hub.unsubscribe sid)
    discard <| liftM (m := BaseIO) (EIO.toBaseIO slot.close)

/-! ## The route -/

def lastEventIdHeader : Header.Name := ⟨"last-event-id", by decide, by decide⟩

/-- The reads of the GET: the two the POST also checks, `Last-Event-ID`, and
the bearer credential. -/
def listenReads : Reads :=
  [ .plainHeader originHeader (description := some "Validated against the server's origin policy (DNS-rebinding defence).")
  , .plainHeader protocolVersionHeader (description := some "A handshake-era revision, or absent; 2026-07-28 has no GET stream (405).")
  , .plainHeader lastEventIdHeader (description := some "The last event id the client saw; the stream resumes after it.") ]
  ++ protectedExtra

theorem listenReads_ok : Reads.wellFormed listenReads = true := by decide

theorem listenReads_auth : listenReads.declaresAuthorization = true := by decide

theorem listenReads_origin : listenReads.declaresSingletonHeader originHeader = true := by decide

/-- Where the GET's answer comes from, before any stream: refused, or a stream. -/
inductive Opened (P : Type) (C : Type) where
  | reply (r : Reply)
  | stream (p : P) (c : C)

def refusedReply (e : Oauth.ResourceServer.Endpoint) : Refused → Reply
  | .authz r => .refused (.json (encodeError none (.unauthorized r))) (refusalChallenge e r)
  | .notApplicable why => .message 403 (encodeError none (.invalidRequest why))
  | .unavailable why => .message 503 (encodeError none (.internal why))

/-- The answer to a GET whose method this era has no stream for. -/
def notAllowed : Reply := .notAllowed [.get, .post] (encodeError none (.invalidRequest
  "this endpoint opens a GET stream only for a handshake-era revision (2025-03-26 to 2025-11-25)"))

/-- **Is this GET one the handshake era answers with a stream?** Origin first
(as for the POST: `Http.OriginPolicy`), then the revision: a handshake-era
one, or none (2025-03-26 clients send none). Anything else — 2026-07-28, an
unknown revision, a repeated header — is `405`, the spec's answer for "no
stream here". Pure, so the theorems below are about what is decided. -/
def admitGet (policy : Http.OriginPolicy) (origin version : Http.Field) : Option Reply :=
  if !policy.admits origin then
    some (.message 403 (encodeError none (.invalidRequest "Origin not allowed")))
  else match version with
    | .absent => none
    | .value v => if Legacy.versions.contains v then none else some notAllowed
    | .invalid => some notAllowed

theorem admitGet_modern (policy : Http.OriginPolicy) (o : Http.Field) (h : policy.admits o = true) :
    admitGet policy o (.value protocolVersion) = some notAllowed := by
  simp [admitGet, h, Legacy.versions, protocolVersion]

theorem admitGet_origin (policy : Http.OriginPolicy) (o v : Http.Field) (h : policy.admits o = false) :
    admitGet policy o v = some (.message 403 (encodeError none (.invalidRequest "Origin not allowed"))) := by
  simp [admitGet, h]

/-- **`GET` at an MCP endpoint, protected exactly as its `POST`**
(`handWrittenRouteAt`'s order: the `Origin` (`originScreen`, the route's
screen), then the pure guard, then the effectful establishment), opening
`feed`'s stream for the admitted caller. `admitGet` in the handler still reads
the Origin with the revision — the pure decision is shared — and on this route
always passes it, since the screen admitted the same value. The screen is what
makes the Origin check the first, not the last, of the route's checks.

`key` names the hub subscription the caller's stream waits under. `feed` is
built for the stream's request (`RequestTime`, the dispatcher's reading), so a
feed that reads through the PEP mints it for that request. -/
def listenRouteAt {Env D K : Type} [BEq K] {dec : Oauth.Introspection.DetailsDecoder D} (path : String)
    (prot : Env → Protection dec)
    (feed : (env : Env) → RequestTime → Feed (Admitted (prot env).admission))
    (hub : Env → Hub K) (key : (env : Env) → Admitted (prot env).admission → K)
    (policy : Http.OriginPolicy) (budget : Env → StreamBudget) (listen : Listen := {}) : AnyRoute Env :=
  anyRouteGuarded
    ({ method := .get, path
       summary := some "MCP server-to-client stream (Streamable HTTP, handshake era: GET)"
       reads := listenReads, readsOk := listenReads_ok, bodyFormat := .raw
       screen := originScreen policy listenReads_origin
       screenRefusals := originScreenRefusals
       screenDeclared := originScreen_declared policy listenReads_origin
       handler := fun _ (_ : NoBody) => pure (.ok .accepted)
       handlerWithCtx := some fun (q : Σ env : Env, Pending (prot env).admission) _ ctx => do
         let ⟨env, pend⟩ := q
         let e := (prot env).endpoint
         match admitGet policy (field (ctx.header originHeader (by decide)))
             (field (ctx.header protocolVersionHeader (by decide))) with
         | some r => return .ok r
         | none =>
         match ← pend.establish e with
         | .error c => return .ok (challengeReply c)
         | .ok a =>
         match ctx.time? with
         -- Unreachable from the dispatcher, which stamps every request.
         | none => return .ok (ofResponse (Http.errorResponse 500 none
             (.internal "the request carries no time reading")))
         | some t =>
         -- The feed reads under the PEP minted for THIS stream's request
         -- (`McpAuthz.bindingExecAdmittedFor` at `t`): a certificate it is
         -- handed by re-establishment is checked at or after `t`.
         let f := feed env t
         let lid := match ctx.header lastEventIdHeader (by decide) with
           | .one v => some v
           | _ => none
         match ← f.start a lid with
         | .error r => return .ok (refusedReply e r)
         | .ok c0 =>
         let again : IO (Except String (Admitted (prot env).admission)) := do
           return (← pend.establish e).mapError fun _ => "re-admission refused"
         -- The stream ends when the caller's token does (`McpHttp.streamsFor`):
         -- under local verification re-establishing is the same certificate, so
         -- nothing else would end it at `exp`.
         return .ok (.pushes { budget := streamsFor (budget env) (Oauth.ResourceServer.Certified.remaining a), eventName := some Mcp.Http.messageEvent
                               eventId := fun x => some x.id, retryMs := some listen.retryMs
                               produce := produce f (hub env) (key env a) again a c0 listen.floorMs }) }
      : Route (Σ env : Env, Pending (prot env).admission) NoBody Reply Empty)
    (fun env ctx => ((prot env).admission.provide (prot env).endpoint listenReads_auth env ctx).map (⟨env, ·⟩))
    Reply.envelope

/-- **The GET stream answers a refused `Origin` with `403`, whatever the
token, before the guard and before introspection** — the POST's order
(`McpHttp.guardedRouteIO_origin_refused`), over this route's own `prepare`. -/
theorem listenRouteAt_origin_refused {Env D K : Type} [BEq K] {dec : Oauth.Introspection.DetailsDecoder D}
    (path : String) (prot : Env → Protection dec)
    (feed : (env : Env) → RequestTime → Feed (Admitted (prot env).admission))
    (hub : Env → Hub K) (key : (env : Env) → Admitted (prot env).admission → K)
    (policy : Http.OriginPolicy) (budget : Env → StreamBudget) (listen : Listen) (env : Env)
    (req : RawRequest) (h : policy.admits (requestOrigin listenReads listenReads_origin req) = false) :
    (listenRouteAt path prot feed hub key policy budget listen).prepare env req = .error originRefused := by
  unfold listenRouteAt
  refine prepare_originScreen _ policy listenReads_origin ?_ _ env req ?_
  · rfl
  · exact h

/-- **A server that says it pushes channel messages.** Only this function sets
`claude/channel`; the app that mounts `listenRouteAt` beside the POST is the
one that applies it, so the capability is advertised where the stream is. -/
def withChannel {m : Type → Type u} (s : Server m) : Server m :=
  { s with handshakeExperimental := s.handshakeExperimental ++ [Channel.capability] }

/-- A handshake-era `initialize` of a `withChannel` server declares
`claude/channel` (over HTTP: `Http.admitLegacy` passes no operator options). -/
theorem withChannel_advertises {m : Type → Type u} (s : Server m) :
    Channel.capability ∈ (withChannel s).handshakeExperimental := by
  simp [withChannel]

/-- …and the modern era's `server/discover` does not (it has no push path). -/
theorem withChannel_discover {m : Type → Type u} (s : Server m) :
    (withChannel s).capabilities = s.capabilities := rfl

end McpHttp.Push
