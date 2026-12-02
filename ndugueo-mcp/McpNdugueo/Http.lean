-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Http.Origin
public import McpNdugueo.Http.Metadata
public import OauthRsNdugueo
public import CryptoOpenssl.Token
public import Mcp.Http
public import Mcp.Principal
public import Mcp.Mandated
public import Mcp.State.Openssl
public import Ndugueo.Dispatch
public import Ndugueo.EventsThen
-- The binding is Ndugueo's: an app that serves MCP through it derives `Ndugueo.ApiType` for
-- its tools' types, and the protocol core names no such handler.
public import Ndugueo.Deriving -- shake: keep (`deriving Ndugueo.ApiType` runs its handler)

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Http` — the MCP endpoint as one Ndugueo route

`Mcp.Http.handle` decides everything; this module is the plumbing that puts it
behind Ndugueo. It is a separate library so that the MCP core does not import
Ndugueo's HTTP server.

What Ndugueo contributes, and why it is worth going through it rather than
`Std.Http` directly:

* **Declared reads.** The route declares the four headers it reads — `Origin`,
  `MCP-Protocol-Version`, `Mcp-Method`, `Mcp-Name` — and the handler's context
  can read nothing else (an undeclared read does not compile). The same
  declaration puts them in the OpenAPI document.
* **One value per header.** A header sent twice is `Single.repeated`, never
  resolved to one of the copies; it maps to `Field.invalid`, which the MCP
  layer refuses (403 for `Origin`, 400 with -32020 for the rest).
* **The body cap** (`App.maxBodySize`) and Ndugueo's framing.

## What had to be bent, stated

* **The response type.** A route's `Out` carries the OpenAPI schema and its
  envelope is a function of `Out`. An MCP response is a JSON-RPC message, an
  SSE stream of them, or `202` with nothing — so `Out` is `Reply`, whose schema
  is "any JSON" (true of a JSON-RPC message) and whose envelope picks the
  status, media type and body.
* **Streaming.** Ndugueo's `EventStream`: progress notifications
  are sent as they happen and `subscriptions/listen` is a real long-lived
  stream (`respondLive`, below). The finite `.stream` reply remains for the
  buffered endpoint's shape.

The reply type, its envelope and the four reads live in `McpHttp.Reply`, the
Origin screen in `McpHttp.Origin`: this module reaches the resource-server role's
`Oauth.ResourceServer`, and the program route a Worker serves
(`McpProgram.Route`) needs those and nothing of it.
-/

open Ndugueo Std.Http Mcp
open Rfc8259 (JsonValue)
open Oauth Oauth.AccessToken
open Oauth.ResourceServer (admit challengeRefusal bearerRead metadataRoute)

open Rfc8259 (jsonText)

namespace McpHttp

/-! ## Live delivery

The buffered endpoint (`Mcp.Http.handle`) runs the dispatcher to completion
and only then answers, so a progress bar saw every update at the end, and a
`subscriptions/listen` stream could only be acknowledged and closed. Here the
request's work is a Ndugueo `EventsThen JsonValue Reply`: the
dispatcher runs as the work, every notification it emits
for the request is an event, and its reply is the answer. Ndugueo decides the
rest (`Ndugueo.EventsThen.step`, whose theorems are in
`Ndugueo.EventsThenTheory`):

* **JSON unless and until there is something to stream.** If the reply comes
  before any notification, the answer is the plain `Reply` — `application/json`
  with the status `Mcp.Http.statusOf` gives, so `404`, `400`, `-32021`'s `400`
  and every other status MUST holds exactly as in the buffered endpoint
  (`Ndugueo.EventsThen.run_answer_first`, `Ndugueo.answered_value`). If a
  notification (progress, a log message) comes first, the answer commits to
  `text/event-stream`: that notification, every later one as it is emitted,
  then the response, and nothing after it
  (`Ndugueo.EventsThen.run_events_then_answer`). This is the Python SDK's
  rule too (it adds a 15 s window; ours has none).
* **The response is one text, either way.** The stream's last event is the
  text the JSON answer would have carried (`Ndugueo.EventsThen.finalTextOf`
  over `Reply.envelope`), so `bodyContent`'s framing (`Mcp.frame`, total on a
  `Mcp.Message`) holds for both deliveries.
* **`subscriptions/listen` is a real stream.** Its acknowledgement is emitted
  as an event, so the stream opens at once; the work then waits for its
  request to be cancelled — by the client (the stream just ends, the spec's
  abrupt close: nothing more is sent, `run_closed_silent`) or by the stream's
  `maxDurationMs` (graceful closure: the closing `SubscriptionsListenResult` is
  the last event, `run_deadline_answer`). This server publishes no change
  notification, so in between the stream carries heartbeats only.
* **Admission is shared.** Origin, JSON, header/body agreement: `Http.admit`,
  the function `Mcp.Http.handleWith_admits` proves the buffered endpoint is
  built from. An admission's answer is `EventsThen.now`: the plain reply, with
  no work and no stream.
* **A closed stream cancels its request** (MCP 2026-07-28, "Cancellation":
  "Closing the SSE response stream MUST be treated by the server as
  cancellation of that request"). The request's context is Ndugueo's work
  context, cancelled when the machine says `cancelWork` — and the handler
  reads it as `Call.cancelled`. "Nothing is sent for a request after its
  stream closed" and "a close in flight cancels the work" are
  `Ndugueo.EventsThen.run_closed_silent` and `run_in_flight_closed`, about the
  decisions the transport performs.
* **No thread waits on a gone client.** The work's side of every hand-over is
  `Ndugueo.EventsThen.handOver`, which waits for the transport OR the
  cancellation, never the transport alone (closing a `Std.CloseableChannel`
  does not release a sender already waiting on it; `McpCancelChecks`).
-/

/-- How one request's work ended, reported once it has: MCP's "Both parties
SHOULD log cancellation reasons for debugging". -/
structure Settled where
  id : Mcp.RequestId
  method : String
  /-- The client closed the request's stream before its reply, so the reply
  (and anything the handler emitted after the close) was not sent. -/
  cancelled : Bool

instance : Nonempty Settled := ⟨⟨.int 0, "", false⟩⟩

/-- The default report: a cancellation, on stderr; nothing otherwise. -/
def logSettled (s : Settled) : IO Unit := do
  if s.cancelled then
    let e ← IO.getStderr
    e.putStrLn s!"mcp: request {s.id} ({s.method}) cancelled: the client closed its response stream; its handler has returned and nothing more was sent"
    e.flush

/-- An `IO` failure inside a handler becomes an internal error reply, as
Ndugueo's last-resort boundary would have made it a `500`. Without this the
transport would wait for a reply that never comes. -/
def serveTotal (s : Server IO) (now : Nat) (fresh : s.Fresh)
    (scope : Scope IO) (r : Request) : IO Mcp.Reply := do
  try serve s now fresh scope r
  catch e => pure { id := r.id, notifications := [], body := .error (.internal s!"handler failed: {e}") }

/-- **One admitted request, as work that emits its notifications.** The
request's two dispatcher inputs from the outside world: the time, and the
fresh nonce that seals any `requestState` in the reply (`Server.drawFresh`:
`Crypto.Aead.Nonce.fresh`, the type's only source, when the server seals;
nothing when it does not), drawn here. A reply seals at most one state, so
this is one nonce per sealing, whichever way the reply is delivered.

**The time is the request's** (`t : RequestTime`, the dispatcher's one
reading, the instant a route's guard judged the caller's token at), never a
reading of its own: the type has no public constructor, so a second clock
reading — or one taken once at boot and reused — does not elaborate here.
Until 2026-11-29 this function read `Crypto.unixNow` itself, a second reading
that nothing related to the instant the caller was admitted at.

The request's scope (`Mcp.Scope`) is the work's: a notification is an event
of THIS request's response (`emit`), and `cancelled` is the request's
context. `settled` is told how the request's work ended, once the handler has
returned (default: `logSettled`). -/
def respondLive (s : Server IO) (budget : StreamBudget) (t : RequestTime) (r : Request)
    (toReply : Http.HttpResponse → Reply := ofResponse) (era : Http.Era := .modern)
    (settled : Settled → IO Unit := logSettled) : IO (EventsThen JsonValue Reply) := do
  let now := t.now
  let fresh ← s.drawFresh
  return .working {
    budget
    eventName := some Mcp.Http.messageEvent
    finalName := some Mcp.Http.messageEvent
    settled := fun c => settled { id := r.id, method := r.method, cancelled := c }
    work := fun emit => do
      let ctx ← Std.Async.ContextAsync.getContext
      let scope : Scope IO := { emit := fun n => emit (encodeNotification n).val, cancelled := ctx.isCancelled }
      let reply ← serveTotal s now fresh scope r
      if Method.parse r.method == some .subscriptionsListen && !reply.notifications.isEmpty then
        -- `subscriptions/listen`: the acknowledgement opens the stream; the
        -- result closes it when the request is cancelled — gracefully (the
        -- deadline: it is sent) or abruptly (the client left: it is not).
        for n in reply.notifications do emit (encodeNotification n).val
        Std.Async.ContextAsync.awaitCancellation
        pure (toReply (era.respond s.info { reply with notifications := [] }))
      else
        pure (toReply (era.respond s.info reply)) }

/-! ## The route -/

/-- **The answer to a request the dispatcher did not stamp**: `500`, an
internal error — the endpoint has no instant to serve it at, and reading a
clock of its own is what `respondLive` refuses to do. Every request the
dispatcher routes is stamped (`Ndugueo.RawRequest.stamp`), so only a request
built by hand reaches it: a missing reading fails closed, as
`RequestContext.isBefore` does. -/
def unstamped (r : Request) : Http.HttpResponse :=
  Http.errorResponse 500 (some r.id) (.internal "the request carries no time reading")

/-- The endpoint's handler: admission (shared with the buffered endpoint),
then live delivery. Both protocol eras arrive here (`Http.eraOf`): the
handshake era's `initialize` and `ping` are answered by `Http.admit` from
`s` — this function's `Server`, which a guarded route builds only from the
caller's evidence — and every other request of either era is dispatched to
`serve s`. So there is no era, and no method, that reaches an answer without
the guard having admitted the caller first. -/
def endpoint (s : Server IO) (budget : StreamBudget) (policy : Http.OriginPolicy)
    (time? : Option RequestTime) (req : Http.HttpRequest) (toReply : Http.HttpResponse → Reply := ofResponse) :
    IO (EventsThen JsonValue Reply) :=
  match Http.admit Http.checkHeaders s policy req with
  | .answer a => pure (.now (toReply a))
  | .dispatch r era =>
    match time? with
    | some t => respondLive s budget t r toReply era
    | none => pure (.now (toReply (unstamped r)))

/-- **The text the endpoint's response carries**, as JSON or as a stream's
last event: `Reply.envelope`'s content, planned by Ndugueo
(`Ndugueo.EventsThen.finalTextOf`). -/
def finalText : Reply → String := EventsThen.finalTextOf Reply.envelope

/-- `budget` bounds this endpoint's concurrent event streams (progress and
`subscriptions/listen`); over it, a request that would stream is answered
`503` (Ndugueo.Stream). -/
def route (s : Server IO) (policy : Http.OriginPolicy) (path : String) (budget : StreamBudget) :
    AnyRoute Unit :=
  anyEventsRoute (fun _ => ()) Reply.envelope
    ({ method := .post, path, summary := some "MCP endpoint (Streamable HTTP, 2026-07-28)"
       reads := reads, bodyFormat := .raw
       handler := fun _ (_ : NoBody) => pure (.ok (.now .accepted))
       handlerWithCtx := some fun _ _ ctx => do
         let req : Http.HttpRequest :=
           { origin := field (ctx.header originHeader)
             protocolVersion := field (ctx.header protocolVersionHeader)
             mcpMethod := field (ctx.header methodHeader)
             mcpName := field (ctx.header nameHeader)
             body := ctx.rawBody }
         pure (.ok (← endpoint s budget policy ctx.time? req)) } : Route Unit NoBody (EventsThen JsonValue Reply) Empty)

/-! ## The endpoint behind a guard — the authorization seam

`route` above admits every caller its `OriginPolicy` admits: right for a local
server over stdio's HTTP twin, and the reason an unguarded server needs no
authorization. A server that WRITES something people share — a catalogue, say —
needs to know who is calling before any tool runs.

`guardedRoute` is that seam, and it is deliberately only a seam:

* the app declares the extra reads its guard needs (an `Authorization` header,
  a session cookie, …) in `extra`, and they are published in the OpenAPI
  document like any route's reads;
* `provide` runs BEFORE the body is parsed (Ndugueo's `AnyRoute.run`), turns
  the request into the app's evidence `P` or refuses with a `Refusal` — `401`,
  since an MCP reply is a value, not a page;
* `server p` builds the MCP server FROM that evidence, so every tool handler
  is a closure over who called. A tool that writes can only be reached
  through a value of `P`.

What it does not do is decide what `P` should be: that is the app's. RFC 9728
protected-resource metadata, audience-bound access tokens and Rich Authorization
Requests (RFC 9396) replace an app's `provide` and leave this function as it
is. -/

/-! ## Origin before authentication

Streamable HTTP, "Security Warning": "Servers MUST validate the `Origin`
header on all incoming connections to prevent DNS rebinding attacks … If the
`Origin` header is present and invalid, servers MUST respond with HTTP 403
Forbidden." The authorization chapter, for its part, answers a request
without a valid token `401`. A request with both defects gets one answer, and
**the Origin is read first**: it is the DNS-rebinding defence, it needs no
secret and no network, and reading it first means a cross-origin request never
reaches the token verifier — nor, under introspection, the authorization
server. Both orders refuse the request; only this one meets the transport's
MUST.

The order the other way — the bearer guard as the provider, the Origin check in
the handler (`Http.admit`) — answers a cross-origin request with no token `401`
with a challenge, and under introspection the POST asks the AS about the token
of a request whose `Origin` it had not read. The GET stream checked it after the
pure guard and before introspection: two orders for one rule.

**How the order is held.** Every guarded route registers `originScreen
policy` as its **screen** (`Ndugueo.Route.screen`): the first
check Ndugueo makes (`Ndugueo.AnyRoute.checks`), before the route's required
reads, its guard and its decoder, on the request's head alone — no body, no
clock, no environment. The application hands the route its guard and its
policy separately, and the route builder puts the policy in the screen, so no
argument admits a guard, or a required credential, before the Origin. And a
guarded route may declare its credential `required`: the required reads come
after the screen (`Ndugueo.PipelineTheory.screenFirstSpec`).

The handler still runs `Http.admit`, which checks the Origin again: the
admission is shared with the unguarded endpoint and the buffered one
(`Mcp.Http.handleWith_admits`), and on a guarded route it always passes the
Origin it is handed, because the screen admitted that same value.

TheoDD-comment-required: made unrepresentable — a guarded MCP route's Origin
check is its screen, which Ndugueo runs before the required reads and the
guard (`Ndugueo.PipelineTheory.screenFirstSpec`), and the builders take the
policy, never a composed provider, so a route whose Origin is checked after
authentication has no constructor here. Regression theorems kept:
`guardedRoute_origin_refused` (here), `guardedRouteIO_origin_refused`
(McpHttp.Introspection) and `listenRouteAt_origin_refused` (McpHttp.Push),
each over the route's own `prepare` and quantified over every guard,
environment and request: a refused Origin is answered `originRefused`
(`403`), and `runVia_screened` then says no handler runs — so no
introspection. `originFirstSpec`'s counter is the guard-as-provider order,
and fails under that mutation (checked).

**Why a screen, not a composed guard.** Composing the Origin check into the
front of the guard (`originFirst policy provide`) puts it before Ndugueo's
required reads only if every extra read is optional (`optionalOnly`, an
auto-bound `by decide`); a required credential would otherwise be answered `401`
before the Origin was read. The screen is the framework's place for the rule,
and the side condition is gone. -/

/-- **The guarded endpoint's declaration, under a given screen.** One builder,
so `guardedRoute` and `originFirstSpec`'s counter differ in the screen alone;
the screen is an argument with no default, so a route without the Origin
screen says `fun _ => none` where it is built. -/
def guardedEndpoint {P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (screen : RequestContext (reads ++ extra) → Option Refusal)
    (screenRefusals : List RefusalShape)
    (screenDeclared : ∀ ctx f, screen ctx = some f → f.shape ∈ screenRefusals)
    (server : P → RequestTime → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : Http.HttpResponse → Reply) :
    Route P NoBody (Answered JsonValue Reply) Empty :=
  Route.answering finalText
  { method := .post, path, summary := some "MCP endpoint (Streamable HTTP, 2026-07-28), guarded"
    reads := reads ++ extra, readsOk := readsOk, bodyFormat := .raw
    screen, screenRefusals, screenDeclared
    handler := fun _ (_ : NoBody) => pure (.ok (.now .accepted))
    handlerWithCtx := some fun p _ ctx => do
      let req : Http.HttpRequest :=
        { origin := field (ctx.header originHeader (originDeclared extra))
          protocolVersion := field (ctx.header protocolVersionHeader
            (declaresSingletonHeader_append extra protocolVersionHeader (by decide)))
          mcpMethod := field (ctx.header methodHeader
            (declaresSingletonHeader_append extra methodHeader (by decide)))
          mcpName := field (ctx.header nameHeader
            (declaresSingletonHeader_append extra nameHeader (by decide)))
          body := ctx.rawBody }
      match ctx.time? with
      | some t => pure (.ok (← endpoint (server p t) (budget p) policy (some t) req toReply))
      -- Unreachable from the dispatcher, which stamps every request; the
      -- server is built for a request's instant, and this one has none.
      | none => pure (.ok (.now (toReply (Http.errorResponse 500 none
          (.internal "the request carries no time reading"))))) }

/-- **The guarded endpoint, its server built for the request's instant**
(`t : RequestTime`, the dispatcher's one reading — the instant the guard
judged the caller's token at): what a protected route mounts, so the PEP it
mints binds the caller's certificate to the request it was checked for
(`McpAuthz.bindingExecAdmittedFor`). `guardedRoute` is this for a server that
does not look at the instant. -/
def guardedRouteFor {Env P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal P)
    (server : P → RequestTime → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : Http.HttpResponse → Reply := ofResponse) :
    AnyRoute Env :=
  anyRouteGuarded
    (guardedEndpoint extra readsOk (originScreen policy (originDeclared extra)) originScreenRefusals
      (originScreen_declared policy (originDeclared extra)) server policy path
      budget toReply)
    provide (Answered.envelope Reply.envelope)

/-- `guardedRouteFor` answers a refused `Origin` with `403`, whatever the token. -/
theorem guardedRouteFor_origin_refused {Env P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal P)
    (server : P → RequestTime → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : Http.HttpResponse → Reply) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRouteFor extra readsOk provide server policy path budget toReply).prepare env req
      = .error originRefused :=
  prepare_originScreen
    (guardedEndpoint extra readsOk (originScreen policy (originDeclared extra)) originScreenRefusals
      (originScreen_declared policy (originDeclared extra)) server policy path
      budget toReply)
    policy (originDeclared extra) rfl provide env req h

/-- **Hand-written: no delegation theorem covers it**: `server`
is any `Server`. A server whose tools act only through the PEP is mounted with
`McpHttp.protectedRouteAt` (`McpNdugueo.Protected`).

The MCP endpoint, admitting only callers `provide` turns into evidence `P`
— and only after their `Origin` is admitted (`originScreen`, the route's
screen, which Ndugueo runs before the required reads and the guard); the
server answering them is built from that evidence. `extra` may declare its
credential `required`: the screen answers first either way. -/
def guardedRoute {Env P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal P)
    (server : P → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : Http.HttpResponse → Reply := ofResponse) :
    AnyRoute Env :=
  guardedRouteFor extra readsOk provide (fun p _ => server p) policy path budget toReply

/-- **A guarded MCP route answers a refused `Origin` with `403`, whatever the
token** — for every guard, server, environment and request: the screen
refuses (`originScreen`), so neither the required reads nor the guard are
consulted, and no handler runs (`AnyRoute.runVia_screened`). -/
theorem guardedRoute_origin_refused {Env P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal P)
    (server : P → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : Http.HttpResponse → Reply) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRoute extra readsOk provide server policy path budget toReply).prepare env req
      = .error originRefused :=
  guardedRouteFor_origin_refused extra readsOk provide (fun p _ => server p) policy path budget toReply env req h

/-! ### The order has teeth

`originFirstSpec` states the property over route BUILDERS — the extra reads,
a policy and a guard in, a route out — so it is a property of what the
dispatcher sends, not of `originScreen` alone. Its counter is the plausible
wrong order: the same endpoint with no screen, the guard as the
provider, the Origin read only in the handler. A guard that refuses every
request (no token) separates them: the counter answers it with the guard's
refusal, not `403`. -/

/-- A guarded-route builder: the extra reads, their well-formedness, the
policy and the guard. -/
abbrev GuardedBuilder (Env P : Type) : Type 1 :=
  (extra : Reads) → Reads.wellFormed (reads ++ extra) = true → Http.OriginPolicy →
    (Env → RequestContext (reads ++ extra) → Except Refusal P) → AnyRoute Env

/-- What a guarded-route builder must do with a refused `Origin`: answer it
`originRefused`, for every extra reads (required ones included), policy, guard,
environment and request. -/
def OriginFirst {Env P : Type} (build : GuardedBuilder Env P) : Prop :=
  ∀ extra readsOk policy provide env req,
    policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false →
      (build extra readsOk policy provide).prepare env req = .error originRefused

/-- **Origin before authentication, with the guard-as-provider order as its
counter**, for every server, path and budget the routes are built with. The
property quantifies over every `extra` — a required credential
included — where a composed check needed `extra` optional. -/
def originFirstSpec {Env P : Type} [Inhabited Env]
    (server : P → Server IO) (path : String) (budget : P → StreamBudget) :
    Formality.Spec (GuardedBuilder Env P) where
  prop := OriginFirst
  impl := fun extra readsOk policy provide =>
    guardedRoute extra readsOk provide server policy path budget ofResponse
  satisfies := fun extra readsOk policy provide env req h =>
    guardedRoute_origin_refused extra readsOk provide server policy path budget ofResponse env req h
  -- The other order: the same endpoint with no screen, the guard as its
  -- provider (the Origin read only by `Http.admit`, in the handler).
  counter := fun extra readsOk policy provide =>
    anyRouteGuarded (guardedEndpoint extra readsOk (fun _ => none) [] (fun _ _ h => by cases h) (fun p _ => server p)
      policy path budget ofResponse)
      provide (Answered.envelope Reply.envelope)
  rejects := fun hspec => by
    have h := hspec [] (by decide) (.exact []) (fun _ _ => .error noTokenRefusal) default
      (withOrigin "http://evil.example") (by rw [requestOrigin_withOrigin]; rfl)
    rw [AnyRoute.prepare_eq] at h
    simp only [guardedEndpoint, Route.answering, anyRouteGuarded, AnyRoute.reads, AnyRoute.screen] at h
    rw [missingRequired_reads] at h
    injection h with h
    have := congrArg HttpErrorResponse.status h
    revert this
    simp [noTokenRefusal, Refusal.uniform, Refusal.pick, originRefused, HttpErrorResponse.unauthorized]

/-! ## A caller's streams end when its token does

A stream holds the caller's authority for as long as it is open — a
`subscriptions/listen` for the operator's `maxDurationMs`, an hour under
`StreamPolicy.recommended` — and nothing re-checks the token after the head is
sent. So a protected endpoint hands each admitted caller the operator's budget
narrowed to the time its token had left when it was judged
(`Oauth.ResourceServer.Certified.remaining`): `streamsFor`, whose policy is
`streamPolicyFor` (`Ndugueo.StreamBudget.endingWithin`). The stream, its
grace included, then ends within that time of its start (`tokenStreamsSpec`).

**What it does not bound**, stated: the time between the token's check and
the stream's start (the dispatcher's work before the first event), and the
difference between the wall clock `exp` is read on and the monotonic clock
the stream's deadline runs on. Both are the request's own latency, not a
second lifetime. -/

/-- **The policy of a stream for a caller whose token had `remaining`
seconds left**: the operator's, ending within that time, grace included. -/
def streamPolicyFor (p : StreamPolicy) (remaining : Nat) : StreamPolicy :=
  p.endingWithin (remaining * 1000)

/-- **The budget a protected endpoint hands a caller whose token had
`remaining` seconds left**: the operator's slots, the narrowed policy. -/
def streamsFor (budget : StreamBudget) (remaining : Nat) : StreamBudget :=
  budget.endingWithin (remaining * 1000)

theorem streamsFor_policy (budget : StreamBudget) (remaining : Nat) :
    (streamsFor budget remaining).policy = streamPolicyFor budget.policy remaining :=
  budget.endingWithin_policy _

/-- A policy choice for a caller's streams: the operator's policy and the
seconds the caller's token had left, to the policy its streams run under. -/
abbrev StreamChoice : Type := StreamPolicy → Nat → StreamPolicy

/-- **A caller's stream ends with its token**: for every operator policy and
every remaining lifetime longer than the grace, the stream's deadline plus its
grace is within that lifetime — and never past the operator's own deadline. -/
def EndsWithToken (f : StreamChoice) : Prop :=
  ∀ p remaining, p.graceMs < remaining * 1000 →
    (f p remaining).maxDurationMs + (f p remaining).graceMs ≤ remaining * 1000 ∧
      (f p remaining).maxDurationMs ≤ p.maxDurationMs

/-- **Streams end at token expiry, with the operator's budget as its counter**:
the plausible wrong choice hands every caller the operator's policy unchanged,
so a token with ten seconds left holds a `subscriptions/listen` open for the
policy's hour. -/
def tokenStreamsSpec : Formality.Spec StreamChoice where
  prop := EndsWithToken
  impl := streamPolicyFor
  satisfies := fun p _ h => ⟨p.endingWithin_ends h, p.endingWithin_le _⟩
  counter := fun p _ => p
  rejects := fun h => by
    have := (h StreamPolicy.recommended 10 (by decide)).1
    exact absurd this (by decide)

/-! ## The protected endpoint — MCP authorization, resource-server side

The resource-server rules — the bearer guard, the audience check (RFC 8707),
the challenges (RFC 6750 / RFC 9728) and the metadata document — are the
resource-server package's (`Oauth.ResourceServer`, the namespace of
`formality-oauth-rs`): a resource server is a role any Ndugueo app
plays. What stays here is what is MCP's: the `Reply` envelope a refusal leaves
through, a TOOL's refusal as a challenge (`refusalChallenge`), and binding the
server's sealed state to the caller's principal BY THE ROUTE (MRTR rule 5).

| MCP 2026-07-28, "Authorization" | where |
|---|---|
| "MUST implement OAuth 2.0 Protected Resource Metadata (RFC 9728)" | `Oauth.ResourceServer.metadataRoute` |
| `resource_metadata` in every 401 | `Oauth.ResourceServer.admit_challenge_points` |
| audience (RFC 8707); invalid/expired → 401 | `Oauth.ResourceServer.audienceAdmitSpec`, `admit_invalid_is_401` |
| "MUST NOT pass through the token" | the server is built from `VerifiedAccess`, which has no token field (formality-mcp's `McpGuards`) |
| 403 `insufficient_scope` for a tool's refusal | `replyAt_refused` (below) |
| bind `requestState` to the principal | `handWrittenRoute`: `Server.boundTo (principalOf v.claims)` | -/

def protectedExtra : Reads := [bearerRead]

theorem protectedReads_ok : Reads.wellFormed (reads ++ protectedExtra) = true := by decide

/-- **Who is calling**, for MRTR rule 5: issuer, subject, client and grant of
the verified token, framed injectively (`Mcp.frameAll_injective`), so two
callers differing in any of them get different principals. -/
def principalOf (c : AccessClaims) : String :=
  String.ofList (frameAll [c.iss.toString, c.sub.wire, c.clientId.wire, toString c.grantId])

/-- **The caller's ledger**, for a mandated tool set (`Mcp.MandatedTools`,
decisions/0002 Q3): the run counted for this grant's principal — the same
principal the sealed state is bound to. A server builder for the protected
route writes `D.toolSet (ledgerOf store v.claims) host`. -/
def ledgerOf {L : Type} (store : Mcp.LedgerStore L) (c : AccessClaims) : Mcp.Ledger IO L :=
  store.ledger (principalOf c)

/-- **RFC 6750 §3.1: the status a refusal is sent with is its challenge's** —
over the whole response path a dispatched reply takes: `Mcp.Http.replyResponse`
(which computes the status from the reply's body, `Mcp.Http.statusOf`), then
`replyAt` (which adds the challenge from the reply's refusal,
`Mcp.Http.refusalOf`), then `Reply.envelope` (what Ndugueo sends). For a
reply the dispatcher refused, three things are one: the status Mcp.Http
computed, the challenge's `status` (which `Oauth.BearerChallenge.status` derives
from its `error`), and the wire status — so `insufficient_scope` leaves as
`403` and `invalid_token` as `401`, with that challenge and no other.

A shape that leaves the two to agree by inspection is unsafe: `statusOf` and
`refusalChallenge` would each map the refusal to a number, and nothing would
say they matched. A `statusOf` that answered every
unauthorized error with `401` breaks this theorem. -/
theorem respond_refused_status (e : Oauth.ResourceServer.Endpoint) (info : Implementation)
    (reply : Mcp.Reply) (ref : AuthzRefusal) (h : Http.refusalOf reply.body = some ref) :
    (Http.replyResponse info reply).status = (refusalChallenge e ref).status ∧
      (replyAt e (Http.replyResponse info reply)).envelope.status
        = some (Oauth.ResourceServer.challengeStatus (refusalChallenge e ref).status) ∧
      (replyAt e (Http.replyResponse info reply)).envelope.challenges
        = [(refusalChallenge e ref).toChallenge] := by
  have hr : (Http.replyResponse info reply).refusal = some ref := h
  have hb : reply.body = .error (.unauthorized ref) := by
    unfold Http.refusalOf at h
    split at h
    · rename_i hrb; cases h; exact hrb
    · cases h
  refine ⟨?_, ?_, ?_⟩
  · show Http.statusOf reply.body = _
    rw [hb]; cases ref <;> rfl
  · rw [(replyAt_refused e _ ref hr).1]; rfl
  · rw [(replyAt_refused e _ ref hr).1]; rfl

/-- **Hand-written: no delegation theorem covers it**. `server` is
any `Server`, so its tools may act on their own; the protected route, whose
tools act only through the PEP, is `McpHttp.protectedRoute` (`McpNdugueo.Protected`).

**The protected MCP endpoint.** `server` is the application's server for a
verified caller; the route verifies the bearer token into `VerifiedAccess k.keys x`
with the keys the authorization server publishes (`k : AsKeys x.issuer`, RFC
9068 §4)
(`admit`), binds the server's sealed state to the caller's principal, and
answers refusals with the challenge. The token is judged at the dispatcher's
reading for the request (`Oauth.ResourceServer.verified`, `ctx.time?`); a request
without one is refused (`Oauth.ResourceServer.verified_unstamped`). -/
def handWrittenRoute {Env : Type} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (server : VerifiedAccess k.keys x → Server IO) (policy : Http.OriginPolicy) (budget : StreamBudget) :
    AnyRoute Env :=
  guardedRoute protectedExtra protectedReads_ok
    (fun env ctx => Oauth.ResourceServer.verified x k e (by decide) env ctx)
    (fun v => (server v).boundTo (principalOf v.claims)) policy e.mountPath
    (fun v => streamsFor budget (v.claims.exp - v.verifiedAt)) (replyAt e)

/-- **`handWrittenRoute`, its server built for the request's instant too** —
what `McpHttp.protectedRoute` mounts: the same guard, binding, budget and
refusals. -/
def handWrittenRouteFor {Env : Type} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (server : VerifiedAccess k.keys x → RequestTime → Server IO) (policy : Http.OriginPolicy)
    (budget : StreamBudget) : AnyRoute Env :=
  guardedRouteFor protectedExtra protectedReads_ok
    (fun env ctx => Oauth.ResourceServer.verified x k e (by decide) env ctx)
    (fun v t => (server v t).boundTo (principalOf v.claims)) policy e.mountPath
    (fun v => streamsFor budget (v.claims.exp - v.verifiedAt)) (replyAt e)

theorem handWrittenRouteFor_origin_refused {Env : Type} {x : Expected} {k : AsKeys x.issuer}
    (e : Oauth.ResourceServer.Endpoint) (server : VerifiedAccess k.keys x → RequestTime → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenRouteFor (Env := Env) e server policy budget).prepare env req = .error originRefused :=
  guardedRouteFor_origin_refused _ _ _ _ _ _ _ _ env req h

/-- **A verified caller's streams end when its token does**: the budget
`handWrittenRoute` hands a caller is `streamsFor` at the time the
certificate had left (`Oauth.ResourceServer.Certified.remaining`, whichever
details decoder names it). Stated as the route's own definition, so a route
that hands every caller the operator's budget unchanged — the hour-long
`subscriptions/listen` on a ten-minute token — breaks it. -/
theorem handWrittenRoute_streams {Env : Type} {x : Expected} {k : AsKeys x.issuer}
    {D : Type} {dec : Oauth.Introspection.DetailsDecoder D} (e : Oauth.ResourceServer.Endpoint)
    (server : VerifiedAccess k.keys x → Server IO) (policy : Http.OriginPolicy) (budget : StreamBudget) :
    handWrittenRoute (Env := Env) e server policy budget =
      guardedRoute protectedExtra protectedReads_ok
        (fun env ctx => Oauth.ResourceServer.verified x k e (by decide) env ctx)
        (fun v => (server v).boundTo (principalOf v.claims)) policy e.mountPath
        (fun v => streamsFor budget (Oauth.ResourceServer.Certified.verified (dec := dec) v).remaining)
        (replyAt e) := rfl

/-- **`handWrittenRoute` answers a refused `Origin` with `403`** before its
bearer guard — the corollary every app that mounts it inherits (an app may mount
`guardedRoute` directly: `guardedRoute_origin_refused`). -/
theorem handWrittenRoute_origin_refused {Env : Type} {x : Expected} {k : AsKeys x.issuer}
    (e : Oauth.ResourceServer.Endpoint) (server : VerifiedAccess k.keys x → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenRoute (Env := Env) e server policy budget).prepare env req = .error originRefused :=
  guardedRoute_origin_refused _ _ _ _ _ _ _ _ env req h

/-- The metadata document and the endpoint, as routes of an app. -/
def handWrittenRoutes {Env : Type} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (server : VerifiedAccess k.keys x → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) : List (AnyRoute Env) :=
  [metadataRoute e md, handWrittenRoute e server policy budget]

/-- The keys (method, path) the two routes occupy — functions of the endpoint's
path alone, so an app can prove its routes distinct without knowing the rest. -/
theorem handWrittenRoutes_keys {Env : Type} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (server : VerifiedAccess k.keys x → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) :
    (handWrittenRoutes (Env := Env) e md server policy budget).map AnyRoute.key =
      [(.get, e.metadataPath), (.post, e.mountPath)] := rfl

/-- Mount an MCP server as an Ndugueo `App`.

`deployment` is the CALLER's to state, like every other app's (Ndugueo
`Deployment`): how this server is
reached is a fact about the deployment, not about the protocol, so this library
must not choose it. An MCP endpoint sets no cookies, and the spec's own
DNS-rebinding defence is `policy` (the per-request `Origin` check), so
`.anyHost "<reason>"` is often honest here -- but that is for the caller to say,
with the reason, not for this function to assume. -/
def app (s : Server IO) (policy : Http.OriginPolicy) (path : String)
    (deployment : Ndugueo.Deployment) (budget : StreamBudget) : App Unit :=
  { info := { title := s.info.name, version := s.info.version }
    env := ()
    routes := [route s policy path budget]
    -- One route: distinct by `simp` (a singleton is `Nodup`). `decide` cannot see it,
    -- because `path` is a parameter.
    routesDistinct := by simp
    staticDir := none
    deployment }

end McpHttp
