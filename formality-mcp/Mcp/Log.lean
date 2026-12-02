-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Log` — `notifications/message`, filtered by the request that asked

The Model Context Protocol's logging page (its requirements are catalogued
under `log`) made logging **request-scoped** in 2026-07-28: there is no `logging/setLevel`
method and no session-wide level. A request asks by carrying
`io.modelcontextprotocol/logLevel` in its `_meta`, and then:

* "The server **MUST NOT** emit `notifications/message` for a request that
  does not include this field." — `mkCall_log_no_level`.
* "… the server **MAY** send `notifications/message` notifications at or above
  the requested level on the response stream of that request, before the final
  response." — the filter is implemented (`LoggingLevel.admits`), so a
  message below the level the request asked for is never sent
  (`mkCall_log_below`), and one at or above it is sent exactly once, as the
  request's own notification (`mkCall_log_at_least`).
* "`notifications/message` is request-scoped: the server **MUST NOT** deliver
  it on a `subscriptions/listen` stream or on any stream other than the one
  carrying the response to the request that set the log level." —
  `GoesToItsStream` (the only channel a `Call` has is its own request's
  `Scope`), and `serve_listen` (a `subscriptions/listen` request is answered
  with the acknowledgement and nothing else — it is never handed a `Call`).
* "Servers that emit log message notifications **MUST** declare the `logging`
  capability." — `Server.logging` is one field, and it both advertises the
  capability (`capabilities_logging`) and enables `Call.log`
  (`mkCall_log_undeclared`), so the two cannot disagree in the dangerous
  direction.
* "If the `io.modelcontextprotocol/logLevel` value … is not a recognized log
  level, the server **SHOULD** reject that request with … `-32602`." —
  `RequestMeta.decode` refuses it (`Mcp.Meta`, `.illTyped`), and
  `serve_ill_typed_log_level` says the dispatcher's answer is `-32602`.

The feature is **deprecated** in 2026-07-28 ("New implementations SHOULD NOT
adopt it"): `Server.logging` defaults to `false`, so a server that does not
want it neither advertises it nor pays for it, and this tree's servers keep
their stderr logging. The catalogue's `log/deprecation` and
`log/server-considerations` rows record the deviation and the reason; this
module is what a server opts into.

## Why the filters live in `mkCall`

`mkCall` is the only place a handler's `Call` is built (`Mcp.Server.route`),
and it is where the request's `_meta`, the transport's `Scope` and the
server's capability already meet. A handler receives a function of three
arguments and no other route to the transport (`Mcp.Cancel`'s argument for
`progress`, one field over), so the four conditions — the server declared the
capability, the request asked for a level, the message is at or above it, and
the request has not been cancelled — cannot be skipped by a handler.

## The honest wall

* **What a message may contain is not statable here.** "Log messages MUST NOT
  contain credentials or secrets, personal identifying information, internal
  system details that could aid attacks" is a judgement about a `JsonValue`
  the handler chose; `data` is free JSON by the specification's own type, and
  no theorem can say a particular value holds no secret. Covered by review, and
  by nothing else.
* **Rate limiting and the other SHOULDs** ("rate limit log messages", "validate
  all data fields", "monitor for sensitive content") are not implemented: the
  library bounds a message's *eligibility*, not its rate or its content. The
  catalogue's `log/server-considerations` row says so.
* **A message is only as isolated as `Scope` is.** The transport builds one
  `Scope` per request (`McpNdugueo.Http.respondLive`), and `mkCall` hands a
  handler exactly that one; a handler that stores its `Call` and calls it from
  another request's work can still cross the line. That is `IO`'s, not the
  type's — the same wall as `Ndugueo.EventsThen`'s (`mux_isolated` is over a
  model; the socket-level check is `mcpndugueotest`'s `McpLoggingChecks`).
-/

open Rfc8259 (JsonValue)

namespace Mcp.Log

/-! ## The message on the wire -/

/-- **`notifications/message`'s `params`**, as the specification's
`LoggingMessageNotificationParams`: the level (required), the logger name
(optional) and any JSON data (required — which is why `data` is not an
`Option`). The derived encoder is the wire form; `Mcp.logNotification` in
`Mcp.Server` is the same object written out, and `notification_eq` below says
the two cannot disagree. -/
structure Message where
  level : LoggingLevel
  logger : Option String
  data : JsonValue.Bounded 510
  deriving Json.Encode, Json.Decode

/-- The notification that carries a message. -/
def Message.notification (m : Message) : Notification :=
  logNotification m.level m.logger m.data

/-- **One wire shape, two spellings**: the notification `Mcp.Server`'s
`logNotification` writes is the one this module's derived encoder writes for
the same three fields. -/
theorem notification_eq (level : LoggingLevel) (logger : Option String) (data : JsonValue.Bounded 510) :
    (⟨level, logger, data⟩ : Message).notification = logNotification level logger data := rfl

/-! ## The dispatcher's binding, as a state machine -/

/-- A transport that records every notification handed to it, and answers
`cancelled` with `c` (`Mcp.Cancel.recorder`'s twin, so the two features are
stated over the same transport). -/
def recorder (c : Bool) : Scope (StateM (List Notification)) :=
  ⟨fun n => modify (· ++ [n]), pure c⟩

/-- A request's `_meta` with the level it asked for (and no progress token). -/
def requested (l : Option LoggingLevel) : RequestMeta :=
  { protocolVersion := Mcp.protocolVersion
    clientCapabilities := { experimental := none, roots := none, sampling := none, elicitation := none
                            extensions := none }
    clientInfo := none, logLevel := l, progressToken := none }

/-- **A request that asked for nothing receives nothing**, whatever the
handler logs and whatever level it logs at. -/
theorem mkCall_log_no_level (rm : RequestMeta) (h : rm.logLevel = none) (ins : InputResponses)
    (st : Option String) (logs : Bool) (l : LoggingLevel) (g : Option String) (d : JsonValue.Bounded 510) :
    (((mkCall (recorder false) rm ins st logs).log l g d).run []).2 = [] := by
  unfold mkCall
  rw [h]
  simp [StateT.run, pure, StateT.pure]

/-- **A message below the requested level is never sent**: a request for
`error` gets nothing from `debug`, `info`, `notice` or `warning`. -/
theorem mkCall_log_below (want : LoggingLevel) (l : LoggingLevel) (h : want.admits l = false)
    (rm : RequestMeta) (hl : rm.logLevel = some want) (ins : InputResponses)
    (st : Option String) (g : Option String) (d : JsonValue.Bounded 510) :
    (((mkCall (recorder false) rm ins st true).log l g d).run []).2 = [] := by
  unfold mkCall
  rw [hl]
  simp [StateT.run, pure, StateT.pure, h]

/-- **A message at or above the requested level is sent, once, as the request's
own notification** — with the logger and the data it was given. -/
theorem mkCall_log_at_least (want : LoggingLevel) (l : LoggingLevel) (h : want.admits l = true)
    (rm : RequestMeta) (hl : rm.logLevel = some want) (ins : InputResponses)
    (st : Option String) (g : Option String) (d : JsonValue.Bounded 510) :
    (((mkCall (recorder false) rm ins st true).log l g d).run []).2 = [logNotification l g d] := by
  unfold mkCall recorder
  rw [hl]
  simp [StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, h]

/-- **A cancelled request receives nothing**, even a message it asked for and
that is at or above its level: the stream is gone, and "MUST NOT send any
further messages for it" (`Mcp.Cancel`). -/
theorem mkCall_log_cancelled (want l : LoggingLevel) (h : want.admits l = true)
    (rm : RequestMeta) (hl : rm.logLevel = some want) (ins : InputResponses)
    (st : Option String) (g : Option String) (d : JsonValue.Bounded 510) :
    (((mkCall (recorder true) rm ins st true).log l g d).run []).2 = [] := by
  unfold mkCall recorder
  rw [hl]
  simp [StateT.run, bind, StateT.bind, pure, StateT.pure, h]

/-- **A server that does not declare `logging` sends nothing**, whatever the
request asked for: the capability and the ability are one field
(`Server.logging` reaches `mkCall` as `logs`). -/
theorem mkCall_log_undeclared (l : LoggingLevel) :
    ∀ (rm : RequestMeta) (ins : InputResponses) (st : Option String) (g : Option String)
      (d : JsonValue.Bounded 510),
    (((mkCall (recorder false) rm ins st false).log l g d).run []).2 = [] := by
  intro rm ins st g d
  unfold mkCall
  simp [StateT.run, pure, StateT.pure]

/-! ### The level filter, with teeth -/

/-- How a dispatcher builds a handler's `Call`, given a transport, the
server's `logging` declaration and the request's `_meta`. -/
abbrev CallBuilder :=
  Scope (StateM (List Notification)) → RequestMeta → InputResponses → Option String → Bool →
    Call (StateM (List Notification))

/-- **The property, over call builders**: a request that asked for no level is
handed nothing; a message below the requested level is never handed over; and
a message at or above it is handed over exactly once, as `logNotification`.
The third conjunct is what stops a builder that drops every message from
passing vacuously. -/
def HonoursRequestedLevel (b : CallBuilder) : Prop :=
  (∀ rm ins st l g d, rm.logLevel = none →
      (((b (recorder false) rm ins st true).log l g d).run []).2 = []) ∧
  (∀ want l g d, want.admits l = false →
      (((b (recorder false) (requested (some want)) .empty none true).log l g d).run []).2 = []) ∧
  (∀ want l g d, want.admits l = true →
      (((b (recorder false) (requested (some want)) .empty none true).log l g d).run []).2
        = [logNotification l g d])

/-- **The plausible wrong builder**: logging before 2026-07-28 was not
request-scoped — a `sendLoggingMessage` a handler calls when it likes, at
whatever level, for whichever client happens to be attached. It filters by
nothing, because there was no per-request level to filter by. -/
def mkCallUnfiltered : CallBuilder := fun sc rm ins st _logs =>
  { requestMeta := rm, inputResponses := ins, state := st
    progress := fun _ _ _ => pure ()
    cancelled := sc.cancelled
    log := fun level logger data => sc.emit (logNotification level logger data) }

/-- `mkCall` honours the request's level: the three conjuncts of
`HonoursRequestedLevel`, one theorem each. -/
theorem mkCall_honours_level : HonoursRequestedLevel mkCall :=
  ⟨fun rm _ _ _ _ _ h => mkCall_log_no_level rm h _ _ true _ _ _,
   fun want l _ _ h => mkCall_log_below want l h (requested (some want)) rfl .empty none _ _,
   fun want l _ _ h => mkCall_log_at_least want l h (requested (some want)) rfl .empty none _ _⟩

/-- **The level filter, with teeth**: `mkCall` honours the request's level and
`mkCallUnfiltered` — the session-wide logger — does not. -/
def levelSpec : Formality.Spec CallBuilder where
  prop := HonoursRequestedLevel
  impl := mkCall
  satisfies := mkCall_honours_level
  counter := mkCallUnfiltered
  rejects := by
    intro h
    have h1 := h.1 (requested none) .empty none .emergency none (JsonValue.Bounded.str "boom") rfl
    have hc : (((mkCallUnfiltered (recorder false) (requested none) .empty none true).log
        .emergency none (JsonValue.Bounded.str "boom")).run []).2
        = [logNotification .emergency none (JsonValue.Bounded.str "boom")] := by
      unfold mkCallUnfiltered recorder requested
      simp [StateT.run, pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet]
    rw [hc] at h1
    exact absurd h1 (by simp)

/-! ### Request-scoped delivery, with teeth -/

/-- A transcript that names the stream each notification was handed to: in the
transport, two requests in flight are two `Scope`s, and `named 1` is one of
them. -/
abbrev NamedTranscript := StateM (List (Nat × Notification))

/-- The transport of ONE request. Every notification it takes is labelled with
this request's number, and nothing else is (that is what `respondLive` gives a
request: its own `emit`). -/
def named (k : Nat) (c : Bool := false) : Scope NamedTranscript :=
  ⟨fun n => modify (· ++ [(k, n)]), pure c⟩

abbrev NamedBuilder :=
  Scope NamedTranscript → RequestMeta → InputResponses → Option String → Bool →
    Call NamedTranscript

/-- **The property, over call builders**: every notification a call's `log`
hands over carries that call's own stream's number, and a call that asked for
a message does hand one over. -/
def GoesToItsStream (b : NamedBuilder) : Prop :=
  (∀ rm ins st l g d, ∀ e ∈ (((b (named 1) rm ins st true).log l g d).run []).2,
      e.1 = 1) ∧
  (∀ l g d,
      (((b (named 1) (requested (some .debug)) .empty none true).log l g d).run []).2 ≠ [])

/-- **The only emission `mkCall`'s `log` has**: with the declaration, the
request's level admitting the message and the request uncancelled, it is
`scope.emit`; in every other case it is nothing. -/
theorem mkCall_log_def {m : Type → Type u} [Monad m] (sc : Scope m) (logs : Bool)
    (rm : RequestMeta) (ins : InputResponses) (st : Option String) (level : LoggingLevel)
    (logger : Option String) (data : JsonValue.Bounded 510) :
    (mkCall sc rm ins st logs).log level logger data =
      (if !logs then pure ()
       else match rm.logLevel with
         | none => pure ()
         | some want =>
           if !want.admits level then pure ()
           else do
             if ← sc.cancelled then pure ()
             else sc.emit (logNotification level logger data)) := rfl

/-- **Every notification a call's `log` hands over is its own stream's.** -/
theorem named_log_stream {rm : RequestMeta} {ins : InputResponses} {st : Option String}
    {l : LoggingLevel} {g : Option String} {d : JsonValue.Bounded 510} {e : Nat × Notification}
    (he : e ∈ (((mkCall (named 1) rm ins st true).log l g d).run []).2) : e.1 = 1 := by
  unfold mkCall named at he
  cases hlv : rm.logLevel with
  | none => simp [hlv, StateT.run, pure, StateT.pure] at he
  | some want =>
    by_cases ha : want.admits l
    · simp [hlv, ha, StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet] at he
      obtain rfl | rfl := he <;> rfl
    · simp [hlv, ha, StateT.run, pure, StateT.pure] at he

/-- **The plausible wrong builder**: the session-scoped logger — it filters by
level, but writes to whatever sink is attached to the connection (label `0`),
which is the design 2026-07-28 removed. A request whose stream is another
request's would receive a message it did not ask for. -/
def mkCallAmbient : NamedBuilder := fun sc rm ins st logs =>
  { requestMeta := rm, inputResponses := ins, state := st
    progress := fun _ _ _ => pure ()
    cancelled := sc.cancelled
    log := fun level logger data =>
      if !logs then pure ()
      else match rm.logLevel with
        | none => pure ()
        | some want => if !want.admits level then pure ()
          else modify (· ++ [(0, logNotification level logger data)]) }

/-- **A call that asked for a message hands one over** — the second conjunct of
`GoesToItsStream`, which keeps a builder that drops every message from passing
it vacuously. -/
theorem mkCall_asked_sends (l : LoggingLevel) (g : Option String) (d : JsonValue.Bounded 510) :
    (((mkCall (named 1) (requested (some .debug)) .empty none true).log l g d).run []).2
      ≠ [] := by
  simp [mkCall, named, requested, StateT.run, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, LoggingLevel.admits, LoggingLevel.severity]

theorem mkCall_goes_to_its_stream : GoesToItsStream mkCall :=
  ⟨fun _ _ _ _ _ _ _ he => named_log_stream he, fun l g d => mkCall_asked_sends l g d⟩

/-- **Request-scoped delivery, with teeth**: a call's messages go on the scope
of the call — `mkCall` — and `mkCallAmbient` puts them on the connection's. -/
def requestScopeSpec : Formality.Spec NamedBuilder where
  prop := GoesToItsStream
  impl := mkCall
  satisfies := mkCall_goes_to_its_stream
  counter := mkCallAmbient
  rejects := by
    intro h
    have h1 := h.1 (requested (some .debug)) .empty none .emergency none (JsonValue.Bounded.str "boom")
      (0, logNotification .emergency none (JsonValue.Bounded.str "boom"))
    have he : (0, logNotification .emergency none (JsonValue.Bounded.str "boom"))
        ∈ (((mkCallAmbient (named 1) (requested (some .debug)) .empty none true).log
            .emergency none (JsonValue.Bounded.str "boom")).run []).2 := by
      unfold mkCallAmbient requested
      simp [StateT.run, pure, modify, modifyGet,
        MonadStateOf.modifyGet, StateT.modifyGet, LoggingLevel.admits, LoggingLevel.severity]
    exact absurd (h1 he) (by decide)

/-! ## The dispatcher -/

/-- **An unrecognised `_meta.logLevel` is `-32602`** ("If the
`io.modelcontextprotocol/logLevel` value … is not a recognized log level, the
server SHOULD reject that request with a standard JSON-RPC error"). The
decoder refuses it as an ill-typed `_meta` field
(`Mcp.Meta.RequestMeta.decode`, whose only accepted strings are the eight
names — `Mcp.Meta.LoggingLevel.parse_wire`), and this is the dispatcher's
answer for any such refusal (the same `.illTyped` branch as any other ill-typed
`_meta` field). -/
theorem serve_ill_typed_log_level {m : Type → Type u} [Monad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (why : String)
    (hInit : req.method ≠ legacyInitialize)
    (hr : req.params.bind Json.repeatIn = none)
    (h : RequestMeta.decode req.params = .error (MetaError.illTyped MetaKey.logLevel why)) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := []
             body := .error (.invalidParams (MetaError.illTyped MetaKey.logLevel why).describe) } := by
  have hb : (req.method == legacyInitialize) = false := by simpa using hInit
  simp [serve, serveWith, gate, hb, hr, h, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- **A `subscriptions/listen` request never reaches a handler**: `route`'s
branch for it returns `.listen`, with no `Call` built, so the only notification
such a stream can carry is the acknowledgement (`serve_listen`). No
`notifications/message` can be delivered there, whatever a server's tools
log. -/
theorem route_listen {m : Type → Type u} [Monad m] (s : Server m) (now : Nat) (scope : Scope m)
    (a : Admitted) (id : RequestId) (params : Option JsonValue) (p : ListenParams)
    (hm : a.method = .subscriptionsListen) (hp : decodeParams ListenParams params = .ok p) :
    route s now scope a id params = pure (.listen id) := by
  unfold route routePlan
  rw [hm]
  simp [hp]

/-- **A `subscriptions/listen` stream carries the acknowledgement and nothing
else** — so a log message cannot be on it (`log/request-scoped`). -/
theorem serveWith_listen {m : Type → Type u} [Monad m] [LawfulMonad m] (fi : InputFinisher)
    (s : Server m) (now : Nat) (fresh : s.Fresh) (scope : Scope m) (req : Request) (a : Admitted)
    (p : ListenParams) (hg : gate s req = .ok a) (hm : a.method = .subscriptionsListen)
    (hp : decodeParams ListenParams req.params = .ok p) :
    serveWith fi s now fresh scope req =
      pure { id := req.id, notifications := [listenAck req.id]
             body := finish fi s.stateSeal s.stateTtl now fresh
               a.requestMeta.clientCapabilities (.listen req.id) } := by
  unfold serveWith
  rw [hg]
  simp only [route, routePlan, hm, hp, Planned.run_answer, pure_bind]

/-- **A `subscriptions/listen` stream carries the acknowledgement and nothing
else** — so a log message cannot be on it (`log/request-scoped`). -/
theorem serve_listen {m : Type → Type u} [Monad m] [LawfulMonad m] (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) (a : Admitted) (p : ListenParams)
    (hg : gate s req = .ok a) (hm : a.method = .subscriptionsListen)
    (hp : decodeParams ListenParams req.params = .ok p) :
    serve s now fresh scope req =
      pure { id := req.id, notifications := [listenAck req.id]
             body := finish finishInput s.stateSeal s.stateTtl now fresh
               a.requestMeta.clientCapabilities (.listen req.id) } :=
  serveWith_listen finishInput s now fresh scope req a p hg hm hp

/-- **The capability is the declaration**: `server/discover` advertises
`logging: {}` exactly when the server emits log messages, because both read
`Server.logging`. -/
theorem capabilities_logging {m : Type → Type u} (s : Server m) :
    s.capabilities.logging = if s.logging then some (.obj []) else none := rfl

theorem capabilities_logging_isSome {m : Type → Type u} (s : Server m) :
    s.capabilities.logging.isSome = s.logging := by
  rw [capabilities_logging]
  cases s.logging <;> rfl

end Mcp.Log
