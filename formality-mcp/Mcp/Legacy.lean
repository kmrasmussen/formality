-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Wire

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Legacy` — a handshake-era front for the one dispatcher (stdio and HTTP)

This package implements the stateless 2026-07-28 revision, and **dual-era
support was rejected** because it doubles the state machine. This module is the
narrow exception, and the reason for it is measured, not assumed (2026-11-07):

> Claude Code 2.1.318 delivers a server's own notifications to the model —
> its *channels* (`notifications/claude/channel`, research preview) — only on
> a handshake-era connection. Its debug log, for a modern server that
> declared `claude/channel`: *"Channel notifications skipped: connection
> negotiated a modern protocol revision with no unsolicited notification
> path"*. The same events from a server that answered `server/discover` with
> `-32601` and then `initialize` reached the model (`← probe: …`).

So a server that wants to *push* to Claude Code must, today, look like a
handshake-era server. What this module does NOT do is grow a second state
machine. It is a **lift**: the one piece of connection state the old era has
(the `initialize` handshake) is held here, and every other request is
rewritten into a 2026-07-28 request — `_meta` with the protocol version and
capabilities filled in — and handed to the SAME `serve`. Every rule, schema,
refusal and theorem about `serve` therefore holds of what a legacy client is
answered, because it is what a modern client is answered.

## What a lifted request says about its client

* `protocolVersion` — 2026-07-28, the only version `serve` speaks.
* `clientCapabilities` — **empty, always**. In the handshake era a server asks
  the user for input with a server-to-client *request* (`elicitation/create`),
  which this front never sends; MRTR's `input_required` result is a modern
  shape a legacy client cannot read. Declaring no capabilities makes the
  dispatcher's own rule (mrtr rule 7, `finishInput`) answer any input request
  with `-32021` instead — a refusal the client understands, rather than a
  result it would misread.
* `clientInfo` — what `initialize` sent, when it decodes as an
  `Implementation`; otherwise omitted (it is optional).
* `progressToken` — carried over: the key is the same in both eras.

## The handshake (the part that IS stateful)

`initialize` → the negotiated version (the client's if this front speaks it,
else this front's newest — the lifecycle page's rule), `capabilities` =
`Server.capabilities` (derived, as for `server/discover`) plus the
`experimental` entries the operator declares (e.g. `claude/channel`), and
`serverInfo`/`instructions`. Requests other than `ping` before `initialize`
are refused. `server/discover` is answered `-32601`: a dual-era client
(Claude Code) probes it first, and a modern answer would put the connection in
the era with no push path — the one thing this front exists to avoid.

## Known limits (not hidden)

* Results keep 2026-07-28's extra members (`resultType`, `_meta.serverInfo`,
  cache hints). Legacy clients ignore unknown members; verified with Claude
  Code 2.1.318's MCP channel, not with every client.
* Over HTTP (since 2026-11-07, `Mcp.Http.eraOf`/`admitLegacy`) the same
  `step` is used from an open phase on every POST: the handshake era's
  sessions (`Mcp-Session-Id`) are a MAY, and this front issues none, so no
  state survives between requests. What that costs is in `Mcp.Http`'s
  "Two eras" section. The reason for the HTTP lift was claude.ai's connector,
  which speaks the handshake era over Streamable HTTP.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (Bounded)

namespace Mcp.Legacy

/-- The handshake-era revisions this front answers, newest first. -/
def versions : List String := ["2025-11-25", "2025-06-18", "2025-03-26"]

/-- "If the server supports the requested protocol version, it MUST respond
with the same version. Otherwise, the server MUST respond with another
protocol version it supports" — the newest. -/
def negotiate (asked : String) : String :=
  if versions.contains asked then asked else "2025-11-25"

/-- The revision a request with no version header is read as, over HTTP:
"the server SHOULD assume protocol version 2025-03-26" (2025-06-18,
Transports §Protocol Version Header). -/
def assumedVersion : String := "2025-03-26"

theorem assumedVersion_mem : assumedVersion ∈ versions := by decide

theorem negotiate_mem (asked : String) : negotiate asked ∈ versions := by
  unfold negotiate
  split
  · simpa using ‹versions.contains asked = true›
  · simp [versions]

theorem negotiate_same (asked : String) (h : asked ∈ versions) : negotiate asked = asked := by
  simp [negotiate, h]

/-- Where a connection is in the handshake. -/
inductive Phase where
  /-- Before `initialize`. -/
  | fresh
  /-- `initialize` answered; `initialized` says whether the client's
  `notifications/initialized` has arrived (pushes wait for it). -/
  | open (version : String) (clientInfo : Option Implementation) (initialized : Bool)

/-- The `_meta` a lifted request carries (see the module docstring). -/
def liftMeta (clientInfo : Option Implementation) (legacyMeta : Option JsonValue) : JsonValue :=
  let token := match legacyMeta with
    | some (.obj kvs) => Json.member? kvs MetaKey.progressToken
    | _ => none
  .obj <|
    [(MetaKey.protocolVersion, .str protocolVersion),
     (MetaKey.clientCapabilities, .obj [])]
    ++ Json.memberOf MetaKey.clientInfo clientInfo
    ++ (match token with | some t => [(MetaKey.progressToken, t)] | none => [])

/-- A legacy request's params, as the 2026-07-28 request `serve` reads:
every member kept, in place, each `_meta` replaced by `liftMeta` of itself
(appended when there is none). In place and each: params naming `_meta` twice
still do after lifting, so `gate` refuses them as it refuses any repeat —
lifting is not a path around `json-unique-names`. -/
def liftParams (clientInfo : Option Implementation) (params : Option JsonValue) : JsonValue :=
  match params with
  | some (.obj kvs) =>
    if (Json.names kvs).contains MetaKey.field then
      .obj (kvs.map fun (k, v) => if k == MetaKey.field then (k, liftMeta clientInfo (some v)) else (k, v))
    else .obj (kvs ++ [(MetaKey.field, liftMeta clientInfo none)])
  | _ => .obj [(MetaKey.field, liftMeta clientInfo none)]

/-- The revision an `initialize` asks for (`""` when it names none). -/
def askedVersion (params : Option JsonValue) : String :=
  match params.bind (·.lookup "protocolVersion") with
  | some (.str v) => v
  | _ => ""

/-- The `clientInfo` an `initialize` carries, when it reads as one. -/
def askedClientInfo (params : Option JsonValue) : Option Implementation :=
  (params.bind (·.lookup "clientInfo")).bind fun j => (Json.decode j).toOption

/-- What the operator adds to a handshake-era server's advertised
capabilities: `experimental` entries, e.g. `[("claude/channel", {})]`. -/
structure Options where
  experimental : List (String × JsonValue) := []

/-- `initialize`'s `capabilities`: the derived ones, plus the experimental
entries of the server (those its transport delivers, `Server.handshakeExperimental`)
and of the operator. -/
def capabilities {m : Type → Type u} (s : Server m) (o : Options) : ServerCapabilities :=
  let ex := s.handshakeExperimental ++ o.experimental
  { s.capabilities with
    experimental := if ex.isEmpty then none else some (.obj ex) }

def initializeResult {m : Type → Type u} (s : Server m) (o : Options) (id : RequestId)
    (version : String) : Message :=
  -- The capabilities are a `ServerCapabilities`, whose free-form members are
  -- `JsonValue`; the one place a legacy result can exceed a message is here,
  -- and it is answered as an internal error rather than a message that cannot
  -- be framed (the modern path, `Mcp.Server.route`, bounds it per field).
  match fieldOr (Json.encode (capabilities s o)), fieldOr (Json.encode s.info) with
  | .ok caps, .ok info =>
    let instr := match s.instructions with
      | some i => [( "instructions", (fieldOf i : Field))]
      | none => []
    encodeResult s.info id .complete
      ([("protocolVersion", fieldOf version), ("capabilities", caps), ("serverInfo", info)] ++ instr) []
  | _, _ => encodeError (some id) (.internal "the initialize result is nested deeper than a message can carry")

/-- What to do with one incoming message. -/
inductive Action where
  /-- Write these messages; nothing is dispatched. -/
  | answer (msgs : List Message)
  /-- Run THE dispatcher on this (lifted) request and write its reply. -/
  | dispatch (r : Request)
  /-- The client finished the handshake: pushes may start. -/
  | ready
  | nothing

/-- One step of the handshake-era front. Pure: the transport's whole
decision, so the theorems below are about what it does. -/
def step {m : Type → Type u} (s : Server m) (o : Options) : Phase → Incoming → Phase × Action
  | p, .invalid id e => (p, .answer [encodeError id e])
  | p, .ignored _ => (p, .nothing)
  | .open v ci false, .notification "notifications/initialized" _ => (.open v ci true, .ready)
  | p, .notification _ _ => (p, .nothing)
  | p, .request r =>
    if r.method == "server/discover" then
      (p, .answer [encodeError (some r.id) (.methodNotFound r.method)])
    else if r.method == "ping" then
      (p, .answer [envelope (some r.id) "result" (Bounded.obj [] : Params)])
    else if r.method == legacyInitialize then
      let v := negotiate (askedVersion r.params)
      (.open v (askedClientInfo r.params) false, .answer [initializeResult s o r.id v])
    else match p with
      | .fresh => (p, .answer [encodeError (some r.id)
          (.invalidRequest "send initialize first (this endpoint speaks the handshake era)")])
      | .open _ ci _ => (p, .dispatch { r with params := some (liftParams ci r.params) })

/-! ## What `step` guarantees -/

variable {m : Type → Type u} (s : Server m) (o : Options)

/-- `server/discover` is never answered as a modern server would: a dual-era
client then uses the handshake, the era with a push path. -/
theorem step_discover (p : Phase) (r : Request) (h : r.method = "server/discover") :
    step s o p (.request r) = (p, .answer [encodeError (some r.id) (.methodNotFound r.method)]) := by
  simp [step, h]

/-- Nothing is dispatched before `initialize`. -/
theorem step_fresh_no_dispatch (r : Request) (r' : Request) (p' : Phase) :
    step s o .fresh (.request r) ≠ (p', .dispatch r') := by
  unfold step
  by_cases h1 : r.method = "server/discover" <;> by_cases h2 : r.method = "ping" <;>
    by_cases h3 : r.method = legacyInitialize <;> simp_all

/-- A dispatched request is the client's request — same id, same method —
with only its params lifted. So `serve`'s answer is for the request the
client sent, and `serve_id` (`Mcp.Theory`) carries over unchanged. -/
theorem step_dispatch (p p' : Phase) (r r' : Request)
    (h : step s o p (.request r) = (p', .dispatch r')) :
    r'.id = r.id ∧ r'.method = r.method ∧ p' = p := by
  unfold step at h
  by_cases h1 : r.method = "server/discover" <;> by_cases h2 : r.method = "ping" <;>
    by_cases h3 : r.method = legacyInitialize <;> cases p <;> simp_all
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- **`initialize` is answered with a negotiated revision, from any phase**:
the reply names `negotiate` of what the client asked, which is always one of
`versions` (`negotiate_mem`), and is the client's own when this front speaks
it (`negotiate_same`). -/
theorem step_initialize (p : Phase) (r : Request) (h : r.method = legacyInitialize) :
    ∃ v ci, v ∈ versions ∧ step s o p (.request r) = (.open v ci false, .answer [initializeResult s o r.id v]) := by
  refine ⟨negotiate (askedVersion r.params), askedClientInfo r.params, negotiate_mem _, ?_⟩
  simp [step, h, legacyInitialize]

/-- `initialize`'s capabilities are the derived ones, with `experimental`
exactly the operator's: what is advertised is what the server has. -/
theorem capabilities_tools : (capabilities s o).tools = s.capabilities.tools := rfl
theorem capabilities_resources : (capabilities s o).resources = s.capabilities.resources := rfl

end Mcp.Legacy
