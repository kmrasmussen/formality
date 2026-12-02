-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Deriving -- shake: keep (`deriving Ndugueo.ApiType` runs its handler)
public import Check.Race
public import BlockOn
public import McpNdugueo.Http
public import McpHttpClient
public import NdugueoNative.Server
public import Std.Http.Server

public section
@[expose] section

/-!
# Logging, end to end — the real client reads the stream

`Mcp.Call.log` sends `notifications/message` on the
request's stream, filtered by the request's `_meta.logLevel`
(`io.modelcontextprotocol/logLevel`) and by the server's `logging` capability
(`Mcp.Log`). The theorems say what the dispatcher's binding does; these checks
say what a CLIENT receives, over a real socket, read by formality-mcp's own
HTTP client (`McpHttpClient`, whose channel decodes an event stream with
formality-parse's proved WHATWG decoder) — the client an application uses, not
a test reader.

* `server/discover` advertises `logging: {}` exactly when the server sets
  `Server.logging` (`capabilities_logging`);
* a call whose `_meta.logLevel` is `error` receives its `error` and `critical`
  messages — not its `debug`, `info` or `warning` ones — in order, with the
  logger name and the data intact, then its response
  (`mkCall_log_below`, `mkCall_log_at_least`);
* a call with no level receives its response alone (`mkCall_log_no_level`);
* a call to a server with `logging := false` receives its response alone,
  whatever level it asks for (`mkCall_log_undeclared`);
* an unrecognised level is refused `-32602` (`serve_ill_typed_log_level`);
* two calls in flight at once, their handlers held at a meeting point between
  their first and second message so that both streams are open together, each
  receive only their own stream's messages (`named_log_stream`,
  `requestScopeSpec`).

No check waits on the clock: every ordering is a meeting point
(`Check.Race.Rendezvous`), whose patience only bounds how long a FAILING run
takes to say so.
-/

open Mcp
open Rfc8259 (JsonValue)
open Std Std.Async Std.Http
open Ndugueo (StreamBudget StreamPolicy)

namespace McpLoggingChecks

/-- The fixture's input: which levels to log (their wire words, so one fixture
serves every case), the logger name, and whether to meet the other call
between the first message and the rest. -/
structure LogArgs where
  levels : List String
  logger : Option String
  meet : Bool
  deriving Ndugueo.ApiType

/-- **The fixture**: one `notifications/message` per requested level with the
data `note <n>`, then a text result. With `meet`, it waits at `r` after the
first — both calls of the isolation check must have emitted one before either
emits another. -/
def announceTool (r : Check.Race.Rendezvous) : Tool IO :=
  { In := LogArgs, returns := .content, name := ⟨"announce", by decide⟩, title := none
    description := some "Test fixture: logs a message per requested level, then answers."
    annotations := none, objectInput := rfl
    handler := fun a call => do
      let mut i : Nat := 0
      for w in a.levels do
        i := i + 1
        if let some level := LoggingLevel.parse w then
          call.log level a.logger (.str s!"note {i}")
        if a.meet && i == 1 then
          let _ ← r.arrive
      pure (.complete (.ok [.text s!"{a.levels.length} messages"])) }

/-- A server with one logging tool. `logging` is the capability the logging
page requires of a server that emits — `false` makes the fixture's `log`
calls no-ops. -/
def logServer (key : Crypto.Aead.Key .aes256Gcm) (r : Check.Race.Rendezvous)
    (logging : Bool := true) : Server IO :=
  { info := { name := "logging-fixture", version := "0", title := none, description := none
              websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [announceTool r], uniqueNames := by simp
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    logging := logging
    stateSeal := aeadSeal key, stateTtl := 60 }

/-- The request metadata of a call, with or without a level. -/
def metaWith (level : Option LoggingLevel) : RequestMeta :=
  { protocolVersion := Mcp.protocolVersion
    clientCapabilities := { experimental := none, roots := none, sampling := none, elicitation := none
                            extensions := none }
    clientInfo := none, logLevel := level, progressToken := none }

/-- A `tools/call` of the fixture, as the client builds it. -/
def call (id : Nat) (level : Option LoggingLevel) (levels : List String) (logger : Option String)
    (meet : Bool) : JsonValue :=
  Core.request (.int id) .toolsCall (metaWith level)
    [("name", .str "announce"),
     ("arguments", .obj [("levels", Json.encode levels),
                         ("logger", Json.encode logger),
                         ("meet", Json.encode meet)])]

/-- A `server/discover` probe, as the client builds it. -/
def discover (id : Nat) : JsonValue :=
  Core.request (.int id) .discover (metaWith none) []

/-- **A hand-built `tools/call` with a raw `_meta.logLevel`** — the client's
own `RequestMeta` cannot hold an unparsed level, which is the point: the value
this check sends is one no `LoggingLevel` names. -/
def callWithRawLevel (id : Nat) (raw : String) : JsonValue :=
  .obj [("jsonrpc", .str jsonrpcVersion), ("id", Json.encode id),
        ("method", .str Method.toolsCall.wire),
        ("params", .obj [("name", .str "announce"),
          ("arguments", .obj [("levels", Json.encode ["error"]), ("logger", .null),
                              ("meet", .bool false)]),
          (MetaKey.field, .obj [(MetaKey.protocolVersion, .str Mcp.protocolVersion),
                                (MetaKey.clientCapabilities, .obj []),
                                (MetaKey.logLevel, .str raw)])])]

/-- `(level, logger, data)` of a `notifications/message`, as received. -/
def messageOf (j : JsonValue) : Option (LoggingLevel × Option String × JsonValue) := do
  guard (j.lookup "method" == some (.str "notifications/message"))
  let ps ← j.lookup "params"
  let level ← (ps.lookup "level").bind fun v => (Json.decode (α := LoggingLevel) v).toOption
  let logger ← (ps.lookup "logger").bind fun v => (Json.decode (α := Option String) v).toOption
  let data ← ps.lookup "data"
  pure (level, logger, data)

/-- Is `j` the response to request `id`, with the fixture's text? -/
def isAnswer (id : Nat) (n : Nat) (j : JsonValue) : Bool :=
  j.lookup "id" == some (Json.encode id) &&
    (Rfc8259.jsonText j).contains s!"{n} messages"

/-- The error code of `j`, if it is a JSON-RPC error. -/
def errorCode (j : JsonValue) : Option Int :=
  (j.lookup "error").bind fun e => (e.lookup "code").bind fun c => (Json.decode (α := Int) c).toOption

/-- Is `logging` declared by this `server/discover` result? -/
def declaresLogging (j : JsonValue) : Bool :=
  (j.lookup "result").bind (·.lookup "capabilities") |>.bind (·.lookup "logging") |>.isSome

/-- Serve `s` on an ephemeral loopback port: the client's channel and the way
to stop the server again (the fixture leaves no listener behind for the rest of
`mcpndugueotest`). -/
def serveFixture (s : Server IO) : IO (Option (Channel × (Unit → IO Unit))) := do
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let app := McpHttp.app s .loopback "/mcp" (.anyHost "a loopback test fixture with no cookies") budget
  let handler : Server.StatelessHandler :=
    { onRequest := Ndugueo.handle app .silent, onFailure := fun _ => pure () }
  let server ← Formality.blockOn (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler
    Ndugueo.serverConfig)
  let stop : Unit → IO Unit := fun () => discard (Formality.blockOnResult server.shutdown)
  let some (.v4 addr) := server.localAddr | do stop (); return none
  let some ep := McpHttpClient.Endpoint.parse s!"http://127.0.0.1:{addr.port}/mcp"
    | do stop (); return none
  return some (McpHttpClient.channelWith ep (← IO.mkRef []) none, stop)

/-- Every check. -/
def run (check : String → Bool → String → IO Unit) : IO Unit := do
  let key ← Crypto.Aead.Key.generate .aes256Gcm
  let meeting ← Check.Race.Rendezvous.new 2
  let s := logServer key meeting
  -- The same server with the capability off: its fixture's `log` calls are no-ops.
  let quietMeeting ← Check.Race.Rendezvous.new 1
  let quiet := logServer key quietMeeting false
  match ← serveFixture s, ← serveFixture quiet with
  | some (ch, stopMain), some (quietCh, stopQuiet) =>
    let exchangeIn (c : Channel) (req : JsonValue) : IO (List JsonValue) := do
      match ← c.exchange req with
      | .ok ms => pure ms
      | .error e => do check s!"logging: the exchange succeeds ({e.describe})" false ""; pure []
    let exchange := exchangeIn ch
    let quietExchange := exchangeIn quietCh

    -- 1. The capability is advertised, and only when the server declares it.
    let ds ← exchange (discover 1)
    check "logging: server/discover advertises logging: {} on a server that emits"
      (ds.length == 1 && ds.head?.any declaresLogging) (toString (ds.map Rfc8259.jsonText))
    let qds ← quietExchange (discover 2)
    check "logging: server/discover advertises no logging capability on a server with logging := false"
      (qds.length == 1 && qds.head?.any (!declaresLogging ·)) (toString (qds.map Rfc8259.jsonText))

    -- 2. Asked for `error`: its error-and-above messages, in order, then the response.
    let ms ← exchange (call 3 (some .error) ["debug", "info", "warning", "error", "critical"] (some "db") false)
    check "logging: a call asking for error receives error and critical (not debug, info or warning), in order, with logger and data, then its response"
      (ms.length == 3 &&
        ms.filterMap messageOf ==
          [(.error, some "db", .str "note 4"), (.critical, some "db", .str "note 5")] &&
        ms.getLast?.any (isAnswer 3 5))
      (toString (ms.map Rfc8259.jsonText))

    -- 3. Did not ask: the response alone.
    let ms ← exchange (call 4 none ["debug", "emergency"] none false)
    check "logging: a call without _meta.logLevel receives its response alone"
      (ms.length == 1 && ms.head?.any (isAnswer 4 2)) (toString (ms.map Rfc8259.jsonText))

    -- 4. The server does not declare the capability: nothing, whatever was asked.
    let ms ← quietExchange (call 5 (some .debug) ["emergency"] none false)
    check "logging: a server with logging := false sends nothing, whatever the request asked for"
      (ms.length == 1 && ms.head?.any (isAnswer 5 1)) (toString (ms.map Rfc8259.jsonText))

    -- 5. An unrecognised level is -32602.
    let ms ← exchange (callWithRawLevel 6 "verbose")
    check "logging: an unrecognised _meta.logLevel is refused -32602"
      (ms.length == 1 && ms.head?.any (errorCode · == some (-32602)))
      (toString (ms.map Rfc8259.jsonText))

    -- 6. Two calls at once, held together between their first and second
    -- messages: each stream carries its own only.
    let ta ← IO.asTask (exchange (call 7 (some .warning) ["debug", "warning", "error"] (some "a") true))
    let tb ← IO.asTask (exchange (call 8 (some .error) ["warning", "error", "emergency"] (some "b") true))
    let ra ← IO.wait ta
    let rb ← IO.wait tb
    match ra, rb with
    | .ok ma, .ok mb =>
      check "isolation: call A receives only its stream's messages, in order, then its response"
        (ma.filterMap messageOf ==
            [(.warning, some "a", .str "note 2"), (.error, some "a", .str "note 3")] &&
          ma.length == 3 && ma.getLast?.any (isAnswer 7 3))
        (toString (ma.map Rfc8259.jsonText))
      check "isolation: call B likewise, though both streams were open together"
        (mb.filterMap messageOf ==
            [(.error, some "b", .str "note 2"), (.emergency, some "b", .str "note 3")] &&
          mb.length == 3 && mb.getLast?.any (isAnswer 8 3))
        (toString (mb.map Rfc8259.jsonText))
    | _, _ => check "isolation: both exchanges completed" false ""
    stopMain ()
    stopQuiet ()
  | _, _ => check "logging: the fixture servers are listening" false ""

end McpLoggingChecks
