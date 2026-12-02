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
# Progress, end to end — the real client reads the stream

The MCP endpoint answers a request whose handler
reports progress with a `text/event-stream` of the request's notifications,
then its response (`Ndugueo.EventsThen`, through `McpHttp.respondLive`). The
theorems say what the transport DECIDES (`Ndugueo.EventsThenTheory`); these
checks say what a client RECEIVES, over a real socket, read by formality-mcp's
own HTTP client (`McpHttpClient`, whose channel decodes an event stream with
formality-parse's proved WHATWG decoder) — the client an application uses, not
a test reader.

* a call that asked for progress (`_meta.progressToken`) receives every
  progress notification its handler emitted, in order, tagged with its token,
  then its response, and nothing else;
* a call that did not ask receives its response alone (its handler's progress
  is a no-op: `Mcp.mkCall`);
* two calls in flight at once, their handlers held at a meeting point between
  their first and second progress so that both streams are open together, each
  receive only their own token's notifications.

No check waits on the clock: every ordering is a meeting point
(`Check.Race.Rendezvous`), whose patience only bounds how long a FAILING run
takes to say so.
-/

open Mcp
open Rfc8259 (JsonValue)
open Std Std.Async Std.Http
open Ndugueo (StreamBudget StreamPolicy)

namespace McpProgressChecks

/-- The fixture's input: how many steps, and whether to meet the other call
between the first and the rest. -/
structure StepsArgs where
  n : Nat
  meet : Bool
  deriving Ndugueo.ApiType

/-- **The fixture**: `n` progress notifications, then a text result. With
`meet`, it waits at `r` after the first — both calls of the isolation check
must have emitted one before either emits another. -/
def stepsTool (r : Check.Race.Rendezvous) : Tool IO :=
  { In := StepsArgs, returns := .content, name := ⟨"steps", by decide⟩, title := none
    description := some "Test fixture: reports progress n times, then answers."
    annotations := none, objectInput := rfl
    handler := fun a call => do
      for i in [1:a.n + 1] do
        call.progress i (some a.n) (some s!"step {i}")
        if a.meet && i == 1 then
          let _ ← r.arrive
      pure (.complete (.ok [.text s!"{a.n} steps"])) }

def stepsServer (key : Crypto.Aead.Key .aes256Gcm) (r : Check.Race.Rendezvous) : Server IO :=
  { info := { name := "progress-fixture", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [stepsTool r], uniqueNames := by simp
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    stateSeal := aeadSeal key, stateTtl := 60 }

/-- The request metadata of a call, with or without a progress token. -/
def metaWith (token : Option Nat) : RequestMeta :=
  { protocolVersion := Mcp.protocolVersion
    clientCapabilities := { experimental := none, roots := none, sampling := none, elicitation := none
                            extensions := none }
    clientInfo := none, logLevel := none, progressToken := token.map fun n => (Json.encodeBounded n).weaken (by decide) }

/-- A `tools/call` of the fixture, as the client builds it. -/
def callSteps (id : Nat) (token : Option Nat) (n : Nat) (meet : Bool) : JsonValue :=
  Core.request (.int id) .toolsCall (metaWith token)
    [("name", .str "steps"), ("arguments", .obj [("n", Json.encode n), ("meet", .bool meet)])]

/-- `(token, progress)` of a `notifications/progress` message. -/
def progressOf (j : JsonValue) : Option (Nat × Nat) := do
  guard (j.lookup "method" == some (.str "notifications/progress"))
  let ps ← j.lookup "params"
  let tok ← (ps.lookup MetaKey.progressToken).bind fun v => (Json.decode (α := Nat) v).toOption
  let p ← (ps.lookup "progress").bind fun v => (Json.decode (α := Nat) v).toOption
  pure (tok, p)

/-- Is `j` the response to request `id`, with the fixture's text? -/
def isAnswer (id : Nat) (n : Nat) (j : JsonValue) : Bool :=
  j.lookup "id" == some (Json.encode id) &&
    (Rfc8259.jsonText j).contains s!"{n} steps"

/-- Every check. -/
def run (check : String → Bool → String → IO Unit) : IO Unit := do
  let key ← Crypto.Aead.Key.generate .aes256Gcm
  let meeting ← Check.Race.Rendezvous.new 2
  let s := stepsServer key meeting
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let app := McpHttp.app s .loopback "/mcp" (.anyHost "a loopback test fixture with no cookies") budget
  let handler : Server.StatelessHandler :=
    { onRequest := Ndugueo.handle app .silent, onFailure := fun _ => pure () }
  let server ← Formality.blockOn (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler
    Ndugueo.serverConfig)
  let some (.v4 addr) := server.localAddr
    | check "progress: the fixture server is listening" false ""; return
  let some ep := McpHttpClient.Endpoint.parse s!"http://127.0.0.1:{addr.port}/mcp"
    | check "progress: the endpoint URL parses" false ""; return
  let ch := McpHttpClient.channelWith ep (← IO.mkRef []) none
  let exchange (req : JsonValue) : IO (List JsonValue) := do
    match ← ch.exchange req with
    | .ok ms => pure ms
    | .error e => do check s!"progress: the exchange succeeds ({e.describe})" false ""; pure []

  -- 1. Asked for progress: every notification, in order, then the response.
  let ms ← exchange (callSteps 1 (some 5) 3 false)
  check "progress: three notifications, in order, tagged with the call's token, then the response"
    (ms.length == 4 && (ms.take 3).map progressOf == [some (5, 1), some (5, 2), some (5, 3)]
      && ms.getLast?.any (isAnswer 1 3))
    (toString (ms.map Rfc8259.jsonText))

  -- 2. Did not ask: the response alone.
  let ms ← exchange (callSteps 2 none 3 false)
  check "progress: a call without a progress token receives its response alone"
    (ms.length == 1 && ms.head?.any (isAnswer 2 3)) (toString (ms.map Rfc8259.jsonText))

  -- 3. Two calls at once, held together between their first and second
  -- notifications: each stream carries its own token's only.
  let ta ← IO.asTask (exchange (callSteps 3 (some 7) 3 true))
  let tb ← IO.asTask (exchange (callSteps 4 (some 8) 2 true))
  let ra ← IO.wait ta
  let rb ← IO.wait tb
  match ra, rb with
  | .ok ma, .ok mb =>
    check "isolation: call A receives only its token's progress, in order, then its response"
      (ma.filterMap progressOf == [(7, 1), (7, 2), (7, 3)] && ma.length == 4 && ma.getLast?.any (isAnswer 3 3))
      (toString (ma.map Rfc8259.jsonText))
    check "isolation: call B likewise, though both streams were open together"
      (mb.filterMap progressOf == [(8, 1), (8, 2)] && mb.length == 3 && mb.getLast?.any (isAnswer 4 2))
      (toString (mb.map Rfc8259.jsonText))
  | _, _ => check "isolation: both exchanges completed" false ""
  discard <| Formality.blockOnResult server.shutdown

end McpProgressChecks
