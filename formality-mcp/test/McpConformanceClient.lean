-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpHttpClient

/-!
# The client under the official conformance suite

`npx conformance client --command "mcp-conformance-client" --scenario <s>`
starts a mock server, appends its URL to the command, and sets
`MCP_CONFORMANCE_SCENARIO`. This program is an ordinary client of
formality-mcp: it discovers, lists, and exercises what the server offers.
Where a scenario asks for something specific, that is stated per scenario
below; nothing here writes wire bytes by hand.

Input requests are answered by a generic stand-in user: a form is filled from
its requested schema (strings `"test"`, numbers `1`, booleans `true`), a
sampling request is answered with a fixed assistant message, a roots request
with no roots. That is what a test user would type, not protocol logic.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

/-- The member `k` of `v`, read as an `α` (`none`: absent, or not an `α`). For
reading what a peer sent, in a test client. -/
def getAs? (α : Type) [Json.Decode α] (v : JsonValue) (k : String) : Option α :=
  (v.lookup k).bind fun x => (Json.decode x).toOption

def clientMeta (version : String) : RequestMeta :=
  { protocolVersion := version
    clientCapabilities :=
      { ClientCapabilities.withElicitForm with
        sampling := some { context := none, tools := none }, roots := some (.obj []) }
    clientInfo := some { name := "formality-mcp-conformance-client", version := "0.1.0", title := none
                         description := none, websiteUrl := none }
    logLevel := none, progressToken := none }

def fillForm (schema : JsonValue) : JsonValue :=
  match schema.lookup "properties" with
  | some (.obj props) => .obj <| props.map fun (k, v) =>
      (k, match getAs? String v "type" with
        | some "boolean" => .bool true
        | some "number" | some "integer" => Json.encode (1 : Nat)
        | _ => .str "test")
  | _ => .obj []

def standInUser : Answerer := fun _ req => pure <| .ok <| match req with
  | .elicitForm _ schema => .obj [("action", .str "accept"), ("content", fillForm schema)]
  | .elicitUrl _ _ => .obj [("action", .str "decline")]
  | .sampling _ => .obj [("role", .str "assistant"), ("model", .str "stand-in"),
      ("stopReason", .str "endTurn"), ("content", .obj [("type", .str "text"), ("text", .str "Paris")])]
  | .listRoots => .obj [("roots", .arr [])]

def log (s : String) : IO Unit := do (← IO.getStderr).putStrLn s!"conformance-client: {s}"

/-- **A stand-in caller's arguments for a tool**: its `inputSchema`'s
`required` properties, each filled as `fillForm` fills a form field (strings
`"test"`, numbers `1`, booleans `true`); nothing for a tool that requires
nothing. Until 2026-11-13 every tool but two was called with `{}`, which the
client refuses to send for a tool with a required argument
(`Core.outgoing`) — so `http-invalid-tool-headers`' `valid_tool`, which requires
`region`, was never called. -/
def standInArguments (schema : JsonValue) : JsonValue :=
  let required : List String := (getAs? (List String) schema "required").getD []
  match fillForm schema with
  | .obj props => .obj (props.filter fun (k, _) => required.contains k)
  | _ => .obj []

def argsFor (scenario : String) (tools : List ToolDescriptor) (t : ToolDescriptor) : JsonValue :=
  if t.name == "add_numbers" then .obj [("a", Json.encode (5 : Nat)), ("b", Json.encode (3 : Nat))]
  -- json-schema-2020-12-preservation: send the focal tool's schema back,
  -- verbatim, through the echo tool.
  else if scenario == "json-schema-2020-12-preservation" && t.name == "json_schema_echo" then
    .obj [("schema", ((tools.find? (·.name == "json_schema_2020_12_tool")).map (·.inputSchema)).getD .null)]
  else standInArguments t.inputSchema

/-- **A call this client decided not to send** — its tool's schema was
refused at `tools/list`, its arguments fail the tool's `inputSchema`, or a
mirrored argument has no faithful header. Each is the client doing what
2026-07-28 asks of it (basic, "JSON Schema Usage", "`$ref` Resolution":
"Schemas that fail to validate due to an unresolved external `$ref` SHOULD be
rejected"; server/tools, "x-mcp-header"), decided before a byte left it, so
it is an outcome the suite judges by its own checks, not a failure of the
run. Until 2026-11-13 the run counted it as one and exited 1, so
`json-schema-ref-no-deref` — whose one check passed — reported OVERALL FAILED. -/
def notSentByClient : ClientError → Bool
  | .toolNotCallable _ _ | .argumentsInvalid _ _ | .unsendable _ => true
  | _ => false

/-- `MCP_CONFORMANCE_CONTEXT.toolCalls`, when the scenario names the calls to
make (http-custom-headers does). -/
def contextCalls : IO (Option (List (String × JsonValue))) := do
  let some ctx := (← IO.getEnv "MCP_CONFORMANCE_CONTEXT") | return none
  let .ok j := JsonValue.parse ctx | return none
  let some (.arr calls) := j.lookup "toolCalls" | return none
  return some (calls.filterMap fun c =>
    match getAs? String c "name", c.lookup "arguments" with
    | some n, some a => some (n, a)
    | _, _ => none)

/-- Pre-registered credentials the scenario hands over in
`MCP_CONFORMANCE_CONTEXT` (`auth/pre-registration`): `client_secret_basic` at
the issuer it names, and only there. -/
def contextClient : IO (List (String × Oauth.ClientAuth)) := do
  let some ctx := (← IO.getEnv "MCP_CONFORMANCE_CONTEXT") | return []
  let .ok j := JsonValue.parse ctx | return []
  match getAs? String j "client_id", getAs? String j "client_secret", getAs? String j "issuer" with
  | some id, some sec, some iss => return [(iss, .basic id ⟨sec⟩)]
  | _, _, _ => return []

/-- The client identifier URL the suite's `auth/basic-cimd` scenario expects
(`@modelcontextprotocol/conformance@0.2.0-alpha.12` checks the authorization
request's `client_id` against exactly this string; its mock AS does not fetch
it). It is the suite's fixed identity for "a CIMD client", not a document we
host — the document this client WOULD publish there is
`Config.metadataDocument`, and an authorization server that supports client
metadata documents fetches and validates it. -/
def conformanceClientIdUrl : Option McpHttpClient.Auth.PublishedClientId :=
  McpHttpClient.Auth.PublishedClientId.parse? "https://conformance-test.local/client-metadata.json"

/-- Where the suite's servers are: this machine. -/
def conformancePeers : Fetch.AddressPolicy :=
  .allowLoopback "the MCP conformance suite: its servers and mock authorization server are on localhost"

/-- The authorization configuration: headless (the suite's mock AS approves
without a person), the redirect URI any loopback client would register. -/
def authConfig : IO McpHttpClient.Auth.Config := do
  return { redirectUri := .ofLiteral "http://localhost:3000/callback"
           clientName := "formality-mcp-conformance-client"
           -- A CLI tool redirecting to localhost (MCP: native).
           kind := .native
           -- The suite runs every server on `http://localhost` and its metadata
           -- names loopback URLs: the development relaxation, stated.
           peerAddresses := conformancePeers
           clientIdMetadataUrl := conformanceClientIdUrl
           preRegistered := ← contextClient
           userAgent := McpHttpClient.Auth.followRedirect conformancePeers
           -- MCP's refresh-token rows: offline_access where the AS lists it,
           -- `refresh_token` in grant_types (auth/offline-access-scope).
           offline := true
           log := fun s => log s!"auth: {s}" }

def run (url : String) (scenario : String) : IO UInt32 := do
  let named ← contextCalls
  match ← McpHttpClient.connect url (clientMeta protocolVersion) (auth := some (← authConfig)) with
  | .error e => log s!"connect: {e}"; return 1
  | .ok (c, disc) =>
    log s!"discovered {jsonText disc}"
    let caps := (disc.lookup "capabilities").getD (.obj [])
    let has (k : String) := (caps.lookup k).isSome
    let mut failures := 0
    -- Tools.
    if has "tools" || scenario != "" then
      match ← c.call .toolsList [] with
      | .ok (.complete r) =>
        let tools := (getAs? (List ToolDescriptor) r "tools").getD []
        log s!"{tools.length} tools"
        let plan : List (String × JsonValue) := match named with
          | some calls => calls
          | none => tools.map fun t => (t.name, argsFor scenario tools t)
        for (name, args) in plan do
          let some t := tools.find? (·.name == name) | log s!"{name} not offered (excluded or unknown)"
          if scenario == "json-schema-2020-12-preservation" && t.name != "json_schema_echo" then continue
          match ← c.callDriven .toolsCall [("name", .str t.name), ("arguments", args)]
              standInUser 4 with
          | .ok r => log s!"called {t.name}: {(jsonText r).take 160}"
          -- A JSON-RPC error from the peer is an answer, not a client failure;
          -- only a protocol or transport failure on OUR side fails the run.
          | .error (.peer c m _) => log s!"call {t.name}: peer answered {c}: {m}"
          | .error e =>
            if notSentByClient e then
              log s!"call {t.name}: refused by this client: {e}"
            else
              log s!"call {t.name}: {e}"
              failures := failures + 1
      | .ok _ => failures := failures + 1
      | .error e => log s!"tools/list: {e}"; failures := failures + 1
    -- Resources and prompts, when offered (http-standard-headers exercises
    -- Mcp-Name on resources/read and prompts/get).
    if has "resources" then
      match ← c.call .resourcesList [] with
      | .ok (.complete r) =>
        for res in (getAs? (List ResourceDescriptor) r "resources").getD [] do
          match ← c.callDriven .resourcesRead [("uri", .str res.uri)] standInUser 4 with
          | .ok _ => log s!"read {res.uri}"
          | .error e => log s!"read {res.uri}: {e}"
      | _ => pure ()
    if has "prompts" then
      match ← c.call .promptsList [] with
      | .ok (.complete r) =>
        for p in (getAs? (List PromptDescriptor) r "prompts").getD [] do
          let args := JsonValue.obj ((p.arguments.getD []).map fun a => (a.name, .str "test"))
          match ← c.callDriven .promptsGet [("name", .str p.name), ("arguments", args)] standInUser 4 with
          | .ok _ => log s!"got prompt {p.name}"
          | .error e => log s!"prompt {p.name}: {e}"
      | _ => pure ()
    return if failures == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  let scenario := (← IO.getEnv "MCP_CONFORMANCE_SCENARIO").getD ""
  match args.getLast? with
  | some url => run url scenario
  | none => IO.eprintln "usage: mcp-conformance-client <server-url>"; return 2
