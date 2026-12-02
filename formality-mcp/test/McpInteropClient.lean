-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import McpHttpClient

/-!
# The formality-mcp CLIENT driving a reference SERVER

The second half of the interop evidence: `interop/reference_server.py`, a
server written with the official Python SDK (mcp 2.3.0, which implements
2026-07-28), launched as a subprocess and driven over stdio by `Mcp.Client`.

Usage: `mcp-interop-client <python> <reference_server.py>`

Every check is counted, and the run fails on zero checks as well as on any
failure: a harness that reports success having checked nothing is a vacuous gate,
and refuses rather than passes.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

/-- The member `k` of `v`, read as an `α` (`none`: absent, or not an `α`). -/
def getAs? (α : Type) [Json.Decode α] (v : JsonValue) (k : String) : Option α :=
  (v.lookup k).bind fun x => (Json.decode x).toOption

/-- Typed arguments for the reference server's `add`, encoded by the SAME
derived codec a formality-mcp server would decode them with. -/
structure AddArgs where
  a : Int
  b : Int
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def clientMeta : RequestMeta :=
  { protocolVersion := protocolVersion
    clientCapabilities := ClientCapabilities.withElicitForm
    clientInfo := some { name := "formality-mcp-interop", version := "0.1.0", title := none
                         description := none, websiteUrl := none }
    logLevel := none, progressToken := none }

structure Tally where
  passed : Nat
  failed : Nat

def check (t : IO.Ref Tally) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then
    IO.println s!"PASS  {name}"
    t.modify fun s => { s with passed := s.passed + 1 }
  else
    IO.println s!"FAIL  {name}  -- {detail}"
    t.modify fun s => { s with failed := s.failed + 1 }

def firstText (r : JsonValue) : String :=
  match r.lookup "content" with
  | some (.arr xs) => match xs.head? with
    | some c => (getAs? String c "text").getD ""
    | none => ""
  | _ => ""

/-- Answer the reference server's elicitation: the user is sure. Anything else
is refused rather than guessed at. -/
def answerer (t : IO.Ref Tally) : Answerer := fun key req =>
  match req with
  | .elicitForm msg schema => do
    check t "elicitation arrives as form mode with a schema"
      (getAs? String schema "type" == some "object") (jsonText schema)
    IO.println s!"      (answering '{key}': {msg})"
    return .ok (.obj [("action", .str "accept"), ("content", .obj [("sure", .bool true)])])
  | _ => return .error (.cannotAnswer key "only form elicitation is supported by this harness")

def run (conn : IO (Except ClientError (Connection × JsonValue))) : IO UInt32 := do
  let t ← IO.mkRef ({ passed := 0, failed := 0 } : Tally)
  match ← conn with
  | .error e =>
    IO.println s!"FAIL  connect: {e}"
    return 1
  | .ok (c, disc) =>
    check t "server/discover: modern server, supports 2026-07-28"
      ((getAs? (List String) disc "supportedVersions").map (·.contains protocolVersion)
        == some true) (jsonText disc)
    check t "discover result carries cache hints"
      ((disc.lookup "ttlMs").isSome && (disc.lookup "cacheScope").isSome) (jsonText disc)

    match ← c.call .toolsList [] with
    | .ok (.complete r) =>
      let names := match r.lookup "tools" with
        | some (.arr ts) => ts.filterMap fun (tool : JsonValue) => getAs? String tool "name"
        | _ => []
      check t "tools/list decodes" (names.contains "add" && names.contains "confirm_delete") s!"{names}"
      let descs := (getAs? (List ToolDescriptor) r "tools").getD []
      check t "tool descriptors decode into ToolDescriptor" (descs.length == names.length)
        s!"{descs.length} vs {names.length}"
    | .ok _ => check t "tools/list" false "input_required on tools/list"
    | .error e => check t "tools/list" false e.describe

    -- Typed call: the arguments are encoded from a Lean value by its derived codec.
    let args := Json.encode ({ a := 2, b := 40 } : AddArgs)
    match ← c.call .toolsCall [("name", .str "add"), ("arguments", args)] with
    | .ok (.complete r) =>
      check t "tools/call add: structuredContent" ((r.lookup "structuredContent").map jsonText
        == some "{\"result\":42}") (jsonText r)
      let decoded := (Json.decode (α := CallToolResult) r).toOption
      check t "CallToolResult decodes" ((decoded.map (·.isError)) == some false) (jsonText r)
    | .ok _ => check t "tools/call add" false "unexpected input_required"
    | .error e => check t "tools/call add" false e.describe

    match ← c.call .toolsCall [("name", .str "weather"), ("arguments", .obj [("city", .str "Oslo")])] with
    | .ok (.complete r) =>
      check t "tools/call weather: structured output object"
        ((r.lookup "structuredContent").bind (fun s => getAs? String s "city")
          == some "Oslo") (jsonText r)
    | _ => check t "tools/call weather" false "did not complete"

    match ← c.call .toolsCall [("name", .str "fails"), ("arguments", .obj [])] with
    | .ok (.complete r) =>
      check t "a raising tool is a tool execution error (isError)"
        (getAs? Bool r "isError" == some true) (jsonText r)
    | .ok _ => check t "fails" false "input_required"
    | .error e => check t "a raising tool is a tool execution error (isError)" false e.describe

    match ← c.call .toolsCall [("name", .str "add"), ("arguments", .obj [("a", Json.encode (1 : Nat))])] with
    | .error (.peer code _ _) =>
      check t "missing argument: peer error carries the server's code" (code == -32602) s!"{code}"
    | .ok (.complete r) =>
      -- Recorded, not failed: the spec allows input validation errors as tool
      -- execution errors, and SDKs differ. What matters is the client decodes it.
      check t "missing argument: reported (as isError result)"
        (getAs? Bool r "isError" == some true) (jsonText r)
    -- The client validates a call against the tool's received inputSchema and
    -- does not send one that fails it: the expected outcome now, and the one
    -- this leg measured (2026-11-12: this check had kept expecting the server
    -- to see the call, and failed).
    | .error (.argumentsInvalid tool _) =>
      check t "missing argument: refused by the client before sending (inputSchema)" (tool == "add")
    | _ => check t "missing argument" false "unexpected"

    -- MRTR: the reference server asks, the client answers and retries with a
    -- fresh id, the original arguments and the state echoed verbatim.
    match ← c.callDriven .toolsCall [("name", .str "confirm_delete"),
        ("arguments", .obj [("path", .str "/tmp/demo")])] (answerer t) 3 with  -- not-scratch: a tool-call argument echoed back by a fake tool, never touched
    | .ok r =>
      check t "MRTR: confirm_delete completes after the elicitation round trip"
        (firstText r == "deleted /tmp/demo") (jsonText r)
    | .error e => check t "MRTR: confirm_delete" false e.describe

    match ← c.call .resourcesRead [("uri", .str "ref://greeting")] with
    | .ok (.complete r) =>
      let contents := (getAs? (List ResourceContents) r "contents").getD []
      check t "resources/read decodes into ResourceContents"
        (contents == [.text "ref://greeting" (some "text/plain") "hello from the reference server"])
        (jsonText r)
    | _ => check t "resources/read" false "did not complete"

    match ← c.call .resourcesRead [("uri", .str "ref://nope")] with
    | .error (.peer code _ _) =>
      check t "unknown resource: peer code is -32602 or the legacy -32002 (both accepted)"
        (code == -32602 || code == -32002) s!"{code}"
    | _ => check t "unknown resource" false "did not error"

    match ← c.call .promptsGet [("name", .str "summarize"), ("arguments", .obj [("text", .str "abc")])] with
    | .ok (.complete r) =>
      let decoded := (Json.decode (α := GetPromptResult) r).toOption
      check t "prompts/get decodes into GetPromptResult"
        ((decoded.map (·.messages.length)) == some 1) (jsonText r)
    | _ => check t "prompts/get" false "did not complete"

    -- A method the reference server does not know.
    match ← c.call .completionComplete [("ref", .obj [("type", .str "ref/prompt"), ("name", .str "summarize")]),
        ("argument", .obj [("name", .str "text"), ("value", .str "a")])] with
    | .error (.peer code _ _) => check t "completion/complete without the capability is an error" (code == -32601) s!"{code}"
    | .ok _ => check t "completion/complete answered (capability present)" true
    | .error e => check t "completion/complete" false e.describe

    let code ← c.close
    check t "connection closes cleanly (stdio: the server exits on stdin close)" (code == 0) s!"exit {code}"

    let s ← t.get
    IO.println s!"\n{s.passed}/{s.passed + s.failed} checks passed"
    if s.passed + s.failed == 0 then
      IO.println "REFUSING: zero checks ran -- an empty run is not a pass"
      return 1
    return if s.failed == 0 then 0 else 1

def main (args : List String) : IO UInt32 :=
  match args with
  | ["--http", url] => run (McpHttpClient.connect url clientMeta)
  | [python, script] => run (Stdio.connect python #["-I", script] clientMeta)
  | _ => do
    IO.println "usage: mcp-interop-client <python> <reference_server.py>\n       mcp-interop-client --http <url>"
    return 2
