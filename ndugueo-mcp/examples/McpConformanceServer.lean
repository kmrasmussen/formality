-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo.Deriving
import McpNdugueo.Http
import NdugueoNative

/-!
# The conformance fixture server

The official conformance suite (`@modelcontextprotocol/conformance`) tests a
server by calling tools, prompts and resources with names it fixes
(`test_simple_text`, `test_input_required_result_elicitation`, …) and checking
the wire. This server implements each of them, from the scenario
descriptions, with formality-mcp's ordinary typed API — no fixture-only
escape hatches — so a passing scenario is evidence about the library, not
about a bespoke wire writer.

`mcp-conformance-server <port>` serves Streamable HTTP on 127.0.0.1, with the
loopback origin policy.

Where a scenario needed something the library did not have, the library grew
it (progress notifications, completion, resource templates, `-32601` for the
legacy `initialize`), and the change is in the library with its own reasons.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace Conformance

/-- A tool or prompt that takes no arguments: `{type: object, properties: {},
additionalProperties: false}`. -/
structure NoArgs where
  deriving Ndugueo.ApiType

/-- 1×1 red PNG. -/
def redPixel : String :=
  "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR42mP8z8DwHwAFBQIAX8jx0gAAAABJRU5ErkJggg=="

/-- A 44-byte WAV header with no samples (8 kHz mono 8-bit). -/
def silentWav : String := "UklGRiQAAABXQVZFZm10IBAAAAABAAEAQB8AAEAfAAABAAgAZGF0YQAAAAA="

def noArgsTool (name : String) (valid : ToolName.validChars name.toList = true)
    (description : String)
    (h : NoArgs → Call IO → IO (Outcome (ToolReply .content))) : Tool IO :=
  { In := NoArgs, returns := .content, name := ⟨name, valid⟩, title := none
    description := some description, annotations := none, objectInput := rfl, handler := h }

def done (cs : List ContentBlock) : IO (Outcome (ToolReply .content)) :=
  pure (.complete (.ok cs))

def ask (rs : InputRequests) (state : Option String) : IO (Outcome (ToolReply .content)) :=
  pure (.inputRequired (.ask rs state))

/-! ## Typed questions the fixtures ask -/

structure UserName where
  name : String
  deriving Ndugueo.ApiType

structure Ok where
  ok : Bool
  deriving Ndugueo.ApiType

structure Color where
  color : String
  deriving Ndugueo.ApiType

structure Context where
  context : String
  deriving Ndugueo.ApiType

def userName : Question UserName := { key := "user_name", message := "What is your name?", flat := by decide }
def confirmQ : Question Ok := { key := "confirm", message := "Please confirm", flat := by decide }
def step1 : Question UserName := { key := "step1", message := "Step 1: What is your name?", flat := by decide }
def step2 : Question Color := { key := "step2", message := "Step 2: What is your favorite color?", flat := by decide }
def userContext : Question Context :=
  { key := "user_context", message := "What context should the prompt use?", flat := by decide }

/-- Sampling and roots are deprecated (SEP-2577) and this library offers no
typed helper for them; the fixtures build the requests as JSON and read the
responses as JSON, which is the honest level of support. -/
def samplingRequest (text : String) (maxTokens : Nat) : InputRequest :=
  .sampling (.obj [("messages", .arr [.obj [("role", .str "user"),
    ("content", .obj [("type", .str "text"), ("text", .str text)])]]),
    ("maxTokens", Json.encode maxTokens)])

/-- The string member `k` of `v`, if it is one. -/
def strAt? (v : JsonValue) (k : String) : Option String :=
  match v.lookup k with
  | some (.str s) => some s
  | _ => none

def sampledText (r : JsonValue) : String :=
  match r.lookup "content" with
  | some c => match strAt? c "text" with
    | some t => t
    | none => match c with
      | .arr xs => (xs.head? >>= fun x => strAt? x "text").getD "(no text)"
      | _ => "(no text)"
  | none => "(no content)"

def rootUris (r : JsonValue) : List String :=
  match r.lookup "roots" with
  | some (.arr xs) => xs.filterMap fun x => strAt? x "uri"
  | _ => []

/-! ## Tools -/

def tools : List (Tool IO) := [
  noArgsTool "test_simple_text" (by decide) "Returns simple text." fun _ _ =>
    done [.text "This is a simple text response for testing."],
  noArgsTool "test_image_content" (by decide) "Returns a PNG image." fun _ _ =>
    done [.image redPixel "image/png"],
  noArgsTool "test_audio_content" (by decide) "Returns WAV audio." fun _ _ =>
    done [.audio silentWav "audio/wav"],
  noArgsTool "test_embedded_resource" (by decide) "Returns an embedded resource." fun _ _ =>
    done [.resource (.text "test://embedded-resource" (some "text/plain")
      "This is an embedded resource content.")],
  noArgsTool "test_multiple_content_types" (by decide) "Returns text, an image and a resource." fun _ _ =>
    done [.text "Multiple content types test:", .image redPixel "image/png",
      .resource (.text "test://mixed-content-resource" (some "application/json")
        "{\"test\":\"data\",\"value\":123}")],
  noArgsTool "test_error_handling" (by decide) "Always fails (a tool execution error)." fun _ _ =>
    pure (.complete (.failed [.text "This tool intentionally returns an error for testing"])),
  noArgsTool "test_tool_with_progress" (by decide) "Reports progress 0, 50, 100 of 100." fun _ call => do
    call.progress 0 (some 100) none
    IO.sleep 50
    call.progress 50 (some 100) none
    IO.sleep 50
    call.progress 100 (some 100) none
    done [.text "Progress tool completed."],
  noArgsTool "test_logging_tool" (by decide) "Does work that a logging server would log; this one never logs." fun _ _ =>
    done [.text "Done (no log messages: this server sends none)."],
  -- Needs sampling. Without the capability the dispatcher answers -32021 with
  -- data.requiredCapabilities = {sampling: {}} -- the tool does not check.
  noArgsTool "test_missing_capability" (by decide) "Requires the sampling capability." fun _ call =>
    match call.inputResponses.get? "probe" with
    | some _ => done [.text "sampling answered"]
    | none => ask (.single "probe" (samplingRequest "Say hello" 10)) none,
  noArgsTool "test_streaming_elicitation" (by decide) "Asks for input through MRTR (never a server-initiated request)." fun _ call =>
    match userName.answer? call.inputResponses with
    | .ok (some (.accept u)) => done [.text s!"Hello, {u.name}!"]
    | _ => ask (.single userName.key userName.request) none,
  noArgsTool "test_input_required_result_elicitation" (by decide) "MRTR: one elicitation." fun _ call =>
    match userName.answer? call.inputResponses with
    | .ok (some (.accept u)) => done [.text s!"Hello, {u.name}!"]
    | .ok (some .decline) => done [.text "Hello, anonymous (declined)!"]
    | .ok (some .cancel) => done [.text "Hello, anonymous (cancelled)!"]
    -- Missing or wrong keys, or content failing the schema: ask again
    -- ("the server SHOULD respond with a new InputRequiredResult").
    | _ => ask (.single userName.key userName.request) none,
  noArgsTool "test_input_required_result_sampling" (by decide) "MRTR: one sampling request." fun _ call =>
    match call.inputResponses.get? "capital_question" with
    | some r => done [.text s!"The model said: {sampledText r}"]
    | none => ask (.single "capital_question" (samplingRequest "What is the capital of France?" 100)) none,
  noArgsTool "test_input_required_result_list_roots" (by decide) "MRTR: one roots/list request." fun _ call =>
    match call.inputResponses.get? "client_roots" with
    | some r => done [.text s!"Roots: {String.intercalate ", " (rootUris r)}"]
    | none => ask (.single "client_roots" .listRoots) none,
  noArgsTool "test_input_required_result_request_state" (by decide) "MRTR: state round trip." fun _ call =>
    match confirmQ.answer? call.inputResponses, call.state with
    | .ok (some (.accept _)), some "awaiting-confirmation" => done [.text "state-ok: confirmed"]
    | _, _ => ask (.single confirmQ.key confirmQ.request) (some "awaiting-confirmation"),
  noArgsTool "test_input_required_result_multiple_inputs" (by decide) "MRTR: three input requests at once." fun _ call =>
    match userName.answer? call.inputResponses, call.inputResponses.get? "greeting",
          call.inputResponses.get? "client_roots", call.state with
    | .ok (some (.accept u)), some g, some r, some "multi" =>
        done [.text s!"name={u.name}; greeting={sampledText g}; roots={(rootUris r).length}"]
    | _, _, _, _ =>
        ask ⟨[(userName.key, userName.request), ("greeting", samplingRequest "Generate a greeting" 50),
              ("client_roots", .listRoots)], by simp, by decide⟩ (some "multi"),
  noArgsTool "test_input_required_result_multi_round" (by decide) "MRTR: two rounds, evolving state." fun _ call =>
    match call.state with
    | some s =>
      if s.startsWith "round-2:" then
        match step2.answer? call.inputResponses with
        | .ok (some (.accept c)) => done [.text s!"{(s.drop 8).toString} likes {c.color}"]
        | _ => ask (.single step2.key step2.request) (some s)
      else
        match step1.answer? call.inputResponses with
        | .ok (some (.accept u)) => ask (.single step2.key step2.request) (some s!"round-2:{u.name}")
        | _ => ask (.single step1.key step1.request) (some "round-1")
    | none => ask (.single step1.key step1.request) (some "round-1"),
  noArgsTool "test_input_required_result_tampered_state" (by decide) "MRTR with integrity-protected state." fun _ call =>
    match call.state, confirmQ.answer? call.inputResponses with
    | some _, .ok (some _) => done [.text "state verified"]
    | _, _ => ask (.single confirmQ.key confirmQ.request) (some "integrity-protected"),
  -- Asks only for what THIS request declared it can answer.
  noArgsTool "test_input_required_result_capabilities" (by decide) "MRTR adapted to declared capabilities." fun _ call =>
    let caps := call.requestMeta.clientCapabilities
    let wanted : List (String × InputRequest) :=
      (if caps.elicitForm then [(userName.key, userName.request)] else [])
      ++ (if caps.hasSampling then [("greeting", samplingRequest "Generate a greeting" 50)] else [])
      ++ (if caps.hasRoots then [("client_roots", .listRoots)] else [])
    let answered := wanted.all fun (k, _) => (call.inputResponses.get? k).isSome
    match wanted with
    | [] => done [.text "no input capability declared; nothing to ask"]
    | w :: ws =>
      if answered then done [.text "all declared inputs answered"]
      else
        -- keys are distinct literals, but the list is computed, so uniqueness
        -- is checked rather than proved here.
        if h : ((w :: ws).map Prod.fst).Nodup then ask ⟨w :: ws, by simp, h⟩ none
        else pure (.complete (.failed [.text "internal: duplicate input keys"]))
]

/-! ## Prompts -/

structure TwoArgs where
  arg1 : String
  arg2 : String
  deriving Ndugueo.ApiType

structure ResourceArg where
  resourceUri : String
  deriving Ndugueo.ApiType

def userText (t : String) : PromptMessage := { role := .user, content := .text t }

def promptDone (msgs : List PromptMessage) : IO (Outcome GetPromptResult) :=
  pure (.complete { description := none, messages := msgs })

def prompts : List (Prompt IO) := [
  { Args := NoArgs, name := "test_simple_prompt", title := none
    description := some "A simple prompt.", stringArgs := by decide
    get := fun _ _ => promptDone [userText "This is a simple prompt for testing."] },
  { Args := TwoArgs, name := "test_prompt_with_arguments", title := none
    description := some "A prompt with two required arguments.", stringArgs := by decide
    get := fun a _ => promptDone [userText s!"Prompt with arguments: arg1='{a.arg1}', arg2='{a.arg2}'"] },
  { Args := ResourceArg, name := "test_prompt_with_embedded_resource", title := none
    description := some "A prompt embedding a resource.", stringArgs := by decide
    get := fun a _ => promptDone
      [ { role := .user, content := .resource (.text a.resourceUri (some "text/plain") "Embedded resource content for testing.") }
      , userText "Please process the embedded resource above." ] },
  { Args := NoArgs, name := "test_prompt_with_image", title := none
    description := some "A prompt with an image.", stringArgs := by decide
    get := fun _ _ => promptDone
      [ { role := .user, content := .image redPixel "image/png" }, userText "Please analyze the image above." ] },
  { Args := NoArgs, name := "test_input_required_result_prompt", title := none
    description := some "A prompt that asks for context first (MRTR on prompts/get).", stringArgs := by decide
    get := fun _ call => match userContext.answer? call.inputResponses with
      | .ok (some (.accept c)) => promptDone [userText s!"Use this context: {c.context}"]
      | _ => pure (.inputRequired (.ask (.single userContext.key userContext.request) none)) }
]

/-! ## Resources -/

def cache : CacheHint := { ttlMs := 0, cacheScope := .«public» }

def staticResource (uri name desc mime : String) (contents : ResourceContents) : Resource IO :=
  { descriptor := { uri, name, title := none, description := some desc, mimeType := some mime, size := none }
    cache, read := fun _ => pure (.complete [contents]) }

def resources : List (Resource IO) := [
  staticResource "test://static-text" "static-text" "A static text resource." "text/plain"
    (.text "test://static-text" (some "text/plain") "This is the content of the static text resource."),
  staticResource "test://static-binary" "static-binary" "A static PNG." "image/png"
    (.blob "test://static-binary" (some "image/png") redPixel) ]

def dataTemplate : ResourceTemplate IO :=
  { descriptor := { uriTemplate := "test://template/{id}/data", name := "template-data", title := none
                    description := some "Data for an id.", mimeType := some "application/json" }
    parts := [.lit "test://template/".toList, .var "id", .lit "/data".toList]
    parsed := by decide
    cache
    read := fun uri vars _ =>
      let id := ((vars.find? (·.1 == "id")).map (·.2)).getD ""
      pure (.complete [.text uri (some "application/json")
        (jsonText (.obj [("id", .str id), ("templateTest", .bool true),
                         ("data", .str s!"Data for ID: {id}")]))]) }

/-! ## The server -/

def server (key : Crypto.Aead.Key .aes256Gcm) : Server IO :=
  { info := { name := "formality-mcp-conformance", version := "0.1.0", title := none
              description := some "formality-mcp conformance fixture", websiteUrl := none }
    instructions := none
    discoverCache := cache
    tools := some { tools := tools, uniqueNames := by unfold tools; decide, listCache := cache }
    resources := some { resources := resources, uniqueUris := by unfold resources staticResource; decide
                        templates := [dataTemplate], listCache := cache }
    prompts := some { prompts := prompts, uniqueNames := by unfold prompts; decide, listCache := cache }
    completions := some { complete := fun _ _ v => pure (["paris", "park", "party"].filter (·.startsWith v)) }
    stateSeal := aeadSeal key
    stateTtl := 300 }

end Conformance

/-- `mcp-conformance-server <port> [<stream-max-ms>]`. The optional second
argument shortens how long an event stream may live (`StreamPolicy.maxDurationMs`),
so a driver can watch a `subscriptions/listen` stream close
GRACEFULLY in seconds rather than in the recommended hour. -/
def main (args : List String) : IO UInt32 := do
  let (port?, maxMs?) := match args.map String.toNat? with
    | [some p] => (some p, none)
    | [some p, some m] => (some p, some m)
    | _ => (none, none)
  match port? with
  | some port =>
    if port == 0 || port > 65535 then IO.eprintln "port out of range"; return 2
    let key ← Crypto.Aead.Key.generate .aes256Gcm
    let rec_ := Ndugueo.StreamPolicy.recommended
    let policy : Ndugueo.StreamPolicy := match maxMs? with
      | some (m + 1) => { rec_ with maxDurationMs := m + 1, maxDurationOk := Nat.succ_pos m }
      | _ => rec_
    let budget ← Ndugueo.StreamBudget.new 64 policy
    Ndugueo.run (McpHttp.app (Conformance.server key) .loopback "/mcp"
      (.anyHost "an MCP endpoint over Streamable HTTP: it sets no cookies, so there is no origin-scoped state to protect, and the spec's DNS-rebinding defence is the per-request Origin check (OriginPolicy .loopback, bound to 127.0.0.1)") budget) port.toUInt16 "127.0.0.1"
    return 0
  | none => IO.eprintln "usage: mcp-conformance-server <port> [<stream-max-ms>]"; return 2
