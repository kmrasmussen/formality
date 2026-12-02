-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp

public section
@[expose] section

/-!
# The client's schema checks, observed — for `mcptest`

`Mcp.Core.outgoing_toolsCall` and `sendsOnlyCheckedSpec` say what the client
builds; these checks drive a real `Mcp.Connection` over an in-process channel
and watch what reaches it.

* **Against a server of this package** (`Mcp.Stdio.handleLine`, the stdio
  line handler, in process): every tool it lists reads — its schemas are
  formality-json-schema's derived ones (`Mcp.Derive`; Ndugueo's `ApiType`
  derives the same five instances) — a valid
  call goes through, and a call whose arguments fail the read schema is
  refused **before the channel sees a `tools/call`**.
* **Against a scripted server**: the conformance suite's focal schema
  (`allOf`, `if`/`then`/`else`, `$anchor`) is refused and its tool not
  called, while the `tools/list` result is returned as the server sent it
  (SEP-1613's preservation); `x-mcp-header` reads wherever it stands, an
  annotation to JSON Schema (MCP's placement rule is the HTTP channel's,
  `Mcp.Http.headerParams`); `format` reads; a `structuredContent` that fails its
  `outputSchema` is an error, and one marked `isError` is passed; a call
  before any listing reads `tools/list` first.
* **Pagination and re-listing**, against scripted servers that
  remember what they were asked: a list over three pages (an empty-string
  cursor among them) is read whole and is one table; a name on two pages is
  ambiguous; a cursor handed back twice, a server minting cursors forever and
  a `nextCursor` that is not a string are refused, typed, after the requests
  the bound allows and no more, and leave the table as it was; a call refused
  `-32602` once is answered after one re-listing and one retry, one refused
  every time is retried once and its refusal returned; a re-listing showing
  the arguments no longer fit refuses the retry before it is sent; `-32601`
  is not re-listed for.
-/

open Mcp
open Rfc8259 (JsonValue)

namespace McpClientSchemaChecks

/-! ## A server of this package, in process -/

structure Args where
  n : Nat
  label : Option String
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure Reply where
  total : Nat
  note : Option String
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-- A structured tool with an `Option` argument and an `Option` in its
result (published as `anyOf [α, null]`). -/
def summer : Tool IO :=
  { In := Args, returns := .bounded Reply inferInstance, name := ⟨"summer", by decide⟩
    title := none, description := none, annotations := none, objectInput := rfl
    handler := fun a _ => pure (.complete (.ok { total := a.n, note := a.label })) }

def server (key : Crypto.Aead.Key .aes256Gcm) : Server IO :=
  { info := { name := "schema-checks", version := "0", title := none, description := none
              websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [summer], uniqueNames := by decide
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    stateSeal := aeadSeal key, stateTtl := 60 }

/-- The method of every message sent, in order. -/
abbrev Sent := IO.Ref (List String)

def methodOf (req : JsonValue) : String :=
  match req.lookup "method" with
  | some (.str m) => m
  | _ => ""

/-- A channel into `s`'s stdio line handler, recording each method sent. -/
def inProcess (s : Server IO) (sent : Sent) : Channel where
  exchange req := do
    sent.modify (· ++ [methodOf req])
    let some m := (message? req).toOption | return .error (.transport "too deep")
    let line := frame m
    return .ok ((← Stdio.handleLine s 1000 noEmit line).map (·.val))
  close := pure 0

/-- A channel answering each request with `answer method params`'s result. -/
def scripted (sent : Sent) (answer : String → JsonValue → JsonValue) : Channel where
  exchange req := do
    let method := methodOf req
    sent.modify (· ++ [method])
    let id := (req.lookup "id").getD .null
    let params := (req.lookup "params").getD (.obj [])
    return .ok [.obj [("jsonrpc", .str "2.0"), ("id", id), ("result", answer method params)]]
  close := pure 0

def rm : RequestMeta :=
  { protocolVersion, clientCapabilities := .none, clientInfo := none, logLevel := none
    progressToken := none }

/-- A connection that collects what it logs. -/
def connect (ch : Channel) (logged : IO.Ref (List String)) : IO Connection :=
  Connection.new ch rm (fun s => logged.modify (· ++ [s]))

def parse! (s : String) : JsonValue := (JsonValue.parse s).toOption.getD .null

/-- A number, as the value it is. -/
def num (n : Nat) : JsonValue := Json.encode n

def callTool (c : Connection) (name : String) (args : JsonValue) : IO (Except ClientError Received) :=
  c.call .toolsCall [("name", .str name), ("arguments", args)]

def isArgumentsInvalid : Except ClientError Received → Bool
  | .error (.argumentsInvalid _ _) => true
  | _ => false

def isNotCallable (why : ToolRefusal → Bool) : Except ClientError Received → Bool
  | .error (.toolNotCallable _ w) => why w
  | _ => false

def isInputRefusal : ToolRefusal → Bool
  | .inputSchema _ => true
  | _ => false

def isComplete : Except ClientError Received → Bool
  | .ok (.complete _) => true
  | _ => false

/-! ## The scripted server's tools -/

/-- The conformance suite's focal schema (`json-schema-2020-12`, 0.2.0-alpha.12),
verbatim: `$anchor`, `allOf`, `if`/`then`/`else`. -/
def focal : String :=
  "{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\",\"type\":\"object\",\"$defs\":{\"address\":{\"$anchor\":\"addressDef\",\"type\":\"object\",\"properties\":{\"street\":{\"type\":\"string\"},\"city\":{\"type\":\"string\"}}}},\"properties\":{\"name\":{\"type\":\"string\"},\"address\":{\"$ref\":\"#/$defs/address\"},\"contactMethod\":{\"type\":\"string\",\"enum\":[\"phone\",\"email\"]},\"phone\":{\"type\":\"string\"},\"email\":{\"type\":\"string\"}},\"allOf\":[{\"anyOf\":[{\"required\":[\"phone\"]},{\"required\":[\"email\"]}]}],\"if\":{\"properties\":{\"contactMethod\":{\"const\":\"phone\"}},\"required\":[\"contactMethod\"]},\"then\":{\"required\":[\"phone\"]},\"else\":{\"required\":[\"email\"]},\"additionalProperties\":false}"

def tool (name inputSchema : String) (outputSchema : Option String := none) : JsonValue :=
  .obj ([("name", .str name), ("inputSchema", parse! inputSchema)] ++
    (outputSchema.map fun o => [("outputSchema", parse! o)]).getD [])

/-- The scripted `tools/list`. -/
def listed : JsonValue := .obj [("tools", .arr [
  tool "focal" focal,
  tool "echo" "{\"type\":\"object\",\"properties\":{\"schema\":{\"type\":\"object\"}},\"required\":[\"schema\"]}",
  tool "mirrored" "{\"type\":\"object\",\"properties\":{\"region\":{\"type\":\"string\",\"x-mcp-header\":\"Region\"}}}",
  tool "deepMirror" "{\"type\":\"object\",\"properties\":{\"xs\":{\"type\":\"array\",\"items\":{\"type\":\"object\",\"properties\":{\"r\":{\"type\":\"string\",\"x-mcp-header\":\"R\"}}}}}}",
  tool "dated" "{\"type\":\"object\",\"properties\":{\"at\":{\"type\":\"string\",\"format\":\"date-time\"}}}",
  tool "typed" "{\"type\":\"object\"}" (some "{\"type\":\"object\",\"properties\":{\"n\":{\"type\":\"integer\"}},\"required\":[\"n\"]}"),
  tool "twice" "{\"type\":\"object\"}",
  tool "twice" "{\"type\":\"object\"}",
  tool "draft7" "{\"$schema\":\"http://json-schema.org/draft-07/schema#\",\"type\":\"object\"}"])]

/-- The scripted results: `typed` answers with `structuredContent` as the
arguments say (`{"n": "x"}` fails its `outputSchema`), marked `isError` when
asked to. -/
def answer (method : String) (params : JsonValue) : JsonValue :=
  if method == Method.toolsList.wire then listed
  else
    let args := (params.lookup "arguments").getD (.obj [])
    let sc := (args.lookup "reply").getD (.obj [])
    let err := args.lookup "error" == some (.bool true)
    .obj [("content", .arr []), ("structuredContent", sc), ("isError", .bool err)]

/-- A `tools/list` whose one schema names `type` twice (`object`, then `string`):
which of the two the server checks is not knowable. -/
def listedTwice : JsonValue := .obj [("tools", .arr [
  .obj [("name", .str "t"), ("inputSchema", .obj [("type", .str "object"), ("type", .str "string")])]])]

def run (check3 : String → Bool → String → IO Unit) : IO Unit := do
  let check (n : String) (ok : Bool) (d : String := "") : IO Unit := check3 n ok d
  /- ## A server of this package -/
  let key ← Crypto.Aead.Key.generate .aes256Gcm
  let sent : Sent ← IO.mkRef []
  let logged ← IO.mkRef []
  let c ← connect (inProcess (server key) sent) logged
  let l ← c.call .toolsList []
  let t ← c.tools.get
  check "client schemas: every tool our server lists reads (an Option argument, anyOf with null)"
    (isComplete l && t.read.map (·.name) == ["summer"] && t.refused.isEmpty)
    s!"refused: {t.refused.map fun (n, w) => s!"{n}: {w}"}"
  check "client schemas: …its outputSchema too"
    ((t.read.head?.bind (·.output)).isSome)
  let ok ← callTool c "summer" (.obj [("n", num 3), ("label", .str "x")])
  check "client schemas: a call whose arguments validate is sent and answered" (isComplete ok)
    (match ok with | .error e => e.describe | _ => "")
  sent.set []
  let bad ← callTool c "summer" (.obj [("n", .str "three")])
  check "client schemas: arguments that fail the inputSchema are refused, typed"
    (isArgumentsInvalid bad) (match bad with | .error e => e.describe | _ => "sent")
  check "client schemas: …and nothing reached the channel" ((← sent.get).isEmpty) s!"{← sent.get}"
  let extra ← callTool c "summer" (.obj [("n", num 3), ("admin", .bool true)])
  check "client schemas: an argument the closed inputSchema does not name is refused"
    (isArgumentsInvalid extra)
  let unknown ← callTool c "nope" (.obj [])
  check "client schemas: a tool the server does not list is not called (read again, once)"
    (isNotCallable (· == .notListed) unknown && (← sent.get) == ["tools/list"]) s!"{← sent.get}"

  /- ## A scripted server -/
  let sent : Sent ← IO.mkRef []
  let logged ← IO.mkRef []
  let c ← connect (scripted sent answer) logged
  -- A call before any listing reads `tools/list` first.
  let e ← callTool c "echo" (.obj [("schema", .obj [])])
  check "client schemas: a call before any listing reads tools/list, then calls"
    (isComplete e && (← sent.get) == ["tools/list", "tools/call"]) s!"{← sent.get}"
  let t ← c.tools.get
  let refusedOf (n : String) := t.refused.lookup n
  check "client schemas: the conformance suite's focal schema is refused (allOf, if/then/else, $anchor)"
    ((refusedOf "focal").any isInputRefusal)
    s!"{(refusedOf "focal").map toString}"
  check "client schemas: …and the refusal is logged, with its reason"
    ((← logged.get).any (fun s => s.startsWith "tool 'focal' is not callable: inputSchema refused"))
    s!"{← logged.get}"
  -- The `tools/list` result is returned as the server sent it.
  let l ← c.call .toolsList []
  check "client schemas: tools/list is returned verbatim, the refused tool's schema included (SEP-1613)"
    (match l with
     | .ok (.complete r) => r == listed
     | _ => false)
  sent.set []
  let f ← callTool c "focal" (.obj [("name", .str "n")])
  check "client schemas: a refused tool is not called"
    (isNotCallable isInputRefusal f && (← sent.get).isEmpty) s!"{← sent.get}"
  check "client schemas: x-mcp-header where MCP allows it reads, and asserts nothing"
    ((t.read.any (·.name == "mirrored")) &&
      isComplete (← callTool c "mirrored" (.obj [("region", .str "eu")])))
  check "client schemas: x-mcp-header anywhere else reads too: to JSON Schema an annotation (HTTP's headerParams refuses the placement)"
    ((t.read.any (·.name == "deepMirror")) && (refusedOf "deepMirror").isNone)
  check "client schemas: format reads, as an annotation"
    ((t.read.any (·.name == "dated")) &&
      isComplete (← callTool c "dated" (.obj [("at", .str "not a date")])))
  check "client schemas: two descriptors of one name are refused, both"
    (refusedOf "twice" == some .ambiguous && !(t.read.any (·.name == "twice")))
  check "client schemas: draft-07 is refused as a dialect"
    (match refusedOf "draft7" with
     | some (.inputSchema e) => (e.reason matches .unsupportedDialect _)
     | _ => false)
  -- Output.
  let good ← callTool c "typed" (.obj [("reply", .obj [("n", num 1)])])
  check "client schemas: structuredContent that validates against outputSchema is returned"
    (isComplete good)
  let wrong ← callTool c "typed" (.obj [("reply", .obj [("n", .str "x")])])
  check "client schemas: structuredContent that fails outputSchema is an error, typed"
    (match wrong with | .error (.outputInvalid "typed" _) => true | _ => false)
  let failed ← callTool c "typed" (.obj [("reply", .obj []), ("error", .bool true)])
  check "client schemas: …unless the result is marked isError (the tool failed; not its output)"
    (isComplete failed)

  /- ## Repeated member names -/
  -- What is sent: params naming a member twice are not sent.
  sent.set []
  let r ← c.call .toolsCall [("name", .str "typed"), ("name", .str "echo"), ("arguments", .obj [])]
  check "repeated names: params naming a member twice are not sent, typed"
    ((match r with | .error (.unsendable _) => true | _ => false) && (← sent.get).isEmpty)
    s!"{← sent.get}"
  -- What is received: a response naming a member twice anywhere is refused.
  let sent2 : Sent ← IO.mkRef []
  let logged2 ← IO.mkRef []
  let c2 ← connect (scripted sent2 fun _ _ => listedTwice) logged2
  let l2 ← c2.call .toolsList []
  check "repeated names: a response naming a member twice (deep in a schema) is refused"
    (match l2 with | .error (.protocol w) => w.startsWith "the response names the member type" | _ => false)
    (match l2 with | .error e => e.describe | .ok _ => "accepted")
  check "repeated names: …and nothing of it reached the tool table"
    (!(← c2.tools.get).listed)

/-! ## Pagination and re-listing -/

/-- Every request a stateful script received: its method and its params. -/
abbrev Asked := IO.Ref (List (String × JsonValue))

/-- A channel answering each request with `answer n method params`, `n` the
number of requests before it: a result, or a JSON-RPC error `(code, message)`. -/
def stateful (asked : Asked) (answer : Nat → String → JsonValue → Except (Int × String) JsonValue) :
    Channel where
  exchange req := do
    let method := methodOf req
    let params := (req.lookup "params").getD (.obj [])
    let n := (← asked.get).length
    asked.modify (· ++ [(method, params)])
    let id := (req.lookup "id").getD .null
    let body := match answer n method params with
      | .ok r => ("result", r)
      | .error (c, m) => ("error", .obj [("code", Json.encode c), ("message", .str m)])
    return .ok [.obj [("jsonrpc", .str "2.0"), ("id", id), body]]
  close := pure 0

/-- The cursor a request carried, if any (`null` for none). -/
def cursorOf (params : JsonValue) : JsonValue := (params.lookup cursorKey).getD .null

def page (tools : List JsonValue) (next : Option JsonValue) : JsonValue :=
  .obj ([("tools", .arr tools)] ++ (next.map fun c => [(nextCursorKey, c)]).getD [])

def object : String := "{\"type\":\"object\"}"

/-- Three pages: `a`; at `""` (a cursor, not the end) `b` and `dup`; at `p3`
`dup` again and `nextCursor: null` (the end). -/
def threePages (cursor : JsonValue) : JsonValue :=
  match cursor with
  | .str "" => page [tool "b" object, tool "dup" object] (some (.str "p3"))
  | .str "p3" => page [tool "dup" object] (some .null)
  | _ => page [tool "a" object] (some (.str ""))

def listOnly (pages : JsonValue → JsonValue) (_ : Nat) (method : String) (params : JsonValue) :
    Except (Int × String) JsonValue :=
  if method == Method.toolsList.wire then .ok (pages (cursorOf params))
  else .ok (.obj [("content", .arr [])])

def methods (asked : Asked) : IO (List String) := return (← asked.get).map (·.1)

def listsOf (asked : Asked) : IO Nat :=
  return ((← asked.get).filter (·.1 == Method.toolsList.wire)).length

def isListing (f : ListingFailure → Bool) : Except ClientError Received → Bool
  | .error (.listing g) => f g
  | _ => false

def isPeer (code : Int) : Except ClientError Received → Bool
  | .error (.peer c _ _) => c == code
  | _ => false

def describeR : Except ClientError Received → String
  | .error e => e.describe
  | .ok _ => "ok"

/-- A server whose `tools/call` answers `fail n` for the `n`-th call it
receives (`none`: success), listing `t` with schema `schemaAt l` at its
`l`-th listing. -/
def calls (asked : Asked) (fail : Nat → Option (Int × String))
    (schemaAt : Nat → String := fun _ => object) : IO Channel := do
  let callsSeen ← IO.mkRef 0
  let listsSeen ← IO.mkRef 0
  let inner (k l : Nat) := stateful asked fun _ method _ =>
    if method == Method.toolsList.wire then .ok (page [tool "t" (schemaAt l)] none)
    else match fail k with
      | some e => .error e
      | none => .ok (.obj [("content", .arr [])])
  return { exchange := fun req => do
             let k ← callsSeen.get
             let l ← listsSeen.get
             if methodOf req == Method.toolsCall.wire then callsSeen.modify (· + 1)
             else listsSeen.modify (· + 1)
             (inner k l).exchange req
           close := pure 0 }

def runListing (check3 : String → Bool → String → IO Unit) : IO Unit := do
  let check (n : String) (ok : Bool) (d : String := "") : IO Unit := check3 n ok d
  /- Three pages. -/
  let asked : Asked ← IO.mkRef []
  let logged ← IO.mkRef []
  let c ← connect (stateful asked (listOnly threePages)) logged
  let l ← c.call .toolsList []
  let t ← c.tools.get
  check "pagination: three pages are read, following each nextCursor (the empty one too)"
    ((← asked.get).map (cursorOf ·.2) == [.null, .str "", .str "p3"])
    s!"{(← asked.get).map fun (_, p) => Rfc8259.jsonText (cursorOf p)}"
  check "pagination: the caller gets one list, every page's tools in order, no nextCursor"
    (match l with
     | .ok (.complete r) => (descriptorsOf r).filterMap (·.lookup "name") ==
         [.str "a", .str "b", .str "dup", .str "dup"] && (r.lookup nextCursorKey).isNone
     | _ => false) (describeR l)
  check "pagination: the table is every page's tools (a, b)"
    (t.read.map (·.name) == ["a", "b"])
  check "pagination: a name on two pages is ambiguous, refused"
    (t.refused.lookup "dup" == some .ambiguous)
  asked.set []
  let b ← callTool c "b" (.obj [])
  check "pagination: a tool from a later page is called, with no listing first"
    (isComplete b && (← methods asked) == ["tools/call"]) s!"{← methods asked}"

  /- A cursor handed back twice. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (stateful asked (listOnly fun cur => match cur with
      | .null => page [tool "a" object] (some (.str "x"))
      | _ => page [tool "b" object] (some (.str "x")))) logged
  let l ← c.call .toolsList []
  check "pagination: a cursor handed back twice is refused, typed"
    (isListing (· == .cursorRepeated "x") l) (describeR l)
  check "pagination: …after two requests, the cursor never sent twice"
    ((← asked.get).map (cursorOf ·.2) == [.null, .str "x"])
  check "pagination: …and a failed listing leaves the table as it was"
    (!(← c.tools.get).listed)

  /- Fresh cursors forever. -/
  let asked : Asked ← IO.mkRef []
  let ch := stateful asked fun n _ _ => .ok (page [] (some (.str s!"c{n}")))
  let c ← Connection.new ch rm (fun s => logged.modify (· ++ [s])) (maxPages := 5)
  let l ← c.call .toolsList []
  check "pagination: a server minting cursors forever is refused at the page bound, typed"
    (isListing (· == .tooManyPages 5) l) (describeR l)
  check "pagination: …after exactly maxPages requests" ((← listsOf asked) == 5) s!"{← listsOf asked}"

  /- A nextCursor that is not a string. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (stateful asked (listOnly fun _ => page [] (some (num 2)))) logged
  let l ← c.call .toolsList []
  check "pagination: a nextCursor that is not a string is refused, typed"
    (isListing (· == .cursorNotString) l) (describeR l)

  /- A page by hand: one request, the table untouched. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (stateful asked (listOnly threePages)) logged
  let p ← c.call .toolsList [(cursorKey, .str "p3")]
  check "pagination: a caller paging by hand gets that one page, and the table is not touched"
    ((match p with | .ok (.complete r) => r == threePages (.str "p3") | _ => false) &&
      (← listsOf asked) == 1 && !(← c.tools.get).listed)

  /- -32602 once, then success. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (← calls asked (fun k => if k == 0 then some (-32602, "Invalid params") else none)) logged
  let r ← callTool c "t" (.obj [])
  check "re-list: -32602 once — the client lists again, once, and the retry is answered"
    (isComplete r && (← methods asked) == ["tools/list", "tools/call", "tools/list", "tools/call"])
    s!"{describeR r}: {← methods asked}"

  /- -32020 every time. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (← calls asked (fun _ => some (-32020, "Header mismatch"))) logged
  let r ← callTool c "t" (.obj [])
  check "re-list: -32020 every time — one re-listing, one retry, then the refusal, typed"
    (isPeer (-32020) r && (← methods asked) == ["tools/list", "tools/call", "tools/list", "tools/call"])
    s!"{describeR r}: {← methods asked}"

  /- The schema changed: the re-listing shows the arguments no longer fit. -/
  let asked : Asked ← IO.mkRef []
  let narrowed := "{\"type\":\"object\",\"properties\":{\"n\":{\"type\":\"integer\"}},\"required\":[\"n\"]}"
  let c ← connect (← calls asked (fun _ => some (-32602, "Invalid params"))
    (fun l => if l == 0 then object else narrowed)) logged
  let r ← callTool c "t" (.obj [])
  check "re-list: a re-listing whose schema refuses the arguments refuses the retry before it is sent"
    (isArgumentsInvalid r && (← methods asked) == ["tools/list", "tools/call", "tools/list"])
    s!"{describeR r}: {← methods asked}"

  /- Not every refusal is re-listed for. -/
  let asked : Asked ← IO.mkRef []
  let c ← connect (← calls asked (fun _ => some (-32601, "Method not found"))) logged
  let r ← callTool c "t" (.obj [])
  check "re-list: -32601 is the call's outcome — no re-listing, no retry"
    (isPeer (-32601) r && (← methods asked) == ["tools/list", "tools/call"])
    s!"{describeR r}: {← methods asked}"

end McpClientSchemaChecks
