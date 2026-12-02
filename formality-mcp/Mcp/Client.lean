-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Wire
public import Mcp.ClientSchema
public import Mcp.ClientListing
public import Oauth.Rfc.Rfc6750
public import Spec
import JsonSchema2020.Completeness
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Client` — the client side, pure core first

The client mirrors the server's split: everything with a rule in it is a pure
function (`Core`), and `Stdio` is the process plumbing around it.

What the spec asks of a client, and where it is met:

| rule | where |
|---|---|
| every request carries `protocolVersion` and `clientCapabilities` in `_meta` | `Core.request` takes a `RequestMeta`, whose two required fields are not `Option`s — there is no way to build a request without them |
| request ids MUST NOT be null, MUST NOT repeat while in flight | ids come from `IdSupply`, a counter; `Mcp.Theory.fresh_ids_distinct` |
| MRTR retry: new id, original params, `inputResponses`, `requestState` echoed EXACTLY, and absent if the server sent none | `Core.retryParams`; `Mcp.Theory.retry_echoes_state` |
| an unrecognized `resultType` is invalid; an absent one is `complete` | `ResultType.decode` (`Mcp.Wire`) |
| local errors must not be mistakable for the peer's | `ClientError.peer` holds only what the peer sent; every other constructor is local |
| probe with `server/discover` on stdio | `Stdio.connect` |
| validate schemas by their declared or default dialect (MCP base, "JSON Schema Usage") | every tool's `inputSchema`/`outputSchema` is read at `tools/list` by formality-json-schema (`Mcp.ClientSchema`); a tool whose schema is refused is not called |
| clients SHOULD validate structured results against `outputSchema` | `Core.checkResult`, on every complete `tools/call` result |
| (ours) a `tools/call` is sent only with arguments that validate against the schema read for its tool | `Core.outgoing`, the one builder of a sent message; `sendsOnlyCheckedSpec` |
| (ours, `json-unique-names`) no message sent names a member twice; a response naming one twice anywhere is refused | `Core.outgoing` (`outgoing_distinct`); `Core.decodeResponse` (`decodeResponse_unique`) |
| pagination: follow `nextCursor` until absent, cursors opaque, an empty one not the end | `Connection.listTools`, by `Listing.listPages` (`Mcp.ClientListing`: `listPages_chain`, `pagesSpec`); at most `Connection.maxPages` requests, no cursor twice (`requests_bounded`, `requests_nodup`) |
| on `HeaderMismatch` for `Mcp-Param`, call `tools/list` and retry (SHOULD) | `Connection.call`, by `Listing.relistOnce` on `-32020` and `-32602`: one re-listing, one retry (`relistOnceSpec`) |

Not implemented, stated plainly: the legacy (`initialize`) era, so a dual-era
fallback is reported as an error rather than attempted; `subscriptions/listen`;
cancellation (stdio would send `notifications/cancelled`, but this client has
one request in flight and reads to its response, and a server that honours
the cancellation need not send one — it needs a reader demultiplexing by id;
over HTTP the act is closing the stream, which formality-tls's exchange
cannot do from another thread).

## Tool calls are checked before they are sent

Every message this client sends is built by **one function**,
`Core.outgoing`, and a `tools/call` it builds only when the call's arguments
validate against the `inputSchema` this client read for that tool at
`tools/list` (`outgoing_toolsCall`; `sendsOnlyCheckedSpec`, whose counter is
the client that builds the request and sends it unchecked). A call naming
a tool whose schema was refused, or one the server did not list, is refused
here, typed (`ClientError.toolNotCallable`, `.argumentsInvalid`), and never
sent. That `Connection.send` is `outgoing`'s only caller, and `outgoing`
`Core.request`'s, is pinned by `#uses` in `test/McpGuards.lean` — a function
being called is not statable, so the pin is the next best thing: a second
path to the channel changes that output and stops the build.

A call to a tool the table knows nothing of first reads the server's
`tools/list` (`Connection.call`), so a caller need not list before calling.
-/

open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace Mcp

/-- **A refusal, as the server stated it**: the HTTP status, and the RFC 6750
§3 `Bearer` challenge when the server sent exactly one readable one
(`Oauth.BearerChallenge.read`). What a caller does next is decided by these,
as types — `invalid_token` (obtain a new token), `insufficient_scope` and
the `scope` the server named (ask for it), `invalid_request` (the request is
wrong) — never by matching the text of a message.

Built from a response only by `McpHttpClient.classify` (formality-mcp's HTTP
client), the one reading of a response's status. -/
structure HttpRefusal where
  status : Nat
  challenge : Option Oauth.BearerChallenge
  deriving DecidableEq, Repr

/-- The RFC 6750 §3.1 `error` code, if the challenge names one. -/
def HttpRefusal.error? (r : HttpRefusal) : Option Oauth.BearerError :=
  r.challenge.bind (·.error)

/-- The scope the challenge names (RFC 6750 §3 `scope`; for
`insufficient_scope`, "the scope necessary to access the protected
resource"). Empty when it names none. -/
def HttpRefusal.scope (r : HttpRefusal) : List String :=
  (r.challenge.map (·.scope)).getD []

/-- `(HTTP 403): insufficient_scope (scope "a b") — description`. The status
is printed as `(HTTP n)` and the code as its wire spelling: an end-to-end
drive matches those two facts and nothing else of this prose
(`client_refused`). -/
def HttpRefusal.describe (r : HttpRefusal) : String :=
  s!"(HTTP {r.status})"
  ++ (match r.error? with | some e => s!": {e.wire}" | none => "")
  ++ (if r.scope.isEmpty then "" else s!" (scope \"{" ".intercalate r.scope}\")")
  ++ (match r.challenge.bind (·.errorDescription) with | some d => s!" — {d}" | none => "")

/-- **Why this client could not obtain or renew a token** — its own
authorization, as opposed to the server's refusal (`ClientError.refused`).
Until 2026-11-12 the flow's failures reached the caller as `transport`. -/
inductive AuthorizationFailure where
  /-- The authorization flow (discovery, registration, the user agent, the
  code's redemption) stopped; `why` is its account. -/
  | flow (why : String)
  /-- The token endpoint refused a refresh with an RFC 6749 §5.2 error other
  than `invalid_grant` (which this client answers by authorizing again):
  `invalid_client`, `invalid_scope`, `unauthorized_client`, … The refresh
  token is not used again. -/
  | refreshRefused (error : String) (description : Option String)
  /-- A refresh whose outcome this client did not learn: no answer, an answer
  it could not read, a status that is neither a token nor an error. The
  refresh token is not used again — the server may have rotated it. -/
  | refreshUnanswered (why : String)

def AuthorizationFailure.describe : AuthorizationFailure → String
  | .flow w => s!"authorization failed: {w}"
  | .refreshRefused e d => s!"refresh refused: {e}" ++ ((d.map (" — " ++ ·)).getD "")
  | .refreshUnanswered w => s!"refresh unanswered: {w}"

/-- An error the client reports. `peer` is the ONLY constructor carrying a
JSON-RPC error code, and it only ever holds what the peer sent. -/
inductive ClientError where
  /-- The server answered with a JSON-RPC error. Any integer: a legacy server
  may send `-32002`, and the spec says the client SHOULD still accept it. -/
  | peer (code : Int) (message : String) (data : Option JsonValue)
  /-- The server sent something this client cannot make sense of. -/
  | protocol (why : String)
  /-- The process or pipe failed. -/
  | transport (why : String)
  /-- The server asked for input this client has no way to provide. -/
  | cannotAnswer (key : String) (why : String)
  /-- More MRTR rounds than the caller allowed. -/
  | tooManyRounds (rounds : Nat)
  /-- The server REFUSED the request (`401`/`403`, or a `400` carrying an RFC
  6750 challenge) and the client does not try again: it holds no way to
  authorize (a static credential, or none), or the step-up machine gave up
  (`McpHttpClient.AuthMachine.GiveUp`). `refusal` is what the server said,
  typed; `why` is this client's own account of why it stopped (empty when
  there is nothing to add). Not a protocol violation: a refusal is the server
  doing its job. -/
  | refused (refusal : HttpRefusal) (why : String)
  /-- The call cannot be sent conformingly, so it was not sent: an argument the
  tool mirrors into a header (`x-mcp-header`) has a value no header can carry
  faithfully (`Mcp.Http.ParamHeader.unsendable`). Decided by this client,
  before any byte left it. -/
  | unsendable (why : String)
  /-- This client could not obtain or renew a token (`AuthorizationFailure`). -/
  | authorization (failure : AuthorizationFailure)
  /-- **Not sent**: this client will not call `tool` (`ToolRefusal`: its
  schema was refused at `tools/list`, or the server did not list it). Decided
  by this client, before any byte left it. -/
  | toolNotCallable (tool : String) (why : ToolRefusal)
  /-- **Not sent**: the arguments do not validate against the `inputSchema`
  this client read for `tool`. Decided by this client. -/
  | argumentsInvalid (tool : String) (error : _root_.Json.Schema.ValidationError)
  /-- The server's `structuredContent` does not validate against the
  `outputSchema` it published for `tool` (MCP: "Servers MUST provide
  structured results that conform to this schema"). The result is not
  returned as if it did. -/
  | outputInvalid (tool : String) (error : _root_.Json.Schema.ValidationError)
  /-- This client could not read the server's whole `tools/list`
  (`ListingFailure`: its cursors cycle, it has more pages than this client
  reads, a cursor that is not one). The table is left as it was. -/
  | listing (failure : ListingFailure)

def ClientError.describe : ClientError → String
  | .peer c m _ => s!"server error {c}: {m}"
  | .protocol w => s!"protocol violation by server: {w}"
  | .transport w => s!"transport: {w}"
  | .cannotAnswer k w => s!"cannot answer input request {k}: {w}"
  | .tooManyRounds n => s!"gave up after {n} input-required rounds"
  | .refused r w => s!"refused by server {r.describe}" ++ (if w.isEmpty then "" else s!" — {w}")
  | .unsendable w => s!"not sent: {w}"
  | .authorization f => f.describe
  | .toolNotCallable t w => s!"not sent: tool '{t}' is not callable: {w}"
  | .argumentsInvalid t e => s!"not sent: arguments for tool '{t}' fail its inputSchema: {e}"
  | .outputInvalid t e => s!"result of tool '{t}' fails its outputSchema: {e}"
  | .listing f => s!"tools/list not read: {f}"

instance : ToString ClientError := ⟨ClientError.describe⟩

/-- What a response decodes to. -/
inductive Received where
  | complete (result : JsonValue)
  | inputRequired (requests : List (String × InputRequest)) (requestState : Option String)

namespace Core

/-! ## Ids -/

/-- A supply of request ids: a counter. Every id it hands out is distinct from
every id it handed out before, so a retry can never reuse its original's id. -/
structure IdSupply where
  next : Nat

def IdSupply.fresh (s : IdSupply) : RequestId × IdSupply :=
  (.int s.next, ⟨s.next + 1⟩)

/-! ## Requests -/

/-- Build a request. `meta` is required by the signature; the encoder puts it
under `params._meta` unconditionally. -/
def request (id : RequestId) (method : Method) (rm : RequestMeta)
    (params : List (String × JsonValue)) : JsonValue :=
  .obj [("jsonrpc", .str jsonrpcVersion), ("id", Json.encode id),
        ("method", .str method.wire),
        ("params", .obj (params ++ [(MetaKey.field, rm.toJson)]))]

/-- **Why `params` cannot be sent as given**, or `none`: a name twice (the
server would refuse it; `Lean.Json`'s map, before MCP's own JSON value, silently
sent the last), or `_meta`, which `request` writes from the `RequestMeta`. -/
def paramsProblem? (params : List (String × JsonValue)) : Option String :=
  if (Json.names params).contains MetaKey.field then
    some s!"params carry {MetaKey.field}, which the client writes itself"
  else (Parse.firstRepeated (Json.names params)).map fun k => s!"params name {k} more than once"

/-- The keys MRTR adds to a retry. -/
def inputResponsesKey : String := "inputResponses"
def requestStateKey : String := "requestState"

/-- The params of an MRTR retry: the ORIGINAL params (minus any MRTR keys of a
previous round), the client's answers, and the server's `requestState`
verbatim — or no `requestState` at all if the server sent none ("the client
MUST NOT include one in the retry"). -/
def retryParams (orig : List (String × JsonValue)) (state : Option String)
    (answers : List (String × JsonValue)) : List (String × JsonValue) :=
  orig.filter (fun (k, _) => k != inputResponsesKey && k != requestStateKey)
  ++ [(inputResponsesKey, .obj answers)]
  ++ (match state with | some s => [(requestStateKey, .str s)] | none => [])

/-! ## Responses -/

/-- A JSON-RPC error object as received (`code`, `message`, optional `data`). -/
structure ErrorObject where
  code : Int
  message : String
  data : Option JsonValue
  deriving Json.Decode

/-- Where in a message a repeated name was found, for the message. -/
def repeatedAt (path : List _root_.Json.Step) (k : String) : String :=
  let at_ := if path.isEmpty then "" else
    s!" (at {({ path, reason := .missing } : _root_.Json.DecodeError).pointer})"
  s!"the response names the member {k} more than once{at_}"

/-- Decode a response to the request with id `expected`.

`none` means "not a response to this request" (a notification, which the
caller skips). A response carrying a different id is a protocol violation:
this client has one request in flight at a time. **A message whose envelope
names a member twice, or a response to this request that does so anywhere,
is refused** (formality-json's `json-unique-names`): nothing of it reaches the
caller, the schema reader or the result check (`decodeResponse_unique`). -/
def decodeResponse (expected : RequestId) (j : JsonValue) :
    Option (Except ClientError Received) :=
  match j with
  | .obj kvs =>
    match Parse.firstRepeated (_root_.Json.names kvs) with
    | some k => some (.error (.protocol (repeatedAt [] k)))
    | none =>
    let get? := _root_.Json.member? kvs
    match get? "id" with
    | none =>
      -- A notification (or an error that could not be correlated).
      match get? "error" with
      | some e => some (.error (.protocol s!"uncorrelated error {jsonText e}"))
      | none => none
    | some idj =>
      match RequestId.decode idj with
      | .error e => some (.error (.protocol e.describe))
      | .ok id =>
        if id != expected then
          some (.error (.protocol s!"response for id {id}, expected {expected}"))
        else
        match _root_.Json.repeatIn j with
        | some (p, k) => some (.error (.protocol (repeatedAt p k)))
        | none =>
        match get? "result", get? "error" with
        | some r, none => some (decodeResult r)
        | none, some e => some (.error (decodeError e))
        | _, _ => some (.error (.protocol "response must have exactly one of result and error"))
  | _ => some (.error (.protocol "message is not an object"))
where
  decodeError (e : JsonValue) : ClientError :=
    match Json.decode (α := ErrorObject) e with
    | .ok o => .peer o.code o.message o.data
    | .error _ => .protocol s!"malformed error object {jsonText e}"
  decodeResult (r : JsonValue) : Except ClientError Received := do
    let rt ← match ResultType.decode (r.lookup resultTypeKey) with
      | .ok t => pure t
      | .error w => throw (.protocol w)
    match rt with
    | .complete => return .complete r
    | .inputRequired =>
      let reqs ← match r.lookup "inputRequests" with
        | some (.obj kvs) =>
            kvs.mapM fun (k, v) => match Json.decode (α := InputRequest) v with
              | .ok ir => pure (k, ir)
              | .error w => throw (.protocol s!"input request {k}: {w}")
        | some _ => throw (.protocol "inputRequests must be an object")
        | none => pure []
      let st ← match r.lookup requestStateKey with
        | none => pure none
        | some (.str s) => pure (some s)
        | some _ => throw (.protocol "requestState must be a string")
      if reqs.isEmpty && st.isNone then
        throw (.protocol "input_required result with neither inputRequests nor requestState")
      return .inputRequired reqs st

/-- **What reaches the caller has no repeated name anywhere**: a response
`decodeResponse` accepts — as a result or as input requests — is a message
in which no object, at any depth, names a member twice. So nothing above this
function (the caller, `ToolTable.ofList`'s schema reader, `checkResult`)
reads a value on which a first-wins and a last-wins reader disagree. -/
theorem decodeResponse_unique {expected : RequestId} {j : JsonValue} {r : Received}
    (h : decodeResponse expected j = some (.ok r)) : Json.repeatIn j = none := by
  unfold decodeResponse at h
  split at h
  · rename_i kvs
    split at h
    · cases h
    · simp only at h
      split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i hr; exact hr
  · cases h

/-! ## Tool calls, checked -/

/-- **The call a `tools/call`'s params make**: the tool's name and the
arguments the server receives — `{}` when there are none, which is how the
server reads an absent `arguments` (`Mcp.Tool.decodeArgs`; MCP:
`arguments` is optional). Params `outgoing` sends name each member once
(`paramsProblem?`), so the first member of a name is the one sent. -/
def callOf (ps : List (String × JsonValue)) : Option (String × JsonValue) :=
  match _root_.Json.member? ps "name" with
  | some (.str n) => some (n, (_root_.Json.member? ps "arguments").getD (.obj []))
  | _ => none

/-- **Check a call against the table**: the tool is callable, and the
arguments validate against the `inputSchema` read for it. -/
def checkCall (t : ToolTable) (name : String) (args : JsonValue) : Except ClientError Unit :=
  match t.find name with
  | .error why => .error (.toolNotCallable name why)
  | .ok tool =>
    match _root_.Json.Schema.validate tool.input args with
    | .ok () => .ok ()
    | .error e => .error (.argumentsInvalid name e)

/-- **The message this client sends for a request** — or why it sends none.
Params naming a member twice, or `_meta`, are not sent (`paramsProblem?`). A
`tools/call` is built only when `checkCall` passes on the arguments it will
carry; every other method, as `request` builds it. The only caller of
`request` (pinned). -/
def outgoing (t : ToolTable) (id : RequestId) (method : Method) (rm : RequestMeta)
    (params : List (String × JsonValue)) : Except ClientError JsonValue :=
  match paramsProblem? params with
  | some why => .error (.unsendable why)
  | none =>
  if method = .toolsCall then
    match callOf params with
    | none => .error (.toolNotCallable "" (.malformed "a tools/call names its tool by a `name` string"))
    | some (name, args) =>
      match checkCall t name args with
      | .error e => .error e
      | .ok () => .ok (request id method rm params)
  else .ok (request id method rm params)

/-- **Check a result against the tool's `outputSchema`** (MCP: "Clients
SHOULD validate structured results against this schema"). When the tool has
an `outputSchema` and the result carries `structuredContent`, it must
validate; a result the server marked `isError` is the tool's failure, not its
output, and is passed as it is. -/
def checkResult (tool : ReadTool) (result : JsonValue) : Except ClientError Unit :=
  match tool.output, result.lookup "structuredContent" with
  | some out, some sc =>
    if result.lookup "isError" == some (.bool true) then .ok () else
    match _root_.Json.Schema.validate out sc with
    | .ok () => .ok ()
    | .error e => .error (.outputInvalid tool.name e)
  | _, _ => .ok ()

/-! ### What is sent is checked -/

/-- **A call the table allows**: its params name a tool the table read, and
the arguments they carry validate against that tool's `inputSchema`. -/
def Checked (t : ToolTable) (params : List (String × JsonValue)) : Prop :=
  ∃ name args tool, callOf params = some (name, args) ∧ t.find name = .ok tool ∧
    _root_.Json.Schema.validate tool.input args = .ok ()

/-- **Every `tools/call` this client sends carries arguments that validate
against the schema it read for that tool**: `outgoing` builds the message
from exactly the params it checked, and only when they pass. -/
theorem outgoing_toolsCall {t : ToolTable} {id : RequestId} {rm : RequestMeta}
    {params : List (String × JsonValue)} {req : JsonValue}
    (h : outgoing t id .toolsCall rm params = .ok req) :
    req = request id .toolsCall rm params ∧ Checked t params := by
  simp only [outgoing, ↓reduceIte] at h
  cases hp : paramsProblem? params with
  | some why => rw [hp] at h; cases h
  | none =>
  rw [hp] at h
  simp only at h
  cases hc : callOf params with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨name, args⟩ := p
    rw [hc] at h
    simp only at h
    cases hk : checkCall t name args with
    | error e => rw [hk] at h; cases h
    | ok u =>
      rw [hk] at h
      cases h
      refine ⟨rfl, name, args, ?_⟩
      simp only [checkCall] at hk
      cases hf : t.find name with
      | error w => rw [hf] at hk; cases hk
      | ok tool =>
        rw [hf] at hk
        simp only at hk
        cases hv : _root_.Json.Schema.validate tool.input args with
        | error e => rw [hv] at hk; cases hk
        | ok v => exact ⟨tool, hc, rfl, by cases v; exact hv⟩

/-- Every other method's message is `request`'s, unchanged, for params it can
send. -/
theorem outgoing_other {t : ToolTable} {id : RequestId} {method : Method} {rm : RequestMeta}
    {params : List (String × JsonValue)} (h : method ≠ .toolsCall)
    (hp : paramsProblem? params = none) :
    outgoing t id method rm params = .ok (request id method rm params) := by
  simp [outgoing, h, hp]

/-- **Nothing this client sends names a member twice**: whatever `outgoing`
builds, its params name each member once and none of them `_meta` — so the
params object `request` writes (theirs, then `_meta`) has distinct names. -/
theorem outgoing_distinct {t : ToolTable} {id : RequestId} {method : Method} {rm : RequestMeta}
    {params : List (String × JsonValue)} {req : JsonValue}
    (h : outgoing t id method rm params = .ok req) :
    (_root_.Json.names (params ++ [(MetaKey.field, rm.toJson)])).Nodup := by
  have hp : paramsProblem? params = none := by
    cases hp : paramsProblem? params with
    | none => rfl
    | some w => simp [outgoing, hp] at h
  simp only [paramsProblem?] at hp
  split at hp
  · cases hp
  · rename_i hm
    have hr : Parse.firstRepeated (_root_.Json.names params) = none := by
      cases hf : Parse.firstRepeated (_root_.Json.names params) with
      | none => rfl
      | some k => rw [hf] at hp; cases hp
    have hn := (Parse.firstRepeated_eq_none_iff _).mp hr
    simp only [_root_.Json.names, List.map_append, List.map_cons, List.map_nil] at hn hm ⊢
    rw [List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro hab; subst hab
    exact hm (List.contains_iff_mem.mpr ha)

/-- **A result `checkResult` passes conforms**: when the tool has an
`outputSchema` and the result's `structuredContent` is not an error's, it
validates. -/
theorem checkResult_conforms {tool : ReadTool} {result sc : JsonValue} {out : _root_.Json.Schema}
    (h : checkResult tool result = .ok ()) (ho : tool.output = some out)
    (hs : result.lookup "structuredContent" = some sc)
    (he : result.lookup "isError" ≠ some (.bool true)) :
    _root_.Json.Schema.validate out sc = .ok () := by
  simp only [checkResult, ho, hs] at h
  have : (result.lookup "isError" == some (.bool true)) = false := by
    simpa using he
  rw [this] at h
  simp only [Bool.false_eq_true, ite_false] at h
  cases hv : _root_.Json.Schema.validate out sc with
  | ok u => rfl
  | error e => rw [hv] at h; cases h

/-! ### Which refusals send the client back to `tools/list` -/

/-- **A refusal that may mean the table is stale**: `-32020` (`HeaderMismatch`:
MCP's SHOULD — "call `tools/list` to check for changes to the tool's
`inputSchema`, then retry") and `-32602` (invalid params: what a server
answers arguments its *current* schema refuses — a tool whose schema changed
since this client read it). Every other error is the call's outcome as it is.
Read from the code alone: the message is prose, and `-32020` does not say
whether the header at fault was an `Mcp-Param` — so any `-32020` is answered
(a version or `Mcp-Name` mismatch costs one listing and fails again, typed). -/
def relistsOn : ClientError → Bool
  | .peer c _ _ => c == ErrorCode.headerMismatch.toInt || c == ErrorCode.invalidParams.toInt
  | _ => false

theorem relistsOn_iff (e : ClientError) :
    relistsOn e = true ↔ ∃ c m d, e = .peer c m d ∧ (c = -32020 ∨ c = -32602) := by
  cases e <;> simp [relistsOn, ErrorCode.toInt]

/-! ### With teeth: the client that sends what it was given -/

/-- A message builder: the table, the id, the method, the metadata and the
params to the message sent, or why none is. -/
abbrev Outgoing := ToolTable → RequestId → Method → RequestMeta → List (String × JsonValue) →
  Except ClientError JsonValue

/-- **The property**: every `tools/call` sent is `request`'s message for the
params, and those params are `Checked`. -/
def SendsOnlyChecked (out : Outgoing) : Prop :=
  ∀ t id rm params req, out t id .toolsCall rm params = .ok req →
    req = request id .toolsCall rm params ∧ Checked t params

/-- **The client that builds the request and sends it unchecked**: the
arguments as the caller gave them, the schema `tools/list` published passed
through unread. -/
def sendsUnchecked : Outgoing := fun _ id method rm params => .ok (request id method rm params)

/-- A table with one tool, `t`, whose arguments are an object with no member. -/
def oneToolTable : ToolTable :=
  { read := [{ name := "t", input := _root_.Json.Schema.object [], output := none }], listed := true }

/-- A call of `t` whose arguments are a string, not an object. -/
def stringArgs : List (String × JsonValue) := [("name", .str "t"), ("arguments", .str "x")]

/-- Its arguments do not validate against `t`'s schema. -/
theorem stringArgs_unchecked : ¬ Checked oneToolTable stringArgs := by
  rintro ⟨name, args, tool, hc, hf, hv⟩
  have hc' : callOf stringArgs = some ("t", .str "x") := rfl
  rw [hc'] at hc
  cases hc
  have hf' : oneToolTable.find "t" =
      .ok { name := "t", input := _root_.Json.Schema.object [], output := none } := rfl
  rw [hf'] at hf
  cases hf
  obtain ⟨_, h⟩ := _root_.Json.Schema.validateJson_object_complete [] [] _
    (_root_.Json.Schema.validateJson_of_validate hv)
  cases h

/-- **Every `tools/call` sent is checked, with teeth**: `outgoing` satisfies
it; the client that sends what it was given does not — on a call whose
arguments are a string where the tool's schema asks for an object. -/
def sendsOnlyCheckedSpec : Formality.Spec Outgoing where
  prop := SendsOnlyChecked
  impl := outgoing
  satisfies := fun _ _ _ _ _ h => outgoing_toolsCall h
  counter := sendsUnchecked
  rejects := fun h =>
    stringArgs_unchecked (h oneToolTable (.int 1)
      { protocolVersion := "", clientCapabilities := .none, clientInfo := none,
        logLevel := none, progressToken := none } stringArgs _ rfl).2

end Core

/-! ## Version selection -/

namespace Core

/-- The protocol versions this client speaks, most preferred first. -/
def clientVersions : List String := supportedVersions

/-- "The client SHOULD select a mutually supported version from the
`supported` list and retry": the first of ours the server lists. -/
def chooseVersion (ours theirs : List String) : Option String :=
  ours.find? (theirs.contains ·)

end Core

/-! ## Connections, over any transport -/

/-- One request out, the messages it produced back: the notifications scoped to
it and, last, its response. stdio and Streamable HTTP differ only here. -/
structure Channel where
  exchange : JsonValue → IO (Except ClientError (List JsonValue))
  /-- Release the transport (stdio: close the server's stdin and wait). -/
  close : IO UInt32

/-- A connection: a channel, an id supply, and the per-request metadata every
request carries. -/
structure Connection where
  channel : Channel
  ids : IO.Ref Core.IdSupply
  requestMeta : RequestMeta
  /-- The tools this client will call, from the last `tools/list` it read
  (`Mcp.ClientSchema`). -/
  tools : IO.Ref ToolTable
  /-- Where a tool this client will not call is reported (MCP, for a tool
  excluded at `tools/list`: "Clients SHOULD log a warning"). -/
  log : String → IO Unit
  /-- The most `tools/list` requests one listing makes (`Listing.listPages`). -/
  maxPages : Nat

/-- Standard error, prefixed `mcp: `. -/
def stderrLog (s : String) : IO Unit := do (← IO.getStderr).putStrLn s!"mcp: {s}"

/-- **How many pages one listing reads, at most**: a hundred. The spec leaves
the page size to the server ("clients MUST NOT assume a fixed page size"), so
no bound is right for every server; this one admits thousands of tools at
any reasonable page size, and stops a server that mints a fresh cursor on
every page — the loop the repeated-cursor check cannot see — after a hundred
round trips. A caller that knows its server passes its own. -/
def defaultMaxPages : Nat := 100

/-- A connection over `channel`, with no tool read yet. -/
def Connection.new (channel : Channel) (rm : RequestMeta) (log : String → IO Unit := stderrLog)
    (maxPages : Nat := defaultMaxPages) : IO Connection :=
  return { channel, ids := ← IO.mkRef ⟨1⟩, requestMeta := rm, tools := ← IO.mkRef {}, log,
           maxPages }

/-- Replace the table with what a whole listing says (`ToolTable.ofPages`),
and log every tool this client will not call, with its reason. -/
def Connection.learn (c : Connection) (pages : List JsonValue) : IO Unit := do
  let t := ToolTable.ofPages pages
  c.tools.set t
  for (name, why) in t.refused do
    c.log s!"tool '{name}' is not callable: {why}"

/-- **Send one request, as the checks allow, and decode its response.** The
message is `Core.outgoing`'s (the only caller, pinned); a `tools/call`
result is checked against the tool's `outputSchema` (`Core.checkResult`)
before it is returned. A `tools/list` result is one page, and changes nothing
here: the table is a whole listing's (`Connection.listTools`). -/
def Connection.send (c : Connection) (rm : RequestMeta) (method : Method)
    (params : List (String × JsonValue)) : IO (Except ClientError Received) := do
  let t ← c.tools.get
  let (id, next) := (← c.ids.get).fresh
  c.ids.set next
  let req ← match Core.outgoing t id method rm params with
    | .error e => return .error e
    | .ok r => pure r
  match ← c.channel.exchange req with
  | .error e => return .error e
  | .ok msgs =>
    match msgs.findSome? (Core.decodeResponse id) with
    | none => return .error (.protocol "no response to the request")
    | some (.error e) => return .error e
    | some (.ok r) =>
      match method, r with
      | .toolsCall, .complete res =>
        -- `outgoing` built this call only from a tool `t` holds.
        match (Core.callOf params).map (t.find ·.1) with
        | some (.ok tool) =>
          match Core.checkResult tool res with
          | .ok () => return .ok r
          | .error e => return .error e
        | _ => return .ok r
      | _, _ => return .ok r

/-- `send`, as the connection's metadata says. On `-32022` naming a version
this client also speaks, send ONCE more with that version (a fresh id: the
retry is a new request). -/
def Connection.sendVersioned (c : Connection) (method : Method)
    (params : List (String × JsonValue)) : IO (Except ClientError Received) := do
  match ← c.send c.requestMeta method params with
  | .error (.peer (-32022) m (some d)) =>
    let theirs := ((d.lookup "supported").bind fun v =>
      (Json.decode (α := List String) v).toOption).getD []
    match Core.chooseVersion Core.clientVersions theirs with
    | some v => c.send { c.requestMeta with protocolVersion := v } method params
    | none => return .error (.peer (-32022) m (some d))
  | r => return r

/-- **Read the server's whole tool list** — every page, by
`Listing.listPages`: at most `maxPages` requests, no cursor twice, each
cursor sent back as received — and make it the table (`learn`). Returns the
pages as the server sent them. A listing that fails leaves the table as it
was: a table is a whole listing's or none. -/
def Connection.listTools (c : Connection) : IO (Except ClientError (List JsonValue)) := do
  let fetch (cur : Option String) : IO (Except ClientError ToolsPage) := do
    match ← c.sendVersioned .toolsList (pageParams cur) with
    | .error e => return .error e
    | .ok (.inputRequired _ _) => return .error (.listing .inputRequired)
    | .ok (.complete r) => return (ToolsPage.read r).mapError .listing
  match ← Listing.listPages .listing fetch c.maxPages with
  | .error e => return .error e
  | .ok pages => c.learn pages; return .ok pages

/-- The re-listing a refused call asks for: the listing, its pages dropped. -/
def Connection.relist (c : Connection) : IO (Except ClientError Unit) := do
  return (← c.listTools).map fun _ => ()

/-- **Send one request and decode its response**, as MCP's client rules ask:

* `tools/list` with no params reads the whole list (`listTools`) and returns
  it as one result (`joinPages`: the server's own, for a single page); with
  params — a cursor, from a caller paging by hand — it is that one request,
  and the table is not touched.
* `tools/call` naming a tool the table knows nothing of reads the list first,
  so a caller need not list before it calls and the call is still checked;
  then the call is made by `Listing.relistOnce`: refused with `-32020` or
  `-32602` (`Core.relistsOn`), the client reads the list again, once, and
  sends the call once more — then returns what it got (`relistOnceSpec`).
* every request: `sendVersioned`'s one retry on `-32022`. -/
def Connection.call (c : Connection) (method : Method)
    (params : List (String × JsonValue)) : IO (Except ClientError Received) := do
  match method with
  | .toolsList =>
    if params.isEmpty then return (← c.listTools).map (.complete ∘ joinPages)
    else c.sendVersioned method params
  | .toolsCall =>
    if let some (name, _) := Core.callOf params then
      unless (← c.tools.get).knows name do
        if let .error e ← c.listTools then return .error e
    Listing.relistOnce Core.relistsOn (c.sendVersioned method params) c.relist
  | _ => c.sendVersioned method params

/-- Probe with `server/discover` (the spec's recommended opening move on stdio,
harmless elsewhere): a modern server answers with `supportedVersions`, and this
client requires its own version to be among them. -/
def Connection.discover (c : Connection) : IO (Except ClientError JsonValue) := do
  match ← c.call .discover [] with
  | .error (.peer code m _) =>
      if code == -32022 then return .error (.protocol s!"server shares no protocol version with this client ({m})")
      return .error (.protocol s!"server/discover failed ({code}: {m}); the server is probably legacy (pre-2026-07-28), which this client does not implement")
  | .error e => return .error e
  | .ok (.inputRequired _ _) =>
      return .error (.protocol "server/discover may not return input_required")
  | .ok (.complete r) =>
      match (r.lookup "supportedVersions").map (Json.decode (α := List String)) with
      | some (.ok vs) =>
        if vs.any Core.clientVersions.contains then return .ok r
        else return .error (.protocol s!"server supports {vs}; this client speaks {Core.clientVersions}")
      | _ => return .error (.protocol "discover result lacks supportedVersions")

def Connection.close (c : Connection) : IO UInt32 := c.channel.close

/-- Answer one input request, or refuse. Supplied by the caller: it is where a
UI would show a form. -/
abbrev Answerer := String → InputRequest → IO (Except ClientError JsonValue)

/-- Call an MRTR-capable method, driving the input-required loop: answer every
input request, then retry with a FRESH id, the original params, the answers,
and the server's `requestState` echoed verbatim. -/
def Connection.callDriven (c : Connection) (method : Method)
    (params : List (String × JsonValue)) (answer : Answerer) (maxRounds : Nat) :
    IO (Except ClientError JsonValue) := do
  let mut ps := params
  for round in [0:maxRounds + 1] do
    match ← c.call method ps with
    | .error e => return .error e
    | .ok (.complete r) => return .ok r
    | .ok (.inputRequired reqs st) =>
      if round ≥ maxRounds then return .error (.tooManyRounds round)
      let mut answers := #[]
      for (k, r) in reqs do
        match ← answer k r with
        | .ok a => answers := answers.push (k, a)
        | .error e => return .error e
      -- Always from the ORIGINAL params: see `Core.retryParams`.
      ps := Core.retryParams params st answers.toList
  return .error (.tooManyRounds maxRounds)

/-! ## Stdio transport -/

namespace Stdio

/-- The stdio channel: write the request as one line, read lines until the
response carrying its id. -/
def channel (child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }) :
    Channel where
  exchange req := do
    let some m := (message? req).toOption
      | return .error (.transport "request too deep to frame")
    let line := frame m
    let some idj := req.lookup "id" | return .error (.transport "request without id")
    let .ok id := RequestId.decode idj | return .error (.transport "request id unusable")
    child.stdin.putStr (line ++ "\n")
    child.stdin.flush
    let mut seen : Array JsonValue := #[]
    repeat
      let l ← child.stdout.getLine
      if l.isEmpty then return .error (.transport "server closed stdout")
      match JsonValue.parse l.trimAsciiEnd.toString with
      | .error _ => return .error (.protocol "server wrote a line that is not JSON")
      | .ok j =>
        seen := seen.push j
        if (Core.decodeResponse id j).isSome then return .ok seen.toList
    return .error (.transport "unreachable: the read loop only exits by returning")
  close := do
    let (_, child) ← child.takeStdin
    child.wait

/-- Launch a server and probe it with `server/discover`. -/
def connect (cmd : String) (args : Array String) (rm : RequestMeta) :
    IO (Except ClientError (Connection × JsonValue)) := do
  let child ← IO.Process.spawn
    { cmd, args, stdin := .piped, stdout := .piped, stderr := .inherit }
  let c ← Connection.new (channel child) rm
  match ← c.discover with
  | .ok r => return .ok (c, r)
  | .error e => return .error e

end Stdio

end Mcp
