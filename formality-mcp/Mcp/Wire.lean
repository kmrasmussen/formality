-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server
public import Mcp.Message -- shake: keep (`Message`, `Params`, `Field` below)
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Wire` — JSON-RPC messages on and off the wire

Decoding what a client sends, encoding what a server sends, and the
`resultType` rule both directions share.

## `resultType`

"A `resultType` of any value unrecognized by the client MUST be considered
invalid", and "clients MUST treat an absent `resultType` as `complete`" (for
servers implementing earlier versions). `ResultType.decode` is that rule, and
`Mcp.Theory` pins it with a `Formality.Spec` whose counterexample is the
permissive decoder that reads every unknown value as `complete` — the
plausible mistake, since it makes old and new servers "just work".

## Parsing untrusted lines

Every line a server reads is parsed by `formality-parse`'s RFC 8259 parser,
which is total and depth-bounded (512) — not by `Lean.Json.parse`, whose parser
is six `partial def`s and aborts the process on deep enough nesting. A stdio
server multiplexes every request a client makes through one process; an
`abort()` there loses all of them.

## Repeated member names

The value is formality-rfc8259's `JsonValue`, which keeps an object's members as
written, repeats included (it was `Lean.Json` once, whose map had already kept
the last of each). A message is refused here when its envelope
names a member twice (`decodeIncoming`: `-32600`, with no id, since which `id`
was meant is the question), and by `gate` when its `params` do so anywhere
(`-32602`, with the id): formality-json's declared strengthening
`json-unique-names` (RFC 8259 §4 "SHOULD be unique"; RFC 7493 §2.3 MUST),
applied at the protocol layer.

## Framing, and why it is total

A message is a `Mcp.Message` — a `JsonValue.Bounded 512` — so `frame` returns
a `String` for every message there is. The depth obligation is discharged
where the message is BUILT (`Mcp.Message`), not at the framer: there is no
`Option`, no stand-in error, and no transport that has to answer a refusal.
`frame_no_eol` and `frame_parse` are formality-rfc8259's theorems about the
printer, reached through `frame_eq_print`.
-/

open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)
open Rfc8259.JsonValue (Bounded)

namespace Mcp

/-! ## `resultType` -/

inductive ResultType where
  | complete
  | inputRequired
  deriving DecidableEq, Repr

def ResultType.wire : ResultType → String
  | .complete => "complete"
  | .inputRequired => "input_required"

/-- Decode a received `resultType` field. `none` is the field being ABSENT. -/
def ResultType.decode : Option JsonValue → Except String ResultType
  | none => .ok .complete
  | some (.str "complete") => .ok .complete
  | some (.str "input_required") => .ok .inputRequired
  | some j => .error s!"unrecognized resultType {jsonText j}"

/-- The key, spelled once. -/
def resultTypeKey : String := "resultType"

/-! ## Server → client -/

def jsonrpcVersion : String := "2.0"

/-- The envelope: `jsonrpc`, the optional `id`, and one member `k` holding the
result, the error, or a notification's params. `v` is a `Params` (511); the
object is one level more (`Bounded.obj`), a `Message` (512). -/
def envelope (id : Option RequestId) (k : String) (v : Params) : Message :=
  Bounded.obj <|
    [("jsonrpc", Bounded.str jsonrpcVersion)]
    ++ (match id with
        | some i => [("id", (RequestId.bounded i).weaken (by decide))]
        | none => [])
    ++ [(k, v)]

/-- Every result carries `resultType` and `_meta.serverInfo`: both are added
HERE, the single encoder of results, so no route can forget either. -/
def encodeResult (info : Implementation) (id : RequestId) (rt : ResultType)
    (fields : Fields) (extraMeta : List (String × MetaValue)) : Message :=
  let metaObj : Bounded 510 :=
    Bounded.obj ((MetaKey.serverInfo, metaValueOf info) :: extraMeta)
  let resultObj : Params :=
    Bounded.obj (fields ++ [(resultTypeKey, Bounded.str rt.wire), (MetaKey.field, metaObj)])
  envelope (some id) "result" resultObj

def encodeError (id : Option RequestId) (e : McpError) : Message :=
  envelope id "error" (McpError.toJson e)

def encodeNotification (n : Notification) : Message :=
  Bounded.obj
    [("jsonrpc", Bounded.str jsonrpcVersion), ("method", Bounded.str n.method),
     ("params", n.params)]

/-- The response half of a reply. -/
def encodeBody (info : Implementation) (id : RequestId) : Body → Message
  | .complete fs extra => encodeResult info id .complete fs extra
  | .inputRequired rs st =>
      let ir : List (String × JsonValue) := rs.map fun (k, r) => (k, Json.encode r)
      match Bounded.check? 509 (JsonValue.obj ir) with
      | some obj =>
        let st := match st with | some s => [("requestState", Bounded.str s.token)] | none => []
        let ir := if ir.isEmpty then [] else [("inputRequests", obj.weaken (by decide))]
        encodeResult info id .inputRequired (ir ++ st) []
      | none =>
        -- A `requestedSchema`/`sampling` params tree nested past what the
        -- envelope can carry. Answered as an internal error carrying the
        -- request's id, as every construction failure is; no message that
        -- cannot be framed is ever built.
        encodeError (some id) (.internal "the input requests are nested deeper than a message can carry")
  | .error e => encodeError (some id) e

/-- All messages a reply puts on the wire, in order: notifications scoped to
the request first, the response last. -/
def encodeReply (info : Implementation) (r : Reply) : List Message :=
  r.notifications.map encodeNotification ++ [encodeBody info r.id r.body]

/-! ## Client → server -/

/-- What one incoming message is, from the server's side. -/
inductive Incoming where
  | request (r : Request)
  | notification (method : String) (params : Option JsonValue)
  /-- Answer with this error. `id` is `none` exactly when it could not be read. -/
  | invalid (id : Option RequestId) (e : McpError)
  /-- Not answered: a JSON-RPC *response* from a client, which "clients do not
  send". Logged, not answered, because answering a response would itself be a
  protocol violation (a response has no id we may reply to). -/
  | ignored (why : String)

def decodeIncomingValue (j : JsonValue) : Incoming :=
  match j with
  | .obj kvs =>
    match Parse.firstRepeated (Json.names kvs) with
    | some k => .invalid none (.invalidRequest s!"the message names the member {k} more than once")
    | none =>
    let get? := Json.member? kvs
    match get? "jsonrpc" with
    | some (.str "2.0") =>
      match get? "method", get? "id" with
      | some (.str method), some idj =>
        match RequestId.decode idj with
        | .ok id => .request { id, method, params := get? "params" }
        | .error e => .invalid none (.invalidRequest e.describe)
      | some (.str method), none => .notification method (get? "params")
      | some _, _ => .invalid none (.invalidRequest "method must be a string")
      | none, _ =>
        if (get? "result").isSome || (get? "error").isSome then
          .ignored "a client sent a JSON-RPC response; servers do not send requests"
        else .invalid none (.invalidRequest "neither a request nor a notification")
    | _ => .invalid none (.invalidRequest "jsonrpc must be \"2.0\"")
  | _ => .invalid none (.invalidRequest "a message must be a JSON object")

/-- What one inbound `Message` is. The value's depth is the parser's budget by
its type; the reading is the same for a message and for a legacy lift. -/
def decodeIncoming (m : Message) : Incoming :=
  decodeIncomingValue m.val

/-! ## Framing (stdio): one message per line -/

/-- Serialize one message for a newline-delimited stream: the bounded printer,
which is total — `Mcp.Message` is a value within the printer's budget by its
type, so there is no `Option` here and nothing for a transport to answer.

**Why it needs no line check.** The printer emits no whitespace between
tokens and escapes every character below U+0020 inside a string (a `\n` in a
string becomes the two characters `\` `n`), so its text holds no LF and no
CR, for every value it prints: `JsonValue.print_noControl`, proved where the
printer lives. Until 2026-11-15 this function re-scanned the text
(`frameText`) and refused a message holding a line break, because that
property was not yet a theorem; the rule then lived in two places, and the
re-scan was a runtime error path for a case the printer never produces. It was
deleted: the layer that owns the printer states the rule once, and
`frame_no_eol` below cites it.

**Why CR matters as well as LF.** A framed message is also an SSE `data:`
line (`Mcp.Http.renderSse`), and the WHATWG event-stream decoder ends a line
at CR, LF or CR LF (§9.2.5): a bare CR would cut the line, and the rest would
be read as a field of the reader's choosing — the injection
`Whatwg.EventStream.encoderSpec` exists to rule out. On stdio a CR is not a
delimiter, but a reader that strips a trailing CR before splitting is common.
The printer's `NoControl` covers both, so the round trip
`Mcp.Http.parseSse_renderSse` needs no normalisation clause. -/
def frame (m : Message) : String :=
  m.print

/-- **Framing is the printer**: the one fact every property of `frame` is
read through. -/
theorem frame_eq_print (m : Message) : frame m = m.print := (rfl)

/-- **A framed message has no line break in it**: neither LF (stdio's
delimiter) nor CR (an event-stream line terminator). -/
theorem frame_no_eol (m : Message) :
    '\n' ∉ (frame m).toList ∧ '\r' ∉ (frame m).toList :=
  Bounded.print_no_eol m

/-- **What is framed reads back as exactly the message framed**: the printer
and the parser are inverses inside the budget the type states. -/
theorem frame_parse (m : Message) : JsonValue.parse (frame m) = .ok m.val :=
  Bounded.parse_print m

end Mcp
