-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Meta
public import Oauth.Scope
public import Mcp.JsonRpc
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Error` — the errors a server in this package can send

`ErrorCode` (in `Mcp.JsonRpc`) closes the set of integers. This module closes the
set of *shapes*: two MCP errors carry REQUIRED `data`, and a closed code alone
would still let a server send `-32021` without `data.requiredCapabilities`, or
`-32022` without `data.supported`. Here each such error is a constructor whose
arguments are that data, so there is no way to build the code without it.

The client side is deliberately NOT this type. An error *received* from a peer
can carry any integer at all (a legacy server sends `-32002`, and the client
SHOULD still accept it), so `Mcp.Client` keeps the peer's raw code — and keeps it
in a constructor apart from locally-raised errors, because the spec asks that
local errors "cannot be mistaken for errors received from the peer".
-/

open Rfc8259 (JsonValue Decimal)
open Rfc8259.JsonValue (Bounded)

namespace Mcp

/-- **Why a caller's authorization did not cover a call** (2026-10-15).

MCP 2026-07-28 ("Error Handling") fixes the HTTP answers — `401` when the token
is invalid, `403` "Invalid scopes or insufficient permissions" — and the HTTP
binding sends each with RFC 6750's `WWW-Authenticate` challenge. What it does
not fix is how a refusal decided INSIDE a tool (a per-call policy decision,
formality-authz's PEP) reaches the transport. Here it is a value: a tool built
by an authorization layer returns `ToolReply.refused`, the dispatcher turns it
into this error, and `Mcp.Http` gives it its status (`statusOf_refused`). -/
inductive AuthzRefusal where
  /-- The token is valid and its authorization does not cover this request:
  RFC 6750 `insufficient_scope`, `403`. The client's remedy is step-up
  authorization. `scope` is the scopes the call needs (RFC 6750 §3 `scope`, MCP
  "Runtime Insufficient Scope Errors"): what a client adds when it steps up.
  Empty when no scope would help — a RAR denial is about the call's
  parameters, not its reach. -/
  | insufficient (why : String) (scope : Oauth.ScopeSet)
  /-- The authorization the token names no longer stands (revoked, absent, not
  this caller's): RFC 6750 `invalid_token`, `401`. -/
  | invalidGrant (why : String)
  /-- The token is valid and covers the call, but the authentication behind
  it is too weak or too old for it: RFC 9470 `insufficient_user_authentication`,
  `401`, with the `acr_values` and `max_age` the tool requires. The client's
  remedy is to re-authorize so the resource owner authenticates again
  (`Oauth.Rfc9470.Requirement.challenge`). -/
  | userAuthentication (why : String) (acrValues : List String) (maxAge : Option Nat)
  deriving Repr, DecidableEq

def AuthzRefusal.why : AuthzRefusal → String
  | .insufficient w _ | .invalidGrant w | .userAuthentication w _ _ => w

/-- The JSON-RPC codes the two refusals travel under in the BODY of the `403`
/ `401` (the HTTP status and challenge are what the spec defines; the body of
such a response is ours to choose, and a JSON-RPC error keeps it correlated to
the request id). Application codes, outside the reserved range by `AppCode`'s
proof; `-31403`/`-31401` mirror the statuses so a log reader need not look
them up; the step-up refusal, also a `401`, takes `-31470` after its RFC so
the two `401`s stay distinct. -/
def AuthzRefusal.appCode : AuthzRefusal → AppCode
  | .insufficient _ _ => ⟨-31403, by decide⟩
  | .invalidGrant _ => ⟨-31401, by decide⟩
  | .userAuthentication _ _ _ => ⟨-31470, by decide⟩

/-- An error this package's server may emit. -/
inductive McpError where
  | parse (why : String)
  | invalidRequest (why : String)
  | methodNotFound (method : String)
  /-- The legacy `initialize`: `-32601` like any method this server does not
  implement ("If the server does not implement the requested RPC method, it
  MUST respond with … -32601"), with the supported versions in `data`, because
  "a server that supports only modern versions SHOULD name the protocol
  versions it supports in any error it returns to an `initialize` request". -/
  | legacyHandshake (supported : List String)
  | invalidParams (why : String)
  /-- `-32602` with `data.uri` (SEP-2164; replaces the retired `-32002`). -/
  | resourceNotFound (uri : String)
  | internal (why : String)
  | headerMismatch (why : String)
  /-- `-32021`, carrying the capabilities the request would have needed. -/
  | missingCapability (required : ClientCapabilities)
  /-- `-32022`, carrying what was asked for and what is on offer. -/
  | unsupportedVersion (requested : String) (supported : List String)
  /-- An application error, outside the reserved range by construction. -/
  | application (code : AppCode) (why : String)
  /-- The caller's authorization does not cover this call (`AuthzRefusal`). -/
  | unauthorized (r : AuthzRefusal)

namespace McpError

def code : McpError → ErrorCode
  | .parse _ => .parseError
  | .invalidRequest _ => .invalidRequest
  | .methodNotFound _ => .methodNotFound
  | .legacyHandshake _ => .methodNotFound
  | .invalidParams _ => .invalidParams
  | .resourceNotFound _ => .invalidParams
  | .internal _ => .internalError
  | .headerMismatch _ => .headerMismatch
  | .missingCapability _ => .missingRequiredClientCapability
  | .unsupportedVersion _ _ => .unsupportedProtocolVersion
  | .application c _ => .application c
  | .unauthorized r => .application r.appCode

def message : McpError → String
  | .parse w => s!"Parse error: {w}"
  | .invalidRequest w => s!"Invalid request: {w}"
  | .methodNotFound m => s!"Method not found: {m}"
  | .legacyHandshake _ => "Method not found: initialize (this server speaks only per-request protocol versions; see data.supported)"
  | .invalidParams w => s!"Invalid params: {w}"
  | .resourceNotFound u => s!"Resource not found: {u}"
  | .internal w => s!"Internal error: {w}"
  | .headerMismatch w => s!"Header mismatch: {w}"
  | .missingCapability _ => "Missing required client capability"
  | .unsupportedVersion _ _ => "Unsupported protocol version"
  | .application _ w => w
  | .unauthorized r => s!"Unauthorized: {r.why}"

/-- The `data` member, present exactly for the two errors the schema gives a
required `data` shape. Bounded at `Field`'s inner level: `data` is a member of
the error object, whose members are `MetaValue` (509); an error's `data` is
510, its own members 509. -/
def data : McpError → Option (Bounded 510)
  | .missingCapability req =>
      some (Bounded.obj
        [("requiredCapabilities", (Json.encodeBounded req).weaken (by decide))] : Bounded 510)
  | .unsupportedVersion requested supported =>
      some (Bounded.obj
        [("supported", (Json.encodeBounded supported).weaken (by decide)),
         ("requested", Bounded.str requested)] : Bounded 510)
  | .legacyHandshake supported =>
      some (Bounded.obj
        [("supported", (Json.encodeBounded supported).weaken (by decide))] : Bounded 510)
  | .resourceNotFound uri =>
      some (Bounded.obj [("uri", Bounded.str uri)] : Bounded 510)
  | _ => none

/-- The JSON-RPC `error` object, within a message's `Params` budget (511). -/
def toJson (e : McpError) : Bounded 511 :=
  Bounded.obj <|
    [("code", Bounded.num (Decimal.ofInt e.code.toInt)), ("message", Bounded.str e.message)]
    ++ (match e.data with | some d => [("data", d)] | none => [])

end McpError

end Mcp
