-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Instances
public import Json.Text
public import Rfc8259.Bounded -- `RequestId.bounded`: an id inside a message's budget
-- `jsonText`: the compact text of a value at whatever depth it has —
-- formality-parse's, not the web framework's.
public import Rfc8259.JsonText
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.JsonRpc` — the JSON-RPC 2.0 layer, as MCP 2026-07-28 constrains it

MCP is JSON-RPC 2.0 with three tightenings that matter for correctness, and each
is carried by a type here rather than by a check somewhere downstream:

* **A request id is never `null`** (basic/index §Requests: "Unlike base
  JSON-RPC, the ID MUST NOT be `null`"). `RequestId` has a string constructor
  and an integer constructor and nothing else, so a `null` id is not a value a
  sender in this package can hold.

* **The error-code space is partitioned** (basic/index §Error Codes). `-32020`
  to `-32099` belongs to the MCP specification, and an implementation "MUST NOT
  emit any code from this sub-range that is not defined by this specification";
  `-32002` and `-32042` are retired and "MUST NOT" be emitted; `-32000` to
  `-32019` is legacy and new implementations "SHOULD NOT use codes from this
  sub-range at all". `ErrorCode` is a closed inductive whose encoder can only
  produce allowed integers — see `Mcp.Theory` for the statements, and note that
  an application-defined code can only be built from an integer *outside* the
  whole JSON-RPC reserved range, with the proof as a field.

* **Direction is part of the type.** In 2026-07-28 "Servers MUST NOT initiate
  JSON-RPC requests, and clients do not send JSON-RPC responses" (basic/patterns).
  The message types are therefore split by who sends them (`Mcp.Wire`), and
  this module supplies only the pieces both directions share.
-/

open Rfc8259 (JsonValue Decimal)

namespace Mcp

/-! ## Request ids -/

/-- A JSON-RPC request id as MCP permits it: a string or an integer.

There is deliberately no `null` constructor. The spec's TypeScript has
`string | number`, and its prose says "a string or integer ID"; a fractional
number is refused by the decoder rather than truncated, because two ids that
print differently must not collide after a lossy conversion. -/
inductive RequestId where
  | str (s : String)
  | int (n : Int)
  deriving DecidableEq, Repr, Inhabited, Hashable

instance : Json.Encode RequestId where
  encode
    | .str s => .str s
    | .int n => .num (Decimal.ofInt n)

/-- A request id at the depth of its encoding (a scalar): the envelope and a
`_meta` subscription id both carry one inside a bounded message. -/
def RequestId.bounded : RequestId → JsonValue.Bounded 1
  | .str s => JsonValue.Bounded.str s
  | .int n => JsonValue.Bounded.num (Decimal.ofInt n)

/-- Why an id was refused. Kept as a type so the caller can tell "absent" (which
makes a message a notification) from "present but unusable" (which makes it an
invalid request). -/
inductive IdError where
  | null
  | notInteger
  | wrongType
  deriving DecidableEq, Repr

def IdError.describe : IdError → String
  | .null => "request id must not be null"
  | .notInteger => "request id must be a string or an integer"
  | .wrongType => "request id must be a string or an integer"

/-- Decode a present id. `null` is refused — by name, since it is the case the
MCP spec singles out. -/
def RequestId.decode : JsonValue → Except IdError RequestId
  | .str s => .ok (.str s)
  | .num n => if n.exponent == 0 then .ok (.int n.mantissa) else .error .notInteger
  | .null => .error .null
  | _ => .error .wrongType

instance : ToString RequestId where
  toString
    | .str s => s!"\"{s}\""
    | .int n => toString n

/-! ## Error codes -/

/-- An application-defined error code, which the spec says "SHOULD be allocated
outside the JSON-RPC reserved range (`-32768` to `-32000`)". The range proof is
a field, so a value of this type cannot collide with any code JSON-RPC or MCP
gives a meaning to. -/
structure AppCode where
  code : Int
  outside : code < -32768 ∨ -32000 < code
  deriving DecidableEq

/-- Every error code this package can emit.

**Closed on purpose.** There is no constructor taking an arbitrary `Int`, so
`-32002` (retired "resource not found"), `-32042` (retired "URL elicitation
required"), any undefined code in MCP's `-32020..-32099` range and any legacy
`-32000..-32019` code are not merely avoided — they have no inhabitant. Adding a
code means adding a constructor, which breaks the theorems in `Mcp.Theory`
until the new code is shown to be allowed. That breakage is the point. -/
inductive ErrorCode where
  /-- `-32700`: the message was not JSON. -/
  | parseError
  /-- `-32600`: JSON, but not a valid request object. -/
  | invalidRequest
  /-- `-32601`: unknown method, or a method behind a server capability the
  server did not advertise. -/
  | methodNotFound
  /-- `-32602`: missing/ill-typed params, missing required `_meta`, unknown
  tool, unknown resource (since 2026-07-28), invalid cursor. -/
  | invalidParams
  /-- `-32603`. -/
  | internalError
  /-- `-32020`: HTTP headers disagree with the body (Streamable HTTP only). -/
  | headerMismatch
  /-- `-32021`: the request needs a client capability it did not declare. -/
  | missingRequiredClientCapability
  /-- `-32022`: the request's protocol version is not one this server speaks. -/
  | unsupportedProtocolVersion
  /-- Outside the reserved range entirely. -/
  | application (c : AppCode)
  deriving DecidableEq

/-- The wire integer. The ONLY function in this package that turns an error
into a number. -/
def ErrorCode.toInt : ErrorCode → Int
  | .parseError => -32700
  | .invalidRequest => -32600
  | .methodNotFound => -32601
  | .invalidParams => -32602
  | .internalError => -32603
  | .headerMismatch => -32020
  | .missingRequiredClientCapability => -32021
  | .unsupportedProtocolVersion => -32022
  | .application c => c.code

/-! ## Protocol versions -/

/-- The revision this package implements. -/
def protocolVersion : String := "2026-07-28"

/-- Every version this server accepts. A list rather than a single value because
`UnsupportedProtocolVersionError.data.supported` is a list on the wire; today
it has one element, because this package does not implement the legacy
(`initialize`-handshake) era at all. -/
def supportedVersions : List String := [protocolVersion]

end Mcp
