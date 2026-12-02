-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Depth
public import Rfc8259.Bounded
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Message` — a wire message, with the budget in its type

JSON-RPC's framing (one message per stdio line, one `data:` line per SSE
event) is total exactly when every message prints, and formality-rfc8259's
printer prints a value iff it nests at most `defaultMaxDepth` (512) levels
(`JsonValue.print_isSome_of_depth_le`). Until the type carried it, the package carried
that obligation at run time: `Mcp.Wire.frame : JsonValue → Option String`, and
three transports each had to answer a refusal, with a stand-in error on two of
them and a dropped message on the third. A message that could not be framed
therefore *existed*, and the bug was where it went.

Here the budget is in the type. `Message` is a `JsonValue.Bounded 512`, so:

* `Mcp.Wire.frame : Message → String` is total — there is no unframeable
  message to send;
* the encoder's own members are `Params` (511), `Field` (510) and `MetaValue`
  (509), computed from the envelope's levels (`Bounded.obj` adds one), so a
  reply builder cannot put a value in a position the envelope cannot carry;
* a value whose depth no type knows (a JSON Schema, rendered by a recursive
  function, or an MRTR `requestedSchema`) enters through `field?`, the named
  run-time refinement `Rfc8259.JsonValue.Bounded.check?` documents — at the
  point it is ABOUT to become a message, never at the framer.

The budgets, from the envelope outwards:

| value | level | why |
|---|---|---|
| `Message` | 512 | the printer's and the parser's budget |
| `Params` | 511 | `params` / `result` / `error` member of the envelope object |
| `Field` | 510 | a member of a result object, or of an error's `data` object |
| `MetaValue` | 509 | a member of `_meta`, or of `data`'s object |

`Bounded.obj` returns one level more than its members, so `envelope` takes a
`Bounded 511`, `encodeResult` takes `Bounded 510` fields, and the arithmetic is
done by the elaborator rather than restated here.
-/

namespace Mcp

open Rfc8259 (JsonValue)

/-- **A whole wire message**: a JSON value within the printer's budget. -/
abbrev Message := JsonValue.Bounded 512

/-- A member of the envelope object: a notification's `params`, a result or an
error. -/
abbrev Params := JsonValue.Bounded 511

/-- A member of a result object, or of an error's `data` object. -/
abbrev Field := JsonValue.Bounded 510

/-- A member of `_meta`, or of `data`'s object. -/
abbrev MetaValue := JsonValue.Bounded 509

/-- The default message: `null`, the shallowest value. For `getD`/`getLastD`
sites, where a caller has usually established the list is non-empty. -/
instance : Inhabited Message := ⟨⟨.null, by simp [JsonValue.depth]⟩⟩

/-- The members of a result object. -/
abbrev Fields := List (String × Field)

/-- A value whose depth no type knows, as a result field: `some` exactly when
it is within `Field`'s budget. Its `none` is the caller's to answer (the
route's `-32603`), never the framer's. -/
def field? (j : JsonValue) : Except String Field :=
  match JsonValue.Bounded.check? 510 j with
  | some b => .ok b
  | none => .error s!"the value is nested deeper than 510 levels"

/-- A value whose depth no type knows, as a whole message. The client's send
boundary: its caller may hand it arbitrary tool arguments, so the request is
checked once here and a failure is a typed `ClientError`. -/
def message? (j : JsonValue) : Except String Message :=
  match JsonValue.Bounded.check? 512 j with
  | some b => .ok b
  | none => .error "the message is nested deeper than 512 levels"

/-- A typed value as a result field, when its type carries the bound: the
member budget is the type's, so `decide` discharges it at the call site. -/
def fieldOf {α : Type} [Json.Encode α] {d : Nat} [Json.EncodeDepth α d]
    (a : α) (h : d ≤ 510 := by decide) : Field :=
  (Json.encodeBounded a).weaken h

/-- A typed value as a member of a result object's `_meta`. -/
def metaValueOf {α : Type} [Json.Encode α] {d : Nat} [Json.EncodeDepth α d]
    (a : α) (h : d ≤ 509 := by decide) : MetaValue :=
  (Json.encodeBounded a).weaken h

end Mcp
