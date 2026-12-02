-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Translate

public section
@[expose] section

/-
  ApiCompat.Wire — what one schema of an API contributes to its surface: a
  modelled `Shape`, or the schema recorded as published when it is outside the
  model.

  A surface — a framework's endpoints (a route table's paths, methods and
  kinds), an MCP server's tools (`Mcp.ToolSurface`) — is a list of named places
  that carry a `Wire` each way. The places are the framework's; the `Wire`, its
  canonical JSON and how an outbound one is published are the same for all of
  them, and are here.

  Until 2026-11-19 this was the first half of the framework's surface and
  canonical modules, which also extract its surface from its route table; the
  split leaves the extraction in the framework and the model below it. The
  canonical bytes did not move: the keys and the rendering are the ones those
  modules wrote.
-/

open Rfc8259 (JsonValue)

namespace ApiCompat

/-- A request or response shape, or why it could not be modelled. -/
inductive Wire where
  | shape (s : Shape)
  /-- Outside the modelled fragment; compared by its published JSON, which is
  equality, not compatibility. -/
  | unmodelled (why : String) (published : JsonValue)
  deriving Inhabited

def Wire.ofSchema (s : Json.Schema) : Wire :=
  match ApiCompat.ofSchema false s with
  | .ok sh => .shape sh
  | .error why => .unmodelled why (Json.Schema.toValue s)

/-- **What a reader of an OUTBOUND schema is told to accept**
(`Direction.response`, published by `Direction.publish`): the shape, opened. An unmodelled schema is
kept as recorded — such a schema is compared by the equality of what it
records, which is the EMITTED schema; that its published (opened) form admits
at least as much is the JSON-Schema fact `Shape.accept_opened` proves for the
modelled fragment, and an assumption outside it. -/
def Wire.opened : Wire → Wire
  | .shape s => .shape s.opened
  | w => w

/-! ## Canonical JSON -/

namespace Key
def unmodelled : String := "unmodelled"
def published : String := "published"
end Key

def Wire.toJson : Wire → JsonValue
  | .shape s => s.toJson
  | .unmodelled why pub => sortedObj [(Key.unmodelled, .str why), (Key.published, pub)]

/-- The member `k` of an object that names each member once. -/
def getField (j : JsonValue) (k : String) : Except String JsonValue := do
  let ms ← objPairs j
  match ms.lookup k with
  | some v => .ok v
  | none => .error s!"missing member `{k}`"

/-- Read a `Wire` back. The fuel bounds the nesting of a shape
(`Shape.ofJsonFuel`); the caller gives the text's length, which bounds any
nesting the text can contain. -/
def Wire.ofJson (fuel : Nat) (j : JsonValue) : Except String Wire :=
  match getField j Key.unmodelled, getField j Key.published with
  | .ok (.str why), .ok pub => .ok (.unmodelled why pub)
  | _, _ => .shape <$> Shape.ofJsonFuel fuel j

end ApiCompat
