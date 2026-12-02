-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp

public section
@[expose] section

/-!
# The fixtures `mcptest` and ndugueo-mcp's `mcpndugueotest` share

A tally, a stateful test tool (`stepper`, sealed state across two rounds), a
structured one (`summer`, published open), and the JSON builders for the calls
the suites send. Both suites share this module, so the Ndugueo binding's suite
drives the same server the protocol suite does rather than a copy of it. The
argument and result types derive the neutral
classes (`Mcp.Derive`) — exactly what `deriving Ndugueo.ApiType` expands to.
-/

open Mcp
open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)

namespace McpTestKit

/-! JSON literals, for the fixtures below (what `Lean.Json`'s coercions gave). -/

local instance : Coe String JsonValue := ⟨.str⟩

def getAs? (α : Type) [Json.Decode α] (v : JsonValue) (k : String) : Option α :=
  (v.lookup k).bind fun x => (Json.decode x).toOption

structure Tally where
  passed : Nat := 0
  failed : Nat := 0

def check (t : IO.Ref Tally) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then t.modify fun s => { s with passed := s.passed + 1 }
  else
    IO.println s!"FAIL  {name}  -- {detail}"
    t.modify fun s => { s with failed := s.failed + 1 }

/-! ## A test server -/

structure Args where
  n : Nat
  label : Option String
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure Ok where
  ok : Bool
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

def okQuestion : Question Ok := { key := "ok", message := "OK?", flat := by decide }

/-- Round 1 asks and parks `n` in state; round 2 answers with the parked
value, so a state that was tampered with or re-bound would show up in the
output if the dispatcher let it through. -/
def stepper : Tool IO :=
  { In := Args, returns := .content, name := ⟨"stepper", by decide⟩, title := none
    description := none, annotations := none, objectInput := rfl
    handler := fun a call =>
      match call.state, okQuestion.answer? call.inputResponses with
      | some st, .ok (some (.accept _)) => pure (.complete (.ok [.text s!"state={st}"]))
      | _, .error e => pure (.complete (.failed [.text e]))
      | _, _ => pure (.inputRequired (.ask (.single okQuestion.key okQuestion.request)
                  (some s!"n={a.n}"))) }

/-- A structured result with an Option, a list and a nested structure: what
the publication rule publishes open. -/
structure Inner where
  k : String
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure SumReply where
  total : Nat
  note : Option String
  items : List Inner
  deriving Json.Encode, Json.EncodeDepth, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-- A structured, read-only tool: its result schema is published open, its
arguments' closed, and its annotations recorded on the surface. -/
def summer : Tool IO :=
  { In := Args, returns := .bounded SumReply inferInstance, name := ⟨"summer", by decide⟩
    title := none, description := none
    annotations := some { title := none, readOnlyHint := some true, destructiveHint := none
                          idempotentHint := none, openWorldHint := some false }
    objectInput := rfl
    handler := fun a _ => pure (.complete (.ok { total := a.n, note := a.label, items := [⟨"x"⟩] })) }

/-- Is any `additionalProperties` key `false`, at any depth? -/
partial def anyClosed : JsonValue → Bool
  | .obj kvs => kvs.any fun (k, v) => (k == "additionalProperties" && v == .bool false) || anyClosed v
  | .arr xs => xs.any anyClosed
  | _ => false

def testServer (key : Crypto.Aead.Key .chacha20Poly1305) : Server IO :=
  { info := { name := "test", version := "0", title := none, description := none, websiteUrl := none }
    instructions := none
    discoverCache := { ttlMs := 0, cacheScope := .«private» }
    tools := some { tools := [stepper], uniqueNames := by decide
                    listCache := { ttlMs := 0, cacheScope := .«private» } }
    resources := none, prompts := none, completions := none
    stateSeal := aeadSeal key, stateTtl := 60 }

def metaJson (caps : JsonValue) : JsonValue :=
  JsonValue.obj [(MetaKey.protocolVersion, JsonValue.str protocolVersion),
              (MetaKey.clientCapabilities, caps)]

def formCaps : JsonValue := JsonValue.obj [("elicitation", JsonValue.obj [])]

def callLine (id : Nat) (args : JsonValue) (extra : List (String × JsonValue)) : String :=
  jsonText (JsonValue.obj [("jsonrpc", "2.0"), ("id", Json.encode id), ("method", "tools/call"),
    ("params", JsonValue.obj ([("name", JsonValue.str "stepper"), ("arguments", args),
      (MetaKey.field, metaJson formCaps)] ++ extra))])

/-- A test fixture or a received message as the raw JSON a check reads: the
wire's `Message` and a peer's `JsonValue` both. -/
class ToJsonValue (α : Type) where
  toJsonValue : α → JsonValue

instance : ToJsonValue JsonValue := ⟨id⟩
instance : ToJsonValue Message := ⟨(·.val)⟩

def errCode {α : Type} [ToJsonValue α] (j : α) : Option Int :=
  (ToJsonValue.toJsonValue j).lookup "error" |>.bind (getAs? Int · "code")
def result {α : Type} [ToJsonValue α] (j : α) : Option JsonValue :=
  (ToJsonValue.toJsonValue j).lookup "result"

/-- The first message of a list, as a JSON value: a test usually wants the
response. Polymorphic so a `List Message` (the wire's type) and a
`List JsonValue` (a peer's raw messages) both work. -/
def one {α : Type} [ToJsonValue α] (msgs : List α) : JsonValue :=
  (msgs.head?).map (ToJsonValue.toJsonValue) |>.getD JsonValue.null

end McpTestKit
