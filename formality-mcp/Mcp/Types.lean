-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Derive -- shake: keep (`deriving Json.Encode, …` runs its handlers)
public import Mcp.Message -- `Field`, `fieldOf`: a result member carries its depth
-- `MetaKey.field`: the `_meta` member's name, defined once in the package.
public import Mcp.Meta
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Types` — the protocol's data, as Lean types

Transcribed from `schema/2026-07-28/schema.ts`, which the spec names as "the
source of truth for all protocol messages and structures". Where the TypeScript
is a plain record, the Lean type is a structure with `deriving ApiType`, so its
codec is generated from the field list (one fact, not two). Where it is a
discriminated union keyed on a `type` field (content blocks, resource
contents), the codec is written by hand in this file — formality-json's
deriver writes a sum type in Lean's tagged shape, not MCP's. The hand-written
decoders read objects with formality-json's `decodeObject` and `Reader.field`,
so they refuse what the derived ones refuse: a member named twice, a member
of the wrong type (an ill-typed optional member is refused, not read as
absent), each with the JSON Pointer of the refusal.

Optional TypeScript fields are `Option` fields with **no default value**: the
tree's no-defaults rule (DEFAULTS-AUDIT.md) applies to data as well as to
settings, so a constructor site states `title := none` rather than inheriting
it silently.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (BoundedObject)

namespace Mcp

/-! ## Small enums -/

inductive Role where
  | user | assistant
  deriving DecidableEq, Repr

def Role.wire : Role → String
  | .user => "user" | .assistant => "assistant"

instance : Json.Encode Role := ⟨fun r => .str r.wire⟩
instance : Json.Decode Role where
  decode
    | .str "user" => .ok .user
    | .str "assistant" => .ok .assistant
    | .str s => .error (.here (.other s!"unknown role {s}"))
    | v => Json.mismatch .string v

/-- `cacheScope`. -/
inductive CacheScope where
  | «public» | «private»
  deriving DecidableEq, Repr

def CacheScope.wire : CacheScope → String
  | .«public» => "public" | .«private» => "private"

instance : Json.Encode CacheScope := ⟨fun s => .str s.wire⟩
instance : Json.EncodeDepth CacheScope 1 := ⟨fun s => by cases s <;> exact Nat.le_refl _⟩
instance : Json.Decode CacheScope where
  decode
    | .str "public" => .ok .«public»
    | .str "private" => .ok .«private»
    | .str s => .error (.here (.other s!"unknown cacheScope {s}"))
    | v => Json.mismatch .string v

/-- The two caching hints every cacheable result MUST carry (server/utilities/
caching). `ttlMs : Nat`, because "Servers MUST provide a `ttlMs` value that is
`>= 0`" — a negative TTL has no inhabitant here, so the clause needs no check. -/
structure CacheHint where
  ttlMs : Nat
  cacheScope : CacheScope
  deriving DecidableEq, Repr

def CacheHint.fields (h : CacheHint) : Fields :=
  [("ttlMs", fieldOf h.ttlMs), ("cacheScope", fieldOf h.cacheScope)]

/-! ## Content -/

/-- The contents of a resource: text or base64 blob, never both and never
neither (the TypeScript's `TextResourceContents | BlobResourceContents`). -/
inductive ResourceContents where
  | text (uri : String) (mimeType : Option String) (text : String)
  | blob (uri : String) (mimeType : Option String) (base64 : String)
  deriving Repr, BEq

namespace ResourceContents

def uri : ResourceContents → String
  | .text u _ _ => u | .blob u _ _ => u

instance : Json.Encode ResourceContents where
  encode
    | .text u m t => .obj <| [("uri", .str u)] ++ Json.memberOf "mimeType" m ++ [("text", .str t)]
    | .blob u m b => .obj <| [("uri", .str u)] ++ Json.memberOf "mimeType" m ++ [("blob", .str b)]

instance : Json.Decode ResourceContents where
  decode := Json.decodeObject fun ms => do
    let u ← Json.Reader.field (α := String) "uri" ms
    let m ← Json.Reader.field (α := Option String) "mimeType" ms
    match Json.member? ms "text", Json.member? ms "blob" with
    | some _, none => return .text u m (← Json.Reader.field "text" ms)
    | none, some _ => return .blob u m (← Json.Reader.field "blob" ms)
    | some _, some _ => throw (.here (.other "resource contents carry both text and blob"))
    | none, none => throw (.here (.other "resource contents carry neither text nor blob"))

end ResourceContents

/-- `ContentBlock`: text, image, audio, a resource link, or an embedded
resource. `annotations` are carried as raw JSON — they are hints, and the spec
says clients must treat them as untrusted. -/
inductive ContentBlock where
  | text (text : String)
  | image (base64 : String) (mimeType : String)
  | audio (base64 : String) (mimeType : String)
  | resourceLink (uri : String) (name : String) (description : Option String)
      (mimeType : Option String)
  | resource (contents : ResourceContents)
  deriving Repr, BEq

namespace ContentBlock

instance : Json.Encode ContentBlock where
  encode
    | .text t => .obj [("type", .str "text"), ("text", .str t)]
    | .image d m => .obj [("type", .str "image"), ("data", .str d), ("mimeType", .str m)]
    | .audio d m => .obj [("type", .str "audio"), ("data", .str d), ("mimeType", .str m)]
    | .resourceLink u n d m => .obj <|
        [("type", .str "resource_link"), ("uri", .str u), ("name", .str n)]
        ++ Json.memberOf "description" d ++ Json.memberOf "mimeType" m
    | .resource c => .obj [("type", .str "resource"), ("resource", Json.encode c)]

instance : Json.Decode ContentBlock where
  decode := Json.decodeObject fun ms => do
    let field {α : Type} [Json.DecodeField α] (k : String) : Except Json.DecodeError α :=
      Json.Reader.field k ms
    match ← field (α := String) "type" with
    | "text" => return .text (← field "text")
    | "image" => return .image (← field "data") (← field "mimeType")
    | "audio" => return .audio (← field "data") (← field "mimeType")
    | "resource_link" =>
        return .resourceLink (← field "uri") (← field "name") (← field "description")
          (← field "mimeType")
    | "resource" => return .resource (← field "resource")
    | other => throw ((Json.DecodeError.here (.other s!"unknown content block type {other}")).within
        (.member "type"))

end ContentBlock

/-! ## Descriptors (what `*/list` returns) -/

/-- `ToolAnnotations` — hints only; "clients MUST consider tool annotations to
be untrusted unless they come from trusted servers". -/
structure ToolAnnotations where
  title : Option String
  readOnlyHint : Option Bool
  destructiveHint : Option Bool
  idempotentHint : Option Bool
  openWorldHint : Option Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

/-- A tool as `tools/list` puts it on the wire. On the SERVER side this is never
written by hand: `Mcp.Tool` computes it, `inputSchema` included, from the
tool's input type. On the CLIENT side it is what was received.

`_meta` is the protocol's optional per-tool channel (the `Tool` object's
`_meta?`): a bounded OBJECT, as `structuredContent` is, because the schema
declares it an object and the stack's `json-unique-names` rule (RFC 7493 §2.3)
leaves a value a first-wins and a last-wins reader would read differently
without an inhabitant. Its budget is **508**, not `structuredContent`'s 509: a
tool object is an element of the `tools` ARRAY, which is itself a member of the
result object, so `_meta` sits three levels below a message's 512 (512 message
→ 511 result → 510 `tools` member → 509 tool object → 508 `_meta`). A
509-level `_meta` would be admitted by the type and then refused by the
`tools/list` field check — a value the type permits that the wire cannot
carry. The field is omitted when `none` (the deriving's `Json.memberOf`), never
written as `null`: a client that sees `"_meta": null` has been told something,
and nothing is known here.

`@[json_name]` takes a string literal (its syntax is a `strLit`), so the wire
name is spelled once here and once in `MetaKey.field`; `ToolDescriptor.lookup_meta`
below is the check that the two agree — it looks the member up by
`MetaKey.field`, so a rename in either place stops the build. -/
structure ToolDescriptor where
  name : String
  title : Option String
  description : Option String
  inputSchema : JsonValue
  outputSchema : Option JsonValue
  annotations : Option ToolAnnotations
  /-- The protocol's `_meta` member. Named `metaObject` because `meta` is a
  Lean keyword and `_meta` does not parse as a field name; `@[json_name "_meta"]`
  gives it the wire name. -/
  metaObject : Option (BoundedObject 508)

attribute [json_name "_meta"] ToolDescriptor.metaObject

-- No `LawfulCodec` (so not `deriving ApiType`): a JSON-valued field has no
-- lawful codec. The codec is derived after the wire name is recorded: the
-- encoder, the decoder, the schema and the conformance proof all read
-- `@[json_name]` (`Json.Derive.fieldWireName`), so they rename together.
deriving instance Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms for ToolDescriptor

namespace ToolDescriptor

/-! ### The `_meta` member on the wire

Stated here, not in `Mcp.Theory`, because the derived member list
(`jsonMembers`) is a procedure this file declares: `Json.Derive`'s auxiliaries
are not exported, so no importer can compute a descriptor's wire form. The two
`memberOf` laws they rest on are general facts about `Json.memberOf` that
formality-json does not state yet (a framework gap, reported): a member written
by `memberOf k a` has the name `k`, and nothing else. -/

private theorem member?_memberOf_ne {α : Type} [Json.EncodeField α] (k k' : String)
    (hk : k' ≠ k) (a : α) : Json.member? (Json.memberOf k a) k' = none := by
  unfold Json.memberOf
  cases Json.encodeField a with
  | none => rfl
  | some v => simp [Json.member?_cons, Json.member?_nil, Ne.symm hk]

private theorem member?_memberOf_self {α : Type} [Json.EncodeField α] (k : String) (a : α) :
    Json.member? (Json.memberOf k a) k = Json.encodeField a := by
  unfold Json.memberOf
  cases Json.encodeField a <;> simp [Json.member?_cons, Json.member?_nil]

/-- **What a descriptor writes under `_meta` is its `metaObject`**: no member
when `none` — never `"_meta": null` — and the object itself when `some`. -/
theorem lookup_meta (d : ToolDescriptor) :
    (Json.encode d).lookup MetaKey.field = d.metaObject.map (·.val) := by
  show (JsonValue.obj (ToolDescriptor.jsonMembers d)).lookup MetaKey.field = _
  rw [JsonValue.lookup_obj]
  change Json.member? (ToolDescriptor.jsonMembers d) MetaKey.field = _
  simp only [MetaKey.field, jsonMembers, List.nil_append, Json.member?_append]
  rw [member?_memberOf_ne "name" "_meta" (by decide) d.name,
    member?_memberOf_ne "title" "_meta" (by decide) d.title,
    member?_memberOf_ne "description" "_meta" (by decide) d.description,
    member?_memberOf_ne "inputSchema" "_meta" (by decide) d.inputSchema,
    member?_memberOf_ne "outputSchema" "_meta" (by decide) d.outputSchema,
    member?_memberOf_ne "annotations" "_meta" (by decide) d.annotations,
    member?_memberOf_self "_meta" d.metaObject]
  simp only [Option.none_or]
  cases d.metaObject with
  | none => rfl
  | some doc => rfl

end ToolDescriptor

structure ResourceDescriptor where
  uri : String
  name : String
  title : Option String
  description : Option String
  mimeType : Option String
  size : Option Nat
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure ResourceTemplateDescriptor where
  uriTemplate : String
  name : String
  title : Option String
  description : Option String
  mimeType : Option String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure PromptArgument where
  name : String
  title : Option String
  description : Option String
  required : Option Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure PromptDescriptor where
  name : String
  title : Option String
  description : Option String
  arguments : Option (List PromptArgument)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure PromptMessage where
  role : Role
  content : ContentBlock
  deriving Repr, BEq

instance : Json.Encode PromptMessage where
  encode m := .obj [("role", Json.encode m.role), ("content", Json.encode m.content)]
instance : Json.Decode PromptMessage where
  decode := Json.decodeObject fun ms => do
    return { role := ← Json.Reader.field "role" ms
             content := ← Json.Reader.field "content" ms }

/-! ## Server capabilities -/

structure ListChanged where
  listChanged : Option Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure ResourcesCapability where
  subscribe : Option Bool
  listChanged : Option Bool
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms, Repr, BEq

structure ServerCapabilities where
  tools : Option ListChanged
  resources : Option ResourcesCapability
  prompts : Option ListChanged
  completions : Option JsonValue
  logging : Option JsonValue
  experimental : Option JsonValue
  extensions : Option JsonValue
  -- No `LawfulCodec` (so not `deriving ApiType`): a JSON-valued field has no lawful codec.
  deriving Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms

/-! ## Results that are not cached -/

/-- `CallToolResult`, minus `resultType` (which the envelope adds).

`structuredContent` is a **bounded object** (`BoundedObject 509`), not a bare
JSON value: the 2026-07-28 schema declares it `{ [key: string]: unknown }`, and
`Option (JsonValue.Bounded 509)` admitted an array or a scalar at the type
level. The bound leaves room for the result object and the JSON-RPC envelope
(509 + the result's level + the envelope = 511 ≤ `defaultMaxDepth`). -/
structure CallToolResult where
  content : List ContentBlock
  structuredContent : Option (BoundedObject 509)
  isError : Bool

instance : Json.Encode CallToolResult where
  encode r := .obj <|
    [("content", Json.encode r.content)]
    ++ Json.memberOf "structuredContent" r.structuredContent
    ++ [("isError", Json.encode r.isError)]

instance : Json.Decode CallToolResult where
  decode := Json.decodeObject fun ms => do
    return { content := ← Json.Reader.field "content" ms
             structuredContent := ← Json.Reader.field "structuredContent" ms
             -- "If not set, this is assumed to be false" -- the spec's own rule,
             -- applied when DECODING a peer's result, not a default we invent.
             -- Set to anything but a boolean, it is refused: `"isError": "true"`
             -- once read as `false`, a failure taken for a result.
             isError := (← Json.Reader.field (α := Option Bool) "isError" ms).getD false }

structure GetPromptResult where
  description : Option String
  messages : List PromptMessage
  deriving Repr, BEq

instance : Json.Encode GetPromptResult where
  encode r := .obj <| Json.memberOf "description" r.description
    ++ [("messages", Json.encode r.messages)]

instance : Json.Decode GetPromptResult where
  decode := Json.decodeObject fun ms => do
    return { description := ← Json.Reader.field "description" ms
             messages := ← Json.Reader.field "messages" ms }

end Mcp
