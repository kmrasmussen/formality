-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Meta
public import JsonSchema2020.Refusal -- `Json.Schema.validate`, the entry point (formerly through `Ndugueo.Schema`)
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Mcp.Mrtr` — Multi Round-Trip Requests

2026-07-28 removed server-initiated requests. When a server needs something
from the client (a form the user fills in, an LLM sample, the client's roots)
it ANSWERS the request with `resultType: "input_required"`, listing what it
needs; the client gathers it and RETRIES the original request — new id, same
params, plus `inputResponses` and an echoed `requestState`.

Three spec rules become types here:

* "Servers MUST include at least one of `inputRequests` or `requestState`"
  (basic/patterns/mrtr, server rule 6) — `InputRequired` has two constructors,
  `ask` (a non-empty request map, optional state) and `defer` (state only). An
  `InputRequired` with neither has no inhabitant.
* "`inputRequests` keys … MUST be unique within the scope of the request"
  (rule 2) — `InputRequests` carries `keys.Nodup` as a field.
* "Servers MAY send `InputRequiredResult` responses on [prompts/get,
  resources/read, tools/call]. Servers MUST NOT send `InputRequiredResult`
  responses on any other client requests." — `Outcome` is the return type of
  exactly those three handler kinds in `Mcp.Server`, and of nothing else.

## Typed elicitation

A form-mode elicitation carries a `requestedSchema` and gets back `content`
that should match it. Written by hand that is the schema-vs-decoder pair this
project exists to refuse, so `Question α` derives the schema from `α` (via
`deriving ApiType`) and decodes the answer with the same `α`'s decoder, behind
the same validation gate the server uses for tool arguments.

The spec restricts form schemas to flat objects of primitives. That restriction
is checked on the DERIVED schema by `Flat.isFlat`, and `Question` carries the
proof that it holds — so a `Question` over a nested type does not compile.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (Bounded)
open Json.Schema (schemaOf)

namespace Mcp

/-! ## The flat-primitive restriction on elicitation schemas -/

namespace Flat

/-- A primitive property schema: string (possibly an enum), number, integer or
boolean — or `Option` of one, which the derive produces as `anyOf [T, null]`
and which `render` flattens back to `T` (an `Option` field is already omitted
from `required`, which is what "optional" means in a form). -/
def primType : Json.Schema.InstanceType → Bool
  | .string | .integer | .number | .boolean => true
  | _ => false

/-- A schema of exactly one primitive type. -/
def primOnly (s : Json.Schema) : Bool :=
  match s.type with
  | [t] => primType t && s.anyOf.isEmpty
  | _ => false

def isPrimitive (s : Json.Schema) : Bool :=
  primOnly s ||
  (s.type.isEmpty &&
    match s.anyOf with
    | [t, n] => primOnly t && n.type == [.null]
    | _ => false)

/-- The whole schema: an object whose every property is primitive. -/
def isFlat (s : Json.Schema) : Bool :=
  s.type == [.object] && s.properties.all (fun p => isPrimitive p.2)

/-- Render one property in the restricted dialect the spec's
`PrimitiveSchemaDefinition` admits: no `anyOf`, no `null`. -/
def renderProp (s : Json.Schema) : JsonValue :=
  let base := match s.anyOf with
    | t :: _ => t
    | [] => s
  .obj <|
    [("type", .str ((base.type.head?.map (·.name)).getD "string"))]
    ++ (match base.enum with
        | some vs => [("enum", .arr vs)] | none => [])
    ++ (match s.description with
        | some d => [("description", .str d)] | none => [])

/-- The `requestedSchema` object. -/
def render (s : Json.Schema) : JsonValue :=
  let props := s.properties.map (fun (k, v) => (k, renderProp v))
  .obj
    [("type", .str "object"), ("properties", .obj props),
     ("required", Json.encode s.required)]

end Flat

/-! ## What a server can ask for -/

/-- One entry of `inputRequests`. `sampling` and `listRoots` are deprecated by
2026-07-28 (SEP-2577) but still part of the protocol; their params are carried
as JSON because this package implements neither side of them. -/
inductive InputRequest where
  | elicitForm (message : String) (requestedSchema : JsonValue)
  | elicitUrl (message : String) (url : String)
  | sampling (params : JsonValue)
  | listRoots

namespace InputRequest

/-- Does the client's declaration for THIS request cover this input request?
(mrtr server rule 7: "Servers MUST NOT send an `inputRequests` that the client
has not declared support for in its capabilities"; elicitation: "Servers MUST
NOT send elicitation requests with modes that are not supported".) -/
def coveredBy (c : ClientCapabilities) : InputRequest → Bool
  | .elicitForm .. => c.elicitForm
  | .elicitUrl .. => c.elicitUrl
  | .sampling _ => c.hasSampling
  | .listRoots => c.hasRoots

/-- The capability this request needs, as it appears in
`MissingRequiredClientCapabilityError.data.requiredCapabilities`. -/
def needs : InputRequest → ClientCapabilities
  | .elicitForm .. => { ClientCapabilities.none with
      elicitation := some { form := some (Bounded.obj []), url := none } }
  | .elicitUrl .. => { ClientCapabilities.none with
      elicitation := some { form := none, url := some (Bounded.obj []) } }
  | .sampling _ => { ClientCapabilities.none with
      sampling := some { context := none, tools := none } }
  | .listRoots => { ClientCapabilities.none with roots := some (Bounded.obj []) }

instance : Json.Encode InputRequest where
  encode
    | .elicitForm m s => .obj [("method", .str "elicitation/create"),
        ("params", .obj [("mode", .str "form"), ("message", .str m), ("requestedSchema", s)])]
    | .elicitUrl m u => .obj [("method", .str "elicitation/create"),
        ("params", .obj [("mode", .str "url"), ("message", .str m), ("url", .str u)])]
    | .sampling p => .obj [("method", .str "sampling/createMessage"), ("params", p)]
    | .listRoots => .obj [("method", .str "roots/list")]

/-- Decode (client side). A missing `mode` means form mode — the spec's own
backwards-compatibility rule ("Clients MUST treat requests without a `mode`
field as form mode"), not a default this package chose. -/
instance : Json.Decode InputRequest where
  decode := Json.decodeObject fun ms => do
    let field {α : Type} [Json.DecodeField α] (k : String) : Except Json.DecodeError α :=
      Json.Reader.field k ms
    let refuse {β : Type} (k why : String) : Except Json.DecodeError β :=
      throw ((Json.DecodeError.here (.other why)).within (.member k))
    match ← field (α := String) "method" with
    | "elicitation/create" =>
        let elicit : Json.Reader InputRequest := fun ps => do
          let pfield {α : Type} [Json.DecodeField α] (k : String) : Except Json.DecodeError α :=
            Json.Reader.field k ps
          let msg ← pfield (α := String) "message"
          match ← pfield (α := Option String) "mode" with
          | none | some "form" => return .elicitForm msg (← pfield "requestedSchema")
          | some "url" => return .elicitUrl msg (← pfield "url")
          | some other =>
            throw ((Json.DecodeError.here (.other s!"unknown elicitation mode {other}")).within
              (.member "mode"))
        match Json.member? ms "params" with
        | none => throw ((Json.DecodeError.here .missing).within (.member "params"))
        | some p => (Json.decodeObject elicit p).mapError (·.within (.member "params"))
    | "sampling/createMessage" => return .sampling (← field "params")
    | "roots/list" => return .listRoots
    | other => refuse "method" s!"unknown input request method {other}"

end InputRequest

/-- A non-empty map of uniquely-keyed input requests. -/
structure InputRequests where
  entries : List (String × InputRequest)
  nonempty : entries ≠ []
  keysUnique : (entries.map Prod.fst).Nodup

def InputRequests.single (key : String) (r : InputRequest) : InputRequests :=
  ⟨[(key, r)], by simp, by simp⟩

/-- The interim result. See the module docstring for why there are exactly two
constructors. `requestState` is an opaque string the client MUST echo
unmodified; see `RequestState` in `Mcp.Server` for what the server must do
before trusting it. -/
inductive InputRequired where
  | ask (requests : InputRequests) (requestState : Option String)
  | defer (requestState : String)

namespace InputRequired

def requests : InputRequired → List (String × InputRequest)
  | .ask rs _ => rs.entries
  | .defer _ => []

def requestState : InputRequired → Option String
  | .ask _ s => s
  | .defer s => some s

end InputRequired

/-- What a handler of an MRTR-capable method returns. Only `tools/call`,
`prompts/get` and `resources/read` handlers have this type. -/
inductive Outcome (α : Type) where
  | complete (a : α)
  | inputRequired (ir : InputRequired)

/-! ## The client's answers -/

/-- `inputResponses` as received: key → raw response. Raw because a response's
shape depends on which request it answers, which only the asking code knows. -/
structure InputResponses where
  entries : List (String × JsonValue)

def InputResponses.empty : InputResponses := ⟨[]⟩

/-- Read `inputResponses`. An object naming a key twice is refused: which of
two answers to one question the asking code would read is exactly the
ambiguity formality-json's `json-unique-names` refuses. -/
def InputResponses.decode : Option JsonValue → Except String InputResponses
  | none => .ok .empty
  | some (.obj kvs) =>
    match Parse.firstRepeated (Json.names kvs) with
    | some k => .error s!"inputResponses names the key {k} more than once"
    | none => .ok ⟨kvs⟩
  | some _ => .error "inputResponses must be an object"

def InputResponses.get? (r : InputResponses) (k : String) : Option JsonValue :=
  Json.member? r.entries k

/-- A user's answer to a form. -/
inductive Answer (α : Type) where
  | accept (value : α)
  | decline
  | cancel

/-- An elicitation's answer as the client sends it (`ElicitResult`, minus
`_meta`): the user's `action` and, for `accept`, the form's `content`. -/
structure ElicitResponse where
  action : String
  content : Option JsonValue
  deriving Json.Decode

/-! ## Questions: one typed elicitation, asked and answered through one value -/

/-- A form-mode elicitation over `α`. The key, the schema and the decoder all
come from this one value: `ask` produces the request, `answer?` reads the
response to the same key with `α`'s decoder. -/
structure Question (α : Type) [Json.Decode α] [Json.Schema.HasSchema α] where
  key : String
  message : String
  /-- The derived schema is a flat object of primitives — checked by `decide`
  at the definition site, so a nested `α` is a compile error. -/
  flat : Flat.isFlat (schemaOf α) = true

namespace Question

variable {α : Type} [Json.Decode α] [Json.Schema.HasSchema α]

def request (q : Question α) : InputRequest :=
  .elicitForm q.message (Flat.render (schemaOf α))

/-- Read this question's answer from a retry's `inputResponses`.

`none`: not answered (first round, or the client dropped it — the spec says
the server SHOULD then ask again rather than fail). An accepted answer whose
content fails the derived schema, or the decoder, is an error: the content is
attacker-controlled input like any other argument. -/
def answer? (q : Question α) (rs : InputResponses) : Except String (Option (Answer α)) := do
  let some r := rs.get? q.key | return none
  let resp ← (Json.decode (α := ElicitResponse) r).mapError toString
  match resp.action with
  | "decline" => return some .decline
  | "cancel" => return some .cancel
  | "accept" =>
      let some content := resp.content | throw "an accepted elicitation carries no content"
      match Json.Schema.validate (schemaOf α) content with
      | .error e => throw s!"elicitation content fails its schema: {e}"
      | .ok () => return some (.accept (← (Json.decode content).mapError toString))
  | other => throw s!"unknown elicitation action {other}"

end Question

end Mcp
