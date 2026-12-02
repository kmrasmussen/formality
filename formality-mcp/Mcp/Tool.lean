-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Mrtr
public import Mcp.Error
public import Mcp.Types
-- `Direction.publish` (the publication rule): formality-api-compat's, below
-- any web framework.
public import ApiCompat.Translate
-- `Effects.Doc`, the effects document a tool publishes under
-- `_meta["formality/effects"]`: the one document Ndugueo's
-- `x-formality-effects` publishes too.
public import EffectsDoc.Doc
public import Effects.Tool
public import Effects.ToolSpec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u w

/-!
# `Mcp.Tool` — tools, resources and prompts whose wire descriptions are derived

## The headline: a tool has no `inputSchema` field

A tool's `inputSchema` (what `tools/list` tells the client) and its argument
decoder (what `tools/call` runs) are two descriptions of one thing. In every
hand-written MCP server they are two independent facts that merely happen to
agree. `Tool` below has no field in which to write the schema: the descriptor
computes it from the input type `In`, and the decoder validates against *that
same value* before decoding with `In`'s derived decoder (formality-json). They
cannot disagree because there is only one of them.

`Mcp.Theory` states the consequences: the advertised schema is the validated
schema (`advertised_eq_validated`), and an argument object the decoder accepts
has passed that schema (`decodeArgs_validated`).

What is NOT proved — and is said so there — is the converse: that every JSON
value the schema accepts, the derived decoder also accepts. formality-json
proves the derived decoder inverts the derived encoder, and
formality-json-schema that the encoder's output conforms (`Conforms`); the
converse ("schema-valid ⇒ decodes") is stated by neither.

## The same move, three more times

* **Output.** A structured tool's `outputSchema` is derived from `Out`, and the
  dispatcher refuses to emit `structuredContent` that fails it (`Mcp.Server`).
  It is published OPEN (no object refuses an undeclared key, the publication
  rule) while the dispatcher validates against the closed schema, so the server is
  strict in what it sends and a later release may add a result field without
  breaking a client that validates against the list it cached.
* **Prompts.** A prompt's `arguments` list (names, which are required) is
  derived from its argument type, and `prompts/get` decodes with that type.
* **Elicitation.** `Question α` in `Mcp.Mrtr`.
-/

open Rfc8259 (JsonValue)
open Rfc8259.JsonValue (Bounded BoundedObject)
open Json.Schema (schemaOf)

namespace Mcp

/-! ## Names -/

/-- The spec's tool-name grammar: 1–128 characters from `A-Z a-z 0-9 _ - .`.
It is a SHOULD in the spec; here it is a MUST, because the name is also the
dispatch key and a space or comma in it is a bug waiting for a client that
splits on them. -/
def ToolName.validChars (cs : List Char) : Bool :=
  1 ≤ cs.length && cs.length ≤ 128 &&
  cs.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.')

/-- A tool name carrying the proof that it is valid — `by decide` at the
definition site, so an invalid literal is a compile error. -/
structure ToolName where
  val : String
  valid : ToolName.validChars val.toList = true

/-! ## The per-call context a handler sees -/

/-- What every MRTR-capable handler receives besides its typed input.

`state` is **already verified** — or absent. The dispatcher opens the sealed
`requestState` before the handler runs and refuses the request if it fails, so
a handler cannot be handed attacker-controlled state, and there is no field
holding the raw string for it to misuse. (mrtr server rule 4: "servers MUST
treat `requestState` as an attacker-controlled input … MUST reject state that
fails verification".) -/
structure Call (m : Type → Type u) where
  requestMeta : RequestMeta
  inputResponses : InputResponses
  state : Option String
  /-- Report progress on THIS request. The dispatcher builds it: when the
  request carried `_meta.progressToken` it emits `notifications/progress`
  tagged with that token, and otherwise it does nothing — so a handler cannot
  send progress for a request that did not ask, nor name another request's
  token ("Progress notifications MUST only reference tokens that were provided
  in an active request"). Values are `Nat`; the spec allows any number. -/
  progress : (progress : Nat) → (total : Option Nat) → (message : Option String) → m Unit
  /-- **Report a log message on THIS request** (`notifications/message`, the
  specification's logging page). The dispatcher builds it (`Mcp.mkCall`):
  nothing is sent unless the request carried `_meta.logLevel` **and** the
  message is at or above the level it asked for **and** the server declares
  the `logging` capability **and** the request is still wanted. So a handler
  cannot send a message a client did not ask for, and the message goes on this
  request's stream — the `Scope` `mkCall` closes over — and on no other
  (`Mcp.Log`; the request-scoped rule is catalogued as `log/request-scoped`).
  `logger` is the optional channel name ("use consistent logger names");
  `data` is any JSON value. -/
  log : (level : LoggingLevel) → (logger : Option String) → (data : JsonValue.Bounded 510) → m Unit :=
    by exact fun _ _ _ => pure ()
  /-- **Has THIS request been cancelled?** (MCP cancellation; on Streamable
  HTTP, "Closing the SSE response stream MUST be treated by the server as
  cancellation of that request".) The dispatcher builds it from the request's
  transport (`Mcp.Scope.cancelled`), and once it has answered `true`,
  `progress` sends nothing (`Mcp.Cancel.mkCall_cancelled_silent`).

  A handler observes it at its **effect boundary**: before it commits
  something the caller would otherwise be charged for — a write, a call to a
  third party, the next unit of a long computation. What the handler returns
  after a cancellation is never sent (the request's stream is closed), so the
  return value is its own business; what matters is that the work stops.

  The default — never cancelled — is for a `Call` built by hand, as theorem
  fixtures do; the dispatcher's `mkCall` always supplies the transport's. -/
  cancelled : m Bool := by exact pure false

/-! ## What a tool returns -/

/-! ## What a tool needs of its types

Exactly the neutral classes of formality-json and formality-json-schema, and no
more: a tool's **arguments** are decoded and described
(`Json.Decode`, `Json.Schema.HasSchema`); its **structured result** is encoded
and described (`Json.Encode`, `Json.Schema.HasSchema`). A type is each by
`deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema,
Json.Schema.Conforms` (`Mcp.Derive`), or by Ndugueo's `deriving ApiType`,
whose classes these are built from — the instances below make an `ApiType` a
`ToolInput` and a `ToolOutput` without MCP naming Ndugueo. -/

/-- What a tool's arguments type must be: decoded from the wire and described
by a schema. -/
class ToolInput (α : Type) extends Json.Decode α, Json.Schema.HasSchema α

instance (priority := low) {α : Type} [Json.Decode α] [Json.Schema.HasSchema α] : ToolInput α := {}

/-- What a tool's structured result type must be: encoded to the wire and
described by a schema. -/
class ToolOutput (α : Type) extends Json.Encode α, Json.Schema.HasSchema α

instance (priority := low) {α : Type} [Json.Encode α] [Json.Schema.HasSchema α] : ToolOutput α := {}

/-- Whether a tool declares structured output, and if so of which type.

A structured result's depth can be the OUTPUT TYPE's, when the type carries
`Json.EncodeDepth`: `structuredDepth` is that form, and `Server.Tool.render`
then builds the `structuredContent` value from the proof with no depth check at
run time. `structured` is the general form — the type's depth is not in a type
(the app's `Out` may nest values whose encoders do not state a bound) — and
`render` discharges it with `BoundedObject.check?` at the render boundary, the
named run-time refinement `Rfc8259.JsonValue.Bounded` documents. Both are
`Returns` values a tool can declare; only the first removes the check. -/
inductive Returns where
  /-- Unstructured: `content` blocks only, no `outputSchema`. -/
  | content
  /-- Structured, depth checked at render (the app's type carries no bound). -/
  | structured (Out : Type) (api : ToolOutput Out)
  /-- Structured with the type's `EncodeDepth`: the depth obligation is spent
  where the value is built, not at render. -/
  | structuredDepth (Out : Type) (api : ToolOutput Out) (d : Nat) (enc : Json.Encode Out)
      (bound : ∀ v : Out, (@Json.encode Out enc v).depth ≤ d) (fits : d ≤ 509)

/-- **A structured result whose type carries its depth** — how a tool declares
one when `Out` has `Json.EncodeDepth`. The `d` is the instance's (search
computes it from the type), so `fits` is a `decide` on a numeral; a type nested
past 509 has no such declaration. -/
def Returns.bounded (Out : Type) (api : ToolOutput Out) {d : Nat} [enc : Json.Encode Out]
    [ed : Json.EncodeDepth Out d] (fits : d ≤ 509 := by decide) : Returns :=
  .structuredDepth Out api d enc (fun v => ed.depth_le v) fits

/-- The value a successful call produces, by declaration. -/
def Returns.Value : Returns → Type
  | .content => List ContentBlock
  | .structured Out _ => Out
  | .structuredDepth Out _ _ _ _ _ => Out

/-- A tool's reply. `failed` is a **tool execution error** — reported in the
result with `isError: true`, "so the LLM can see that an error occurred and
self-correct" — as opposed to a protocol error, which the dispatcher raises
for an unknown tool or arguments that fail the input schema. -/
inductive ToolReply (r : Returns) where
  | ok (value : r.Value)
  | failed (content : List ContentBlock)
  /-- The caller's authorization does not cover this call — a protocol-level
  refusal (HTTP 403/401 with a challenge), not a tool execution error the model
  should "self-correct" from. Produced by authorization layers (`McpAuthz`). -/
  | refused (r : AuthzRefusal)
  /-- The server could not complete the call (its own fault: storage, a
  transaction that would not commit). `-32603`, HTTP 500. -/
  | internal (why : String)

/-! ## Tools -/

/-! ## The published effects document -/

/-- **The `_meta` object a tool's effects document is published as**:
`{ "formality/effects": doc }`, and nothing else. The depth is the document's
(`Effects.Doc.depth_toJson`, seven levels), so `_meta`'s bound (508) is met by
a proof and nothing is checked at run time; one member, so its names are
distinct. Its value IS `{"formality/effects": doc.toJson}` (`effectsMeta_val`,
`rfl`). -/
def effectsMeta (d : Effects.Doc) : BoundedObject 508 :=
  BoundedObject.ofMembers [(MetaKey.effects, Bounded.weaken (by decide) d.toBounded)]
    (by simp)

theorem effectsMeta_val (d : Effects.Doc) :
    (effectsMeta d).val = .obj [(MetaKey.effects, d.toJson)] := rfl

/-! ## What a body sees of a call -/

/-- The PURE part of a `Call`: what the request carried. Not the callbacks
(`progress`, `log`, `cancelled`), which are effects in the server's monad — a
body that could call them could do something its footprint does not say. -/
structure CallView where
  requestMeta : RequestMeta
  inputResponses : InputResponses
  state : Option String

/-- Forget the callbacks. -/
def Call.view {m : Type → Type u} (c : Call m) : CallView :=
  { requestMeta := c.requestMeta, inputResponses := c.inputResponses, state := c.state }

/-! ## The certificate a published effects document is -/

/-- **A published effects document, certified for `handler`**: the document of
the footprint of a `Program` body that `handler` IS (interpreted, or weakened
into a wider footprint). Indexed by the handler, so a certificate cannot be
moved onto a different handler (`{ t with handler := … }` no longer
type-checks with `t.effects`); its constructor is private, so it is minted only
by `Published.ofSpec`, `ofSpecWeaken` and `ofSpecAround` below (`#mints` pins that). -/
structure Tool.Published {m : Type → Type u} {In : Type} {r : Returns}
    (handler : In → Call m → m (Outcome (ToolReply r))) where
  private mk ::
  /-- The document the listing publishes. -/
  doc : Effects.Doc
  /-- The annotations the same footprint proves (`footprintAnnotations`): what
  the annotation census compares a tool's listed annotations with. -/
  annotations : ToolAnnotations

/-- **The annotations a footprint proves, and none it does not** —
`Effects.Footprint.hints` in MCP's spelling. `readOnlyHint` is `NoMutate`,
decided; `openWorldHint` is "some kind reaches outside". The other two are
derived from read-only only: a read-only tool is not destructive and is
idempotent; otherwise they are omitted, which the specification reads as the
conservative `destructive = true`, `idempotent = false`. -/
def footprintAnnotations (C : Effects.Classified.{w}) (ε : Effects.Footprint C.sig.Kind) :
    ToolAnnotations :=
  let ro := (Effects.Footprint.hints C ε).readOnly
  { title := none
    readOnlyHint := some ro
    openWorldHint := some (Effects.Footprint.hints C ε).openWorld
    destructiveHint := if ro then some false else none
    idempotentHint := if ro then some true else none }

/-- **The postcondition a listing publishes** (decisions/0002 §6): the footprint
AND the specification's postcondition, in normal form, each atom once. Both hold
of a served tool (its body is typed by the footprint, and its specification is
proved of it), so their conjunction does. -/
def certifiedPost (C : Effects.Classified.{w}) (ε : Effects.Footprint C.sig.Kind)
    (post : Effects.Mandate.Fragment C.sig.Kind) : Effects.Mandate.Fragment C.sig.Kind :=
  Effects.Mandate.Fragment.ofAtoms (Effects.Mandate.Fragment.and (.only ε) post).normal.eraseDups

/-- **The document a certificate publishes**: the footprint named and classified
by `C`, and the certified postcondition, its kinds named by `C`. -/
def certifiedDoc (C : Effects.Classified.{w}) (ε : Effects.Footprint C.sig.Kind)
    (post : Effects.Mandate.Fragment C.sig.Kind) : Effects.Doc :=
  { Effects.Doc.ofFootprint C ε with post := some ((certifiedPost C ε post).map C.name) }

/-- A tool over a monad `m`. `In` is the argument type; everything the client is
told about the arguments is computed from it. -/
structure Tool (m : Type → Type u) where
  In : Type
  [api : ToolInput In]
  returns : Returns
  name : ToolName
  title : Option String
  description : Option String
  annotations : Option ToolAnnotations
  /-- "Tool arguments are always JSON objects, so `type: object` is required at
  the root." Discharged by `rfl` on the derived schema; a tool whose input type
  is, say, `String` does not compile. -/
  objectInput : (schemaOf In).type = [.object]
  handler : In → Call m → m (Outcome (ToolReply returns))
  /-- **The effects document the listing publishes** under
  `_meta["formality/effects"]`, as a certificate for THIS handler, or `none` —
  nothing is said when nothing is known. Not a claim: a plain `Tool` cannot
  build a `Published` (private constructor), so only a handler built from a
  specified `Program` body (`Mcp.EffectTool.compile`/`toProgram`,
  `Mcp.MandatedTools.compileOne`) carries one. The document is true of the
  world relative to a well-classified host and, for a mandated tool, a ledger
  from a pinned mint (`Tool.Published.ofSpecAround`). -/
  effects : Option (Tool.Published handler) := none

namespace Tool

variable {m : Type → Type u}

/-- THE input schema. Used by both `descriptor` and `decodeArgs` — that sharing
is the whole design. -/
def inputSchema (t : Tool m) : Json.Schema :=
  @schemaOf t.In t.api.toHasSchema

def outputSchema? (t : Tool m) : Option Json.Schema :=
  match t.returns with
  | .content => none
  | .structured Out api => some (@schemaOf Out api.toHasSchema)
  | .structuredDepth Out api _ _ _ _ => some (@schemaOf Out api.toHasSchema)

/-- What `tools/list` says about this tool. The arguments' schema is published
as a REQUEST's (closed: the server refuses an argument it does not declare)
and the result's as a RESPONSE's (open: a later release may add a field
without breaking a client that validates against the schema it cached) —
the publication rule, `ApiCompat.Direction.publish`. -/
def descriptor (t : Tool m) : ToolDescriptor :=
  { name := t.name.val
    title := t.title
    description := t.description
    inputSchema := ApiCompat.Direction.request.publish t.inputSchema
    outputSchema := t.outputSchema?.map ApiCompat.Direction.response.publish
    annotations := t.annotations
    -- A tool that publishes no effects document says nothing
    -- (`Mcp.Theory.descriptor_meta_none`): an empty channel here would be a claim.
    metaObject := t.effects.map fun p => effectsMeta p.doc }

/-- Decode a call's `arguments`: validate against `inputSchema`, then decode.

Absent `arguments` is decoded as `{}`: the field is optional in
`CallToolRequestParams` and a call with no arguments is a call with an empty
argument object — whether that is acceptable is then the schema's decision
(a tool with a required argument refuses it), not this function's.

The arguments are validated against the schema `tools/list` publishes, and
nothing else: until then an `@[open_world]` input was validated
against a copy with its `properties` stripped, so a modelled argument of the
wrong type passed the schema and was refused by the decoder. -/
def decodeArgs (t : Tool m) (args : Option JsonValue) : Except String t.In :=
  let j := args.getD (.obj [])
  match Json.Schema.validate t.inputSchema j with
  | .error e => .error s!"arguments fail the input schema: {e}"
  | .ok () => match @Json.decode t.In t.api.toDecode j with
    | .ok a => .ok a
    | .error e => .error (toString e)

end Tool

/-! ## Resources -/

/-- A static resource. Its URI is its dispatch key; `resources/read` on any
other URI is `-32602` (2026-07-28 changed resource-not-found from `-32002`). -/
structure Resource (m : Type → Type u) where
  descriptor : ResourceDescriptor
  /-- Required: `resources/read` results are cacheable and MUST carry hints. -/
  cache : CacheHint
  read : Call m → m (Outcome (List ResourceContents))

/-! ## Resource templates (RFC 6570, level 1) -/

/-- A URI template, parsed: literal runs and `{name}` variables. Level 1 of
RFC 6570 only — simple string expansion, no operators — which is what MCP's
examples use. A template with any other expression does not parse. -/
inductive TemplatePart where
  | lit (s : List Char)
  | var (name : String)
  deriving Repr, BEq, DecidableEq

namespace UriTemplate

/-- Parse a level-1 template. Adjacent variables (`{a}{b}`) are refused: with
no literal between them, matching is ambiguous. -/
def parse (t : String) : Option (List TemplatePart) :=
  go (t.length + 1) t.toList [] []
where
  /-- Fuel-bounded (each step consumes at least one character), so the
  definition is structural and `decide` can evaluate a concrete template. -/
  go : Nat → List Char → List Char → List TemplatePart → Option (List TemplatePart)
    | 0, _, _, _ => none
    | _ + 1, [], acc, out => some (out ++ (if acc.isEmpty then [] else [.lit acc]))
    | f + 1, '{' :: rest, acc, out =>
      let name := rest.takeWhile (· != '}')
      let after := rest.drop (name.length + 1)
      if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_') ||
         rest.length == name.length then none
      else
        let out' := out ++ (if acc.isEmpty then [] else [.lit acc])
        match out'.getLast? with
        | some (.var _) => none
        | _ => go f after [] (out' ++ [.var (String.ofList name)])
    | _ + 1, '}' :: _, _, _ => none
    | f + 1, c :: rest, acc, out => go f rest (acc ++ [c]) out

/-- Match a URI against parsed parts. A variable matches a non-empty run
without `/`, up to the next literal; values are taken verbatim (no
percent-decoding — a value is compared, not interpreted). -/
def «match» : List TemplatePart → List Char → Option (List (String × String))
  | [], [] => some []
  | [], _ => none
  | .lit l :: ps, cs =>
      if cs.take l.length == l then «match» ps (cs.drop l.length) else none
  | .var n :: ps, cs =>
      let stop : Char → Bool := match ps with
        | .lit (c :: _) :: _ => fun x => x == c || x == '/'
        | _ => fun x => x == '/'
      let v := cs.takeWhile (fun x => !stop x)
      if v.isEmpty then none
      else («match» ps (cs.drop v.length)).map ((n, String.ofList v) :: ·)
  termination_by ps => ps.length

end UriTemplate

/-- A templated resource. `parts` is the template, already parsed, so a
malformed template is refused where it is written (`by decide` on `parsed`). -/
structure ResourceTemplate (m : Type → Type u) where
  descriptor : ResourceTemplateDescriptor
  parts : List TemplatePart
  parsed : UriTemplate.parse descriptor.uriTemplate = some parts
  cache : CacheHint
  read : (uri : String) → (vars : List (String × String)) → Call m → m (Outcome (List ResourceContents))

/-! ## Completion (server/utilities/completion) -/

/-- Argument completion. Given the reference (`ref/prompt` or
`ref/resource`, as received), the argument name and the partial value,
suggest values. The dispatcher caps the list at the spec's 100 and sets
`hasMore` when it had to cut. -/
structure Completions (m : Type → Type u) where
  complete : (ref : JsonValue) → (argument : String) → (value : String) → m (List String)

/-! ## Prompts -/

namespace PromptArgs

/-- Every property of a prompt's argument type must be a string (or optional
string): on the wire `arguments` is `{ [key]: string }`. -/
def stringProp (s : Json.Schema) : Bool :=
  (s.type == [.string] && s.anyOf.isEmpty) ||
  (s.type.isEmpty &&
    match s.anyOf with
    | [t, n] => t.type == [.string] && t.anyOf.isEmpty && n.type == [.null]
    | _ => false)

def allStrings (s : Json.Schema) : Bool :=
  s.type == [.object] && s.properties.all (fun p => stringProp p.2)

/-- The `arguments` list `prompts/list` advertises, derived from the schema. -/
def describe (s : Json.Schema) : List PromptArgument :=
  s.properties.map fun (k, v) =>
    { name := k, title := none, description := v.description
      required := some (s.required.contains k) }

end PromptArgs

/-- A prompt whose argument list is derived from `Args`. -/
structure Prompt (m : Type → Type u) where
  Args : Type
  [api : ToolInput Args]
  name : String
  title : Option String
  description : Option String
  stringArgs : PromptArgs.allStrings (schemaOf Args) = true
  get : Args → Call m → m (Outcome GetPromptResult)

namespace Prompt

variable {m : Type → Type u}

def argsSchema (p : Prompt m) : Json.Schema :=
  @schemaOf p.Args p.api.toHasSchema

def descriptor (p : Prompt m) : PromptDescriptor :=
  { name := p.name, title := p.title, description := p.description
    arguments := some (PromptArgs.describe p.argsSchema) }

/-- "Missing required arguments: `-32602`" — enforced by the derived schema. -/
def decodeArgs (p : Prompt m) (args : Option JsonValue) : Except String p.Args :=
  let j := args.getD (.obj [])
  match Json.Schema.validate p.argsSchema j with
  | .error e => .error s!"prompt arguments fail their schema: {e}"
  | .ok () => match @Json.decode p.Args p.api.toDecode j with
    | .ok a => .ok a
    | .error e => .error (toString e)

end Prompt

/-! ## Minting a certificate: only from a program body -/

namespace Tool.Published

/-- **The certificate of a served, specified body**: the handler checks the
specification's precondition (a refused input answers `refusal` and runs
nothing) and otherwise interprets `body` with the host `h`. The body is typed by
`ε` and proved to meet `spec` (`holds`), so the document — the footprint and
the certified postcondition — is true of every call. Not exposed: it applies
the private constructor. -/
@[no_expose] def ofSpec {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (_holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    Published (m := m) (fun i c =>
      if decide (spec.pre i) then (body i c.view).interp h else pure (.complete refusal)) :=
  ⟨certifiedDoc C ε spec.post, footprintAnnotations C ε⟩

theorem ofSpec_doc {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    (ofSpec h spec body holds refusal).doc = certifiedDoc C ε spec.post := by
  unfold ofSpec; rfl

theorem ofSpec_annotations {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (h : (o : C.sig.Op) → m (C.sig.Ret o)) (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    (ofSpec h spec body holds refusal).annotations = footprintAnnotations C ε := by
  unfold ofSpec; rfl

/-- **The certificate of a specified body weakened into a server-wide
footprint `ε'`**: the document is the BODY's footprint `ε`, not `ε'` — a client
is told what this tool may do, not what its neighbours may. -/
@[no_expose] def ofSpecWeaken {C : Effects.Classified.{w}}
    {ε ε' : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (hs : Effects.Footprint.Subsumes ε ε') (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (_holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    Published (m := Effects.Program C.sig ε') (fun i c =>
      if decide (spec.pre i) then (body i c.view).weaken hs else pure (.complete refusal)) :=
  ⟨certifiedDoc C ε spec.post, footprintAnnotations C ε⟩

theorem ofSpecWeaken_doc {C : Effects.Classified.{w}}
    {ε ε' : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (hs : Effects.Footprint.Subsumes ε ε') (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    (ofSpecWeaken hs spec body holds refusal).doc = certifiedDoc C ε spec.post := by
  unfold ofSpecWeaken; rfl

theorem ofSpecWeaken_annotations {C : Effects.Classified.{w}}
    {ε ε' : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (hs : Effects.Footprint.Subsumes ε ε') (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r) :
    (ofSpecWeaken hs spec body holds refusal).annotations = footprintAnnotations C ε := by
  unfold ofSpecWeaken; rfl

/-- **The certificate of a specified body served inside a server's own
bookkeeping** (`around`): the handler is `around` given the guarded,
interpreted body as a function of the host it runs under. `around` may do
SERVER-INTERNAL work before and after — `Mcp.Mandated` reads and records the
caller's run in its ledger and refuses outside the mandate — and the document
still describes every operation of the tool's signature the call performs, for
any host `around` passes: the body is typed by `ε`. What this does NOT certify:
that `around`'s own effects are only bookkeeping. That is why it has a name of
its own, and its uses are pinned (`#uses` in `McpGuards`): its one use,
`MandatedTools.compileOne`, passes an `around` built from a `Ledger`, whose
constructor is private and whose mints are pinned (`#mints Mcp.Ledger`). So the
document is true **relative to a well-classified host and a ledger from a
pinned mint** — not of every handler that carries it. The `#uses` pin sees only
the packages `McpGuards` imports; an app package calling `ofSpecAround` directly
is outside it (proof audit 2026-11-29, A4). -/
@[no_expose] def ofSpecAround {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (_holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r)
    (around : In → Call m →
      (((o : C.sig.Op) → m (C.sig.Ret o)) → m (Outcome (ToolReply r))) → m (Outcome (ToolReply r))) :
    Published (m := m) (fun i c => around i c fun h =>
      if decide (spec.pre i) then (body i c.view).interp h else pure (.complete refusal)) :=
  ⟨certifiedDoc C ε spec.post, footprintAnnotations C ε⟩

theorem ofSpecAround_doc {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r)
    (around : In → Call m →
      (((o : C.sig.Op) → m (C.sig.Ret o)) → m (Outcome (ToolReply r))) → m (Outcome (ToolReply r))) :
    (ofSpecAround spec body holds refusal around).doc = certifiedDoc C ε spec.post := by
  unfold ofSpecAround; rfl

theorem ofSpecAround_annotations {m : Type → Type u} [Monad m] {C : Effects.Classified.{w}}
    {ε : Effects.Footprint C.sig.Kind} {In : Type} {r : Returns}
    (spec : Effects.ToolSpec C.sig In)
    (body : In → CallView → Effects.Program C.sig ε (Outcome (ToolReply r)))
    (holds : ∀ v, spec.Holds (fun i => body i v)) (refusal : ToolReply r)
    (around : In → Call m →
      (((o : C.sig.Op) → m (C.sig.Ret o)) → m (Outcome (ToolReply r))) → m (Outcome (ToolReply r))) :
    (ofSpecAround spec body holds refusal around).annotations = footprintAnnotations C ε := by
  unfold ofSpecAround; rfl

end Tool.Published

end Mcp
