-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.State
public import Mcp.Tool
public import Oauth.Rfc.Rfc9470
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `Mcp.Server` — the dispatcher, as a function of the request alone

2026-07-28's central change is that MCP is **stateless**: "all the information
needed to process a request is contained in the request itself", and "Servers
MUST NOT rely on prior requests over the same connection to establish context
(e.g., capabilities, protocol version, client identity)."

So the dispatcher here is

```
serve : Server m → (now : Nat) → (fresh : Crypto.Aead.Nonce) → Request → m Reply
```

— the server's *definition*, the clock, a fresh nonce, and this one request. There is no
connection, no session and no mutable state in the signature, so there is
nowhere for a capability seen on an earlier request to be remembered. That is
the type doing the work; `Mcp.Theory` adds the `Formality.Spec` that shows the
property has teeth, by exhibiting the plausible server that caches capabilities
and proving it violates the property.

`now` is a parameter for the same reason `formality-crypto`'s `verifyTokenAt`
takes one: sealed `requestState` expires, and a dispatcher that read the clock
itself could not be reasoned about. `fresh` is a parameter for the same reason:
sealing `requestState` is AEAD encryption, which needs a never-repeated nonce,
and a dispatcher that drew randomness itself would no longer be a function. The
IO edges draw one per request (`Crypto.Aead.Nonce.fresh`, the only source of
the type); a reply seals at most one state, so that is one nonce per sealing.

## The shape of a dispatch, and where each rule lives

1. `gate` — pure. Legacy `initialize` → `-32601`; `params` naming a member
   twice anywhere → `-32602`; missing/ill-typed `_meta` → `-32602`;
   unsupported version → `-32022`; unknown method → `-32601`; a method
   behind a capability this server does not have → `-32601`.
2. `route` — per method. Decodes the method's params with derived decoders,
   opens sealed state, runs the handler.
3. `finish` — the ONLY producer of an `input_required` body, and the place mrtr
   rule 7 is enforced: an input request the client did not declare a capability
   for becomes `-32021` with `data.requiredCapabilities`.
4. `serve` attaches the request's id. Nothing below it sees an id, so nothing
   below it can attach the wrong one.
-/

open Rfc8259 (JsonValue)
open Rfc8259 (jsonText)
open Rfc8259.JsonValue (Bounded)

namespace Mcp

/-! ## Server definition -/

structure ToolSet (m : Type → Type u) where
  tools : List (Tool m)
  /-- "Tool names SHOULD be unique within a server" — here a MUST, since the
  name is the dispatch key. -/
  uniqueNames : (tools.map (·.name.val)).Nodup
  listCache : CacheHint
  /-- **Listed tools THIS caller may not call yet**, each with the refusal a
  `tools/call` naming it gets — over HTTP a `403 insufficient_scope` naming
  the scopes that would admit it (MCP "Runtime Insufficient Scope Errors").
  The refusal is answered BEFORE anything else about the call is looked at:
  its arguments are not decoded, its state is not opened, its handler does
  not run (`serve_refused`). Listing does not depend on it: every tool in
  `tools` is in `tools/list`, so a client sees the operation, calls it, and
  steps up from the `403` (a client that only calls what it sees would never
  reach a hidden tool's challenge). An entry whose name
  no tool in `tools` has is never consulted — an unknown name is `-32602`. -/
  refusals : List (ToolName × AuthzRefusal) := []

/-! ## A scope floor, for a tool set without a policy enforcement point

`McpAuthz.toolSetFor` computes `refusals` per tool from each tool's effect
footprint, because its tools act through formality-authz's PEP. A server whose
tools need no PEP — a read-only tool surface is the first — still
has one authorization question: does the token carry the scope the resource
was granted under? `withFloor` answers it with the same field: a caller
holding all of `required` is refused nothing; any other caller is refused
EVERY tool, the refusal naming exactly the scopes it lacks, so the transport
answers `403 insufficient_scope` with them (`serve_floor_refuses`). The tool
LIST is untouched (`withFloor_tools`, by `rfl`): a floor cannot add, remove or
re-describe a tool. -/

/-- The scopes of `required` that `held` lacks, in `required`'s order. -/
def missingScopes (required held : Oauth.ScopeSet) : Oauth.ScopeSet :=
  Oauth.ScopeSet.ofList (required.toList.filter (· ∉ held))

/-- Why a tool under a floor is refused. -/
def floorWhy (required held : Oauth.ScopeSet) : String :=
  s!"this server needs the scopes {(missingScopes required held).render}"

/-- The refusals of a floor: none when `held` covers `required`, else every
tool, naming the missing scopes. -/
def floorRefusals {m : Type → Type u} (tools : List (Tool m)) (required held : Oauth.ScopeSet) :
    List (ToolName × AuthzRefusal) :=
  if required ⊆ held then []
  else tools.map fun t => (t.name, .insufficient (floorWhy required held) (missingScopes required held))

/-- **A tool set under a scope floor.** Replaces `refusals` and nothing else. -/
def ToolSet.withFloor {m : Type → Type u} (ts : ToolSet m) (required held : Oauth.ScopeSet) : ToolSet m :=
  { ts with refusals := floorRefusals ts.tools required held }

/-- **A floor changes no tool**: what `tools/list` publishes under a floor is
what it publishes without one. -/
theorem ToolSet.withFloor_tools {m : Type → Type u} (ts : ToolSet m) (required held : Oauth.ScopeSet) :
    (ts.withFloor required held).tools = ts.tools := rfl

/-- **A caller holding the floor is refused nothing.** -/
theorem ToolSet.withFloor_held {m : Type → Type u} (ts : ToolSet m) {required held : Oauth.ScopeSet}
    (h : required ⊆ held) : (ts.withFloor required held).refusals = [] := by
  simp [ToolSet.withFloor, floorRefusals, h]

/-- **A scope the floor needs and the caller lacks is named in the refusal**
(and only such scopes are). -/
theorem mem_missingScopes {required held : Oauth.ScopeSet} {t : Oauth.ScopeToken} :
    t ∈ missingScopes required held ↔ t ∈ required ∧ t ∉ held := by
  rw [missingScopes, Oauth.ScopeSet.mem_ofList, List.mem_filter]
  simp [Oauth.ScopeSet.mem_def]

/-! ## Step-up: tools that need a stronger or more recent authentication (RFC 9470)

A tool may need more than the grant: that the resource owner authenticated
strongly enough (`acr`) and recently enough (`max_age`) — binding a seat to
a grant, for one. The token says how it was authenticated (`acr`,
`auth_time`, RFC 9068 §2.2.1 / RFC 9470 §6.2); `withAuthn` refuses every tool
whose requirement those do not meet, BEFORE the call is looked at, with the
RFC 9470 refusal (`401 insufficient_user_authentication`, `acr_values`,
`max_age`), which `McpHttp.refusalChallenge` renders. The decision is
`Oauth.Rfc9470.Requirement.met` — the one an authorization server uses. -/

open Oauth.Rfc9470 in
/-- The step-up refusals for the tools in `needs` whose requirement the
caller's authentication (`acr`, `authTime`) does not meet at `now`, decided
by `check`. -/
def authnRefusalsWith (check : Check) (l : AcrLadder) (needs : List (ToolName × Requirement))
    (acr : Option Acr) (authTime : Option Nat) (now : Nat) : List (ToolName × AuthzRefusal) :=
  needs.filterMap fun (n, r) =>
    if check l r acr authTime now then none
    else some (n, .userAuthentication "this tool needs a stronger or more recent sign-in" (r.acrValues l) r.maxAge)

open Oauth.Rfc9470 in
def authnRefusals : AcrLadder → List (ToolName × Requirement) → Option Acr → Option Nat → Nat →
    List (ToolName × AuthzRefusal) := authnRefusalsWith Requirement.met

open Oauth.Rfc9470 in
/-- **A tool set under per-tool authentication requirements.** Its step-up
refusals come first: a tool both out of scope and under-authenticated is
answered with the step-up, which also lets the client ask for the scope in
the same re-authorization. -/
def ToolSet.withAuthn {m : Type → Type u} (ts : ToolSet m) (l : AcrLadder) (needs : List (ToolName × Requirement))
    (acr : Option Acr) (authTime : Option Nat) (now : Nat) : ToolSet m :=
  { ts with refusals := authnRefusals l needs acr authTime now ++ ts.refusals }

theorem ToolSet.withAuthn_tools {m : Type → Type u} (ts : ToolSet m) (l : Oauth.Rfc9470.AcrLadder)
    (needs : List (ToolName × Oauth.Rfc9470.Requirement)) (acr : Option Oauth.Rfc9470.Acr) (authTime : Option Nat)
    (now : Nat) : (ts.withAuthn l needs acr authTime now).tools = ts.tools := rfl

open Oauth.Rfc9470 in
/-- **A tool not refused under `withAuthn` had its requirement met**: for every
`(n, r)` in `needs`, if no refusal names `n`, the caller's authentication met
`r` at `now`. -/
theorem authnRefusalsWith_admits {check : Check} {l : AcrLadder} {needs : List (ToolName × Requirement)}
    {acr : Option Acr} {t : Option Nat} {now : Nat} {n : ToolName} {r : Requirement}
    (hn : (n, r) ∈ needs) (hfree : ∀ ref, (n, ref) ∉ authnRefusalsWith check l needs acr t now) :
    check l r acr t now = true := by
  cases hc : check l r acr t now with
  | true => rfl
  | false =>
    exfalso
    apply hfree (.userAuthentication "this tool needs a stronger or more recent sign-in" (r.acrValues l) r.maxAge)
    simp only [authnRefusalsWith, List.mem_filterMap]
    exact ⟨(n, r), hn, by simp [hc]⟩

open Oauth.Rfc9470 in
/-- **A route requiring level `L` never admits a token below `L`**: a tool
under `withAuthn` whose requirement names `w` is called only by a caller whose
token's `acr` meets `w` on the ladder. -/
theorem withAuthn_level {l : AcrLadder} {needs : List (ToolName × Requirement)}
    {acr : Option Acr} {t : Option Nat} {now : Nat} {n : ToolName} {r : Requirement} {w : Acr}
    (hn : (n, r) ∈ needs) (hw : r.acr = some w)
    (hfree : ∀ ref, (n, ref) ∉ authnRefusals l needs acr t now) :
    ∃ a, acr = some a ∧ l.meets a w = true :=
  Requirement.met_acr (authnRefusalsWith_admits hn hfree) hw

open Oauth.Rfc9470 in
/-- **…nor one older than `max_age`.** -/
theorem withAuthn_fresh {l : AcrLadder} {needs : List (ToolName × Requirement)}
    {acr : Option Acr} {t : Option Nat} {now : Nat} {n : ToolName} {r : Requirement} {m : Nat}
    (hn : (n, r) ∈ needs) (hm : r.maxAge = some m)
    (hfree : ∀ ref, (n, ref) ∉ authnRefusals l needs acr t now) :
    ∃ at_, t = some at_ ∧ now ≤ at_ + m :=
  Requirement.met_maxAge (authnRefusalsWith_admits hn hfree) hm

open Oauth.Rfc9470 in
/-- **The resource server's freshness check, with teeth**: whatever tool the
refusals let through had an authentication within its `max_age`. Counter:
`metIgnoringAge` — the step-up checked by level only, which lets an
hour-old passkey bind a seat that asked for one within five minutes. -/
def stepUpSpec : Formality.Spec Check where
  prop check := ∀ l needs acr t now n r m, (n, r) ∈ needs → r.maxAge = some m →
    (∀ ref, (n, ref) ∉ authnRefusalsWith check l needs acr t now) → ∃ at_, t = some at_ ∧ now ≤ at_ + m
  impl := Requirement.met
  satisfies := fun _ _ _ _ _ _ _ _ hn hm hfree => Requirement.met_maxAge (authnRefusalsWith_admits hn hfree) hm
  counter := metIgnoringAge
  rejects := by
    intro h
    let tool : ToolName := ⟨"bind", by decide⟩
    let r : Requirement := { acr := some ⟨"https://refeds.org/profile/mfa"⟩, maxAge := some 300 }
    have hc : metIgnoringAge sampleLadder r (some ⟨"https://refeds.org/profile/mfa"⟩) (some 0) 3600 = true := by
      decide
    obtain ⟨a, ha, hle⟩ := h sampleLadder [(tool, r)] (some ⟨"https://refeds.org/profile/mfa"⟩) (some 0) 3600 tool r 300
      (List.mem_singleton_self _) rfl (by intro ref hm; simp [authnRefusalsWith, hc] at hm)
    cases ha; omega

structure ResourceSet (m : Type → Type u) where
  resources : List (Resource m)
  uniqueUris : (resources.map (·.descriptor.uri)).Nodup
  /-- Consulted, in order, for a URI no static resource has. -/
  templates : List (ResourceTemplate m)
  listCache : CacheHint

structure PromptSet (m : Type → Type u) where
  prompts : List (Prompt m)
  uniqueNames : (prompts.map (·.name)).Nodup
  listCache : CacheHint

/-- A server. Every field is required — including the cache hints, which the
spec makes mandatory on every cacheable result and which only the operator can
choose. A feature set of `none` means the capability is absent, and the
dispatcher answers that feature's methods with `-32601`: the advertised
capabilities and the answered methods are computed from the same field. -/
structure Server (m : Type → Type u) where
  info : Implementation
  instructions : Option String
  discoverCache : CacheHint
  tools : Option (ToolSet m)
  resources : Option (ResourceSet m)
  prompts : Option (PromptSet m)
  completions : Option (Completions m)
  /-- **Does this server emit `notifications/message`?** "Servers that emit log
  message notifications MUST declare the `logging` capability" (the logging
  page §Capabilities), so the declaration and the ability are one field: when
  it is `false` the capability is absent from `server/discover` **and**
  `Call.log` is a no-op for every request (`Mcp.mkCall`), so a server cannot
  send a message without having declared it. `true` advertises `logging: {}`
  and lets a handler log — still only to a request that asked, at or above the
  level it asked for. Opt-in, because the feature is deprecated: a server that
  does not want it advertises nothing and pays nothing. -/
  logging : Bool := false
  /-- How `requestState` is sealed (mrtr rules 4–5), or `none`: **this server
  parks no state**. Then every `requestState` a client sends is refused
  (`-32602`, `StateError.unissued`) — nothing this server could verify was
  ever issued — and a handler that parks state is answered `-32603` rather
  than sent out unprotected. A server with no seal is served with no nonce
  (`StateSeal.Fresh`), so a host with no AEAD (a Worker) can serve it. A
  `StateSeal` written here is a seal (`some`, by coercion). -/
  stateSeal : Option StateSeal
  /-- Lifetime of sealed `requestState`, in seconds (mrtr rule 5: "a short
  expiry"). Unused without a seal. -/
  stateTtl : Nat
  /-- `capabilities.experimental` entries a HANDSHAKE-ERA client is told in
  `initialize` (`Mcp.Legacy.capabilities`), e.g. Claude Code's
  `claude/channel`. Never in `server/discover`: what such an entry promises is
  unsolicited notifications, and 2026-07-28 has no path for them. Set by the
  transport that delivers them (`McpHttp.Push.withChannel`), not by hand. -/
  handshakeExperimental : List (String × JsonValue) := []

namespace Server
variable {m : Type → Type u}

/-- What serving one request of `s` needs from its transport besides the time:
a fresh nonce if `s` seals, nothing if it does not (`StateSeal.Fresh`). -/
abbrev Fresh (s : Server m) : Type := StateSeal.Fresh s.stateSeal

/-- Draw it (`StateSeal.drawFresh`). -/
def drawFresh (s : Server m) : IO s.Fresh := StateSeal.drawFresh s.stateSeal

/-- What `server/discover` advertises — derived, never written by hand. -/
def capabilities (s : Server m) : ServerCapabilities :=
  { tools := s.tools.map fun _ => { listChanged := none }
    resources := s.resources.map fun _ => { subscribe := none, listChanged := none }
    prompts := s.prompts.map fun _ => { listChanged := none }
    completions := s.completions.map fun _ => .obj []
    logging := if s.logging then some (.obj []) else none
    experimental := none, extensions := none }

end Server

/-! ## Requests and replies -/

/-- A request as decoded from the wire: its id is already a valid `RequestId`. -/
structure Request where
  id : RequestId
  method : String
  params : Option JsonValue

/-- Every client-to-server method in 2026-07-28's `ClientRequest` union. -/
inductive Method where
  | discover | toolsList | toolsCall
  | resourcesList | resourcesTemplatesList | resourcesRead
  | promptsList | promptsGet
  | subscriptionsListen | completionComplete
  deriving DecidableEq, Repr

namespace Method

def wire : Method → String
  | .discover => "server/discover"
  | .toolsList => "tools/list"
  | .toolsCall => "tools/call"
  | .resourcesList => "resources/list"
  | .resourcesTemplatesList => "resources/templates/list"
  | .resourcesRead => "resources/read"
  | .promptsList => "prompts/list"
  | .promptsGet => "prompts/get"
  | .subscriptionsListen => "subscriptions/listen"
  | .completionComplete => "completion/complete"

def all : List Method :=
  [.discover, .toolsList, .toolsCall, .resourcesList, .resourcesTemplatesList,
   .resourcesRead, .promptsList, .promptsGet, .subscriptionsListen, .completionComplete]

/-- The inverse of `wire`, by search over `all`, so the two cannot drift. -/
def parse (s : String) : Option Method := all.find? (·.wire == s)

/-- The three methods on which "Servers MAY send `InputRequiredResult`". -/
def allowsInputRequired : Method → Bool
  | .toolsCall | .promptsGet | .resourcesRead => true
  | _ => false

end Method

/-- The legacy handshake's method name. Not a `Method`: this package does not
implement it, and answers it only to say so. -/
def legacyInitialize : String := "initialize"

/-- The body of a reply. `inputRequired` carries sealed state only. -/
inductive Body where
  /-- `fields` are the result's members; `meta` are extra `_meta` entries
  (the envelope adds `serverInfo` to every result). -/
  | complete (fields : Fields) (extraMeta : List (String × MetaValue))
  | inputRequired (requests : List (String × InputRequest)) (state : Option Sealed)
  | error (e : McpError)

/-- A server-to-client notification. There is no server-to-client REQUEST type
in this package: "Servers MUST NOT initiate JSON-RPC requests". -/
structure Notification where
  method : String
  params : Params

/-- The reply to one request: notifications scoped to it, then its response. -/
structure Reply where
  id : RequestId
  notifications : List Notification
  body : Body

def Body.isInputRequired : Body → Bool
  | .inputRequired .. => true
  | _ => false

def Body.errorCode? : Body → Option ErrorCode
  | .error e => some e.code
  | _ => none

/-! ## The gate -/

/-- What `gate` establishes before any handler runs. -/
structure Admitted where
  requestMeta : RequestMeta
  method : Method

/-- Is `method` served by THIS server? A method gated behind a server
capability the server lacks is "not available" (`-32601`), per the schema's
`MethodNotFoundError` description. -/
def Server.serves {m : Type → Type u} (s : Server m) : Method → Bool
  | .discover | .subscriptionsListen => true
  | .toolsList | .toolsCall => s.tools.isSome
  | .resourcesList | .resourcesTemplatesList | .resourcesRead => s.resources.isSome
  | .promptsList | .promptsGet => s.prompts.isSome
  | .completionComplete => s.completions.isSome

/-- Where in `params` a repeated name was found, as an RFC 6901 pointer. -/
def repeatAt (path : List Json.Step) : String :=
  if path.isEmpty then "" else s!" (at {({ path, reason := .missing } : Json.DecodeError).pointer})"

/-- Pure admission control. Order matters and follows the spec: a request
missing a required field is MALFORMED (`-32602`) before it is anything else. -/
def gate {m : Type → Type u} (s : Server m) (req : Request) : Except McpError Admitted := do
  -- A legacy client's opening move. This server does not implement it, so it
  -- is -32601 (404 on HTTP) -- with the supported versions in `data`, which is
  -- how "SHOULD name the protocol versions it supports in any error it returns
  -- to an `initialize` request" is met. Until 2026-10-11 this was -32022; the
  -- official conformance suite caught it.
  if req.method == legacyInitialize then
    throw (.legacyHandshake supportedVersions)
  -- formality-json's `json-unique-names`, for the whole of `params` and at
  -- once: every reader below (`_meta`, the method's params, a tool's
  -- arguments, `inputResponses`) then reads values in which the first member
  -- of a name is the only one. `Lean.Json`'s parse, before MCP's own JSON
  -- value, had already kept the last of each.
  if let some (path, k) := req.params.bind Json.repeatIn then
    throw (.invalidParams s!"params name the member {k} more than once{repeatAt path}")
  let rm ← match RequestMeta.decode req.params with
    | .ok m => pure m
    | .error e => throw (.invalidParams e.describe)
  unless supportedVersions.contains rm.protocolVersion do
    throw (.unsupportedVersion rm.protocolVersion supportedVersions)
  let some method := Method.parse req.method | throw (.methodNotFound req.method)
  unless s.serves method do throw (.methodNotFound req.method)
  return { requestMeta := rm, method }

/-! ## Params, decoded by derived codecs -/

structure ListParams where
  cursor : Option String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure CallToolParams where
  name : String
  arguments : Option JsonValue
  inputResponses : Option JsonValue
  requestState : Option String
  -- No `LawfulCodec` (so not `deriving` the wire classes whole): a JSON-valued field has no lawful codec.
  deriving Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms

structure ReadResourceParams where
  uri : String
  inputResponses : Option JsonValue
  requestState : Option String
  -- No `LawfulCodec` (so not `deriving` the wire classes whole): a JSON-valued field has no lawful codec.
  deriving Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms

structure GetPromptParams where
  name : String
  arguments : Option JsonValue
  inputResponses : Option JsonValue
  requestState : Option String
  -- No `LawfulCodec` (so not `deriving` the wire classes whole): a JSON-valued field has no lawful codec.
  deriving Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms

structure SubscriptionFilter where
  toolsListChanged : Option Bool
  promptsListChanged : Option Bool
  resourcesListChanged : Option Bool
  resourceSubscriptions : Option (List String)
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure CompletionArgument where
  name : String
  value : String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

structure CompleteParams where
  ref : JsonValue
  argument : CompletionArgument
  -- No `LawfulCodec` (so not `deriving` the wire classes whole): a JSON-valued field has no lawful codec.
  deriving Json.Encode, Json.Decode, Json.Schema.HasSchema, Json.Schema.Conforms

/-- "Maximum 100 items per response." Enforced here, once. -/
def completionLimit : Nat := 100

structure ListenParams where
  notifications : SubscriptionFilter
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-- Decode a method's params with its derived decoder. Absent params decode as
`{}` — but `gate` has already refused a request without params, since every
request must carry `_meta` inside them. -/
def decodeParams (α : Type) [Json.Decode α] (params : Option JsonValue) : Except McpError α :=
  match Json.decode (α := α) (params.getD (.obj [])) with
  | .ok a => .ok a
  | .error e => .error (.invalidParams (toString e))

/-! ## Routing -/

/-- What `route` hands to `finish`. `mrtr` is the only constructor that can
become an `input_required` reply, and only MRTR-capable routes build it.

A result's fields are `Mcp.Field`s (510): the depth obligations the wire's
envelope will spend are discharged by the route that builds them, so `finish`
and `Mcp.Wire.encodeBody` have no depth question to answer. -/
inductive Step where
  | done (r : Except McpError Fields)
  | mrtr (binding : String) (o : Outcome (Except McpError Fields))
  | listen (subscriptionId : RequestId)

/-- Cursors: this server never issues one, so any cursor is invalid — the spec's
`-32602` for an "invalid or expired cursor". -/
def checkNoCursor (params : Option JsonValue) : Except McpError Unit := do
  let p ← decodeParams ListParams params
  if p.cursor.isSome then throw (.invalidParams "unknown cursor")

/-- Open the sealed state a retry carries, against the binding of THIS request.
A server with no seal issued none, so it refuses every one (`unissued`). -/
def openState (sealer : Option StateSeal) (binding : String) (now : Nat) :
    Option String → Except McpError (Option String)
  | none => .ok none
  | some token => match sealer with
    | none => .error (.invalidParams StateError.unissued.describe)
    | some sl => match sl.verify binding now token with
      | .ok s => .ok (some s)
      | .error e => .error (.invalidParams e.describe)

/-- A result member whose depth no type knows (a JSON Schema, a schema-bearing
descriptor list): `Mcp.field?`'s refusal, as the internal error it is. -/
def fieldOr (j : JsonValue) : Except McpError Field :=
  match field? j with
  | .ok b => .ok b
  | .error why => .error (.internal why)

/-- A result encoded as an object, as the object's fields: what a handler that
returns a typed record (`GetPromptResult`) contributes to the envelope. -/
def fieldsOfObject (j : JsonValue) : Except McpError Fields :=
  match j with
  | .obj kvs => kvs.mapM fun (k, v) => (k, ·) <$> fieldOr v
  | _ => .error (.internal "the result did not encode as an object")

/-- A tool reply as `CallToolResult` fields. Structured output is GATED:
`structuredContent` that fails the tool's own `outputSchema` becomes an
internal error rather than a result that contradicts what `tools/list` said
("Servers MUST provide structured results that conform to this schema"). -/
def fieldsOfCall (r : CallToolResult) : Except McpError Fields := do
  let content ← fieldOr (Json.encode r.content)
  let sc ← match r.structuredContent with
    | some s => pure [("structuredContent", ← fieldOr (Json.encode s))]
    | none => pure []
  let isError ← fieldOr (Json.encode r.isError)
  pure ([("content", content)] ++ sc ++ [("isError", isError)])

def Tool.render {m : Type → Type u} (t : Tool m) :
    ToolReply t.returns → Except McpError Fields :=
  match t.returns with
  | .content => fun
    | .ok cs => fieldsOfCall { content := cs, structuredContent := none, isError := false }
    | .failed cs => fieldsOfCall { content := cs, structuredContent := none, isError := true }
    | .refused r => .error (.unauthorized r)
    | .internal w => .error (.internal w)
  | .structured Out api => fun
    | .ok v =>
      let jv := @Json.encode Out api.toEncode v
      match Json.Schema.validate (@Json.Schema.schemaOf Out api.toHasSchema) jv with
      | .error e => .error (.internal s!"tool produced output violating its outputSchema: {e}")
      | .ok () =>
        match JsonValue.BoundedObject.check? 509 jv with
        | some sc =>
          fieldsOfCall { content := [.text (jsonText jv)], structuredContent := some sc
                         isError := false }
        | none =>
          .error (.internal "tool output is not a JSON object within 509 levels")
    | .failed cs => fieldsOfCall { content := cs, structuredContent := none, isError := true }
    | .refused r => .error (.unauthorized r)
    | .internal w => .error (.internal w)
  | .structuredDepth Out api _ enc bound fits => fun
    | .ok v =>
      -- The output type's `EncodeDepth` witness: the encoded value IS within
      -- `509`, with no depth check at run time.
      let jv := @Json.encode Out enc v
      let b : JsonValue.Bounded 509 := ⟨jv, Nat.le_trans (bound v) fits⟩
      match Json.Schema.validate (@Json.Schema.schemaOf Out api.toHasSchema) jv with
      | .error e => .error (.internal s!"tool produced output violating its outputSchema: {e}")
      | .ok () =>
        -- "a tool that returns structured content SHOULD also return the
        -- serialized JSON in a TextContent block"
        match JsonValue.BoundedObject.ofBounded? b with
        | some sc =>
          fieldsOfCall { content := [.text (jsonText jv)], structuredContent := some sc
                         isError := false }
        | none =>
          -- The 2026-07-28 schema declares `structuredContent` an object; a
          -- tool whose output is an array or a scalar cannot be carried there.
          .error (.internal "tool output is not a JSON object")
    | .failed cs => fieldsOfCall { content := cs, structuredContent := none, isError := true }
    | .refused r => .error (.unauthorized r)
    | .internal w => .error (.internal w)

def mapOutcome {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .complete a => .complete (f a)
  | .inputRequired ir => .inputRequired ir

/-- `notifications/progress` for a token. -/
def progressNotification (token : Bounded 509) (progress : Nat) (total : Option Nat)
    (message : Option String) : Notification :=
  { method := "notifications/progress"
    params := Bounded.obj <|
      [(MetaKey.progressToken, token.weaken (by decide)),
       ("progress", (fieldOf progress : Field))]
      ++ (match total with | some t => [("total", fieldOf t)] | none => [])
      ++ (match message with | some m => [("message", fieldOf m)] | none => []) }

/-- The method of a log message (`notifications/message`, the logging page
§Protocol Messages), spelled once. -/
def logMessageMethod : String := "notifications/message"

/-- **`notifications/message`** for a level, an optional logger name and any
JSON data: `{ level, logger?, data }`, the specification's
`LoggingMessageNotificationParams`. `Mcp.Log` proves the client's decoder reads
these three members back (`Mcp.Log.decode_logNotification`). -/
def logNotification (level : LoggingLevel) (logger : Option String)
    (data : Bounded 510) : Notification :=
  { method := logMessageMethod
    params := Bounded.obj <|
      [("level", fieldOf level)] ++
      (match logger with | some l => [("logger", fieldOf l)] | none => []) ++
      [("data", data)] }

/-- **What one request's transport gives its dispatch**: where a notification
scoped to the request goes (stdio writes it at once; Streamable HTTP puts it
on the request's response stream), and whether the request has been
cancelled — on Streamable HTTP, by the client closing that stream; on stdio,
by a `notifications/cancelled` naming it.

One value, not two arguments, because the two are one fact about one
request: the stream a notification would go on is the stream whose closing
is the cancellation. The transport builds it per request; the dispatcher
hands it to the handler's `Call` (`mkCall`) and to nothing else. -/
structure Scope (m : Type → Type u) where
  emit : Notification → m Unit
  cancelled : m Bool

/-- A scope that drops every notification and is never cancelled: for callers
(and theorems) that want no request-scoped notifications, and for a transport
that cannot cancel (stdio's sequential loop, `Mcp.Stdio`). -/
def noEmit {m : Type → Type u} [Monad m] : Scope m := ⟨fun _ => pure (), pure false⟩

/-- A scope that writes every notification with `emit` and is never
cancelled. -/
def Scope.uncancelled {m : Type → Type u} [Monad m] (emit : Notification → m Unit) : Scope m :=
  ⟨emit, pure false⟩

/-- The handler's view of one request. Built here and nowhere else: `progress`
is bound to THIS request's token, or is a no-op when it carried none; and
asks the scope first, so a cancelled request's progress is never handed to the
transport ("MUST NOT send any further messages for it";
`Mcp.Cancel.mkCall_cancelled_silent`, and `Mcp.Cancel.callSpec` for the
builder that forgets to ask). `cancelled` is the scope's. `log` is bound the
same way and filtered twice more — by the request's `_meta.logLevel` and by
the server's `logging` declaration (`logs`) — so a message the request did not
ask for has no path to the transport (`Mcp.Log`, `Mcp.Log.levelSpec`). -/
def mkCall {m : Type → Type u} [Monad m] (scope : Scope m) (rm : RequestMeta)
    (ins : InputResponses) (st : Option String) (logs : Bool) : Call m :=
  { requestMeta := rm, inputResponses := ins, state := st
    progress := fun p t msg => match rm.progressToken with
      | some tok => do
        if ← scope.cancelled then pure ()
        else scope.emit (progressNotification tok p t msg)
      | none => pure ()
    log := fun level logger data =>
      if !logs then pure ()
      else match rm.logLevel with
        | none => pure ()
        | some requested =>
          if !requested.admits level then pure ()
          else do
            -- As for progress: a cancelled request's stream is gone, and
            -- "MUST NOT send any further messages for it".
            if ← scope.cancelled then pure ()
            else scope.emit (logNotification level logger data)
    cancelled := scope.cancelled }

/-! ## At most one handler per request

A request is answered by at most one of the server's handlers: a tool's, a
prompt's, a resource's (or a resource template's), or the completion handler —
or by none, when the gate refuses it, its params do not decode, the caller is
refused the tool, or the method has no handler at all. That is not a
property `route` is proved to have after the fact; it is the SHAPE `route` is
built in. Routing is a pure function, `routePlan`, to a `Planned`: the one
`Invocation` the request makes (`none`, or one handler applied to its input and
its `Call`) and a pure continuation from that handler's result to the `Step`.
`route` runs the plan, and running a plan is one invocation followed by a
`pure`. A plan cannot name two handlers: `Planned` holds one `Invocation`.
What the type does NOT stop is an edit to `route` itself (running its plan
twice compiles); that edit is caught by `Mcp.OneHandler.serveWith_eq_plan`,
which stops proving (mutation run 2026-11-29, request 1795976602293-2151404).

`Mcp.OneHandler` states what the shape gives — `serve` is the plan's one
invocation, mapped (`serve_eq_plan`); the invocation is one of the server's own
handlers (`servePlan_offers`); it is of the method the gate admitted
(`servePlan_kind`); a tool handler runs only for a `tools/call` that passed every
check (`servePlan_tool`) — and `Mcp.OneHandler.oneHandlerSpec` gives it teeth. -/

/-- **The four handler families** a server can have. -/
inductive HandlerKind where
  | tool | prompt | resource | completion
  deriving DecidableEq, Repr

/-- The one method each family's handlers answer. -/
def HandlerKind.method : HandlerKind → Method
  | .tool => .toolsCall
  | .prompt => .promptsGet
  | .resource => .resourcesRead
  | .completion => .completionComplete

/-- **The one handler a request invokes**, applied to everything it is given —
or `none`. -/
inductive Invocation (m : Type → Type u) : Type → Type (max 1 u) where
  /-- No handler runs: the request is answered from the server's declaration,
  or refused. -/
  | none : Invocation m Unit
  /-- A tool's handler, on its decoded input. -/
  | tool (t : Tool m) (input : t.In) (call : Call m) : Invocation m (Outcome (ToolReply t.returns))
  /-- A prompt's handler, on its decoded arguments. -/
  | prompt (p : Prompt m) (args : p.Args) (call : Call m) : Invocation m (Outcome GetPromptResult)
  /-- A listed resource's reader. -/
  | resource (r : Resource m) (call : Call m) : Invocation m (Outcome (List ResourceContents))
  /-- A resource template's reader, on the URI and the variables it matched. -/
  | template (t : ResourceTemplate m) (uri : String) (vars : List (String × String)) (call : Call m) :
      Invocation m (Outcome (List ResourceContents))
  /-- The completion handler. -/
  | completion (c : Completions m) (ref : JsonValue) (argument value : String) :
      Invocation m (List String)

namespace Invocation

variable {m : Type → Type u}

/-- The handler's action. -/
def run [Monad m] {α : Type} : Invocation m α → m α
  | .none => pure ()
  | .tool t i c => t.handler i c
  | .prompt p a c => p.get a c
  | .resource r c => r.read c
  | .template t uri vars c => t.read uri vars c
  | .completion c ref arg v => c.complete ref arg v

/-- **Run the handler, then a pure continuation.** `none` is `pure` of the
continuation itself (no `pure () >>=` to rewrite away), so a branch that runs no
handler is `pure` by definition, in every monad. -/
def runThen [Monad m] {α β : Type} : Invocation m α → (α → β) → m β
  | .none, k => pure (k ())
  | .tool t i c, k => do let o ← t.handler i c; pure (k o)
  | .prompt p a c, k => do let o ← p.get a c; pure (k o)
  | .resource r c, k => do let o ← r.read c; pure (k o)
  | .template t uri vars c, k => do let o ← t.read uri vars c; pure (k o)
  | .completion c ref arg v, k => do let o ← c.complete ref arg v; pure (k o)

/-- The family of the handler invoked, if any. -/
def kind {α : Type} : Invocation m α → Option HandlerKind
  | .none => Option.none
  | .tool .. => some .tool
  | .prompt .. => some .prompt
  | .resource .. | .template .. => some .resource
  | .completion .. => some .completion

theorem runThen_eq [Monad m] [LawfulMonad m] {α β : Type} (i : Invocation m α) (k : α → β) :
    i.runThen k = k <$> i.run := by
  cases i <;> simp [runThen, run, bind_pure_comp]

end Invocation

/-- **A request's plan**: the one invocation, and what its result becomes. -/
structure Planned (m : Type → Type u) (β : Type) where
  /-- What the invoked handler returns. -/
  α : Type
  invocation : Invocation m α
  /-- A pure continuation: nothing after the handler can act. -/
  cont : α → β

namespace Planned

variable {m : Type → Type u} {β γ : Type}

/-- Answered without a handler. -/
def answer (b : β) : Planned m β := ⟨Unit, .none, fun _ => b⟩

/-- Answered by one handler, then `k`. -/
def call {α : Type} (i : Invocation m α) (k : α → β) : Planned m β := ⟨α, i, k⟩

def map (f : β → γ) (p : Planned m β) : Planned m γ := ⟨p.α, p.invocation, fun a => f (p.cont a)⟩

/-- **Run a plan**: its one invocation, then `pure`. -/
def run [Monad m] (p : Planned m β) : m β := p.invocation.runThen p.cont

@[simp] theorem run_answer [Monad m] (b : β) : (answer b : Planned m β).run = pure b := rfl

@[simp] theorem run_call [Monad m] {α : Type} (i : Invocation m α) (k : α → β) :
    (call i k).run = i.runThen k := rfl

theorem run_eq [Monad m] [LawfulMonad m] (p : Planned m β) : p.run = p.cont <$> p.invocation.run :=
  Invocation.runThen_eq _ _

theorem run_map [Monad m] [LawfulMonad m] (f : β → γ) (p : Planned m β) :
    (p.map f).run = f <$> p.run := by
  rw [run_eq, run_eq, ← comp_map]; rfl

end Planned

/-- **Route one admitted request**, purely: which handler it invokes (at most
one) and what becomes of its result. `scope` is the request's transport: where
a notification scoped to this request goes, ahead of its response, and whether
the request has been cancelled (`Scope`); it reaches only the invoked handler,
through its `Call` (`mkCall`). -/
def routePlan {m : Type → Type u} [Monad m] (s : Server m) (now : Nat) (scope : Scope m)
    (a : Admitted) (id : RequestId) (params : Option JsonValue) : Planned m Step :=
  let caps := a.requestMeta
  match a.method with
  | .discover => .answer <| .done do
      let sv ← fieldOr (Json.encode supportedVersions)
      let caps ← fieldOr (Json.encode s.capabilities)
      let instr ← match s.instructions with
        | some i => pure [("instructions", ← fieldOr (Json.encode i))]
        | none => pure []
      return [("supportedVersions", sv), ("capabilities", caps)] ++ instr ++ s.discoverCache.fields
  | .toolsList => .answer <| .done do
      checkNoCursor params
      let some ts := s.tools | throw (.methodNotFound a.method.wire)
      let tools ← fieldOr (Json.encode (ts.tools.map Tool.descriptor))
      return [("tools", tools)] ++ ts.listCache.fields
  | .resourcesList => .answer <| .done do
      checkNoCursor params
      let some rs := s.resources | throw (.methodNotFound a.method.wire)
      let res ← fieldOr (Json.encode (rs.resources.map (·.descriptor)))
      return [("resources", res)] ++ rs.listCache.fields
  | .resourcesTemplatesList => .answer <| .done do
      checkNoCursor params
      let some rs := s.resources | throw (.methodNotFound a.method.wire)
      let ts ← fieldOr (Json.encode (rs.templates.map (·.descriptor)))
      return [("resourceTemplates", ts)] ++ rs.listCache.fields
  | .promptsList => .answer <| .done do
      checkNoCursor params
      let some ps := s.prompts | throw (.methodNotFound a.method.wire)
      let ds ← fieldOr (Json.encode (ps.prompts.map Prompt.descriptor))
      return [("prompts", ds)] ++ ps.listCache.fields
  | .completionComplete =>
      match s.completions, decodeParams CompleteParams params with
      | none, _ => .answer (.done (.error (.methodNotFound a.method.wire)))
      | _, .error e => .answer (.done (.error e))
      | some c, .ok p =>
        .call (.completion c p.ref p.argument.name p.argument.value) fun vs =>
          let shown := vs.take completionLimit
          let comp := fieldOr (.obj
            [("values", Json.encode shown), ("total", Json.encode vs.length),
             ("hasMore", Json.encode (decide (vs.length > completionLimit)))])
          .done (comp.map fun c => [("completion", c)])
  | .subscriptionsListen => .answer <|
      match decodeParams ListenParams params with
      | .error e => .done (.error e)
      | .ok _ => .listen id
  | .toolsCall =>
      match decodeParams CallToolParams params with
      | .error e => .answer (.done (.error e))
      | .ok p =>
        match s.tools with
        | none => .answer (.done (.error (.methodNotFound a.method.wire)))
        | some ts =>
          match ts.tools.find? (·.name.val == p.name) with
          | none => .answer (.done (.error (.invalidParams s!"Unknown tool: {p.name}")))
          | some t =>
            match ts.refusals.find? (·.1.val == p.name) with
            | some (_, r) => .answer (.done (.error (.unauthorized r)))
            | none =>
              let args := p.arguments.getD (.obj [])
              let binding := stateBinding a.method.wire p.name args
              match t.decodeArgs p.arguments, InputResponses.decode p.inputResponses,
                    openState s.stateSeal binding now p.requestState with
              | .error e, _, _ => .answer (.done (.error (.invalidParams e)))
              | _, .error e, _ => .answer (.done (.error (.invalidParams e)))
              | _, _, .error e => .answer (.done (.error e))
              | .ok input, .ok rs, .ok st =>
                .call (.tool t input (mkCall scope caps rs st s.logging)) fun o =>
                  .mrtr binding (mapOutcome t.render o)
  | .promptsGet =>
      match decodeParams GetPromptParams params with
      | .error e => .answer (.done (.error e))
      | .ok p =>
        match s.prompts with
        | none => .answer (.done (.error (.methodNotFound a.method.wire)))
        | some ps =>
          match ps.prompts.find? (·.name == p.name) with
          | none => .answer (.done (.error (.invalidParams s!"Unknown prompt: {p.name}")))
          | some pr =>
            let args := p.arguments.getD (.obj [])
            let binding := stateBinding a.method.wire p.name args
            match pr.decodeArgs p.arguments, InputResponses.decode p.inputResponses,
                  openState s.stateSeal binding now p.requestState with
            | .error e, _, _ => .answer (.done (.error (.invalidParams e)))
            | _, .error e, _ => .answer (.done (.error (.invalidParams e)))
            | _, _, .error e => .answer (.done (.error e))
            | .ok input, .ok rs, .ok st =>
              .call (.prompt pr input (mkCall scope caps rs st s.logging)) fun o =>
                .mrtr binding (mapOutcome (fun r => fieldsOfObject (Json.encode r)) o)
  | .resourcesRead =>
      match decodeParams ReadResourceParams params with
      | .error e => .answer (.done (.error e))
      | .ok p =>
        match s.resources with
        | none => .answer (.done (.error (.methodNotFound a.method.wire)))
        | some rs =>
          let binding := stateBinding a.method.wire p.uri .null
          match InputResponses.decode p.inputResponses,
                openState s.stateSeal binding now p.requestState with
          | .error e, _ => .answer (.done (.error (.invalidParams e)))
          | _, .error e => .answer (.done (.error e))
          | .ok ins, .ok st =>
            let call := mkCall scope caps ins st s.logging
            match rs.resources.find? (·.descriptor.uri == p.uri) with
            | some r =>
              .call (.resource r call) fun o =>
                .mrtr binding (mapOutcome (fun cs => do
                  let contents ← fieldOr (Json.encode cs)
                  pure ([("contents", contents)] ++ r.cache.fields)) o)
            | none =>
              match rs.templates.findSome? (fun t =>
                  (UriTemplate.match t.parts p.uri.toList).map (t, ·)) with
              | some (t, vars) =>
                .call (.template t p.uri vars call) fun o =>
                  .mrtr binding (mapOutcome (fun cs => do
                    let contents ← fieldOr (Json.encode cs)
                    pure ([("contents", contents)] ++ t.cache.fields)) o)
              -- 2026-07-28: resource-not-found is -32602 (with data.uri), and
              -- -32002 MUST NOT be sent.
              | none => .answer (.done (.error (.resourceNotFound p.uri)))

/-- Run one admitted request: its plan's one invocation, then `pure`. -/
def route {m : Type → Type u} [Monad m] (s : Server m) (now : Nat) (scope : Scope m)
    (a : Admitted) (id : RequestId) (params : Option JsonValue) : m Step :=
  (routePlan s now scope a id params).run

/-! ## Finishing -/

/-- Merge two capability declarations (used to report every missing one). -/
def ClientCapabilities.merge (a b : ClientCapabilities) : ClientCapabilities :=
  { experimental := a.experimental <|> b.experimental
    roots := a.roots <|> b.roots
    sampling := a.sampling <|> b.sampling
    elicitation := match a.elicitation, b.elicitation with
      | some x, some y => some { form := x.form <|> y.form, url := x.url <|> y.url }
      | x, y => x <|> y
    extensions := a.extensions <|> b.extensions }

/-- **How one request seals a parked state**: the server's seal at this
request's fresh nonce, its binding and its expiry — or nothing, for a server
with no seal (which was handed no nonce). The only place a seal meets a nonce. -/
def sealerFor : (sl : Option StateSeal) → StateSeal.Fresh sl → (binding : String) →
    (expiresAt : Nat) → Option (String → Sealed)
  | some sl, fresh, b, e => some (sl.sealState fresh b e)
  | none, (), _, _ => none

/-- The reply to a handler that parked state on a server with no seal: never
the state in the clear (mrtr rule 4), never silently dropped (the client could
not complete the exchange) — an internal error, before anything is sent. -/
def unsealedState : McpError :=
  .internal "a handler parked requestState, but this server has no seal to protect it with (Server.stateSeal = none)"

/-- Turn an interim result into a body. **The only place an `input_required`
body is created**, and where mrtr rule 7 is enforced. `sealer` is this request's
(`sealerFor`): parked state leaves only through it. -/
def finishInput (sealer : Option (String → Sealed)) (caps : ClientCapabilities)
    (ir : InputRequired) : Body :=
  let missing := ir.requests.filter (fun (_, r) => !r.coveredBy caps)
  match missing with
  | [] => match ir.requestState, sealer with
    | none, _ => .inputRequired ir.requests none
    | some st, some f => .inputRequired ir.requests (some (f st))
    | some _, none => .error unsealedState
  | (_, r) :: rest =>
      .error (.missingCapability (rest.foldl (fun acc (_, r') => acc.merge r'.needs) r.needs))

/-- How an interim result is turned into a body. `finishInput` is the real one;
the type exists so `Mcp.Theory` can state the MRTR capability property about
the DISPATCHER (`serveWith fi`) and exhibit a dispatcher built with a different
finisher that violates it. -/
abbrev InputFinisher :=
  Option (String → Sealed) → ClientCapabilities → InputRequired → Body

def finish (fi : InputFinisher) (sl : Option StateSeal) (ttl now : Nat) (fresh : StateSeal.Fresh sl)
    (caps : ClientCapabilities) :
    Step → Body
  | .done (.ok fs) => .complete fs []
  | .done (.error e) => .error e
  | .mrtr _ (.complete (.ok fs)) => .complete fs []
  | .mrtr _ (.complete (.error e)) => .error e
  | .mrtr binding (.inputRequired ir) => fi (sealerFor sl fresh binding (now + ttl)) caps ir
  | .listen sid => .complete [] [(MetaKey.subscriptionId, (RequestId.bounded sid).weaken (by decide))]

/-- The acknowledgement a `subscriptions/listen` gets. This server emits no
change notifications (no `listChanged`, no `subscribe`), so the honoured subset
is empty, and the stream is then closed gracefully at once: "if the client
requested an unsupported type … it is omitted from this set". -/
def listenAck (sid : RequestId) : Notification :=
  { method := "notifications/subscriptions/acknowledged"
    params := Bounded.obj
      [(MetaKey.field, (Bounded.obj [(MetaKey.subscriptionId,
          (RequestId.bounded sid).weaken (by decide))] : Bounded 510)),
       ("notifications", (Bounded.obj [] : Bounded 510))] }

/-! ## The dispatcher -/

/-- The dispatcher, parameterised by its input finisher. Use `serve`. -/
def serveWith {m : Type → Type u} [Monad m] (fi : InputFinisher) (s : Server m) (now : Nat)
    (fresh : s.Fresh) (scope : Scope m) (req : Request) : m Reply :=
  match gate s req with
  | .error e => pure { id := req.id, notifications := [], body := .error e }
  | .ok a => do
    let step ← route s now scope a req.id req.params
    let notes := match step with
      | .listen sid => [listenAck sid]
      | _ => []
    pure { id := req.id, notifications := notes
           body := finish fi s.stateSeal s.stateTtl now fresh a.requestMeta.clientCapabilities step }

/-- **The dispatcher.** -/
def serve {m : Type → Type u} [Monad m] (s : Server m) (now : Nat) (fresh : s.Fresh)
    (scope : Scope m) (req : Request) : m Reply :=
  serveWith finishInput s now fresh scope req

end Mcp
