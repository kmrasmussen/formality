-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Schema
public import AuthHeaders.Authorization
public import Rfc9110
import Std.Tactic.BVDecide.Normalize.Prop
public import JsonSchema2020.Emit
public import EffectsDoc.Doc

public section
@[expose] section
open Rfc8259 (JsonValue)

namespace Ndugueo

/-! # OpenAPI 3.1 document model

Types mirroring the official OpenAPI 3.1 meta-schema
(`spec/openapi-3.1.schema.json`). Fields the spec marks *required* are plain
fields here, so a document that omits them cannot be constructed at all.
Optional fields are `Option` and are omitted from the output when `none`.

**The document is the stack's JSON value**: every object below is
a `JsonValue.obj` whose members are in the order written here — `openapi`,
`info`, `paths`, … — and every schema is formality-json-schema's `toValue`,
`properties` in field order. Over `Lean.Json` every object was a sorted
`TreeMap`; the text changed, no reader of it did. One thing the map did that
the list does not is collapse a repeated name, last-wins: the lists that could
repeat one (a response's headers, the security schemes) are deduplicated by
name where they are built (`firstByName`).
-/

/-- The HTTP methods a Ndugueo route may have: OpenAPI's path-item methods
    (spec: `$path-item` properties) **less `trace`**. A typo like "pst" is
    unrepresentable, and so is a TRACE route.

    **Why no TRACE** (2026-11-07). RFC 9110 §9.3.8's TRACE reflects the
    request back, header fields included — the cross-site tracing (XST) shape,
    where a script reads back the cookies and `Authorization` it could not
    read directly; §9.3.8 itself warns against sending sensitive fields in it.
    No service in the tree used it. Without the constructor no application can
    declare a TRACE route, and the dispatcher answers every TRACE `501`
    (`ofStdMethod_trace`), by type rather than by convention. -/
inductive Method where
  | get | put | post | delete | options | head | patch
deriving Repr, BEq, DecidableEq

def Method.name : Method → String
  | .get => "get" | .put => "put" | .post => "post" | .delete => "delete"
  | .options => "options" | .head => "head" | .patch => "patch"

/-- The method as it appears in HTTP itself (uppercase), for the `Allow`
    header. Distinct from `Method.name`, which is the lowercase spelling
    OpenAPI path items use as a key — conflating the two puts an
    OpenAPI-flavoured lowercase verb into an HTTP header. -/
def Method.httpName : Method → String
  | .get => "GET" | .put => "PUT" | .post => "POST" | .delete => "DELETE"
  | .options => "OPTIONS" | .head => "HEAD" | .patch => "PATCH"

/-- **A method whose request content has no defined meaning**: RFC 9110 §9.3.1
(GET), §9.3.2 (HEAD), §9.3.5 (DELETE) — "content received in a … request has no
generally defined semantics". A route on one of these takes its typed input
from the QUERY STRING, never from the body: a browser cannot send a GET body at
all, which is why `GET` input read from the body was a defect.

One predicate, read by the dispatcher (`AnyRoute.decodeInput`), the OpenAPI
projection (`AnyRoute.toOperation`) and the API surface's reader
(`Api.Endpoint.requestReader`), so the three cannot disagree about which routes
these are. -/
def Method.bodyless : Method → Bool
  | .get | .head | .delete => true
  | _ => false

/-- **A safe method** (RFC 9110 §9.2.1): "the client does not request, and does
not expect, any state change on the origin server". A user agent may send one
speculatively (a prefetch, a crawler, an `<img src>` on another site), so a
route on one MUST NOT perform an unsafe action (§9.2.1: "the resource owner
MUST disable or disallow that action when it is accessed using a safe request
method").

`Rfc9110.Method.isSafe` restricted to the methods a route can have;
`Method.isSafe_rfc9110` below is the agreement, so the two cannot drift. It is
the one `isSafe` the framework has: `Route.safeOk` (the effect discipline,
`Ndugueo.Effect`) and `Ndugueo.CrossSite` both read it. -/
def Method.isSafe : Method → Bool
  | .get | .head | .options => true
  | _ => false

/-- The method as RFC 9110 names it. -/
def Method.toRfc9110 : Method → Rfc9110.Method
  | .get => .get | .put => .put | .post => .post | .delete => .delete
  | .options => .options | .head => .head | .patch => .patch

/-- **The map preserves the method**: the RFC's spelling of the image is the
spelling Ndugueo sends in `Allow`. -/
theorem Method.toRfc9110_render (m : Method) : m.toRfc9110.render = m.httpName := by
  cases m <;> rfl

/-- **Ndugueo's safe methods are RFC 9110's**, method for method. -/
theorem Method.isSafe_rfc9110 (m : Method) : m.isSafe = m.toRfc9110.isSafe := by
  cases m <;> rfl

/-- The safe methods Ndugueo can route are GET, HEAD and OPTIONS (TRACE, the
fourth safe method, has no Ndugueo constructor). -/
theorem Method.isSafe_iff (m : Method) : m.isSafe = true ↔ m = .get ∨ m = .head ∨ m = .options := by
  cases m <;> simp [Method.isSafe]

/-- **A method whose request a `GET` repeats** — the methods a way back
(`Ndugueo.withReturn`'s `next=`) may name. After signing in, a browser follows
the redirect to `next` with `GET` (RFC 9110 §15.4.4: a `303`'s target is
retrieved with `GET`; §15.4.3: user agents turn a `302` after a `POST` into a
`GET`), so `next` is the refused request only when that request WAS a `GET`,
or a `HEAD` — "identical to GET except that the server MUST NOT send content"
(§9.3.2).

Narrower than `Method.isSafe` (§9.2.1), deliberately: `OPTIONS` is safe, but
its `GET` is a different request, and no browser navigates with one. Every
returnable method is safe (`Method.returnable_isSafe`), so a way back never
repeats a request that asked for a state change. -/
def Method.returnable : Method → Bool
  | .get | .head => true
  | _ => false

/-- A returnable method is a safe one (RFC 9110 §9.2.1). -/
theorem Method.returnable_isSafe {m : Method} (h : m.returnable = true) : m.isSafe = true := by
  cases m <;> simp_all [Method.returnable, Method.isSafe]

/-- **The returnable methods are exactly `GET` and `HEAD`** — not `OPTIONS`,
though it is safe: its `GET` is another request. -/
theorem Method.returnable_iff (m : Method) : m.returnable = true ↔ m = .get ∨ m = .head := by
  cases m <;> simp [Method.returnable]

/-- A media type object. Spec: `$media-type`; `schema` is its only field we use. -/
structure MediaType where
  schema : Json.Schema

def MediaType.toJson (m : MediaType) : JsonValue :=
  -- The schema's own `additionalProperties` is published as validated (the
  -- fork wrote `false` whatever the type said, and Ndugueo rewrote the JSON).
  .obj [("schema", Json.Schema.toValue m.schema)]

/-- How a response's content is sent: one JSON value, or a `text/event-stream`
of them. Decided by the route's `Kind`, never per route. -/
inductive ResponseMedia where
  | json
  | eventStream
  deriving DecidableEq, Repr

/-- The item schema of one event of a stream (`eventItemSchema`), for an event schema already rendered
(`Response.toJson`'s `anyOf` of a response's events and its value). -/
def eventItemSchemaOf (event : JsonValue) : JsonValue :=
  .obj
    [ ("type", .str "object")
    , ("required", .arr [.str "data"])
    , ("properties", .obj
        [ ("event", .obj [("type", .str "string"),
            ("description", .str "the SSE event type; absent means `message`")])
        , ("id", .obj [("type", .str "string")])
        , ("data", .obj
            [ ("type", .str "string")
            , ("contentMediaType", .str "application/json")
            , ("contentSchema", event) ]) ]) ]

/-- The schema of ONE event of a stream, in the shape OpenAPI 3.2 gives
`itemSchema` for `text/event-stream` (§4.8.14 "Sequential Media Types"): an
object of the SSE fields, whose `data` is a string carrying JSON of the event
schema (`contentMediaType` / `contentSchema`, JSON Schema 2020-12 §8). -/
def eventItemSchema (event : Json.Schema) : JsonValue :=
  eventItemSchemaOf (Json.Schema.toValue event)

/-- A response header the document describes. Spec: `$header` (a Header
Object, keyed by name in a Response Object's `headers`) requires a `schema` or
a `content`; every header described here is text, so the schema is always
`{"type": "string"}`, as a `Parameter`'s is. -/
structure ResponseHeader where
  name : String
  description : String
  deriving DecidableEq, Repr

def ResponseHeader.toJson (h : ResponseHeader) : JsonValue :=
  .obj [("description", .str h.description),
    ("schema", .obj [("type", .str "string")])]

/-- A response. Spec: `$response` requires `description`, hence a plain field. -/
structure Response where
  description : String
  content : Option MediaType := none
  media : ResponseMedia := .json
  /-- The response headers the document describes (`$response.headers`):
  today a refusal's `WWW-Authenticate` and `Location`
  (`AnyRoute.refusalResponses`). Omitted when empty. -/
  headers : List ResponseHeader := []
  /-- **The events that may precede the value** (`Ndugueo.EventsThen`), or
  `none`. With a JSON `content`, the response is published under BOTH media
  types: `application/json`, the value alone (the answer when no event came
  first), and `text/event-stream`, whose items are these events and, last, the
  value (`anyOf` the two schemas: an SSE item does not say which it is; the
  route's event names may). (2026-11-21.) -/
  precededBy : Option Json.Schema := none

/-- The media type entry. For a stream, `schema` describes the body as what it
is — text — and the event type goes in `x-itemSchema`: this document is OpenAPI
3.1, whose meta-schema (`spec/openapi-3.1.schema.json`) closes the Media Type
Object to `x-` extensions, and 3.2's `itemSchema` is exactly this field under
its standard name. When the generator moves to 3.2 the prefix goes. -/
def Response.toJson (r : Response) : JsonValue :=
  let fields : List (String × JsonValue) := [("description", .str r.description)]
  let fields := if r.headers.isEmpty then fields
    else fields ++ [("headers", .obj (firstByName (r.headers.map fun h => (h.name, h.toJson))))]
  match r.content, r.media with
  | some m, .json =>
    let json := ("application/json", m.toJson)
    match r.precededBy with
    | none => .obj (fields ++ [("content", .obj [json])])
    | some ev => .obj (fields ++ [("content", .obj
        [ json
        , ("text/event-stream", .obj
            [ ("schema", .obj [("type", .str "string")])
            , ("x-itemSchema", eventItemSchemaOf (.obj [("anyOf", .arr
                [Json.Schema.toValue ev, Json.Schema.toValue m.schema])])) ]) ])])
  | some m, .eventStream =>
    .obj (fields ++ [("content", .obj [("text/event-stream", .obj
      [ ("schema", .obj [("type", .str "string")])
      , ("x-itemSchema", eventItemSchema m.schema) ])])])
  | none, _ => .obj fields

/-- A request body. Spec: `$request-body` requires `content`, so `schema` is
    NOT optional - a body without content is unrepresentable. -/
structure RequestBody where
  schema : Json.Schema
  /-- The media type the body is sent as — `Route.bodyFormat`'s, so the document
  says `application/x-www-form-urlencoded` for a form route rather than
  claiming every body is JSON. Required: a body whose media type the document
  invents is the drift this generator exists to prevent. -/
  mediaType : String
  description : Option String := none
  required : Bool := true

def RequestBody.toJson (b : RequestBody) : JsonValue :=
  let fields : List (String × JsonValue) := [
    ("required", .bool b.required),
    ("content", .obj [(b.mediaType, (MediaType.mk b.schema).toJson)])]
  match b.description with
  | some d => .obj (("description", .str d) :: fields)
  | none => .obj fields

/-! ## Request parameters and security (headers and cookies)

A route's declared reads (`Ndugueo.Reads`) project onto three different
OpenAPI 3.1 constructs, and which one is not a matter of taste:

* an ordinary header or cookie is a **Parameter Object** with `in: header` or
  `in: cookie`;
* `Authorization` is **not** a parameter. OpenAPI 3.1 §4.8.12.1: "If `in` is
  `"header"` and the `name` field is `"Accept"`, `"Content-Type"` or
  `"Authorization"`, the parameter definition SHALL be ignored." It is a
  **Security Scheme** (`type: http`, `scheme: basic|bearer`) plus a per-operation
  **Security Requirement**;
* a cookie that *is* a credential (a session) is likewise a security scheme,
  `type: apiKey, in: cookie`.

`Ndugueo.Reads` carries enough type information to route each read to the
right construct, and `ParamLocation` below has **no `header` inhabitant that a
reserved name can reach** — that is enforced one layer up, where a plain header
read must carry a proof that its name is not reserved. -/

/-- Where a parameter lives. Spec: `$parameter.in`. `query` is emitted for the
typed input of a bodyless route (`Method.bodyless`, `AnyRoute.toOperation`);
`path` is listed because the spec has it — Ndugueo has no path parameters. -/
inductive ParamLocation where
  | query | header | path | cookie
  deriving DecidableEq, Repr

-- One line on purpose: the stringly-typed gate (`test/StringlyTyped.lean`)
-- exempts this definition by its prefix, because it is the ONE place the
-- OpenAPI `in` vocabulary is spelled.
def ParamLocation.name : ParamLocation → String | .query => "query" | .header => "header" | .path => "path" | .cookie => "cookie"

/-- A Parameter Object. The schema is always a string — `{"type": "string"}`,
with an `enum` when the value is one of a fixed set: a header, cookie or query
value arrives as text, and pretending otherwise is the coercion `Ndugueo.Query`
refuses. -/
structure Parameter where
  name : String
  location : ParamLocation
  required : Bool
  description : Option String := none
  /-- The cases, when the value is an enumeration (a query field of an
  enumeration type). -/
  enum : Option (List String) := none
  deriving DecidableEq, Repr

def Parameter.toJson (p : Parameter) : JsonValue :=
  let fields : List (String × JsonValue) := [("name", .str p.name), ("in", .str p.location.name),
    ("required", .bool p.required),
    ("schema", .obj ([("type", .str "string")] ++
      p.enum.toList.map fun cs => ("enum", .arr (cs.map .str))))]
  match p.description with
  | some d => .obj (fields ++ [("description", .str d)])
  | none => .obj fields

/-- A Security Scheme Object, restricted to the kinds this framework can
enforce. -/
inductive SecurityScheme where
  /-- `type: http` with an RFC 9110 auth scheme. -/
  | http (scheme : AuthHeaders.Authorization.Scheme)
  /-- `type: apiKey, in: cookie`: a cookie that is a credential. -/
  | cookie (cookieName : String)
  deriving DecidableEq, Repr

/-- The key a scheme is registered under in `components.securitySchemes`, and
referenced by from an operation's `security`. One function, so the definition
and every reference to it cannot spell the key differently. -/
-- One line, exempt from the stringly-typed gate by prefix: the one spelling.
def cookieSchemeKeyPrefix : String := "cookie_"

def SecurityScheme.key : SecurityScheme → String
  | .http .basic => "basicAuth"
  | .http .bearer => "bearerAuth"
  | .http .dpop => "dpopAuth"
  | .cookie n => cookieSchemeKeyPrefix ++ n

/-- **Keys are injective**, so two different schemes can never be registered
under one key — which is what lets `buildDoc` list every route's schemes without
de-duplicating: equal keys are equal schemes, and the rendered object keeps one.
A `cookie_` prefix that some future scheme's fixed key also started with would
break this proof rather than silently merging two schemes. -/
theorem SecurityScheme.key_injective {s t : SecurityScheme} (h : s.key = t.key) : s = t := by
  have hl := congrArg String.toList h
  cases s with
  | http a => cases t with
    | http b => cases a <;> cases b <;> first | rfl | (simp [key] at hl)
    | cookie m => cases a <;> simp [key, cookieSchemeKeyPrefix, String.toList_append] at hl
  | cookie n => cases t with
    | http b => cases b <;> simp [key, cookieSchemeKeyPrefix, String.toList_append] at hl
    | cookie m =>
      simp only [key, String.toList_append, List.append_cancel_left_eq] at hl
      exact congrArg SecurityScheme.cookie (String.toList_inj.mp hl)

def SecurityScheme.toJson : SecurityScheme → JsonValue
  | .http s => .obj [("type", .str "http"),
      -- RFC 9449 §7.1 registers `DPoP` in the HTTP Authentication Scheme
      -- registry; OpenAPI 3.1 §4.8.27 takes a registered name, compared
      -- case-insensitively, written lower-case as the other two are.
      ("scheme", .str (match s with | .basic => "basic" | .bearer => "bearer" | .dpop => "dpop"))]
  | .cookie n => .obj [("type", .str "apiKey"),
      ("in", .str ParamLocation.cookie.name), ("name", .str n)]

/-- A declared cookie-name **family** — cookies whose names share a prefix, such
as the per-login `oidc_state_<state>`.

**OpenAPI cannot express this.** A Parameter Object names exactly one
parameter; there is no pattern form for `in: cookie`. So a family is emitted
under the `x-ndugueo-cookie-families` extension on the operation (§4.9 allows
`x-` extensions on an Operation Object), where a reader — or a tool that knows
the extension — can see it, and standard tooling will ignore it. Not faked as
a parameter named `oidc_state_*`, which would be a parameter no request ever
carries. -/
structure CookieFamilyDoc where
  prefix_ : String
  description : String
  deriving DecidableEq, Repr

def CookieFamilyDoc.toJson (f : CookieFamilyDoc) : JsonValue :=
  .obj [("prefix", .str f.prefix_), ("description", .str f.description)]

/-- An operation. Spec: `$operation` requires nothing, but we require
    `responses` deliberately - an endpoint with no documented response is
    not useful documentation. -/
structure Operation where
  responses : List (String × Response)
  summary : Option String := none
  description : Option String := none
  operationId : Option String := none
  requestBody : Option RequestBody := none
  tags : List String := []
  /-- Header and cookie parameters: the route's plain reads. -/
  parameters : List Parameter := []
  /-- Security requirements: a list of alternatives, each naming the scheme
  keys that must ALL be satisfied. `none` omits the field. -/
  security : Option (List (List String)) := none
  /-- Cookie-name families, under `x-ndugueo-cookie-families`. -/
  cookieFamilies : List CookieFamilyDoc := []
  /-- The handler's declared effects, under `x-formality-effects`: `Effects.Doc`
  (the type moved to formality-effects-doc; present only for a route
  whose handler is a program, because nothing is known of a legacy ambient one). -/
  effects : Option Effects.Doc := none

def Operation.toJson (o : Operation) : JsonValue :=
  let fields : List (String × JsonValue) := []
  let fields := if o.tags.isEmpty then fields
                else fields ++ [("tags", .arr (o.tags.map .str))]
  let fields := match o.summary with
    | some s => fields ++ [("summary", .str s)] | none => fields
  let fields := match o.description with
    | some d => fields ++ [("description", .str d)] | none => fields
  let fields := match o.operationId with
    | some i => fields ++ [("operationId", .str i)] | none => fields
  let fields := if o.parameters.isEmpty then fields
                else fields ++ [("parameters", .arr (o.parameters.map Parameter.toJson))]
  let fields := match o.requestBody with
    | some b => fields ++ [("requestBody", b.toJson)] | none => fields
  let fields := fields ++
    [("responses", .obj (firstByName (o.responses.map fun (k, v) => (k, v.toJson))))]
  let fields := match o.security with
    | some alts => fields ++ [("security", .arr (alts.map fun keys =>
        .obj (firstByName (keys.map fun k => (k, .arr [])))))]
    | none => fields
  let fields := if o.cookieFamilies.isEmpty then fields
                else fields ++ [("x-ndugueo-cookie-families",
                  .arr (o.cookieFamilies.map CookieFamilyDoc.toJson))]
  let fields := match o.effects with
    | some e => fields ++ [("x-formality-effects", e.toJson)]
    | none => fields
  .obj fields

/-- The info block. Spec: `$info` requires `title` and `version`. -/
structure Info where
  title : String
  version : String
  description : Option String := none
  summary : Option String := none

def Info.toJson (i : Info) : JsonValue :=
  let fields : List (String × JsonValue) := [("title", .str i.title), ("version", .str i.version)]
  let fields := match i.summary with
    | some s => fields ++ [("summary", .str s)] | none => fields
  match i.description with
  | some d => .obj (fields ++ [("description", .str d)])
  | none => .obj fields

/-- A path item: the operations available at one path. Spec: `$path-item`. -/
structure PathItem where
  operations : List (Method × Operation)

def PathItem.toJson (p : PathItem) : JsonValue :=
  .obj (firstByName (p.operations.map fun (m, o) => (m.name, o.toJson)))

/-- A whole OpenAPI document. Spec top level requires `openapi` and `info`;
    `paths` is optional but we always emit it. -/
structure Doc where
  info : Info
  paths : List (String × PathItem)
  openapi : String := "3.1.0"
  /-- `components.securitySchemes`, keyed by `SecurityScheme.key`. Omitted when
  empty. -/
  securitySchemes : List SecurityScheme := []

def Doc.toJson (d : Doc) : JsonValue :=
  let fields : List (String × JsonValue) := [
    ("openapi", .str d.openapi),
    ("info", d.info.toJson),
    ("paths", .obj (firstByName (d.paths.map fun (p, item) => (p, item.toJson))))]
  -- Every route lists its schemes, so one scheme is named once per route;
  -- `SecurityScheme.key` is injective (`key_injective`), so equal keys are
  -- equal schemes and the first of each is all of them.
  if d.securitySchemes.isEmpty then .obj fields
  else .obj (fields ++ [("components", .obj [("securitySchemes",
    .obj (firstByName (d.securitySchemes.map fun s => (s.key, s.toJson))))])])

end Ndugueo