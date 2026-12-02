-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The stack's JSON: the value, its parser and printer
-- (formality-parse), the codecs and their deriving handler (formality-json),
-- the schema, its validator and its deriving handler (formality-json-schema).
-- All Lean-free at run time; the handlers are meta-only.
public import Ndugueo.Stream
public import Ndugueo.ResponseFields
public import Ndugueo.SecurityHeaders
public import Ndugueo.Error
public import Ndugueo.PathNorm
-- `parseFormBody`, for a form body (`decodeForm`). Reached through
-- `AuthHeaders.Authorization` until that module stopped importing it.
public import Url.Query
public import Rfc3986.Grammar
public import Rfc3986.Dereference
public import Ndugueo.Effect
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time: `Ndugueo.All` walks the
-- closure (`#forbid_runtime_imports … : Lean`); this is the compiler's rule.
#lean_free_at_runtime

public section
@[expose] section
open Std.Async Std.Http Std
open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

universe v

namespace Ndugueo

/-- The two schemas of a response that may be preceded by events
(`ApiType.eventsThen?`): the value's, and one event's. -/
structure EventsThenSchema where
  value : Json.Schema
  event : Json.Schema

/-- **A type a route reads or writes**: its codec (formality-json's `Encode`,
`Decode`) and the schema it publishes (formality-json-schema's `HasSchema`).
`deriving ApiType` writes them (`Ndugueo.Deriving`) together with two proofs —
`Json.LawfulCodec` (the round trip) and `Json.Schema.Conforms` (every value the
encoder writes validates against the schema) — and any type with the three
instances is one (the low-priority instance below).

**`Conforms` is a route's OUTPUT obligation, not the class's** :
`Route.outConforms` requires it of `Out`, so the response schema an OpenAPI
document publishes is a true statement about every response the route can
send (`AnyRoute.response_conforms`). An input type need not prove it, and one
cannot always: a `FormBody F` holds the entries a browser sent, and its schema
describes what a page of `F` produces; the server validates a request against
the schema, which is the claim that matters for input (`decodeValidated`).

Nor is `Json.LawfulCodec` required: a type whose round trip is false — a
`JsonValue` field, whose decoder refuses repeated names its encoder can write —
is still a legitimate input; it derives the classes by name instead of
`deriving ApiType`. -/
class ApiType (α : Type) extends Json.Encode α, Json.Decode α, Json.Schema.HasSchema α where
  /-- **An input a browser constructs with an HTML form** decodes itself from
  the submitted `(name, value)` pairs — percent-decoded, in order, duplicates
  KEPT — through that form (`Ndugueo.FormBody`, `Html.Form.decode`), so a
  repeated key is refused rather than resolved. `none` for every other type,
  and a route cannot declare `bodyFormat := .form` on one (`Route.formTyped`):
  the legacy reading — the pairs as a JSON object of strings, first of a
  repeated key winning (`queryToJson_first_wins`) — is gone (2026-11-23). -/
  fromForm? : Option (List (String × String) → Except FrameworkError α) := none
  /-- **The schema of one event, for a type sent as a stream of them**
  (`EventStream Ev`: `schemaOf Ev`). A stream has no JSON value of its own —
  its envelope carries its body — so its `Encode` writes `null` and its schema
  is `null`, which `Conforms` then truthfully covers; what the OpenAPI
  document publishes for the route is this schema, as the event schema
  (`AnyRoute.responseSchema`). `none` for every other type. -/
  eventSchema? : Option Json.Schema := none
  /-- **For a value that may be preceded by events** (`Ndugueo.Answered Ev A`,
  the output of a route whose handler streams `Ndugueo.EventsThen Ev A`): the
  schema of the value `A` — what an `application/json` answer carries, and the
  last event of a `text/event-stream` one — and the schema of one event `Ev`.
  The document publishes both media types (`Ndugueo.OpenApi.Response`'s
  `precededBy`). `none` for every other type. (2026-11-21.) -/
  eventsThen? : Option EventsThenSchema := none

/-- **A type whose form body is decoded by a form** — a route's certificate for
`bodyFormat := .form`. The only instance is `FormBody F`'s (`Ndugueo.Form`),
whose decoder is the form `F` itself; so an input that is not a form has no
inhabitant of this class, and a route that declares a form body on one does not
compile (`Route.formTyped`).

The class exists rather than a bare `ApiType.fromForm?.isSome` obligation so
that the proof is discharged where the decoder is KNOWN (`Ndugueo.Form`'s
instance), not at every use site, where `ApiType` is a parameter and its
`fromForm?` cannot be reduced. -/
class FormDecoded (α : Type) [ApiType α] where
  /-- There is a decoder for this type's form body. -/
  decodes : (ApiType.fromForm? (α := α)).isSome = true


instance (priority := low) {α : Type} [Json.Encode α] [Json.Decode α] [Json.Schema.HasSchema α] :
    ApiType α := {}

/-- **An `ApiType` through a wire type**: `α` is written as `toWire a` and read
back through `ofWire`, and publishes `W`'s schema. For an output whose JSON form
is a projection of it — a result carrying a cookie or a status line that is not
in the body — with `W` a structure that derives `ApiType`, so the codec, the
schema and their agreement are derived rather than written twice by hand.
`Conforms` follows from `W`'s (`ApiType.via_conforms`). -/
@[instance_reducible] def ApiType.via {α W : Type} [ApiType W] (toWire : α → W)
    (ofWire : W → Except Json.DecodeError α) : ApiType α where
  encode a := Json.encode (toWire a)
  decode v := Json.decode (α := W) v >>= ofWire
  schema := Json.Schema.schemaOf W

/-- **What a type `via` a wire writes validates against the wire's schema.** -/
theorem ApiType.via_conforms {α W : Type} [ApiType W] [Json.Schema.Conforms W] (toWire : α → W)
    (ofWire : W → Except Json.DecodeError α) :
    @Json.Schema.Conforms α (ApiType.via toWire ofWire).toHasSchema (ApiType.via toWire ofWire).toEncode :=
  @Json.Schema.Conforms.mk α (ApiType.via toWire ofWire).toHasSchema (ApiType.via toWire ofWire).toEncode
    fun a => Json.Schema.Conforms.valid (toWire a)

/-- **A stream of `Ev`, as a route's output.** Its own JSON form is `null` (the
envelope sends the stream, `EventStream.envelope`; `null` is what a route's
`body` records, as for a redirect), its schema `null`, so `Conforms` holds of
what it encodes; the schema the document publishes is `Ev`'s, as the schema of
each event (`eventSchema?`), and each event is `Ev`'s encoding
(`EventStream.toResponse`), so `Ev`'s `Conforms` is the event-level claim. No
JSON value decodes to a stream. -/
instance {Ev : Type} [ApiType Ev] : ApiType (EventStream Ev) where
  encode _ := .null
  decode _ := .error (.here (.other "an event stream is not a JSON value"))
  schema := Json.Schema.null
  eventSchema? := some (Json.Schema.schemaOf Ev)

/-- What a stream's `Encode` writes (`null`) validates against its schema
(`null`): the route-level claim, truthfully. The claim about its EVENTS is
`Ev`'s own `Conforms`. -/
instance {Ev : Type} [ApiType Ev] : Json.Schema.Conforms (EventStream Ev) :=
  ⟨fun _ => Json.Schema.validateJson_null⟩

/-- **A stream of `Ev` whose frames the handler computed**, as a route's output
(`Ndugueo.EventBatch`). Like `EventStream`'s: its own JSON form is `null` (the
envelope sends the frames), its schema `null`, and the schema the document
publishes is `Ev`'s, as the schema of each event (`eventSchema?`). No JSON
value decodes to a batch. -/
instance {Ev : Type} [ApiType Ev] : ApiType (EventBatch Ev) where
  encode _ := .null
  decode _ := .error (.here (.other "a batch of events is not a JSON value"))
  schema := Json.Schema.null
  eventSchema? := some (Json.Schema.schemaOf Ev)

/-- What a batch's `Encode` writes (`null`) validates against its schema
(`null`); the claim about its EVENTS is `Ev`'s own `Conforms`. -/
instance {Ev : Type} [ApiType Ev] : Json.Schema.Conforms (EventBatch Ev) :=
  ⟨fun _ => Json.Schema.validateJson_null⟩

structure NoBody where
deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

/-- Parse a dotted-quad address. `none` for anything malformed — a listener
should refuse to start rather than fall back to a broader interface than the
caller asked for, which is how a service meant for localhost ends up on the
network.

**The grammar is RFC 3986's `IPv4address`** (§3.2.2, Appendix A: four
`dec-octet`s joined by `.`), decided by `formality-rfc3986`'s ABNF matcher, and
the octets are its `decValue`s. Until 2026-11-15 this was
`(s.splitOn ".").map String.toNat?` with a `< 256` check, which differed from
the dotted quad in two ways nobody had asked for:

* `String.toNat?` skips `_` digit separators, so `"192.0.2._7"` bound
  `192.0.2.7` — a spelling no operator means and no other tool reads that way;
* it accepted leading zeros, so `"0192.0.2.7"` bound `192.0.2.7`, while
  `inet_aton` and every BSD-derived resolver read a leading `0` as **octal**
  (`0192` is 194, an address nobody who wrote it meant). Two readers of one
  configuration value disagreeing about which host it names is the confusion an
  SSRF filter is bypassed with. RFC 3986's `dec-octet` has no leading zeros, so
  neither reading arises.

Both are refusals of operator input, never of a peer's, so the narrowing costs
no interoperability (the project's rule, *strict in what we produce; careful in
what we
refuse*). It also made the parse **kernel-reducible**: `String.splitOn` and
`String.toNat?` are well-founded recursion over `String.Pos`, which the kernel
does not unfold, so every theorem about a literal address had to be
`native_decide`. The RFC 3986 matcher works on `List Char` by
structural recursion, so they are kernel-checked now.

TheoDD-comment-required: regression theorem added —
  `Ndugueo.parseIPv4_isSome_iff` (accepted exactly when RFC 3986's `IPv4address`
  matches, for every string) and `Ndugueo.parseIPv4_rejects_separator_and_zeros`
  (the two spellings above); reverting to the `toNat?` reader breaks both. -/
def parseIPv4 (s : String) : Option Net.IPv4Addr :=
  if Rfc3986.Abnf.accepts Rfc3986.Grammar.IPv4address s.toList then
    match (Rfc3986.splitAll '.' s.toList).map Rfc3986.decValue with
    | [a, b, c, d] => some (Net.IPv4Addr.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8)
    | _ => none
  else none

/-- The raw pieces of a request the dispatcher hands to `AnyRoute.run`.

Everything a route can learn about a request passes through here, and from
here only through `capture` — which consults only the header fields the route
declared (`Ndugueo.capture_congr`). `fieldLines n` is every line the request
carried under the field name `n`, in order. -/
structure RawRequest where
  body : String := ""
  query : Array (String × String) := #[]
  fieldLines : Std.Http.Header.Name → List String := fun _ => []
  /-- **The dispatcher's reading of the clocks for this request**
  (`Ndugueo.RequestTime`), stamped by `handleAdmitted` (`RawRequest.stamp`).
  `none` for a request built anywhere else — a test's `{}` — and then every
  expiry check on its context refuses (`RequestContext.isBefore`): a missing
  reading fails closed. Added 2026-11-10. -/
  time : Option RequestTime := none

/-- **Stamp a request with the dispatcher's reading** — the one way a
`RawRequest` acquires a time. -/
def RawRequest.stamp (t : RequestTime) (req : RawRequest) : RawRequest :=
  { req with time := some t }

/-- **Why a request's content could not be read as the route's body**
: over the app's bound, or not UTF-8 text. A value, answered
through the typed channel like every other refusal before the handler —
until 2026-11-13 both were a THROW from `Host.body`, outside the dispatcher's
`protect`, and both hosts answered a bodyless, undated `500`
(the Worker host's outbound-escape note proposed this type). -/
inductive BodyRefusal where
  /-- More than `limit` bytes (the app's `maxBodySize`). -/
  | tooLarge (limit : UInt64)
  /-- The bytes are not UTF-8. -/
  | notUtf8
  deriving DecidableEq, Repr

/-- **How a body refusal is answered**: `413 Content Too Large` (RFC 9110
§15.5.14) for a body over the bound, `400` for one that is not text. A JSON
body like the other framework refusals; no field that names the request. -/
def BodyRefusal.response : BodyRefusal → HttpErrorResponse
  | .tooLarge _ => { status := .payloadTooLarge, body := strObj [("error", "content_too_large")] }
  | .notUtf8 => { status := .badRequest, body := strObj [("error", "body_not_utf8")] }

/-- **The content, as the route's text**: refused over `limit` bytes, then
refused unless UTF-8. The one function both hosts read a body with — the
native host over the bytes `Std.Http` streamed (at most `limit + 1` of them),
the Worker over the bytes its driver answered the `body` crossing with — so
the bound and the encoding are decided once. -/
def bodyText (limit : UInt64) (bytes : ByteArray) : Except BodyRefusal String :=
  if bytes.size.toUInt64 > limit then .error (.tooLarge limit)
  else match String.fromUTF8? bytes with
    | some s => .ok s
    | none => .error .notUtf8

/-- **The context the dispatcher builds for a request**: the declared reads
(`captureAt`), at the request's time. `AnyRoute.run` builds exactly this
(`AnyRoute.prepare_context`), so a guard, a handler and a program all see its
`time?`, which is `req.time` (`RawRequest.context_time`). -/
def RawRequest.context (req : RawRequest) (rs : Reads) : RequestContext rs :=
  captureAt req.time rs req.query req.fieldLines req.body

/-- **The head of a request, as a route declaring `rs` sees it** — what its
screen (`Route.screen`) is handed: the declared reads, with no body and no
reading of the clocks (`RequestContext.head`). -/
def RawRequest.headContext (req : RawRequest) (rs : Reads) : RequestContext rs :=
  (req.context rs).head

/-- **The head is the query and the field lines, and nothing else of the
request**: two requests that agree on those have the same head, whatever their
bodies and readings. -/
theorem RawRequest.headContext_eq (req : RawRequest) (rs : Reads) :
    req.headContext rs = captureAt none rs req.query req.fieldLines "" :=
  captureAt_head _ _ _ _ _

/-- The head does not depend on the body or the reading. -/
theorem RawRequest.headContext_congr {req req' : RawRequest} (rs : Reads)
    (hq : req.query = req'.query) (hf : req.fieldLines = req'.fieldLines) :
    req.headContext rs = req'.headContext rs := by
  rw [headContext_eq, headContext_eq, hq, hf]

/-- **What the checks before the body see** (the body-after-the-guard rule): the
declared reads at the request's reading of the clocks, and NO body — the
required reads and the guard decide before a byte of the content is read, so
they are handed a context whose `rawBody` is empty whatever the request
carries. The handler's context is `RawRequest.context`, built after the body
is read (`AnyRoute.runStaged`).

A guard therefore cannot depend on the body (`guardContext_congr`); that it
also cannot *ask* for it is the honest wall: `RequestContext.rawBody` is a
field of the one context type, so a guard that reads it compiles and reads
`""`. -/
def RawRequest.guardContext (req : RawRequest) (rs : Reads) : RequestContext rs :=
  captureAt req.time rs req.query req.fieldLines ""

/-- **The guard's context is the query, the field lines and the reading, and
nothing else of the request**: not the body. -/
theorem RawRequest.guardContext_congr {req req' : RawRequest} (rs : Reads)
    (hq : req.query = req'.query) (hf : req.fieldLines = req'.fieldLines)
    (ht : req.time = req'.time) : req.guardContext rs = req'.guardContext rs := by
  unfold guardContext; rw [hq, hf, ht]

/-- **The guard's context is the handler's, with the body left out.** -/
theorem RawRequest.guardContext_eq_context (req : RawRequest) (rs : Reads) :
    req.guardContext rs = ({ req with body := "" } : RawRequest).context rs := rfl

/-- The request body parsed as `application/x-www-form-urlencoded`.

Delegates to `Url.parseFormBody`, so `+` decodes to a space — the rule
that media type defines, and the one that differs from a generic URI query.
Returns `#[]` on a malformed body rather than a partial parse: a form that does
not decode is not a form with some fields missing. A field that is not text —
not UTF-8, or carrying `%00` (RFC 3986 §7.3) — is dropped
(`Url.textPairs`). -/
def RequestContext.formParams {rs : Reads} (c : RequestContext rs) : Array (String × String) :=
  match Url.parseFormBody c.rawBody.toUTF8 with
  | .ok pairs => Url.textPairs pairs
  | .error _ => #[]

/-- Look up one form field. First occurrence wins, and `formParamCount` reports
repeats, for the same reason `param?` does: `code=good&code=evil` in a form body
is the same attack as in a query. -/
def RequestContext.formParam? {rs : Reads} (c : RequestContext rs) (key : String) : Option String :=
  c.formParams.findSome? fun (k, v) => if k == key then some v else none

/-- Look up one query parameter. First occurrence wins, and repeats are visible
in `query` for a caller that needs to reject them — `?code=good&code=evil` is
the same attack shape as a duplicate JSON claim. -/
def RequestContext.param? {rs : Reads} (c : RequestContext rs) (key : String) : Option String :=
  c.query.findSome? fun (k, v) => if k == key then some v else none

/-- How many times a parameter appears. A route handling a security-relevant
parameter should reject anything but one. -/
def RequestContext.paramCount {rs : Reads} (c : RequestContext rs) (key : String) : Nat :=
  c.query.foldl (fun n (k, _) => if k == key then n + 1 else n) 0

/-- How a request body is turned into a route's typed input. See `Route.bodyFormat`.

Three cases, because there are three things a server can honestly do with a
body: decode it as JSON, decode it as an HTML form, or hand it over untouched.
The first two produce the route's `In` through one `ApiType` — the parser, the
schema and the OpenAPI entry stay one fact whichever wire format carried it. -/
inductive BodyFormat where
  /-- `application/json`, validated against `In`'s schema, then decoded. -/
  | json
  /-- `application/x-www-form-urlencoded` — what a browser's `<form
  method="post">` sends. Decoded by `decodeFormBody`, and ONLY by the form the
  route's input carries: `Html.Form` (`Ndugueo.FormBody F`, `ApiType.fromForm?`),
  so duplicates, unknown keys, missing controls and values the control cannot
  send are refused, each control's values checked against what it can send.
  A route whose input has no form cannot declare this (`Route.formTyped`); the
  legacy path — the pairs as a JSON object of strings (`queryToJson`, first of
  a repeated key) — is gone (2026-11-23), because it resolved the
  request's ambiguity instead of refusing it. -/
  | form
  /-- Not decoded. `In` is decoded from `{}` (`NoBody`, in practice) and the
  bytes reach the handler as `RequestContext.rawBody`. -/
  | raw
  deriving Repr, DecidableEq, Inhabited

/-- The media type a body format accepts, as OpenAPI names it. `none` for
`.raw`: the framework does not know the grammar, so it does not publish one. -/
def BodyFormat.mediaTypeName : BodyFormat → Option String
  | .json => some "application/json"
  | .form => some "application/x-www-form-urlencoded"
  | .raw => none

structure Route (Deps In Out Err : Type) [ApiType In] [ApiType Out] [ApiErrorLike Err] where
    method : Method
    path : String
    summary : Option String := none
    description : Option String := none
    /-- The headers and cookies this route reads. See `Ndugueo.Reads`.

    The declaration is the route's whole view of the request beyond its typed
    input and query: `handlerWithCtx` and the guard in `AnyRoute.provide`
    receive a `RequestContext reads`, whose accessors demand a proof that the
    name asked for is declared here — so reading an undeclared header or cookie
    does not compile. The same list is what the server captures and what the
    OpenAPI document publishes. Empty by default: a route that reads nothing
    sees nothing. -/
    reads : Reads := []
    /-- The declaration is well-formed (`Reads.wellFormed`): no cookie or header
    declared twice, no family that aliases a declared name, at most one
    `Authorization`. Checked by `decide` where the route is written. -/
    readsOk : Reads.wellFormed reads = true := by
      first | decide | fail "this route's `reads` is not well-formed: a cookie or header is declared twice, a cookie family's prefix aliases a declared name or another family, or `Authorization` is declared twice"
    /-- **The pre-authentication screen**: a refusal decided from the head of
    the request alone, or `none` to let it through. The FIRST check the
    dispatcher makes (`AnyRoute.checks`), before the required reads, the guard
    and the decoder — so a screened request is answered with the screen's
    refusal whatever its credentials and body, and no guard, decoder or
    handler runs on it (`AnyRoute.prepare_screened`).

    What it is for: a rule that needs no secret and must hold before anyone is
    identified — MCP's `Origin` check (Streamable HTTP, "Security Warning",
    the DNS-rebinding defence), which a protocol server registers on every
    guarded route. What it sees is `RequestContext.head`: the declared reads,
    with no body and no reading of the clocks, and no environment. So a screen
    reads only names the route declared (and the OpenAPI document publishes),
    cannot read the body or the time, and cannot consult a secret or a store:
    those are not in its argument.

    Added 2026-11-11. Until then a
    package wanting this composed it into the guard, and Ndugueo's required
    reads still answered first. -/
    screen : RequestContext reads → Option Refusal := fun _ => none
    /-- **The refusals the screen may answer, declared**
    2026-11-11). The screen is a function, so its refusals cannot be read off
    it; the route lists their shapes here, `screenDeclared` holds the screen to
    the list, and the OpenAPI document publishes the list
    (`AnyRoute.refusalDocs`). Empty for the default screen, which refuses
    nothing. -/
    screenRefusals : List RefusalShape := []
    /-- **The screen refuses only with a declared shape.** For the default
    screen, by its having no refusal; a route that sets a screen proves it
    where the screen is written (the protocol layer's `originScreen_declared`). -/
    screenDeclared : ∀ ctx f, screen ctx = some f → f.shape ∈ screenRefusals := by
      first | (intro _ _ h; cases h; done) | fail "this route sets a `screen` that may refuse: declare the shapes of its refusals in `screenRefusals` and prove `screenDeclared` (every refusal the screen returns has a declared shape) — the OpenAPI document publishes exactly the declared list"
    handler : Deps -> In -> ContextAsync (Except Err Out)
    /-- A handler that also sees the request context. When present it is used
    instead of `handler`; `handler` remains for the common case where a route
    needs only its typed input. -/
    handlerWithCtx : Option (Deps -> In -> RequestContext reads -> ContextAsync (Except Err Out)) := none
    /-- How this route's request body becomes its typed input `In`.

    `.json` for every API route, which is why it is the default. `.form` for a
    route an HTML `<form method="post">` submits to: the body is decoded through
    the SAME `ApiType In` a JSON body is, so the form's fields are the route's
    input type and appear in its schema and OpenAPI entry. `.raw` for a body
    that is not decoded into `In` at all — a webhook signed over its exact
    bytes, a protocol endpoint whose grammar the handler owns — where `In` is
    `NoBody` and the content reaches the handler as `ctx.rawBody`.

    A route-level fact rather than something inferred from `Content-Type`,
    because inferring it means an attacker chooses which parser runs. A route
    that accepts a form accepts a form; a client claiming otherwise is wrong,
    not authoritative.

    Was `jsonBody : Bool` until 2026-10-11. A boolean had room for "JSON" and
    "not JSON", and "not JSON" meant "the handler parses it" — so every form
    in the tree was read with a string key (`params.find? (· == "body")`), the
    exact compromise this framework exists to refuse. `.form` is the third case
    the boolean could not say. See `BodyFormat`. -/
    bodyFormat : BodyFormat := .json
    /-- **A `.form` route's input carries the form that decodes it.**

    `decodeFormBody` decodes a form body through `ApiType.fromForm?` and
    nothing else; this field is the proof that there is such a decoder, so a
    route that declares `bodyFormat := .form` on an input without one does not
    compile. Since 2026-11-23: before it, `decodeFormBody` fell
    back to reading the pairs as a JSON object of strings (`queryToJson`),
    which kept the FIRST of a repeated key — `body=good&body=evil` became
    `body=good`, while every component downstream might read `evil`. The
    typed reading refuses the request instead (`Html.Form.Refusal`), and this
    proof is what says every `.form` route has it.

    Vacuous for every other `bodyFormat`, which is why the default discharges
    it by `cases`; a `.form` route gets `decide` on `fromForm?`, and one whose
    input has no form gets the message below. -/
    formTyped : bodyFormat = .form → (ApiType.fromForm? (α := In)).isSome = true := by
      first
      | (intro _; exact FormDecoded.decodes)
      | (intro h; cases h; done)
      | fail "this route declares `bodyFormat := .form` on an input that has no form: `ApiType.fromForm?` is `none`. Declare its input as `Ndugueo.FormBody F` (F an `Html.Form.Form`, from `derive_form_for In` and `In.FormFor`, or `Html.Form.Form.ofRecord`) so the body is decoded by the page's own form — the legacy JSON bridge, first-of-a-repeated-key, is gone"
    /-- **Legacy.** Query parameters a handler decodes itself with
    `decodeQuery T`, published as OpenAPI `in: query` Parameter Objects with
    `queryParamsOf T` (2026-10-14, a flashcard app).

    Superseded 2026-10-17: a route on a bodyless method
    (`Method.bodyless`: GET, HEAD, DELETE) takes its TYPED INPUT `In` from the
    query string (`AnyRoute.decodeInput`), and the document lists `In`'s
    properties as its query parameters (`AnyRoute.queryInputParams`) — one type,
    named once, so the parser, the schema, the OpenAPI entry and the API surface
    cannot disagree. This field names the type a second time, which is the
    convention the framework exists to refuse; it remains only until the routes
    that set it move their query type into `In`. -/
    queryParams : List Parameter := []
    /-- **What this route's program may do** (2026-11-10; `Ndugueo.Effect`):
    the kinds of operation its `program` may perform, declared like `reads` —
    a reader of the route, and of its OpenAPI entry (`x-formality-effects`),
    sees what the handler may do without reading it. The `program`'s type is
    indexed by this list, so an operation outside it does not compile, and the
    list cannot be understated to get past `safeOk`.

    Meaningless for a route with no `program` (a legacy ambient handler, whose
    `IO` can do anything): such a route is counted by `Ndugueo.Census`, not
    trusted. -/
    footprint : Effect.Footprint := []
    /-- A reviewed reason this route, on a safe method, may mutate
    (`Effect.Exemption`, a closed enum citing its section). `none` for every
    route but one a protocol forces. -/
    exemption : Option Effect.Exemption := none
    /-- **RFC 9110 §9.2.1, at the route's definition**: on GET, HEAD or OPTIONS,
    unless exempted, the footprint holds no `mutate` kind. By `decide`, where
    the route is written; `test/SafeMethod.lean` pins the message. -/
    safeOk : method.isSafe = true → exemption = none → Effects.NoMutate Effect.safety footprint := by
      first | decide | (intro _ _; decide) | fail "this route is on a safe method (GET, HEAD or OPTIONS: RFC 9110 §9.2.1) and its footprint holds a mutating kind (Ndugueo.Effect.safety); a state change belongs on POST, PUT, PATCH or DELETE, or — only where a protocol mandates it — under a reviewed Ndugueo.Effect.Exemption"
    /-- **The handler, as a program** (`Ndugueo.Effect.Program`): what it does,
    as data, under `footprint`. When present it is what the dispatcher runs —
    by interpreting it (`Route.runProgram`), with only the read capability on
    a safe method — and `handler`/`handlerWithCtx` are not called
    (`AnyRoute.invoke_program`). A program cannot perform `IO`: there is no
    constructor that holds an action, so nothing outside `footprint` is
    reachable from it.

    `none` is the legacy ambient handler: `handler`/`handlerWithCtx`, in
    `ContextAsync`, counted by `Ndugueo.Census` until every route is migrated
    and the escape is deleted (the handler design's §5). -/
    program : Option (Deps → In → RequestContext reads → Effect.Program footprint (Except Err Out)) := none
    /-- **The response schema the document publishes is true**: every value
    `Out`'s encoder writes validates against `Out`'s schema
    (`Json.Schema.Conforms`, a `Prop` — free at run time). `deriving ApiType`
    proves it for a derived type; a hand-written output proves it with its
    instance, or the route does not compile. `AnyRoute.response_conforms`
    reads it. (The old `ApiType` deriver's schema half and
    its emitter agreed by convention only.) -/
    outConforms : Json.Schema.Conforms Out := by
      first | infer_instance | fail "this route's output type has no `Json.Schema.Conforms` instance: the response schema the OpenAPI document publishes must be proved true of every value its encoder writes. `deriving ApiType` proves it; a hand-written `Json.Encode` needs its own `Conforms` instance."

/-- **The ambient handler of a route whose body is its `program`.** Never
called: the dispatcher runs `program` when it is present
(`AnyRoute.invoke_program`). Named, rather than a stub per route, so that "this
route has no ambient body" is one greppable fact; it throws, so a dispatcher
defect that reached it would be loud — the 500 of `handlerFailureResponse`,
and a `handlerThrew` event naming the route. -/
def Route.noAmbient {Deps In Out Err : Type} : Deps → In → ContextAsync (Except Err Out) :=
  fun _ _ => throw (IO.userError
    "Ndugueo: the ambient handler of a program route was called — a dispatcher defect (AnyRoute.invoke_program)")

/-- **Run this route's program**, in any monad, given the handlers. On a safe
method without an exemption the program is run by `Effect.execSafe` with the
READ handlers only (`Effect.Handlers.toRead`): the write handler is not passed
to the interpreter at all, and `safeOk` is what lets `execSafe` answer a write
with `absurd`. Otherwise with the full handlers.

Generic in the monad, so the dispatcher (`ContextAsync`, the app's `Caps`) and
the model (`StateM Effect.World`) run the same function
(`Ndugueo.SafeMethods.runProgram_model`). -/
def Route.runProgram {Deps In Out Err : Type} [ApiType In] [ApiType Out] [ApiErrorLike Err]
    {m : Type → Type v} [Monad m] (r : Route Deps In Out Err) (h : Effect.Handlers m) {α : Type}
    (p : Effect.Program r.footprint α) : m α :=
  if hs : r.method.isSafe = true ∧ r.exemption = none then
    Effect.execSafe h.toRead (r.safeOk hs.1 hs.2) p
  else Effect.exec h p

/-- On a safe method without an exemption, `runProgram` is `execSafe` with the
read handlers. -/
theorem Route.runProgram_safe {Deps In Out Err : Type} [ApiType In] [ApiType Out] [ApiErrorLike Err]
    {m : Type → Type v} [Monad m] (r : Route Deps In Out Err) (h : Effect.Handlers m) {α : Type}
    (p : Effect.Program r.footprint α) (hm : r.method.isSafe = true) (he : r.exemption = none) :
    r.runProgram h p = Effect.execSafe h.toRead (r.safeOk hm he) p := by
  unfold Route.runProgram
  split
  · rfl
  · rename_i h; exact absurd (And.intro hm he) h

def pureRoute {Deps In Out : Type} [ApiType In] [ApiType Out] [Json.Schema.Conforms Out]
  (method : Method) (path : String)
  (summary : Option String := none)
  (description : Option String := none)
  (handler : In -> Out) : Route Deps In Out Empty :=
  { method, path, summary, description, handler := fun _ i => pure (Except.ok (handler i))}

/-- A response body other than the serialised `Out`: bytes of a stated media
type, a stream a host runs while it is sent, or a stream whose frames are
already a value.

**One field, three cases** (`bytes`, `stream`, `events`), rather than
a `stream` field beside `body`: two fields that could both be set is a
response with two bodies, and a rule about which one wins is a rule someone
gets wrong. -/
inductive Content where
  /-- These characters, sent as this media type. -/
  | bytes (mediaType : Rfc9110.MediaType) (text : String)
  /-- A `text/event-stream`, produced while it is sent (`Ndugueo.Stream`). A
  host needs `IO` to run its producer: a native host streams it, and a host
  without `IO` (a Worker host) cannot serve it — `events` is what such a
  program produces instead. -/
  | stream (s : ResponseStream)
  /-- **A `text/event-stream` whose frames are this value** (`EventBatch`): the
  document `streamWrites` makes of them, so every host can send it, in the same
  bytes. -/
  | events (frames : List Whatwg.EventStream.Frame)

/-- What a handler produced, plus the response envelope around it.

**Why the envelope is separate from the payload.** The payload is the value the
route's `Out` type describes, and it is what the derived schema and the generated
OpenAPI document are about. Status, headers and cookies are *transport*: they do
not appear in the schema and must not, or the document would start describing
things it cannot check. Keeping them in a distinct field means widening the
response channel costs nothing in the guarantee that a route's schema and its
handler cannot disagree.

Every field defaults, so a handler that returns a plain value — which is every
handler written before this existed — produces `Envelope.plain` and behaves
exactly as it did. -/
structure Envelope where
  /-- Override the success status. `none` means 200, or 302/303 if `location`
  is set. -/
  status : Option Status := none
  /-- `Location`, for a redirect. Setting it makes the default status 303 (See
  Other), which is the correct redirect after a POST: 302 historically let
  clients rewrite the method, and RFC 9110 §15.4.4 says 303 always means "GET
  the other thing". -/
  location : Option String := none
  /-- **The untyped channel**: extra response fields, name and value — the
  escape hatch for a field with no typed channel yet.

  What it may not carry, each refused with a `500` by `applyEnvelope`
  (`Envelope.fieldsRefused`, `Ndugueo.WireFields`) rather than sent:
  a reserved name (`isReservedHeader`: a field with a typed channel, a
  framework-owned field such as `Content-Type` or `Date`, CORS, a validator);
  a name `Std.Http` would rewrite or a value it would trim or drop; and a name
  that occurs twice in the response (RFC 9110 §5.3), whether twice here or
  once here and once in a typed field. Every use is counted
  (`Ndugueo.untypedFieldNames`). -/
  headers : List (String × String) := []
  /-- `Set-Cookie` headers, one per cookie, in order.

  **Checked cookies, not strings.** Until 2026-10-18 this was `List String`, so
  `Rfc6265`'s guarantees reached only callers that chose to render through
  it, and `cookies := ["sid=x"]` compiled. A `SetCookie.Checked` carries the
  proof that it renders (`SetCookie.check` builds one, or refuses), so a
  hand-written cookie string has no inhabitant here, and `applyEnvelope` has no
  `none` to drop. `Ndugueo.Theory.responseHeaders_setCookies` states the
  dispatcher side: the `set-cookie` headers it emits are exactly these
  cookies' headers. -/
  cookies : List Rfc6265.SetCookie.Checked := []
  /-- Send this body instead of the serialised `Out`, with this content type.

  A route still declares a typed `Out` -- the schema and the OpenAPI entry come
  from it as before -- but a response that is a *page* rather than a value can
  say so. Without this, every route is `application/json`, and anything that
  must return HTML (a consent screen, an account chooser, an error page a human
  reads) has to live outside the route table entirely.

  `Out` remains the source of truth for the schema, so this widens only the
  transport, which the OpenAPI document does not describe and should not. The
  same reasoning as `location` and `cookies`: those are not values either.

  The content type is a `Rfc9110.MediaType`, not a `String`. It was a
  string pair for about an hour, and in that hour an HTML page shipped as
  `text/plain` because a hand-written header was overridden and nothing
  complained. A media type decides how a browser interprets bytes -- `text/html`
  where `text/plain` was meant renders attacker-controlled text as markup -- so
  it is exactly the kind of value that must not be a spelling. -/
  body : Option Content := none
  /-- **Who may frame this response.** `deny` unless the route says
  otherwise, and "another origin" cannot be said (`Framing` has no such
  constructor). Rendered as `X-Frame-Options` and as the CSP
  `frame-ancestors` directive, on every response `responseHeaders` builds
  (`Ndugueo.SecurityHeaders`; RFC 9700 §4.16). -/
  framing : Framing := .deny
  /-- **The page's content policy**, if it has one: what it may load and run.
  Sent in the one `Content-Security-Policy` header, after which the framework
  appends `frame-ancestors` from `framing`. `none` sends `frame-ancestors`
  alone. -/
  csp : Option CspPolicy := none
  /-- **The page's `Referrer-Policy`**, if it sets one. `none` leaves the
  browser's default. -/
  referrer : Option ReferrerPolicy := none
  /-- **The response's caching policy** (RFC 9111 §5.2.2), if it states one:
  one `Cache-Control` field, rendered by `CacheControl.render`. An event
  stream without one is sent `no-cache` (`Ndugueo.streamCacheControl`).
  The one source of that field: `cache-control` is a reserved name of the
  untyped `headers` channel (`reservedHeaderNames`, since 2026-11-10).
  (`Ndugueo.ResponseFields`, 2026-11-10.) -/
  cacheControl : Option CacheControl := none
  /-- **`Allow`** (RFC 9110 §10.2.1): the methods the target resource
  supports, if the response states them. The one source of that field on a
  routed response: `allow` is a reserved name of the untyped `headers`
  channel (`reservedHeaderNames`, since 2026-11-10). (`Ndugueo.ResponseFields`,
  2026-11-10.) -/
  allow : Option (List Method) := none
  /-- **The `WWW-Authenticate` challenges** (RFC 9110 §11.6.1), sent as one
  field rendered by `AuthHeaders.WwwAuthenticate.render` (`Envelope.challengeHeaders`).
  The one source of that field: `www-authenticate` is a reserved name of the
  untyped `headers` channel (`reservedHeaderNames`). Empty: no field. -/
  challenges : List AuthHeaders.WwwAuthenticate.Challenge := []
  /-- **RFC 9110 §11.6.1, §15.5.2: a `401` carries at least one challenge.**
  The success-path twin of `HttpErrorResponse.challenged`: until 2026-11-07 an
  envelope could say `status := some .unauthorized` with no challenge (or with
  one as a string in `headers`), and the protocol layer's did. With `Status.other`
  unable to be 401 (`Ndugueo.toCode_eq_401`), this covers the code on the
  wire. The default proof discharges every envelope whose status is a literal
  other than `401`; a status computed at run time must say why it is not a
  challenge-less 401. -/
  challenged : status = some .unauthorized → challenges.isEmpty = false := by
    first | (intro _; rfl) | (intro h; cases h; done) | (intro h; split at h <;> cases h <;> done) | simp

instance : Inhabited Envelope := ⟨{}⟩

/-- **The security an envelope's response is sent under**: its three typed
fields, as the `ResponseSecurity` every `WireResponse` carries
(`Envelope.response`). -/
def Envelope.security (env : Envelope) : ResponseSecurity :=
  { framing := env.framing, csp := env.csp, referrer := env.referrer }

/-- **The one `Content-Security-Policy` value an envelope is sent with**: its
page policy (empty when it has none), then `frame-ancestors` from its framing. -/
def Envelope.cspValue (env : Envelope) : String :=
  (env.csp.getD {}).headerValue env.framing

/-- The envelope's `WWW-Authenticate` field: every challenge in one field (RFC
9110 §11.6.1's `#challenge` list), or none when there is none. -/
def Envelope.challengeHeaders (env : Envelope) : List (String × String) :=
  if env.challenges.isEmpty then [] else
    [(wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render env.challenges)]

/-- **The security headers an envelope is sent with**, from its typed fields
and nothing else: `X-Frame-Options`, `Content-Security-Policy`,
`Referrer-Policy` when it sets one, and `X-Content-Type-Options: nosniff`
(`ResponseSecurity.lines`). -/
def Envelope.securityHeaders (env : Envelope) : List (String × String) :=
  env.security.lines

/-- How an `HtmlPage` is sent: its markup, as `text/html`. The envelope a
page-producing route registers with, so the page type and its transport are
one fact. -/
def HtmlPage.envelope (p : HtmlPage) : Envelope :=
  { body := some (.bytes .html p.html) }

/-- The `Content-Type` header name, once. Not because a constant is safer than a
literal in itself, but because one definition can be found, renamed and
theorised about, and N literals cannot. -/
def contentTypeHeader : String := "content-type"

/-- The `Set-Cookie` field name, once, lower-case. The single spelling that
`reservedHeaderNames` and `responseHeaders` share, so the name that is refused
from the untyped channel and the name the typed channel emits cannot drift. -/
def setCookieFieldName : String := "set-cookie"

/-- The `Location` field name, once, lower-case — the spelling
`reservedHeaderNames` refuses and `responseHeaders` emits (2026-10-22: it was
two literals). -/
def locationFieldName : String := "location"

/-- Header names a handler may NOT set through `Envelope.headers`.

**The bypass this closes.** `Envelope.headers : List (String × String)` is
directly writable, and `applyEnvelope` folded it straight onto the response.
So a handler writing

```lean
{ Envelope.plain with headers := [("set-cookie", "sid=evil; SameSite=None")] }
```

emitted a `Set-Cookie` that never passed `SetCookie.renderChecked` -- skipping
the `cookie-octet` check, the attribute check, and the `SameSite=None` implies
`Secure` rule all at once. (That last rule was claimed here but not enforced by
`Rfc6265` until 2026-10-18; it is now part of `SetCookie.valid`.)

It was worse than an override. `Std.Http`'s `Headers.insert` is
`IndexMultiMap.insert`, which is `entries.push` -- an **append**. So the forged
cookie arrived *alongside* the checked ones rather than replacing them, and the
browser chose. Checked in Lean 4.33's source rather than assumed.

The existing `Header.Value.ofString?` filter in `applyEnvelope` does not help.
It rejects CR, LF and NUL, so it stops response *splitting* -- but
`"sid=evil; SameSite=None"` contains none of those and passes cleanly. The
forged cookie is well-formed. That is the whole point of it.

**What blocking buys.** With these two names refused from the untyped channel,
`location` and `set-cookie` each have exactly one source: `Envelope.location`
and `Envelope.cookies`. So "every `Set-Cookie` this process emits went through
`renderChecked`" becomes a property established by reading `applyEnvelope` --
one function -- rather than a claim that depends on auditing every handler in
every downstream package. That is the difference between a checked property and
a convention, and it is what `Theory.responseHeaders_setCookies` needs in
order to be worth more than its own statement.

It is a small, deliberate expressiveness loss: a caller who genuinely needs a
raw cookie header has to say so by building a `SetCookie`.

Matched case-insensitively, because header names are. A block that missed
`Set-Cookie` while catching `set-cookie` would be one shift key from useless. -/
-- Exempt from the stringly-typed ratchet by `vocabularyDefs` in
-- `test/StringlyTyped.lean`: this line is the ONE definition of these two
-- names, which is what lets every other site refer to it instead of spelling
-- them. See that file's header for why the exemption is a whitelist.
-- 2026-10-22: the security headers joined, each with ONE source, its
-- typed `Envelope` field (`Ndugueo.SecurityHeaders`); `Location` became a
-- named constant, `locationFieldName`.
-- 2026-11-10: `Cache-Control` and `Allow`
-- joined, each with ONE source, its typed `Envelope` field (`cacheControl`,
-- `allow`; `Ndugueo.ResponseFields`), once the four packages that wrote them
-- through `headers` had moved.
-- 2026-11-14: `X-Content-Type-Options` joined, its ONE source
-- `ResponseSecurity.lines`, which sends `nosniff` on every response.
def reservedHeaderNames : List String :=
  [ setCookieFieldName, locationFieldName, wwwAuthenticateHeader
  , xFrameOptionsFieldName, contentSecurityPolicyFieldName
  , contentSecurityPolicyReportOnlyFieldName, referrerPolicyFieldName
  , xContentTypeOptionsFieldName
  , cacheControlFieldName.value, allowFieldName.value ]

/-- **The validator fields** (RFC 9110 §8.8): `ETag` and `Last-Modified`.

Refused from the untyped channel because Ndugueo implements no conditional
requests (§13): a validator it sent would promise `If-Match`/`If-None-Match`
semantics no route honours, and RFC 9110 §9.3.4 adds a MUST NOT of its own —
"an origin server MUST NOT send a validator field … in a successful response to
PUT unless the request's representation data was saved without any
transformation", a fact about the handler's storage the framework cannot see.
With no way to send one, both hold by construction. When conditional requests
are built, validators get a typed channel and leave this list. -/
def validatorFieldNames : List String := ["etag", "last-modified"]

def isValidatorHeader (name : String) : Bool := validatorFieldNames.contains name.toLower

/-- Is this header name reserved to a typed channel? Case-insensitive.

A reserved name, a framework-owned field (`isFrameworkField`,
`Ndugueo.ResponseFields`: `Content-Type`, the framing, `Connection`, `Date`,
`Server` — added 2026-11-10, RFC 9110 §5.3), any CORS name (`isCorsHeader`): this framework sends no
CORS header at all, so the whole `access-control-` family is refused from the
untyped channel, and there is no typed one (`Ndugueo.SecurityHeaders`, "No
CORS") — or a validator (`isValidatorHeader`), for the same reason — or a
field of another role (`isOtherRoleField`, `Ndugueo.ResponseFields`: a request
field such as `Host` or `Authorization`, or a proxy's or cache's; RFC 9110
§2.2, added 2026-11-11). -/
def isReservedHeader (name : String) : Bool :=
  reservedHeaderNames.contains name.toLower || isCorsHeader name || isValidatorHeader name
    || isFrameworkField name || isOtherRoleField name

/-- Drop the reserved names from a handler-supplied header list.

Named, rather than inlined into `applyEnvelope`, so the property below can be
stated about *this* function and so there is one definition to audit. -/
def safeHeaders (hs : List (String × String)) : List (String × String) :=
  hs.filter (fun (n, _) => !isReservedHeader n)

/-- The headers an envelope contributes besides its security headers, in
order: `Location`, the handler's headers with the reserved names removed, one
`Set-Cookie` per checked cookie, then `WWW-Authenticate`. A routed response's
`WireResponse.fields` (with the typed fields); its security headers are its
`WireResponse.security`, rendered by `WireResponse.lines` (2026-11-14). -/
def Envelope.otherHeaders (env : Envelope) : List (String × String) :=
  (match env.location with
    | some loc => [(locationFieldName, loc)]
    | none => [])
  ++ safeHeaders env.headers
  ++ env.cookies.map (fun c => (setCookieFieldName, c.header))
  ++ env.challengeHeaders

/-- Every header an envelope puts on a response, in order: `Location`, the
handler's headers with the reserved names removed, one `Set-Cookie` per
checked cookie, `WWW-Authenticate` — then the security headers from the
envelope's typed fields (`Envelope.securityHeaders`).

A pure function rather than a `let` inside `applyEnvelope`, so that what the
dispatcher sends can be stated as a theorem
(`Ndugueo.Theory.responseHeaders_setCookies`) about the very list sent: a
routed response's lines are the typed fields, then exactly this list, then
`Content-Type` (`Envelope.wireFields`, `WireResponse.lines`). The security
headers moved to its end on 2026-11-14, when they became a field of every
`WireResponse` that `lines` renders after the other fields. -/
def responseHeaders (env : Envelope) : List (String × String) :=
  env.otherHeaders ++ env.securityHeaders

/-- The cookie-names an envelope sets, in order. -/
def Envelope.cookieNames (env : Envelope) : List String :=
  env.cookies.map (·.cookie.name)

/-- **No two `Set-Cookie` fields of this response share a cookie-name**
(RFC 6265 §4.1.1: "Servers SHOULD NOT include more than one Set-Cookie header
field in the same response with the same cookie-name"). `applyEnvelope`
refuses an envelope for which this is false with a 500, rather than letting the
browser pick one of the two — which one wins depends on the browser and on
`Path`/`Domain`, so a callback that set the session twice would "sometimes not
log in". Not a type invariant of `Envelope.cookies`: every builder would then
owe a proof, and the stack's own builders prove it instead
(`Auth.sessionEnvelope_cookieNamesDistinct` and its siblings). -/
def Envelope.cookieNamesDistinct (env : Envelope) : Bool :=
  namesDistinct env.cookieNames
where
  /-- No name occurs twice. Structural, not `decide`: `applyEnvelope` runs it. -/
  namesDistinct : List String → Bool
    | [] => true
    | n :: ns => !ns.contains n && namesDistinct ns

theorem Envelope.namesDistinct_iff (l : List String) :
    Envelope.cookieNamesDistinct.namesDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [Envelope.cookieNamesDistinct.namesDistinct]
  | cons n ns ih =>
    simp [Envelope.cookieNamesDistinct.namesDistinct, ih, List.nodup_cons]

theorem Envelope.cookieNamesDistinct_iff (env : Envelope) :
    env.cookieNamesDistinct = true ↔ env.cookieNames.Nodup :=
  Envelope.namesDistinct_iff _

/-- The names dropped by `safeHeaders`, for reporting.

**Names only, never values.** A rejected value is attacker-controlled and, by
construction, is the thing that failed a safety check -- writing it into a log
would move the injection out of the HTTP response and into the log file, which
is the classic way a header-injection fix becomes a log-injection bug. -/
def reservedDrops (hs : List (String × String)) : List String :=
  hs.filterMap fun (n, _) =>
    if isReservedHeader n then
      some s!"reserved header dropped: {n.toLower} (use Envelope.cookies / redirectChecked / framing / csp / referrer / body; CORS is not sent)"
    else none

/-- The default envelope: 200, no extra headers. -/
def Envelope.plain : Envelope := {}

/-- The redirect statuses a resource that lives elsewhere can be answered with
(RFC 9110 §15.4: 301, 302, 303, 307, 308 — `304` is not a redirect). -/
inductive RedirectStatus where
  | movedPermanently | found | seeOther | temporaryRedirect | permanentRedirect
  deriving DecidableEq, Repr

def RedirectStatus.toStatus : RedirectStatus → Status
  | .movedPermanently => .movedPermanently
  | .found => .found
  | .seeOther => .seeOther
  | .temporaryRedirect => .temporaryRedirect
  | .permanentRedirect => .permanentRedirect

theorem RedirectStatus.toStatus_ne_unauthorized (s : RedirectStatus) :
    s.toStatus ≠ .unauthorized := by
  cases s <;> intro h <;> cases h

/-- A redirect envelope. 303 by default. The status is a `RedirectStatus`
(since 2026-11-07; a `Status` before), so a "redirect" can be neither a `200`
nor a challenge-less `401` (`Envelope.challenged`). -/
def Envelope.redirect (to : String) (status : RedirectStatus := .seeOther) : Envelope :=
  { location := some to, status := some status.toStatus
    challenged := fun h => absurd (Option.some.inj h) status.toStatus_ne_unauthorized }

/-- A route's result: the JSON body, and how to send it. -/
structure RouteResult where
  body : String
  envelope : Envelope := Envelope.plain
  /-- What `applyEnvelope` refused to send, described for a human, by NAME only.

  Dropping is the right runtime behaviour for an unsafe or reserved header --
  it is the only option that neither emits the header nor takes the process
  down -- but a drop with no trace is a bug that presents as "login
  mysteriously does not work", with nothing anywhere to explain it. Recording
  the loss makes the safety measure debuggable rather than merely silent:
  greppable in a log, assertable in a test.

  Empty in the normal case, so nothing that does not trip a check pays for
  this. -/
  dropped : List String := []
  deriving Inhabited

/-- **What a handler's `.ok` becomes**: the output's JSON, compact — the
route's codec, `Json.Encode Out` from its `ApiType`, written by `jsonText` — under the envelope the route
derives from it. The last line of `run`, named so that what a success is sent
as can be stated about this value (`Ndugueo.ResponseTheory.jsonOk_response`)
rather than read off a `do` block. -/
def RouteResult.ofOk {Out : Type} [Json.Encode Out] (envelopeOf : Out → Envelope) (out : Out) :
    RouteResult :=
  { body := jsonText (Json.encode out), envelope := envelopeOf out }

structure AnyRoute (Env : Type) where
    Deps : Type
    In : Type
    Out : Type
    Err : Type
    instIn : ApiType In
    instOut : ApiType Out
    instErr : ApiErrorLike Err
    /-- What the route produces — derived from `Out` by `ResponseKind` when the
    route is registered, never chosen per route. Decides which form of a
    `Refusal` the route sends. -/
    kind : Kind
    route : @Route Deps In Out Err instIn instOut instErr
    /-- Build the handler's dependencies from the environment **and the
    request**, or refuse the request outright.

    Pure `Env → Deps` until 2026-09-08, which could not express authentication:
    verifying a session needs the request (the cookie is in it) and can fail
    (absent, forged, expired). So every protected route had to check its own
    cookie inside the handler — the FastAPI `Depends(get_current_user)` shape,
    where a route that forgets the check compiles, starts, and serves data to
    anonymous callers.

    Fallible and context-aware, `Deps` can be a type that only a successful
    verification produces. A handler *holding* a `Session` is then evidence that
    verification ran, and a protected route cannot be registered without a
    provider that produces one. The check moves from something each route
    remembers to something the wiring enforces.

    `provideOk` states the half that is about this framework rather than about
    the caller's types: **when the provider refuses, the handler does not
    run.**

    It sees the same `RequestContext route.reads` the handler does, so a guard
    reading a session cookie must be registered on a route that declares it —
    which is also what puts the cookie in the OpenAPI document. (`route` is
    therefore the field *before* this one: the provider's type mentions it.) -/
    provide : Env -> RequestContext route.reads -> Except Refusal Deps
    /-- How to wrap this route's output for transport.

    `fun _ => Envelope.plain` for an ordinary JSON route, which is the default
    and what every route written before envelopes existed gets. A route that
    redirects or sets a cookie supplies its own.

    A *function* of the output rather than a fixed value, because the envelope
    usually depends on what the handler produced — a login route redirects to a
    URL it just built, a callback sets a cookie holding a session it just
    created. -/
    envelopeOf : Out → Envelope := fun _ => Envelope.plain
    /-- **The refusals the guard may answer, declared**
    2026-11-11) — the guard's counterpart of `Route.screenRefusals`, here
    because `provide` is. `undeclared` by default: every guard written before
    this field is a function whose refusals the document cannot know, and it
    says so (a `default` response, `AnyRoute.refusalResponses`) rather than
    list statuses it cannot vouch for. A guard that never refuses
    (`anyRoute`) declares none; a declared guard is held to its list by
    `guardDeclared`. -/
    guardRefusals : RefusalDecl := .undeclared
    /-- **The guard refuses only with a declared shape** — trivially, when it
    declares nothing. -/
    guardDeclared : ∀ env ctx f, provide env ctx = .error f → guardRefusals.Admits f.shape := by
      first | (intro _ _ _ _; trivial) | (intro _ _ _ h; cases h; done) | fail "this route declares its guard's refusals: prove `guardDeclared` (every refusal `provide` returns has a shape in `guardRefusals`)"

def anyRoute {Env : Type } {Deps In Out Err : Type}
    [i : ApiType In] [o : ApiType Out] [e : ApiErrorLike Err] [k : ResponseKind Out]
    (provide : Env -> Deps)
    (r: Route Deps In Out Err) : AnyRoute Env :=
  ⟨Deps, In, Out, Err, i, o, e, k.kind, r, fun env _ => .ok (provide env),
   fun _ => Envelope.plain, .declared [], fun _ _ _ h => by cases h⟩

/-- A route whose dependencies are derived from the request and may refuse it.

The constructor for a **protected** route. `provide` sees the `RequestContext`,
so it can read a cookie, and returns `Except`, so it can reject — and when it
rejects, `AnyRoute.run` returns that error without calling the handler
(`provideOk`).

Use it with a `Deps` that cannot be built any other way: then "this handler ran"
and "this request was authenticated" are the same fact, checked by the
elaborator rather than by review. -/
def anyRouteGuarded {Env : Type} {Deps In Out Err : Type}
    [i : ApiType In] [o : ApiType Out] [e : ApiErrorLike Err] [k : ResponseKind Out]
    (r : Route Deps In Out Err)
    (provide : Env -> RequestContext r.reads -> Except Refusal Deps)
    (envelopeOf : Out → Envelope := fun _ => Envelope.plain) : AnyRoute Env :=
  ⟨Deps, In, Out, Err, i, o, e, k.kind, r, provide, envelopeOf, .undeclared, fun _ _ _ _ => trivial⟩

/-- **A guarded route whose guard declares its refusals**: the
shapes `provide` may refuse with, and the proof that it refuses with no other.
The document then lists exactly those (and no `default`), so a client is told
every status the route's checks can answer (`RefusalDocTheory`). -/
def anyRouteGuardedDeclared {Env : Type} {Deps In Out Err : Type}
    [i : ApiType In] [o : ApiType Out] [e : ApiErrorLike Err] [k : ResponseKind Out]
    (r : Route Deps In Out Err)
    (provide : Env -> RequestContext r.reads -> Except Refusal Deps)
    (refusals : List RefusalShape)
    (declared : ∀ env ctx f, provide env ctx = .error f → f.shape ∈ refusals)
    (envelopeOf : Out → Envelope := fun _ => Envelope.plain) : AnyRoute Env :=
  ⟨Deps, In, Out, Err, i, o, e, k.kind, r, provide, envelopeOf, .declared refusals, declared⟩

/-- A route whose handler chooses the response envelope.

`Route`'s handler returns `Except Err Out`, which is the right shape when the
response is a value: the schema describes `Out`, and the framework serialises it.
A redirect or a `Set-Cookie` is not a value, so this variant lets a handler
return both — the payload *and* how to send it.

`Out` still carries the schema, so the OpenAPI document is unaffected. What
widens is only the transport, which the document does not describe and should
not. -/
structure EnvelopeRoute (Deps In Out Err : Type) [ApiType In] [ApiType Out]
    [ApiErrorLike Err] where
  method : Method
  path : String
  summary : Option String := none
  description : Option String := none
  handler : Deps -> In -> ContextAsync (Except Err (Out × Envelope))

/-- Erase an `EnvelopeRoute` into a plain `Route` by discarding the envelope.
Present so the two kinds can share the dispatch table; `runEnvelope` below is
what actually keeps the envelope. -/
def EnvelopeRoute.toRoute {Deps In Out Err : Type} [ApiType In] [ApiType Out] [Json.Schema.Conforms Out]
    [ApiErrorLike Err] (r : EnvelopeRoute Deps In Out Err) : Route Deps In Out Err :=
  { method := r.method, path := r.path, summary := r.summary
  , description := r.description
  , handler := fun d i => do
      let res : Except Err (Out × Envelope) ← r.handler d i
      match res with
      | .error e => return .error e
      | .ok (out, _) => return .ok out }

/-- Register a route that chooses its own response envelope.

`anyRoute` is the ordinary case and gives every route `Envelope.plain`; this is
for a route that redirects, sets a cookie, or picks a status — the OAuth login
and callback are both. `envelopeOf` sees the handler's output, because the
envelope usually depends on it: the login route redirects to a URL it just
built. -/
def anyRouteWith {Env : Type} {Deps In Out Err : Type}
    [i : ApiType In] [o : ApiType Out] [e : ApiErrorLike Err] [k : ResponseKind Out]
    (provide : Env -> Deps) (envelopeOf : Out → Envelope)
    (r : Route Deps In Out Err) : AnyRoute Env :=
  ⟨Deps, In, Out, Err, i, o, e, k.kind, r, fun env _ => .ok (provide env), envelopeOf,
   .declared [], fun _ _ _ h => by cases h⟩

/-- How a stream is sent: as a stream. The one envelope an `EventStream`
route registers with, so the output type and its transport are one fact (as
`HtmlPage.envelope` is for a page). -/
def EventStream.envelope {Ev : Type} [Json.Encode Ev] (s : EventStream Ev) : Envelope :=
  { body := some (.stream s.toResponse) }

/-- **Register a route whose output is a stream of `Ev`.**

The handler returns `Except Err (EventStream Ev)`: an error is still an
ordinary refusal with a status code, because the head has not been sent; a
stream commits it. The OpenAPI document publishes the response as
`text/event-stream` with `Ev`'s schema as the event schema (`Kind.eventStream`). -/
def anyStreamRoute {Env : Type} {Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (provide : Env -> Deps) (r : Route Deps In (EventStream Ev) Err) : AnyRoute Env :=
  anyRouteWith provide EventStream.envelope r

/-- A stream route behind a guard (`anyRouteGuarded`): `provide` may refuse,
and a refusal is the API form whatever the route's caller is. -/
def anyStreamRouteGuarded {Env : Type} {Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (r : Route Deps In (EventStream Ev) Err)
    (provide : Env -> RequestContext r.reads -> Except Refusal Deps) : AnyRoute Env :=
  anyRouteGuarded r provide EventStream.envelope

/-- **How a batch is sent**: as a stream of its frames. The one envelope an
`EventBatch` route registers with, so the output type and its transport are one
fact — and the frames are `EventBatch.frames`, the framing a live stream gives
the same events. -/
def EventBatch.envelope {Ev : Type} [Json.Encode Ev] (b : EventBatch Ev) : Envelope :=
  { body := some (.events b.frames) }

/-- **Register a route whose output is a batch of `Ev`, sent as one
`text/event-stream` document.**

Unlike `anyStreamRoute`, the handler needs no `IO`: the frames are what it
returned. The OpenAPI document publishes the response as `text/event-stream`
with `Ev`'s schema as the event schema (`Kind.eventStream`), as it does for a
live stream. -/
def anyEventBatchRoute {Env : Type} {Deps In Ev Err : Type}
    [ApiType In] [ApiType Ev] [ApiErrorLike Err]
    (provide : Env -> Deps) (r : Route Deps In (EventBatch Ev) Err) : AnyRoute Env :=
  anyRouteWith provide EventBatch.envelope r

/-! ## The refusals the OpenAPI document publishes (2026-11-11)

Before the handler, four checks may refuse a request (`AnyRoute.checks`):
the screen, the required reads, the guard and the decoder. Until 2026-11-11
the document listed only `200`, so a client was told none of them — not the
`401` with its challenge that a protected route answers a missing credential,
not the protocol layer's `403` for a refused `Origin`, not the `400` of a body that
does not parse. Each is now PROJECTED from what the route declares:

| check | read from |
|---|---|
| screen | `Route.screenRefusals` (declared; `screenDeclared` holds the screen to it) |
| required reads | each required read's `Refusal` (`Reads.requiredRefusals`) — a value |
| guard | `AnyRoute.guardRefusals` (declared; `guardDeclared`) — or a `default` response when undeclared |
| decoder | `decodeRefusalShapes`: a `FrameworkError` is `400` or `422` |

`RefusalDocTheory.refusal_documented` is the theorem: every refusal any check
can produce has an entry in the operation's `responses`, at its status (or
`default`, for an undeclared guard's), describing its `WWW-Authenticate` and
`Location`. -/

/-- The statuses the decoder may refuse with: `FrameworkError`'s two
(`RefusalDocTheory.frameworkError_shape`). Neither carries a challenge or a
`Location`. -/
def decodeRefusalShapes : List ResponseShape :=
  [{ code := Status.badRequest.toCode }, { code := Status.unprocessableEntity.toCode }]

/-- Which check a published refusal comes from: what the document's
description says. -/
inductive RefusalSource where
  | screen
  | requiredRead
  | guard
  | decode
  deriving DecidableEq, Repr

def RefusalSource.describe : RefusalSource → String
  | .screen => "the route's pre-authentication screen refuses the request"
  | .requiredRead => "a header or cookie the route requires is absent"
  | .guard => "the route's guard refuses the request"
  | .decode => "the request's input does not decode as the route's input type"

/-- One refusal the document publishes: its shape, in the form the route's
kind sends, and the check it comes from. -/
structure DocumentedRefusal where
  source : RefusalSource
  shape : ResponseShape
  deriving DecidableEq, Repr

/-- A Responses Object key for a status code (OpenAPI 3.1 §4.8.16: "Any HTTP
status code can be used as the property name … quoted"). -/
def codeKey (c : UInt16) : String := toString c

/-- The Responses Object's `default` key (§4.8.16): "the documentation of
responses other than the ones declared for specific HTTP response codes". -/
def defaultResponseKey : String := "default"

/-- `WWW-Authenticate`, described: the auth-schemes its challenges may carry,
or — for an undeclared guard — that it may carry one. -/
def wwwAuthenticateDoc (schemes : List String) : ResponseHeader :=
  { name := wwwAuthenticateHeader
  , description := if schemes.isEmpty
      then "Sent when the refusal carries an authentication challenge (RFC 9110 §11.6.1)."
      else "The authentication challenges (RFC 9110 §11.6.1); auth-scheme: "
        ++ ", ".intercalate schemes ++ "." }

/-- `Location`, described: a refusal of a page route sends the browser where
the missing thing is obtained (the sign-in). -/
def locationDoc : ResponseHeader :=
  { name := locationFieldName
  , description := "Where the refusal sends the browser (for a page: where to sign in)." }

/-- The headers a group of refusals at one status may carry. -/
def refusalHeaders (ds : List DocumentedRefusal) : List ResponseHeader :=
  let schemes := (ds.flatMap (·.shape.challenges)).eraseDups
  (if schemes.isEmpty then [] else [wwwAuthenticateDoc schemes])
    ++ (if ds.any (·.shape.redirects) then [locationDoc] else [])

/-- Why a status may be answered: the checks that may refuse with it. -/
def refusalDescription (ds : List DocumentedRefusal) : String :=
  "Refused: " ++ "; ".intercalate ((ds.map (·.source)).eraseDups.map RefusalSource.describe) ++ "."

/-- The `default` response of a route whose guard does not declare its
refusals (`RefusalDecl.undeclared`): the document says it cannot list them. -/
def undeclaredGuardResponse : Response :=
  { description := "Refused by the route's guard, which does not declare the refusals it may answer, so their statuses are not listed here."
  , headers := [wwwAuthenticateDoc [], locationDoc] }

/-- **An operation's responses**: the success, then one entry per status a
refusal may answer — grouped, so a status appears once — then `default` when
some refusals cannot be listed. A refusal at the success's own status (a
refusal may be any `Status`) joins the success's entry rather than shadowing
it. -/
def refusalResponses (success : Response) (ds : List DocumentedRefusal) (undeclared : Bool) :
    List (String × Response) :=
  let ok := Status.ok.toCode
  let atOk := ds.filter (·.shape.code == ok)
  let successEntry : Response :=
    if atOk.isEmpty then success
    else { success with description := success.description ++ ". Or: " ++ refusalDescription atOk
                        headers := success.headers ++ refusalHeaders atOk }
  let codes := ((ds.map (·.shape.code)).eraseDups).filter (· != ok)
  ((codeKey ok, successEntry) ::
    codes.map fun c =>
      let dc := ds.filter (·.shape.code == c)
      (codeKey c, ({ description := refusalDescription dc, headers := refusalHeaders dc } : Response)))
  ++ (if undeclared then [(defaultResponseKey, undeclaredGuardResponse)] else [])

/-- **A response entry describes a shape**: it names `WWW-Authenticate` when
the shape carries challenges, and `Location` when it redirects. -/
def Response.Describes (resp : Response) (s : ResponseShape) : Prop :=
  (s.challenges ≠ [] → ∃ h ∈ resp.headers, h.name = wwwAuthenticateHeader)
    ∧ (s.redirects = true → ∃ h ∈ resp.headers, h.name = locationFieldName)

/-- **A refusal is documented** by a list of responses when an entry at its
status — or the `default` entry — describes its shape. -/
def Documents (responses : List (String × Response)) (e : HttpErrorResponse) : Prop :=
  ∃ k resp, (k, resp) ∈ responses ∧ (k = codeKey e.status.toCode ∨ k = defaultResponseKey)
    ∧ resp.Describes e.shape

/-- The members `queryToJson` builds its object from.

Extracted as its own definition so the no-coercion property below can be stated
about it. `queryToJson` is literally `.obj ∘ queryFields`
(`queryToJson_eq_obj_fields`) — so a theorem about the fields is a theorem about
the object. (Over `Lean.Json` it was `mkObj`, a `TreeMap.Raw`, and the theorem
had to be stated about the fields to avoid reasoning through the map; over the
member list it is the object.) -/
def queryFields (q : Array (String × String)) : List (String × JsonValue) :=
  q.toList.foldl (init := []) fun acc (k, v) =>
    if acc.any (fun (k', _) => k' == k) then acc else acc ++ [(k, .str v)]

/-- Query pairs as a JSON object, so a route's `ApiType` can decode them.

Later duplicates lose. A query string may legally repeat a key (`?a=1&a=2`) and
there is no agreed meaning; `Std.Http.URI.Query.findAll` exists for a caller who
genuinely wants both. Taking the *first* matches `findFirst?`.

It is `foldl` rather than `foldr` for exactly that reason, and the difference is
not cosmetic: the first version used `foldr`, which visits right-to-left and
makes the LAST duplicate win. The docstring said "first". The theorem below
failed, and the failure was the docstring being wrong rather than the proof --
which is the whole argument for stating the property instead of trusting the
fold's direction. -/
def queryToJson (q : Array (String × String)) : JsonValue :=
  -- Folded over `q.toList` rather than the `Array` directly. Same result, and
  -- `List.foldr` reduces in the kernel where `Array.foldrM.fold` does not --
  -- so the duplicate-key theorem below is provable by `rfl` instead of by
  -- fighting the array's internal recursion. Choosing the representation that
  -- makes the property statable is the point, not an optimisation.
  --
  -- The fold itself is `queryFields`, defined below with the no-coercion
  -- property stated over it. One definition, so the theorem cannot drift from
  -- the function it is about.
  .obj (queryFields q)

/-! ## Query input

A route on a bodyless method takes its typed input from the query string. The
object `queryToJson` builds — every value a string, first occurrence first — is
decoded by the route's own `ApiType`, so `In` is the parser, the JSON Schema,
the OpenAPI parameters and the API surface's request shape at once. -/

/-- The string enumeration a query property admits, if its schema is one —
directly, or as the non-null alternative of an `Option`. -/
def stringEnum? (s : Json.Schema) : Option (List String) :=
  let strs : Json.Schema → Option (List String) := fun s => match s.type, s.enum with
    | [.string], some cs => cs.mapM fun (c : Rfc8259.JsonValue) => match c with
      | .str c => some c
      | _ => none
    | _, _ => none
  match strs s with
  | some cs => some cs
  | none => (s.anyOf.filter fun (a : Json.Schema) => a.type != [.null]).head?.bind strs

/-- The OpenAPI query Parameter Objects for a query type: one per property of
its derived schema, `required` exactly when the schema requires it, with the
enumeration when the property is one. -/
def queryParamsOf (α : Type) [ApiType α] : List Parameter :=
  let sch := Json.Schema.schemaOf α
  sch.properties.map fun (name, p) =>
    { name, location := .query, required := sch.required.contains name,
      description := p.description, enum := stringEnum? p }

/-- The query parameters a type declares: its schema's property names. -/
def queryNames (α : Type) [ApiType α] : List String :=
  (Json.Schema.schemaOf α).properties.map (·.1)

/-- The declared names that occur more than once in a query. -/
def repeatedParams (names : List String) (q : Array (String × String)) : List String :=
  names.filter fun n => (q.toList.filter (·.1 == n)).length > 1

/-- **Decode a bodyless route's input from its query string.**

* A DECLARED parameter given more than once is refused (`badQuery`), never
  resolved. A typed query field is one string, so `?code=good&code=evil` has
  no typed reading, and picking one is the HTTP-parameter-pollution shape —
  two components (this decoder, a proxy, a WAF) reading different values from
  one request. RFC 6749 §3.1: OAuth parameters "MUST NOT be included more than
  once". An UNDECLARED parameter may repeat (`utm_source`, a cache buster):
  nothing reads it.
* Unknown parameters are ignored: the derived decoder alone reads the object,
  with no closed-world validation. A query string collects parameters the
  route never asked for — tracking tags, an authorization server's
  `iss`/`session_state` on a callback (RFC 6749 §3.1: unrecognised parameters
  MUST be ignored) — and refusing them would refuse conforming peers.
* Nothing is coerced: every value is a `.str` (`queryToJson_values_are_strings`).
  A field of another type can never decode, and the API gate says so
  (`Api.Endpoint.queryProblems`). -/
def decodeQueryInput (In : Type) [ApiType In] (q : Array (String × String)) :
    Except FrameworkError In :=
  match repeatedParams (queryNames In) q with
  | n :: _ => .error (FrameworkError.badQuery s!"query parameter `{n}` is given more than once")
  | [] =>
    match ApiType.fromForm? (α := In) with
    | some decode => decode q.toList
    | none =>
    match Json.decode (α := In) (queryToJson q) with
    | .error e => .error (FrameworkError.schemaViolation (toString e))
    | .ok a => .ok a

namespace AnyRoute

def method : AnyRoute Env → Method
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ => r.method

def path : AnyRoute Env → String
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ => r.path

def summary : AnyRoute Env → Option String
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ => r.summary

def description : AnyRoute Env → Option String
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ => r.description

/-- The query parameters this route declared. -/
def queryParams : AnyRoute Env → List Parameter
  | ⟨_, _, _, _, _, _, _, _, r, _, _, _, _⟩ => r.queryParams


/-- The headers and cookies this route declared. -/
def reads (r : AnyRoute Env) : Reads :=
  @Route.reads r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- This route's pre-authentication screen (`Route.screen`). -/
def screen (r : AnyRoute Env) : RequestContext r.reads → Option Refusal :=
  @Route.screen r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- The shapes this route's screen declares (`Route.screenRefusals`). -/
def screenRefusals (r : AnyRoute Env) : List RefusalShape :=
  @Route.screenRefusals r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- **The screen refuses only with a declared shape** (`Route.screenDeclared`). -/
theorem screen_declared (r : AnyRoute Env) (ctx : RequestContext r.reads) (f : Refusal)
    (h : r.screen ctx = some f) : f.shape ∈ r.screenRefusals :=
  @Route.screenDeclared r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route ctx f h

/-- How this route's body becomes its input. -/
def bodyFormat (r : AnyRoute Env) : BodyFormat :=
  @Route.bodyFormat r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- This route's proof that a `.form` body has a typed decoder
(`Route.formTyped`) — what `decodeInput` needs to decode one. -/
theorem formTyped (r : AnyRoute Env) :
    r.bodyFormat = .form → (@ApiType.fromForm? r.In r.instIn).isSome = true :=
  @Route.formTyped r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- What this route's program may do. -/
def footprint (r : AnyRoute Env) : Effect.Footprint :=
  @Route.footprint r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- Why this route may mutate on a safe method, if it may. -/
def exemption (r : AnyRoute Env) : Option Effect.Exemption :=
  @Route.exemption r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- This route's handler program, if its handler is one. -/
def program (r : AnyRoute Env) :
    Option (r.Deps → r.In → RequestContext r.reads → Effect.Program r.footprint (Except r.Err r.Out)) :=
  @Route.program r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route

/-- Is this route's handler a program (`true`), or a legacy ambient one? -/
def isProgram (r : AnyRoute Env) : Bool := r.program.isSome

/-- **RFC 9110 §9.2.1 for this route, as its type carries it** (`Route.safeOk`). -/
theorem safeOk (r : AnyRoute Env) (hm : r.method.isSafe = true) (he : r.exemption = none) :
    Effects.NoMutate Effect.safety r.footprint := by
  cases r with
  | mk Deps In Out Err iIn iOut iErr kind rt provide envOf => exact rt.safeOk hm he

/-- Run this route's program in a monad, as the dispatcher does
(`Route.runProgram`). -/
def runProgram {m : Type → Type v} [Monad m] (r : AnyRoute Env) (h : Effect.Handlers m) {α : Type}
    (p : Effect.Program r.footprint α) : m α :=
  @Route.runProgram r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr m _ r.route h α p

def requestSchema (r : AnyRoute Env) : Json.Schema :=
  @Json.Schema.schemaOf r.In (@ApiType.toHasSchema r.In r.instIn)

/-- The schema of `Out`'s own JSON form. -/
def outSchema (r : AnyRoute Env) : Json.Schema :=
  @Json.Schema.schemaOf r.Out (@ApiType.toHasSchema r.Out r.instOut)

/-- **The response content the document describes**: `Out`'s schema, or, for a
stream, the schema of one event (`ApiType.eventSchema?`), or, for a value that
may be preceded by events, the value's (`ApiType.eventsThen?`; the events'
schema is published beside it, `successResponse`). -/
def responseSchema (r : AnyRoute Env) : Json.Schema :=
  match @ApiType.eventsThen? r.Out r.instOut with
  | some s => s.value
  | none => (@ApiType.eventSchema? r.Out r.instOut).getD r.outSchema

/-- **The schema of one event a route's response may be preceded by**
(`ApiType.eventsThen?`: a route registered with `Route.answering` /
`anyEventsRoute`): the `text/event-stream` alternative's items. `none` for
every other route — a pure stream's events are its *content*, so they are
already `responseSchema`. This is the half of an events route's contract the
document publishes beside the answer's (`successResponse.precededBy`) and the
API surface records beside it (`Ndugueo.Api.Endpoint.events`); without it a
change to what a route STREAMS is invisible to both. -/
def eventsSchema (r : AnyRoute Env) : Option Json.Schema :=
  (@ApiType.eventsThen? r.Out r.instOut).map (·.event)

/-- **Every response a route's codec writes validates against the schema the
document publishes for it** — `ApiType`'s `Conforms`, at the route — for every
route that is not a stream (whose content is its events, each `Ev`'s encoding,
covered by `Ev`'s `Conforms`). What makes the response entry of the OpenAPI
document a theorem rather than a description. -/
theorem response_conforms (r : AnyRoute Env) (h : @ApiType.eventSchema? r.Out r.instOut = none)
    (h' : @ApiType.eventsThen? r.Out r.instOut = none)
    (out : r.Out) :
    Json.Schema.validateJson r.responseSchema (@Json.encode r.Out (@ApiType.toEncode r.Out r.instOut) out)
      = .ok () := by
  unfold responseSchema; rw [h', h]
  exact @Json.Schema.Conforms.valid r.Out (@ApiType.toHasSchema r.Out r.instOut)
    (@ApiType.toEncode r.Out r.instOut)
    (@Route.outConforms r.Deps r.In r.Out r.Err r.instIn r.instOut r.instErr r.route) out

def normalizeBody (body : String) : String :=
  if body.trimAscii.toString.isEmpty then "{}" else body

/-- **Validate a JSON value against `In`'s schema, then decode it.** The half
of input parsing that does not care which wire format the value arrived in, so
a JSON body and a form body cannot be checked by two different rules.

The schema step is the one the published document describes
(`requestSchema`), with no stripped twin: until an `@[open_world]`
type was validated against a copy with its `properties` removed
(`forValidation`), so a *modelled* member of the wrong type passed the schema
and was refused by the decoder instead. The schema's own `additionalProperties`
now opens it, and it still checks the members it models (formality-json-schema
P6): **a deliberate behaviour change** — the refusal is the same status (422,
`schema_violation`) with a schema message. Pinned by
`Ndugueo.Theory.decodeValidated_open_world_typed`. -/
def decodeValidated (In : Type) [ApiType In] (j : JsonValue) : Except FrameworkError In :=
  match Json.Schema.validate (Json.Schema.schemaOf In) j with
  | .error e => .error (FrameworkError.schemaViolation (toString e))
  | .ok _ =>
    match Json.decode (α := In) j with
    | .error e => .error (FrameworkError.schemaViolation (toString e))
    | .ok input => .ok input

/-- Parse and validate a request body.

JSON parsing is formality-rfc8259's `JsonValue.parse` (compiled to its fast twin
by a proved `@[csimp]`): total by construction, nesting bounded at
`defaultMaxDepth` (an ordinary parse error, where `Lean.Json`'s six `partial
def`s had no limit and a deep body aborted the *process*), and it returns the
stack's own value, member order and repeated names kept — so the validator
refuses a repeated name (`json-unique-names`) rather than never seeing it, as
it did when `Lean.Json`'s `TreeMap` collapsed repeats last-wins before
validation (formality-json-schema P2).

That matters here specifically because this function is on the path from an
untrusted request body to a handler. -/
def parseInput (In : Type) [inst : ApiType In] (body : String) : Except FrameworkError In :=
  match JsonValue.parse (normalizeBody body) with
  | Except.error e => Except.error (FrameworkError.badJson (toString e))
  | Except.ok j => decodeValidated In j

/-- **The permit `decodeInput` needs, for a route that does not take a form
body**: vacuous, because the equality it hypothesises cannot hold. -/
theorem formTyped_of_ne {In : Type} [ApiType In] {fmt : BodyFormat} (h : fmt ≠ .form) :
    fmt = .form → (ApiType.fromForm? (α := In)).isSome = true :=
  fun e => (h e).elim

/-- **A typed decoder exists where the route's proof says it does.** The
permit `decodeFormBody` needs to eliminate its impossible branch: `isSome` on
an `Option` is `some` exactly when the option is. -/
theorem fromForm?_eq_some_of_isSome {α : Type} [ApiType α]
    (h : (ApiType.fromForm? (α := α)).isSome = true) :
    ∃ decode, ApiType.fromForm? (α := α) = some decode := by
  cases hf : ApiType.fromForm? (α := α) with
  | none => simp [hf] at h
  | some decode => exact ⟨decode, rfl⟩

/-- Decode an `application/x-www-form-urlencoded` body into a route's input.

The pairs are parsed by `Url.parseFormBody` (so `+` is a space, the rule that
media type defines) and handed to the form the input type carries
(`ApiType.fromForm?`, `Ndugueo.FormBody`): duplicates of a single-valued
control, unknown keys, missing controls and values a control cannot send are
refused (`Html.Form.Refusal`), and a submission a control cannot read is the
handler's `Submitted.invalid`.

**There is no second decoder.** Until 2026-11-23 the `none`
branch turned the pairs into a JSON object of strings (`queryToJson`, FIRST of
a repeated key) and decoded that — so `body=good&body=evil` silently became
`body=good` on this path while a proxy, WAF or the page's own script might read
`evil`. The permit `h` (a route's `formTyped`) says the `none` branch cannot be
reached for a route at all, and here it is `False` rather than a reading.

**Refused, never resolved:** a body that is not a well-formed form, or whose
keys or values are not text after percent-decoding (not UTF-8, or `%00`), is
`badForm` — the whole request, not a request with some fields quietly dropped.
That is the difference from `RequestContext.formParams`, which returns `#[]` on
a malformed body because its callers looked fields up one at a time; a typed
decode has no "the field was absent" reading to fall back on, and inventing one
for a body that was garbled in transit is the silent, permissive failure. -/
def decodeFormBody (In : Type) [ApiType In]
    (h : (ApiType.fromForm? (α := In)).isSome = true) (body : String) :
    Except FrameworkError In :=
  match Url.parseFormBody body.toUTF8 with
  | .error e => .error (FrameworkError.badForm s!"not application/x-www-form-urlencoded: {repr e}")
  | .ok pairs =>
    match pairs.mapM (fun (k, v) => do
        let ks ← Url.text? k
        let vs ← Url.text? v
        pure (ks, vs)) with
    | none => .error (FrameworkError.badForm "a form field is not text after percent-decoding (not UTF-8, or %00)")
    | some ps =>
      match hf : ApiType.fromForm? (α := In) with
      | some decode => decode ps.toList
      | none =>
        -- Unreachable: `h` says there is a decoder. Stated, not guessed.
        False.elim (by rw [hf] at h; exact Bool.noConfusion h)

/-- Turn a request body into the route's input, as the route's `BodyFormat`
says — and only as it says. `h` is the route's `formTyped`: a `.form` body is
decoded only by the input's own form. -/
def decodeBody (In : Type) [ApiType In] (fmt : BodyFormat)
    (h : fmt = .form → (ApiType.fromForm? (α := In)).isSome = true) (body : String) :
    Except FrameworkError In :=
  match fmt with
  | .json => parseInput In body
  | .form => decodeFormBody In (h rfl) body
  | .raw => parseInput In "{}"

/-- **Where a route's typed input comes from**: the query string for a bodyless
method (`Method.bodyless`), the body — as the route's `bodyFormat` says — for
every other. Never both, and never chosen by the client. -/
def decodeInput (In : Type) [ApiType In] (m : Method) (fmt : BodyFormat)
    (h : fmt = .form → (ApiType.fromForm? (α := In)).isSome = true) (req : RawRequest) :
    Except FrameworkError In :=
  if m.bodyless then decodeQueryInput In req.query else decodeBody In fmt h req.body


def run (route : AnyRoute Env) (env : Env) (caps : Effect.Caps) (req : RawRequest)
    : ContextAsync (Except HttpErrorResponse RouteResult) :=
  match route with
  | ⟨_, In, _, _, _, _, _, kind, r, provide, envOf, _, _⟩ => do
    -- The ONE place a request becomes a `RequestContext`: `capture` consults
    -- only the fields `r.reads` declares, so nothing downstream -- guard,
    -- handler -- can see a header the route did not declare.
    let ctx := req.context r.reads
    -- The checks before the body see no body (`RawRequest.guardContext`):
    -- the dispatcher reads it only after they admit.
    let gctx := req.guardContext r.reads
    -- FIRST the screen, on the head alone (`Route.screen`): a refusal that
    -- needs no secret — a cross-origin `Origin` — answers before any credential
    -- is looked at, required or not.
    match r.screen (req.headContext r.reads) with
    | some f => return Except.error (f.pick kind)
    | none =>
    -- The input is decoded below, after the guard, by `decodeInput`: from the
    -- query for a bodyless method, else from the body as the route's
    -- `bodyFormat` says — never as the client's `Content-Type` does.
    -- A `.raw` route's typed input is whatever `{}` decodes to (`NoBody`, in
    -- practice) and the content reaches the handler through `ctx.rawBody`.
    -- Then the reads the route declared `required` -- before the provider,
    -- because it is cheaper and because it is what the OpenAPI `required` and
    -- `security` claim, so a document claim does not wait on a guard. The
    -- refusal is the READ's (a library ships it), in the form this route's
    -- output type calls for (`kind`: a page redirects, an API answers 401).
    match gctx.missingRequired kind with
    | some e => return Except.error e
    | none =>
    -- Then the provider, still before the body is parsed. An unauthenticated
    -- request should not reach the JSON parser: parsing attacker-controlled
    -- bytes is work done on behalf of someone who has not been identified, and
    -- a parse error would leak whether the payload was well-formed to a caller
    -- with no business knowing. Its refusal, too, is resolved by `kind`.
    match provide env gctx with
    | Except.error f => return Except.error (f.pick kind)
    | Except.ok deps =>
    match decodeInput In r.method r.bodyFormat r.formTyped req with
    | Except.error e => return Except.error (ApiErrorLike.toHttpErrorResponse e)
    | Except.ok input =>
      -- A program is interpreted with the app's capabilities — the read ones
      -- only, on a safe method (`Route.runProgram`); a legacy route's
      -- ambient handler is called.
      let outcome ← match r.program with
        | some p => r.runProgram caps.handlers (p deps input ctx)
        | none => match r.handlerWithCtx with
          | some h => h deps input ctx
          | none => r.handler deps input
      match outcome with
      | Except.error e => return Except.error (ApiErrorLike.toHttpErrorResponse e)
      | Except.ok out =>
        return Except.ok (RouteResult.ofOk envOf out)

/-- The query parameters a bodyless route's typed input declares — what
`decodeInput` reads, from the same `In`. -/
def queryInputParams (r : AnyRoute Env) : List Parameter :=
  if r.method.bodyless then @queryParamsOf r.In r.instIn else []

/-- **The refusals the document publishes for this route**, check by check in
the order the dispatcher makes them (`AnyRoute.checks`), each in the form the
route's kind sends. -/
def refusalDocs (r : AnyRoute Env) : List DocumentedRefusal :=
  r.screenRefusals.map (fun s => ⟨.screen, s.pick r.kind⟩)
  ++ r.reads.requiredRefusals.map (fun f => ⟨.requiredRead, f.shape.pick r.kind⟩)
  ++ r.guardRefusals.shapes.map (fun s => ⟨.guard, s.pick r.kind⟩)
  ++ decodeRefusalShapes.map (fun s => ⟨.decode, s⟩)

/-- The success response: `Out`'s schema, as one value or as a stream — and,
for a value that may be preceded by events (`ApiType.eventsThen?`), the
`text/event-stream` alternative with the events' schema (`precededBy`). -/
def successResponse (r : AnyRoute Env) : Response :=
  { description := "Successful response"
  , content := some { schema := r.responseSchema }
  , media := match r.kind with
      | .eventStream => .eventStream
      | .page | .api => .json
  , precededBy := (@ApiType.eventsThen? r.Out r.instOut).map (·.event) }

/-- The OpenAPI operation for this route. -/
def toOperation (r : AnyRoute Env) : Operation :=
  { summary := r.summary
    description := r.description
    -- The success, and every refusal the checks before the handler can
    -- answer (`refusalDocs`; `RefusalDocTheory.refusal_documented`). Not the
    -- handler's own errors (`Err`): an `ApiErrorLike` is a function to any
    -- status, which is the next declaration to add.
    responses := refusalResponses r.successResponse r.refusalDocs (!r.guardRefusals.isDeclared)
    -- Published under the media type the route DECODES, and not at all for a
    -- `.raw` body, whose grammar the framework does not know. (A `.raw` route
    -- used to publish its `NoBody` schema as `application/json`, describing a
    -- body the route never parses as JSON.)
    requestBody := if r.method.bodyless then none
                   else r.bodyFormat.mediaTypeName.map fun mt =>
                     { schema := r.requestSchema, mediaType := mt }
    -- The declared reads, projected construct by construct. Stated as
    -- theorems in `Ndugueo.Theory` (`toOperation_parameters` and siblings) and,
    -- per construct, in `Ndugueo.Reads`.
    -- ...then the query: a bodyless route's typed input, and the legacy
    -- hand-declared list (`Route.queryParams`).
    parameters := r.reads.parameters ++ r.queryInputParams ++ r.queryParams
    security := r.reads.security
    cookieFamilies := r.reads.cookieFamilies
    -- What the handler may do, for a route whose handler is a program: the
    -- document of the same `footprint` its program's type is indexed by,
    -- classified by Ndugueo's table — the one function an MCP listing
    -- publishes its tools' effects with (`Effects.Doc.ofFootprint`).
    effects := if r.isProgram then
        some (Effects.Doc.ofFootprint Effect.classified r.footprint
          (r.exemption.map Effect.Exemption.citation))
      else none }

end AnyRoute


/-- Generate the OpenAPI document from the route table.
    Same list the server dispatches from - they cannot disagree. -/
def buildDoc (info : Info) (routes : List (AnyRoute Env)) : Doc :=
  let paths := routes.foldl (init := ([] : List (String × PathItem))) fun acc r =>
    if acc.any (fun (p, _) => p == r.path) then
      acc.map fun (p, i) =>
        if p == r.path then (p, { operations := i.operations ++ [(r.method, r.toOperation)] })
        else (p, i)
    else acc ++ [(r.path, { operations := [(r.method, r.toOperation)] })]
  -- Every scheme any route's security requirement names, so a reference can
  -- never dangle (`buildDoc_security_defined`). Duplicates are harmless:
  -- `SecurityScheme.key` is injective, and the rendered object keeps one entry
  -- per key.
  { info := info, paths := paths
  , securitySchemes := routes.flatMap fun r => r.reads.securitySchemes }

/-- A route's method and its path as written. -/
def AnyRoute.key (r : AnyRoute Env) : Method × String := (r.method, r.path)

/-- **What the dispatcher looks a route up by**: the method and the route's
path normalised (`dispatchPath`, RFC 3986 §6.2.2) — the class of paths that
reach it (RFC 9110 §4.2.3). `App.routesDistinct` is stated over this key, so
two routes whose paths differ only by normalisation (`/notes`, `/n%6Ftes`)
are refused like two identical ones. -/
def AnyRoute.dispatchKey (r : AnyRoute Env) : Method × String := (r.method, dispatchPath r.path)

/-- The dispatch key is the key with its path normalised. -/
theorem AnyRoute.dispatchKey_eq (r : AnyRoute Env) :
    r.dispatchKey = (r.key.1, dispatchPath r.key.2) := rfl

/-- Over a route list: the dispatch keys are the keys, normalised. A package
that has computed its keys (`McpHttp.admittedRoutes_keys`) gets its dispatch
keys from them. -/
theorem AnyRoute.dispatchKeys_eq (routes : List (AnyRoute Env)) :
    routes.map AnyRoute.dispatchKey = (routes.map AnyRoute.key).map (fun k => (k.1, dispatchPath k.2)) := by
  simp [List.map_map, Function.comp_def, AnyRoute.dispatchKey_eq]

/-- Equal keys, equal dispatch keys: distinct dispatch keys are distinct keys. -/
theorem AnyRoute.nodup_key_of_dispatchKey {routes : List (AnyRoute Env)}
    (h : (routes.map AnyRoute.dispatchKey).Nodup) : (routes.map AnyRoute.key).Nodup := by
  rw [AnyRoute.dispatchKeys_eq] at h
  exact List.Pairwise.of_map (fun k => (k.1, dispatchPath k.2))
    (fun a b hne he => hne (by rw [he])) h

/-- **A route family written over one environment, mounted in another**.
A library that ships routes (a sign-in library's pages, an authorization
server's) declares them over ITS
environment; an application whose environment holds that one as a part
mounts them through the projection. Only `provide` changes: the route, its
schema, its guard and its envelope are the library's, untouched — so a
library's theorems about its routes are about what the application serves. -/
def AnyRoute.comap {Env Env' : Type} (f : Env' → Env) (r : AnyRoute Env) : AnyRoute Env' :=
  { r with provide := fun e ctx => r.provide (f e) ctx
           guardDeclared := fun e ctx => r.guardDeclared (f e) ctx }

/-- Mounting a route elsewhere does not move it: same method, same path. -/
@[simp] theorem AnyRoute.key_comap {Env Env' : Type} (f : Env' → Env) (r : AnyRoute Env) :
    (r.comap f).key = r.key := rfl

/-- **Find the route matching a method and path, after normalisation**: the
route whose path and the request's are one path under RFC 3986 §6.2.2
(`dispatchPath`). Until 2026-11-09 the paths were compared as strings, so
`/n%6Ftes` missed the route `/notes` (rfc9110-4.2.3). -/
def findRoute (routes : List (AnyRoute Env)) (m : Method) (p : String) : Option (AnyRoute Env) :=
  routes.find? fun r => r.method == m && dispatchPath r.path == dispatchPath p

/-- The route the table declares at exactly this method and **written** path:
the lookup the API surface (`Ndugueo.Api.Surface`) is defined by, and what
`findRoute` was before it normalised. -/
def findRouteExact (routes : List (AnyRoute Env)) (m : Method) (p : String) : Option (AnyRoute Env) :=
  routes.find? fun r => r.method == m && r.path == p

/-- **On normal paths the two lookups agree**: where every route path, and the
path asked for, is its own normal form, `findRoute` is `findRouteExact`. So
the surface's statements about `findRouteExact` are statements about the
dispatcher for every request whose path is normal — and every other request
reaches what its normal form reaches (`findRoute_congr`). -/
theorem findRoute_eq_exact (routes : List (AnyRoute Env)) (m : Method) {p : String}
    (hr : ∀ r ∈ routes, dispatchPath r.path = r.path) (hp : dispatchPath p = p) :
    findRoute routes m p = findRouteExact routes m p := by
  unfold findRoute findRouteExact
  rw [hp]
  induction routes with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.find?_cons, hr r List.mem_cons_self,
      ih (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))]

/-- **Equivalent paths find the same route.** -/
theorem findRoute_congr (routes : List (AnyRoute Env)) (m : Method) {p q : String}
    (h : dispatchPath p = dispatchPath q) : findRoute routes m p = findRoute routes m q := by
  simp only [findRoute, h]

end Ndugueo