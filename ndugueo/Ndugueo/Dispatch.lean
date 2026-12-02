-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.LocalPath
public import Ndugueo.Deployment
public import Ndugueo.Event
public import Ndugueo.Status
public import Ndugueo.WireFields
public import Ndugueo.ResponseDate
public import Ndugueo.Diagnostics
public import Ndugueo.Observable
public import Ndugueo.Pages
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time: `Ndugueo.All` walks the
-- closure (`#forbid_runtime_imports … : Lean`); this is the compiler's rule.
#lean_free_at_runtime

/-!
# `Ndugueo.Dispatch` — the dispatcher as a value, without the native server

Everything the dispatcher decides that is not `Std.Http`'s server: the `App`,
`classify` and its theorems, the responses the dispatcher plans
(`MethodRefusal`, the `400`/`501` refusals, `/openapi.json`, `/docs`, `404`,
the handler-threw `500`), `errorResult`/`withReturn`, `cookieRejections`, the
origin gate's verdict as a value (`gate`, `refusalResult`), and the pipeline
itself: `RequestHead`, `Plan`/`planFor`/`plan`, `Host` and `respond`.

The native host is another package: `ndugueo-native`'s `NdugueoNative.Server`
(since 2026-11-11) builds a `RequestHead` from a `Std.Http`
request, interprets `respond` at `ContextAsync` (`nativeHost`,
`handleAdmitted`) and runs the TCP server. A second host — the pure scripted
one in `Ndugueo.PipelineTheory`, a test harness, a Worker (a second host
package) — imports this module and not that one; this package cannot
import it.

## What "without the native server" means, measured (2026-11-11)

**This module's run-time import closure contains none of `Std.Http`'s server
(`Std.Http.Server.*`), its HTTP/1.1 protocol machine (`Std.Http.Protocol.*`)
or its transport (`Std.Http.Transport`)** — the fourteen modules
the native server adds. Pinned by `#forbid_runtime_imports` in `Ndugueo.All`,
which follows every non-`meta` import from this module.

It is NOT free of libuv, and no change in this package could make it so: the
whole of the wall is four import edges in three upstream files (Lean v4.35.0;
measured 2026-11-11):

* `Std.Async.ContextAsync` publicly imports `Std.Internal.UV` — every libuv
  binding: TCP, UDP, DNS, Signal, System, Timer, Loop — and `Std.Async.Timer`,
  and uses neither (a copy without them compiles). So any module that names
  the monad links all of libuv: here `Ndugueo.Effect` (`Effect.Caps`, an `App`
  field, holds its handlers at `ContextAsync`), `Ndugueo.Route` (an ambient
  handler is a `ContextAsync` computation), `Ndugueo.Observable` and
  `Ndugueo.Stream` (a streamed `WireResponse`'s producer);
* `Std.Http.Data.Body.Basic` and `Body.Stream` import the `Std.Async`
  umbrella (TCP, UDP, DNS, Process, Signal), and each needs only
  `Std.Async.ContextAsync` (copies with it in the umbrella's place compile). Any module naming
  `Body`, `Request` or `Response` (here `Ndugueo.Stream`, through
  `Std.Http.Data`) brings it.

With those four import edges removed from the module graph, the run-time
closures of `Ndugueo`, `Ndugueo.Dispatch` and `Ndugueo.Route` hold **no** libuv
module (measured by walking the `.olean` headers with the edges cut; the
database bridge `Ndugueo.EffectDb` was in the package when this was measured and
is another package's since 2026-11-22). So naming `ContextAsync` is not itself the
problem, and the fence `Ndugueo.All` states today — the failing check on
`Std.Internal.UV`, reached as `Ndugueo.Dispatch → Ndugueo.Observable →
Std.Async.ContextAsync → Std.Internal.UV` — turns into a passing one when the
toolchain narrows those imports. Whether a Worker can run `ContextAsync` at
all is a different question, the Worker host's design.

**No `Lean*` module at run time**: JSON is the stack's own
(formality-rfc8259's value, formality-json's codecs, formality-json-schema's
validator), so this module's initialiser calls `lean_initialize_runtime_module`,
never `lean_initialize` — pinned by `#forbid_runtime_imports … : Lean` in
`Ndugueo.All`. Until then `Lean.Data.Json` was reached through `ApiType`, the
`json-schema` fork and every refusal body, and an app's executable carried all
of `Lean` (the Worker host: 68.8 MB of wasm).

At the `meta` level the closure is everything: the deriving handlers'
`Lean.Elab` imports are `meta`, and `Lean` reaches `Std.Http`
(`Lean.Util.ProfilerServer`). That is compile-time code; a plain
`#forbid_imports`, which reads every loaded module, sees it and so cannot
state this module's boundary at all.

The measurement is `Ndugueo.All`'s account of the run-time closure.
-/

public section
@[expose] section
open Std Std.Http
open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

universe v

namespace Ndugueo

/-- **The text of an app's OpenAPI document**: generated from the same route
list the server dispatches from (`buildDoc`), written for a person
(`jsonPretty`). What `/openapi.json` serves; `App.openapi` holds it, rendered
once. -/
def openapiText {Env : Type} (info : Info) (routes : List (AnyRoute Env)) : String :=
  jsonPretty (buildDoc info routes).toJson

/-- A thunk made from `f` yields `f ()`. The proof `App.openapi`'s default
carries. **Not `rfl` at the field**: there the elaborator checks
`(Thunk.mk fun _ => openapiText info routes).get = openapiText info routes`
by unfolding, and its lazy delta unfolds `openapiText` (the higher definition)
before `Thunk.get` — rendering the app's whole document by `whnf`. Measured
2026-11-12: a sign-in library's bearer test went past 13 GB and was killed at the
gate's cap. Through this lemma the check is `f () =?= openapiText …` after
instantiating `f`, which is syntactic. -/
theorem thunk_get_mk {α : Type} (f : Unit → α) : (Thunk.mk f).get = f () := rfl

/-- **An app's page routes, and how it answers one** (`Ndugueo.Pages`).

`table` is the one list of page routes; `shell` renders the response for a
matched page — in a single-page app, the shell document with that page's
title and description (`Ndugueo.Spa.shell`). The dispatcher serves `shell`
for exactly the paths a page of `table` resolves at, and for no other path
(`classify_page_iff`, `pageShellSpec`). Empty by default: an app without
pages is unchanged. -/
structure ShellAnswer where
  /-- The document. -/
  html : String
  /-- The content policy it is sent under. Not optional: a shell is the page
  every view of the app runs in, and has no reason to run without a second
  wall against an injection bug. -/
  csp : CspPolicy

/-- **How a page's shell is sent**: `200`, the document as `text/html`, under
its policy, not framable, the referrer trimmed across origins, and
`Cache-Control: no-cache` — the shell names the current build's assets by
fingerprint, so a cache must revalidate it to see a new deploy (the assets
themselves are `immutable`, `Ndugueo.assetResponseSpec`). Built here, not by
the app, so every shell is a response the dispatcher's theorems already cover
(`DateTheory.planFor_answer_undated`). -/
def shellResponse (a : ShellAnswer) : WireResponse :=
  { status := .ok
  , fields := [(cacheControlFieldName.value, CacheControl.noCache.render)]
  , content := .bytes .html a.html
  , security := { csp := some a.csp, referrer := some .strictOriginWhenCrossOrigin } }

structure PageTable where
  table : List Pages.Page := []
  shell : Pages.PageMatch → ShellAnswer := fun _ => { html := "", csp := .loadsNothing }

/-- The page a table serves at a path: matched on the path the dispatcher
routes by (`dispatchPath`), so the decision is a function of `acceptPath`
like every other. A rendered page path is its own normal form
(`Pages.render_normal`), so this is the path as written. -/
def PageTable.at (t : PageTable) (path : String) : Option Pages.PageMatch :=
  Pages.resolve t.table (dispatchPath path)

/-- An application: what you attach routes to and hand to the server.
    The Lean answer to `FastAPI(title=..., version=...)`. -/
structure App (Env : Type) where
  info : Info
  env : Env
  /-- **How this server is reached.** Required, with no default
  (`Ndugueo.Deployment`, decision 1 of 2026-10-11). `handle` checks every
  request against it before anything else runs. -/
  deployment : Deployment
  /-- **Legacy: ambient `IO` run before every request**, ahead of `refresh`.

  `env` is one fixed value shared by every request, which is right for
  configuration and wrong for anything that changes — a clock most of all. A
  `now : Nat` field on a static `env` is frozen at startup, so session expiry
  would be compared against the boot time and an expired session would stay
  valid indefinitely: silent, and failing open. This hook was the fix
  (2026-09-08), and `AnyRoute.provide` stays pure because of it.

  It is also the hole the handler design flagged: `IO` beside every
  handler, which a program route's footprint says nothing about. Since
  2026-11-10 the refresh is `refresh`, a program over observe-only kinds; this
  field remains for an app whose refresh is not yet one, as an `Option` so
  that `Ndugueo.Census` can count it (a function field's "is it the default?"
  is not decidable). `none` by default. -/
  perRequest : Option (Env → IO Env) := none
  /-- **The per-request refresh, as a program** (the handlers-as-programs design).
  Its footprint is `Effect.refreshFootprint` — the clock and database reads,
  both `observe` — and it is interpreted with the READ capabilities only
  (`App.refreshed`), so a refresh that writes does not compile, and one that
  reads is invisible to every request (`Ndugueo.SafeMethods.refresh_invisible`).
  The default changes nothing. -/
  refresh : Env → Effect.Program Effect.refreshFootprint Env := fun e => .done e
  /-- **What this app's programs are interpreted with** (`Effect.Caps`): a
  reader on a read-only connection, a writer, a clock — derived from the
  environment each request runs with, so a metered connection (`instrument`)
  is what a program uses. `Ndugueo.EffectDb.caps` builds them from formality-orm
  connections. The default has no database: a program that reads or writes
  gets an error naming this field, never an empty result. -/
  effects : Env → Effect.Caps := fun _ => Effect.Caps.none
  routes : List (AnyRoute Env)
  /-- **No two routes share a method and path.** `findRoute` serves the first
  match, so a later duplicate was dead code that still looked like a route —
  and `buildDoc` published the LAST one, so the OpenAPI document described the
  route the server never ran. Decided where the app is written; a duplicate is
  now a compile error rather than a silent shadow.

  TheoDD-comment-required: made unrepresentable — this field, so an `App`
  with a shadowed route has no inhabitant.

  **Up to normalisation** (2026-11-09, rfc9110-4.2.3-2): the key is
  `AnyRoute.dispatchKey`, the method and the path after RFC 3986 §6.2.2, so
  `/notes` and `/n%6Ftes` — one path to the dispatcher (`findRoute`) — cannot
  be two routes either. The raw-key form follows
  (`AnyRoute.nodup_key_of_dispatchKey`). Evaluated by the kernel
  (`decide +kernel`): the normaliser reads the path through `String.toList`,
  which elaboration-time `decide` does not unfold. -/
  routesDistinct : (routes.map AnyRoute.dispatchKey).Nodup := by
    first | decide +kernel | fail "two routes share a method and a path up to normalisation (RFC 3986 §6.2.2): the dispatcher would serve only the first, and the OpenAPI document would describe the last"
  /-- **The text `/openapi.json` serves, rendered at most once per app**.
  The document is a function of `info` and the route list only,
  so it is the same on every request; until 2026-11-12 `planFor` built and
  printed it on every one (the Worker host measured `/openapi.json` at 6 ms
  p50 under workerd, 2.85 before the printer's quadratic cost was added).

  A `Thunk`, so an app that is never asked for its document never renders it,
  and one that is renders it on the first request and keeps the text: the
  runtime caches a forced thunk, and `{ app with env := … }` copies the
  thunk, not the text. **Its type is its correctness**: whatever thunk an app
  holds, its value is `openapiText info routes` — the per-request rendering —
  so a cache that says something else has no inhabitant
  (`App.openapi_eq`). The default's proof is `thunk_get_mk`, never `rfl`:
  see there. -/
  openapi : { t : Thunk String // t.get = openapiText info routes } :=
    ⟨Thunk.mk fun _ => openapiText info routes, thunk_get_mk _⟩
  staticDir : Option String := some "public"
  /-- **The security every file from `staticDir` is sent under**
  (2026-11-14): by default `ResponseSecurity.staticFiles` —
  `default-src 'self'`, nothing inline, `base-uri` and `form-action` `'self'`,
  not framable, `strict-origin-when-cross-origin`, and (as on every response)
  `nosniff`. Until 2026-11-14 a static file was sent with none of these: a page
  from `staticDir` that rendered untrusted text had no second wall against an
  injection bug, and could be framed by any site. An app whose files need a
  wider policy states it here, in the one typed vocabulary there is
  (`CspSource` names no other origin), or opts out by name
  (`ResponseSecurity.withoutContentPolicy`). `staticResponse` reads it; the
  dispatcher sends nothing else (`SecurityTheory.model_static_security`). -/
  staticSecurity : ResponseSecurity := .staticFiles
  /-- Cap on a request body, in bytes.

      Was 8 KiB, which silently truncated anything realistic — a single LLM
      rollout transcript blows through it, and the failure surfaced as a bare
      500 rather than a 413, so it read as a server bug rather than a limit.
      1 MiB comfortably holds a long transcript while still bounding what one
      request can make the server allocate. Override per app when you need
      more. -/
  maxBodySize : UInt64 := 1048576
  /-- **Where this server's typed events go** (`Ndugueo.Event`): one JSON line
  per request, plus startup and failure events. stdout by default. -/
  sink : Sink := Sink.stdout
  /-- **Per-request instrumentation**, run after `perRequest`: returns the
  environment the request runs with and a reading of what it asked of the
  database. An app on formality-orm returns its `Conn.metered` view here, so
  the count is taken at the connection the handler actually uses — not by the
  handler. The default measures nothing and reports `none`. -/
  instrument : Env → IO (Env × IO (Option DbCounts)) := fun e => pure (e, pure none)
  /-- Send a `Server-Timing` header (W3C Server Timing) with the phase
  durations and the database counts — the same measurements as the request
  event. On by default: it carries durations and counts, never data, and the
  W3C spec restricts it to same-origin readers unless `Timing-Allow-Origin`
  says otherwise (§6). An app that considers even its timing private sets
  `false`. -/
  serverTiming : Bool := true
  /-- **The app's page routes** (`PageTable`, `Ndugueo.Pages`): the shell for
  exactly the paths a page resolves at, on `GET` and `HEAD`. Empty by default. -/
  pages : PageTable := {}
  /-- **No two page patterns can match one path** (`Pages.distinct`,
  `Pages.match_disjoint`), so which page a path is does not depend on the
  table's order. Decided where the app is written. -/
  pagesDistinct : Pages.distinct pages.table = true := by
    first | decide +kernel | with_reducible exact (rfl : Pages.distinct [] = true) | fail "two page patterns of this app can match the same path"
  /-- **Nothing else sits at a page's path**: no pattern matches any route's
  path (as the dispatcher routes it, `dispatchPath`), nor `/docs`. Something
  there would answer instead of the page (or a `POST` route would turn the
  page's `GET` into a `405`), so the page the generated client links to would
  not be the thing served. (`/openapi.json` holds a `.`, which no pattern
  matches.) Decided where the app is written; stated on the normal form's
  characters (`dispatchPath` is that, as a `String`) because the kernel
  decodes a computed `String` back to characters very slowly. -/
  pagesClear : (pages.table.all fun p => (Pages.«match» p.segs "/docs").isNone &&
      routes.all fun r => (Pages.matchChars p.segs (Rfc3986.Normalize.normPath r.path.toList)).isNone) = true := by
    first | decide +kernel | with_reducible exact List.all_nil | fail "a route of this app is at a path one of its page patterns matches"

/-- **The capabilities a route program runs with on the native host, at one
request's reading**: the app's (`effects`), both clocks pinned to the reading
(`Effect.Caps.at`), and its emissions (`Effect.emit`) sent to the app's own
sink as `Event.emitted` — so a program's events and the framework's go to one
place, in one rendering (`Emission.toJson`). -/
def App.capsAt {Env : Type} (app : App Env) (env : Env) (t : RequestTime) : Effect.Caps :=
  { (app.effects env).at t with emit := fun e => app.sink (.emitted e) }

/-- The media type a static file is served as, from its extension.

A `MediaType`, not a `String`: this table used to spell five header values
inline, which is the stringly-typed defect `test/StringlyTyped.lean` counts.
The spellings now live once, in `Rfc9110.MediaType.render`.

**An unknown extension is `octetStream`, and that is the safety property.**
RFC 2046 §4.5.1: the recommended action on `application/octet-stream` is *"to
simply offer to put the data in a file"* -- a browser downloads it and never
renders it. Guessing `text/html` for an unlisted extension would render an
uploaded file as markup. `Theory.staticMediaType_unknown` pins this. -/
def staticMediaType (name : String) : Rfc9110.MediaType :=
  if name.endsWith ".html" then .html
  else if name.endsWith ".css" then .css
  else if name.endsWith ".js" then .javascript
  -- An ES module's conventional extension: under `nosniff` (sent on every
  -- response since 2026-11-14) a module served as `octet-stream` is refused.
  else if name.endsWith ".mjs" then .javascript
  else if name.endsWith ".json" then .json
  else if name.endsWith ".svg" then .svg
  else if name.endsWith ".png" then .png
  else .octetStream

/-- **Only a `.html` file is served as HTML.** The property with teeth: a table
whose fallback was `.html` (the "just render it" shortcut) fails this, because
`staticMediaType "upload.txt"` would then be `.html`. Mutation-checked. -/
theorem staticMediaType_html_only (name : String)
    (h : staticMediaType name = .html) : name.endsWith ".html" = true := by
  unfold staticMediaType at h
  split at h
  · assumption
  · split at h <;> (try split at h) <;> (try split at h) <;> (try split at h)
      <;> (try split at h) <;> (try split at h) <;> simp_all

/-- **An unlisted extension is never rendered.** RFC 2046 §4.5.1. -/
theorem staticMediaType_unknown (name : String)
    (h : [".html", ".css", ".js", ".mjs", ".json", ".svg", ".png"].all
           (fun ext => !name.endsWith ext) = true) :
    staticMediaType name = .octetStream := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  simp [staticMediaType, h]

/-- **A static file, planned**: `200`, its bytes, as the media type its
extension names (`staticMediaType`), under the app's declared policy for its
files (`App.staticSecurity`). -/
def staticResponse (sec : ResponseSecurity) (rel : String) (bytes : ByteArray) : WireResponse :=
  { status := .ok, fields := [], content := .binary (staticMediaType rel) bytes, security := sec }

/-- The Swagger UI page, pointing at this app's generated spec. -/
def docsPage : String :=
  "<!doctype html>
<html>
<head>
  <meta charset=\"utf-8\">
  <title>API docs</title>
  <link rel=\"stylesheet\" href=\"https://unpkg.com/swagger-ui-dist/swagger-ui.css\">
  <style>body { margin: 0 }</style>
</head>
<body>
  <div id=\"swagger-ui\"></div>
  <script src=\"https://unpkg.com/swagger-ui-dist/swagger-ui-bundle.js\"></script>
  <script>
    window.onload = () => {
      SwaggerUIBundle({ url: '/openapi.json', dom_id: '#swagger-ui' });
    };
  </script>
</body>
</html>"

/-- **`/openapi.json`, planned**: the generated document's text
(`App.openapi`), as `application/json`. -/
def openapiResponse (text : String) : WireResponse :=
  { status := .ok, fields := [], content := .bytes .json text }

/-- **`/docs`, planned**: the Swagger UI page, as `text/html` — not framable,
not sniffed, and **without a content policy**: the page loads Swagger UI's
script and stylesheet from `unpkg.com` and runs an inline script, and no
`CspPolicy` can admit another origin (`CspSource`). So `/docs` is the one
framework page with no second wall; it renders the app's own OpenAPI document,
not a visitor's input. A stated gap (on the standards catalogue's list):
the fix is to serve Swagger UI from the framework, pinned, and admit the
inline script by its digest. -/
def docsResponse : WireResponse :=
  { status := .ok, fields := [], content := .bytes .html docsPage
  , security := .withoutContentPolicy }

/-- **A path with no route and no file, planned**: `404`, as text. -/
def notFoundResponse : WireResponse := .text .notFound "not found"

/-- **A handler that threw, planned**: `handlerFailureResponse` — `500`, a JSON
body that names nothing (`Ndugueo.Diagnostics`). -/
def handlerThrewResponse : WireResponse :=
  { status := handlerFailureResponse.status, fields := []
  , content := .bytes .json (jsonText handlerFailureResponse.body) }

/-- `Method`'s derived `==` is equality. -/
theorem Method.beq_eq_true {a b : Method} : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- Whether `ms` lists `m`, as a `Bool` the dispatcher can branch on. -/
def hasMethod (ms : List Method) (m : Method) : Bool := ms.any (fun x => decide (x = m))

theorem hasMethod_iff {ms : List Method} {m : Method} : hasMethod ms m = true ↔ m ∈ ms := by
  simp [hasMethod]

/-- The route a request with method `m` runs at `path`: the route declared for
`m`, or — for a `HEAD` with no `HEAD` route of its own — the `GET` route.

RFC 9110 §9.1 makes `GET` and `HEAD` the two methods every general-purpose
server MUST support, and §9.3.2 defines `HEAD` as `GET` without content: the
same handler, the same status and header fields, no body. The body is dropped
by `Std.Http`, which writes no content for a response to `HEAD`
(`maybeSuppressOutgoingBody`, upstream). Until 2026-11-05 a `HEAD` to a
`GET`-only path found no route and was answered `405 Allow: GET`. -/
def routeFor {Env : Type} (app : App Env) (m : Method) (path : String) : Option (AnyRoute Env) :=
  match findRoute app.routes m path with
  | some r => some r
  | none => if m = .head then findRoute app.routes .get path else none

/-- A route `routeFor` finds is in the app's table. -/
theorem routeFor_mem {Env : Type} {app : App Env} {m : Method} {path : String}
    {r : AnyRoute Env} (h : routeFor app m path = some r) : r ∈ app.routes := by
  unfold routeFor findRoute at h
  split at h
  · rename_i r0 h0; cases h; exact List.mem_of_find?_eq_some h0
  · split at h
    · exact List.mem_of_find?_eq_some h
    · cases h

/-- The methods the app's routes declare at `path`, in route-table order. -/
def declaredMethods {Env : Type} (app : App Env) (path : String) : List Method :=
  let ms := app.routes.foldl (init := []) fun acc r =>
    if dispatchPath r.path == dispatchPath path && !acc.contains r.method then acc ++ [r.method] else acc
  -- A page is served on `GET` (and so `HEAD`, `withHead`): a `POST` to a page's
  -- path is a `405 Allow: GET, HEAD`, not a `404`.
  if (app.pages.at path).isSome && !ms.contains .get then ms ++ [.get] else ms

/-- `HEAD` added after the methods wherever `GET` is among them and `HEAD` is not. -/
def withHead (ms : List Method) : List Method :=
  if hasMethod ms .get && !hasMethod ms .head then ms ++ [.head] else ms

/-- The methods this app actually serves at `path`, in route-table order, and
`HEAD` after them wherever `GET` is served (`routeFor`). Empty means the path
has no routes at all. -/
def allowedMethods {Env : Type} (app : App Env) (path : String) : List Method :=
  withHead (declaredMethods app path)

/-- The page a `GET` or `HEAD` to `path` is answered with, if any. -/
def pageFor {Env : Type} (app : App Env) (m : Method) (path : String) : Option Pages.PageMatch :=
  if m == .get || m == .head then app.pages.at path else none

/-- What the dispatcher does with a request, decided from its method and path
alone. -/
inductive Dispatch (Env : Type) where
  /-- The path is not its own RFC 3986 normal form (`pathNonNormal`): it
  holds a dot segment, `.` or `..`, plain or percent-encoded, or a
  percent-encoded unreserved character (`/%6Dcp`, `/%7E`). `400`, before
  anything else is looked at (2026-11-10). See `Ndugueo.PathNorm`,
  "Paths normalisation would change are refused". -/
  | nonNormalPath
  | openapi
  | docs
  /-- A method `Std.Http` parses and Ndugueo does not implement
  (`ofStdMethod` is `none`: `CONNECT`, the WebDAV methods, …). `501`. -/
  | unsupportedMethod
  | route (r : AnyRoute Env)
  /-- A page route (`App.pages`) resolves at this path, on `GET` or `HEAD`:
  the app's shell for that page. -/
  | page (m : Pages.PageMatch)
  /-- No route at this path under any method: a static file, or 404. -/
  | unrouted (m : Method)
  | methodNotAllowed (allowed : List Method)

/-- **The dispatcher's decision, as a value.** `handleAdmitted` branches on
exactly this, and the request event's `Target` is its projection — so what the
event says a request reached is what the dispatcher dispatched it to. Its inputs
are the method and the path: the query, the headers and the body cannot change
it. -/
def classify {Env : Type} (app : App Env) (m? : Option Method) (path : String) : Dispatch Env :=
  if pathNonNormal path then .nonNormalPath
  else if dispatchPath path == "/openapi.json" then .openapi
  else if dispatchPath path == "/docs" then .docs
  else match m? with
    | none => .unsupportedMethod
    | some m =>
      match routeFor app m path with
      | some r => .route r
      | none =>
        match pageFor app m path with
        | some pg => .page pg
        | none =>
        -- The method-mismatch check comes FIRST: a GET to a POST-only path is
        -- a 405, never a static-file miss's 404 (the defect recorded below).
        match allowedMethods app path with
        | [] => .unrouted m
        | allowed => .methodNotAllowed allowed

/-! ### HEAD is GET without content (RFC 9110 §9.1, §9.3.2) -/

/-- A route is what `classify` dispatches to exactly when `routeFor` finds it. -/
theorem classify_eq_route {Env : Type} (app : App Env) (m : Method) (path : String)
    (r : AnyRoute Env) :
    classify app (some m) path = .route r ↔
      pathNonNormal path = false ∧
      dispatchPath path ≠ "/openapi.json" ∧ dispatchPath path ≠ "/docs" ∧ routeFor app m path = some r := by
  unfold classify
  by_cases h0 : pathNonNormal path = true
  · simp [h0]
  simp only [Bool.not_eq_true] at h0
  simp only [h0, Bool.false_eq_true, ite_false, true_and]
  by_cases h1 : dispatchPath path = "/openapi.json"
  · simp [h1]
  by_cases h2 : dispatchPath path = "/docs"
  · simp [h2]
  simp only [h1, h2, beq_iff_eq, ite_false, ne_eq, not_false_eq_true, true_and]
  cases hr : routeFor app m path with
  | some r0 => simp only [Dispatch.route.injEq, Option.some.injEq]
  | none =>
    simp only [reduceCtorEq, iff_false]
    split
    · simp
    · split <;> simp

/-! ### Normalise, then match (RFC 9110 §4.2.3); non-normal paths refused

`classify` reads its path only through `acceptPath` — the refusal of a path
that is not its own normal form, then `dispatchPath` for the two literal
endpoints, `findRoute` and `declaredMethods`. Since 2026-11-10 normalisation
makes no two dispatched paths one except by the case of a hex digit: a path
that §6.2.2.2 (an encoded unreserved character) or §6.2.2.3 (a dot segment)
would change is refused. -/

theorem declaredMethods_congr {Env : Type} (app : App Env) {p q : String}
    (h : dispatchPath p = dispatchPath q) : declaredMethods app p = declaredMethods app q := by
  unfold declaredMethods PageTable.at
  rw [h]

/-- **The dispatcher's decision depends on the path only through
`acceptPath`**: refused, or its normal form. -/
theorem classify_congr {Env : Type} (app : App Env) (m? : Option Method) {p q : String}
    (h : acceptPath p = acceptPath q) : classify app m? p = classify app m? q := by
  cases hp : acceptPath p with
  | none =>
    have hq : acceptPath q = none := hp ▸ h.symm
    simp only [classify, acceptPath_eq_none_iff.mp hp, acceptPath_eq_none_iff.mp hq, ite_true]
  | some k =>
    obtain ⟨hp0, rfl⟩ := acceptPath_eq_some hp
    obtain ⟨hq0, hk⟩ := acceptPath_eq_some (hp ▸ h.symm)
    have hf : ∀ m, findRoute app.routes m p = findRoute app.routes m q :=
      fun m => findRoute_congr app.routes m hk
    simp only [classify, hp0, hq0, Bool.false_eq_true, ite_false, routeFor, allowedMethods, hf,
      declaredMethods_congr app hk, hk, pageFor, PageTable.at]

/-- **No request whose path is not its own normal form is routed**: `classify`
answers it `.nonNormalPath` — before `/openapi.json`, `/docs`, the route table
and static files — and answers nothing else that. -/
theorem classify_nonNormalPath {Env : Type} (app : App Env) (m? : Option Method) (path : String) :
    classify app m? path = .nonNormalPath ↔ pathNonNormal path = true := by
  unfold classify
  cases h0 : pathNonNormal path
  · simp only [Bool.false_eq_true, ite_false, iff_false]
    intro h
    split at h; · cases h
    split at h; · cases h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
  · simp

/-- **The dispatcher factors through `acceptPath`**: refused exactly when
`acceptPath` refuses (`classify_nonNormalPath`), and otherwise a function of
the key it returns (`classify_congr`). So `normalFormSpec`, a property of
`acceptPath`, is a property of what the dispatcher routes by. -/
theorem classify_eq_nonNormalPath_iff {Env : Type} (app : App Env) (m? : Option Method)
    (path : String) : classify app m? path = .nonNormalPath ↔ acceptPath path = none := by
  rw [classify_nonNormalPath, acceptPath_eq_none_iff]

/-- **A routed request's path is its own normal form**, and the route was
found by the raw path with its hex digits upper-cased (`acceptPath_key`,
`acceptPath_upToHexCase`). -/
theorem classify_route_accepted {Env : Type} (app : App Env) (m? : Option Method) (path : String)
    (r : AnyRoute Env) (h : classify app m? path = .route r) :
    acceptPath path = some (dispatchPath path) := by
  cases m? with
  | none =>
    unfold classify at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
  | some m =>
    have := ((classify_eq_route app m path r).mp h).1
    simp [acceptPath, this]

/-- **rfc9110-4.2.3-1: request paths that differ only in hex case get one
decision** (route, 400, 404, 405 or 501): `/a%2fb` and `/a%2Fb` are one path
to the dispatcher. That is all that remains of normalisation as an
equivalence: every other §6.2.2 step — decoding an unreserved character,
removing a dot segment — makes a path that is refused
(`classify_nonNormalPath`). `handleAdmitted` dispatches on `classify` of the
raw request path, so this is a statement about what the server does. -/
theorem classify_equivalent {Env : Type} (app : App Env) (m? : Option Method) {p q : String}
    (h : Rfc3986.Normalize.pctCase p.toList = Rfc3986.Normalize.pctCase q.toList) :
    classify app m? p = classify app m? q := by
  apply classify_congr
  have hd : pathNonNormal p = pathNonNormal q := by
    simp only [pathNonNormal, ← Rfc3986.Normalize.normalUpToCase_pctCase p.toList,
      ← Rfc3986.Normalize.normalUpToCase_pctCase q.toList, h]
  have hn : dispatchPath p = dispatchPath q := by
    simp only [dispatchPath, ← Rfc3986.Normalize.normPath_pctCase p.toList,
      ← Rfc3986.Normalize.normPath_pctCase q.toList, h]
  simp only [acceptPath, hd, hn]

/-- **RFC 9110 §4.2.3, in what remains of it: equivalent paths never reach
two different resources.** Two request paths with one RFC 3986 §6.2.2 normal
form get one decision, unless one of them is refused. Refusing narrows what
§4.2.3 permits ("any HTTP component MAY perform normalization") and never
identifies one resource by two different answers. -/
theorem classify_equivalent_or_refused {Env : Type} (app : App Env) (m? : Option Method)
    {p q : String}
    (h : Rfc3986.Normalize.normPath p.toList = Rfc3986.Normalize.normPath q.toList) :
    classify app m? p = classify app m? q ∨ classify app m? p = .nonNormalPath ∨
      classify app m? q = .nonNormalPath := by
  cases hp : pathNonNormal p
  · cases hq : pathNonNormal q
    · left
      apply classify_congr
      simp only [acceptPath, hp, hq, Bool.false_eq_true, ite_false, dispatchPath_congr h]
    · exact Or.inr (Or.inr ((classify_nonNormalPath app m? q).mpr hq))
  · exact Or.inr (Or.inl ((classify_nonNormalPath app m? p).mpr hp))

/-- **Wherever `GET` is routed, so is `HEAD`** — to the same route, unless the
app declared a `HEAD` route of its own (at this path, up to normalisation).
Never `405`, never `404`. -/
theorem classify_head_of_get {Env : Type} (app : App Env) (path : String) (r : AnyRoute Env)
    (hg : classify app (some .get) path = .route r) :
    ∃ r', classify app (some .head) path = .route r' ∧
      (r' = r ∨ (r'.method = .head ∧ dispatchPath r'.path = dispatchPath path)) := by
  obtain ⟨h0, h1, h2, hr⟩ := (classify_eq_route app .get path r).mp hg
  have hget : findRoute app.routes .get path = some r := by
    unfold routeFor at hr
    split at hr
    · rename_i r0 h0; rw [h0]; exact hr
    · simp at hr
  cases hh : findRoute app.routes .head path with
  | some r' =>
    refine ⟨r', (classify_eq_route app .head path r').mpr ⟨h0, h1, h2, by simp [routeFor, hh]⟩,
      Or.inr ?_⟩
    have := List.find?_some hh
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨Method.beq_eq_true.mp this.1, this.2⟩
  | none =>
    exact ⟨r, (classify_eq_route app .head path r).mpr ⟨h0, h1, h2, by simp [routeFor, hh, hget]⟩,
      Or.inl rfl⟩

/-- **The `GET` route answers a `HEAD` with no route of its own.** -/
theorem classify_head_runs_get {Env : Type} (app : App Env) (path : String) (r : AnyRoute Env)
    (hh : findRoute app.routes .head path = none)
    (hg : findRoute app.routes .get path = some r)
    (h0 : pathNonNormal path = false)
    (ho : dispatchPath path ≠ "/openapi.json") (hd : dispatchPath path ≠ "/docs") :
    classify app (some .head) path = .route r := by
  simp [classify, routeFor, hh, hg, ho, hd, h0]

/-- `Allow` lists `HEAD` wherever `GET` is served — it is served there. -/
theorem allowedMethods_head {Env : Type} (app : App Env) (path : String)
    (h : Method.get ∈ allowedMethods app path) : Method.head ∈ allowedMethods app path := by
  unfold allowedMethods withHead at *
  generalize declaredMethods app path = ms at *
  by_cases hc : (hasMethod ms .get && !hasMethod ms .head) = true
  · simp only [hc, ↓reduceIte]; simp
  · simp only [hc, ↓reduceIte, Bool.false_eq_true] at h ⊢
    refine hasMethod_iff.mp ?_
    have hg := hasMethod_iff.mpr h
    cases hh : hasMethod ms .head
    · simp [hg, hh] at hc
    · rfl

/-- The event's account of a dispatch. An `unrouted` request is `notFound`
until a static file answers it (`Target.static`, set by the dispatcher). -/
def Dispatch.target {Env : Type} : Dispatch Env → Target
  | .nonNormalPath => .nonNormalPath
  | .openapi => .openapi
  | .docs => .docs
  | .unsupportedMethod => .unsupportedMethod
  | .route r => .route (.ofRoute r)
  | .page m => .page m.name
  | .unrouted _ => .notFound
  | .methodNotAllowed _ => .methodNotAllowed

/-- A route target names a route of the app, by its declared pattern. -/
theorem classify_route_target {Env : Type} (app : App Env) (m? : Option Method) (path : String)
    (k : RouteKey) (h : (classify app m? path).target = .route k) :
    ∃ r ∈ app.routes, k.pattern.val = r.path ∧ k.method = r.method := by
  unfold classify at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h
  · split at h
    · rename_i r hr
      cases h
      exact ⟨r, routeFor_mem hr, rfl, rfl⟩
    · split at h
      · cases h
      · split at h <;> cases h

/-- A refusal, as the `RouteResult` `applyEnvelope` sends. -/
def errorResult (e : HttpErrorResponse) : RouteResult :=
  { body := jsonText e.body
  , envelope := { status := some e.status, location := e.location
                 , challenges := e.challenges, headers := e.headers
                 , cacheControl := e.cacheControl
                 , challenged := fun h => e.challenged (Option.some.inj h) } }

/-- **A `401` the dispatcher sends carries its challenge** (RFC 9110 §11.6.1,
§15.5.2). Every refusal reaches the wire through `errorResult` (a handler's
error, a missing required read), whose envelope carries the refusal's
challenges in its typed channel; `responseHeaders` — the list `applyEnvelope`
writes — then has the `WWW-Authenticate` field with at least one challenge
whenever the status code is 401, because `HttpErrorResponse` has no `401`
without one. (Until 2026-11-07 the challenge travelled in the untyped
`headers`, rendered by `wireHeaders`.) -/
theorem errorResult_unauthorized (e : HttpErrorResponse) (h : e.status.toCode = 401) :
    (errorResult e).envelope.status = some e.status ∧ e.challenges ≠ [] ∧
      (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render e.challenges)
        ∈ responseHeaders (errorResult e).envelope := by
  have hne := e.challenged (toCode_eq_401 h)
  refine ⟨rfl, fun h0 => by simp [h0] at hne, ?_⟩
  simp [responseHeaders, Envelope.otherHeaders, Envelope.challengeHeaders, errorResult, hne]

/-- **The responses the dispatcher writes for a method it will not run**, as
data, so what they carry is a theorem rather than a reading of `handleAdmitted`.

* `notImplemented` — a method Ndugueo does not implement at all (`ofStdMethod`
  is `none`): `501`, as RFC 9110 §9.1 asks of an origin server ("SHOULD respond
  with the 501 (Not Implemented) status code"). Until 2026-11-05 this was a
  `405` with no `Allow`, breaking §10.2.1's MUST twice over: the status said
  "this resource does not allow it", and the field that must say what it does
  allow was missing.
* `notAllowed` — a method the app implements, but not at this path: `405` with
  `Allow` listing what is (RFC 9110 §15.5.6). -/
inductive MethodRefusal where
  | notImplemented
  | notAllowed (allowed : List Method)

def MethodRefusal.status : MethodRefusal → Status
  | .notImplemented => .notImplemented
  | .notAllowed _ => .methodNotAllowed


/-- Every method name Ndugueo writes is an RFC 9110 `token` (§9.1: `method =
token`): non-empty, `tchar` only — so no comma, no whitespace. -/
theorem Method.httpName_token (m : Method) :
    Rfc9110.isToken m.httpName.toList = true := by
  cases m <;> decide

/-- **`Allow` is a well-formed `#method` list with no empty element**
(rfc9110-5.6.1.1-1: "a sender MUST NOT generate empty list elements"), its
elements joined by `", "` — the comma and a single SP (rfc9110-5.6.3-1, "a
sender SHOULD generate the optional whitespace as a single SP"). The elements
are exactly the methods, in order, and each is a token, so none is empty and
none contains the separator. -/
theorem allowValue_list (ms : List Method) :
    allowValue ms = String.intercalate ", " (ms.map Method.httpName) ∧
      ∀ m ∈ ms, Rfc9110.isToken m.httpName.toList = true :=
  ⟨rfl, fun m _ => Method.httpName_token m⟩

def MethodRefusal.headers : MethodRefusal → List (String × String)
  | .notImplemented => []
  | .notAllowed ms => [(allowFieldName.value, allowValue ms)]

def MethodRefusal.text : MethodRefusal → String
  | .notImplemented => "not implemented"
  | .notAllowed _ => "method not allowed"

/-- The refusal for a dispatch that runs nothing because of its method. -/
def Dispatch.methodRefusal? {Env : Type} : Dispatch Env → Option MethodRefusal
  | .unsupportedMethod => some .notImplemented
  | .methodNotAllowed allowed => some (.notAllowed allowed)
  | _ => none

/-- **The response for a method refusal, planned**: its status, its fields,
its text. -/
def MethodRefusal.response (r : MethodRefusal) : WireResponse :=
  { status := r.status, fields := r.headers, content := .bytes .plain r.text }

/-- **Every `405` the dispatcher writes carries `Allow`** (RFC 9110 §10.2.1,
§15.5.6), with the methods the path serves. -/
theorem MethodRefusal.allow_of_405 (r : MethodRefusal) (h : r.status = .methodNotAllowed) :
    ∃ ms, r = .notAllowed ms ∧ (allowFieldName.value, allowValue ms) ∈ r.headers := by
  cases r with
  | notImplemented => cases h
  | notAllowed ms => exact ⟨ms, rfl, by simp [MethodRefusal.headers]⟩

/-- The `Allow` a `405` from `classify` carries is `allowedMethods` — what the
path serves, `HEAD` included wherever `GET` is — and never empty. -/
theorem classify_405_allow {Env : Type} (app : App Env) (m? : Option Method) (path : String)
    (r : MethodRefusal) (h : (classify app m? path).methodRefusal? = some r)
    (h405 : r.status = .methodNotAllowed) :
    r = .notAllowed (allowedMethods app path) ∧ allowedMethods app path ≠ [] := by
  unfold classify at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · cases h; cases h405
  · split at h
    · cases h
    · split at h
      · cases h
      cases hal : allowedMethods app path with
      | nil => rw [hal] at h; cases h
      | cons a as =>
        rw [hal] at h
        cases h
        exact ⟨rfl, by simp⟩

/-- The `Cookie:` pieces this request carried that did not parse, by reason and
byte length only — never content, which is attacker-controlled and would move an
injection from the response into the log. The edge-side half of "may skip, never
silently drop": the handler sees rejections that claim a declared name (as
`malformed`), and every rejection is written here. One parser: the same
`Rfc6265` pair classification `capture` uses. -/
def cookieRejections (lines : List String) : List (String × Nat) :=
  (lines.flatMap fun l => Rfc6265.rejected l.toUTF8.data.toList).map
    fun (p, r) => (reprStr r, p.length)

/-- **Bring the browser back.** A refusal with `returnHere` set, of a `GET` or
`HEAD`, gets `next=<path and query of the refused request>` on its `Location`,
so signing in lands where the visitor was going — an authorization server's
`/authorize?…` included, query string and all.

**Only a `GET` or a `HEAD`** (`Method.returnable`, `withReturn_safe_only`).
The browser follows `next` with a `GET` (RFC 9110 §15.4.4), so for any other
method it would name a different request: a signed-out `POST` to a POST-only
form target came back, after signing in, to that path's `405` (found by
a site's chat drive). An unsafe request gets no `next` at
all, and signing in lands where `/login` lands by default. The page that
offered the form is the better place, but naming it means reading `Referer` —
a field every guarded route would have to declare, that a browser may omit or
trim (`Referrer-Policy`), and that names another site for a cross-site `POST`; not done.

`method` is the method of the route the request was dispatched to
(`answerRoute`): the request's own, except a `HEAD` answered by a `GET` route
(`routeFor`), and both are returnable.

Both sides must be `LocalPath`s, or the refusal is sent unchanged: the
`Location` is a local path to begin with, and the request target is one by
construction for any request that reached a route (it was matched by path), but
the check costs nothing and makes the result a theorem rather than an argument
(`withReturn_location`). The value is percent-encoded, so it cannot add a
parameter or end the query (`Url.LocalPath.addParam`). -/
def withReturn (e : HttpErrorResponse) (method : Method) (target : String) : HttpErrorResponse :=
  if e.returnHere && method.returnable then
    match e.location.bind Url.LocalPath.parse?, Url.LocalPath.parse? target with
    | some loc, some t => { e with location := some (loc.addParam "next" (by decide) t.value).value }
    | _, _ => e
  else e

/-- **The rewrite never makes a redirect leave the site**: the `Location` it
sends is the refusal's own, or a `LocalPath`. So a conformance claim about the
refusals a route declares (`Ndugueo.Observable`) survives this last step. -/
theorem withReturn_location (e : HttpErrorResponse) (method : Method) (target l : String)
    (h : (withReturn e method target).location = some l) :
    e.location = some l ∨ Url.isLocalPath l = true := by
  unfold withReturn at h
  split at h
  · split at h
    · rename_i loc t _ _
      simp at h; subst h
      exact Or.inr (loc.addParam "next" (by decide) t.value).isLocal
    · exact Or.inl h
  · exact Or.inl h

/-- **A way back names only a request a `GET` repeats** (regression theorem): a refusal of any method but `GET` and `HEAD` is sent exactly as
the route refused it — no `next`, whatever the target. Until 2026-11-11 a
signed-out `POST` was sent to `/login?next=<its path>`, whose `GET` is `405`
on a POST-only route. `Ndugueo.PipelineTheory.withReturnSpec` is this with
its counter, the any-method rewrite. -/
theorem withReturn_safe_only (e : HttpErrorResponse) (method : Method) (target : String)
    (h : method.returnable = false) : withReturn e method target = e := by
  simp [withReturn, h]

/-- So whenever `withReturn` changes a refusal, the refused request was safe
(RFC 9110 §9.2.1). -/
theorem withReturn_changed_isSafe (e : HttpErrorResponse) (method : Method) (target : String)
    (h : withReturn e method target ≠ e) : method.isSafe = true := by
  cases hm : method.returnable
  · exact absurd (withReturn_safe_only e method target hm) h
  · exact Method.returnable_isSafe hm

/-- **The answer to a path that is not its own normal form: `400`** (RFC 9110
§15.5.1, "the server cannot or will not process the request due to something
that is perceived to be a client error"). A conforming client resolves dot
segments before sending (RFC 3986 §5.2.4), and URI producers "should not"
create an encoded unreserved character (RFC 3986 §2.3). -/
def nonNormalPathStatus : Status := .badRequest

/-- The response for a non-normal-path refusal: `400`, a fixed text, no other
field. Nothing of the path is echoed. -/
def nonNormalPathResponse : WireResponse :=
  .text nonNormalPathStatus "request path not in normal form"

/-! ## A partial PUT is refused (RFC 9110 §14.5)

"An origin server SHOULD respond with a 400 (Bad Request) status code if it
receives Content-Range on a PUT for a target resource that does not support
partial PUT requests." No Ndugueo resource supports one, by type:
`content-range` is a reserved request field (`reservedRequestHeaders`), so no
route can read it. Without this refusal a PUT route would apply a partial body
as the whole representation — the corruption §14.5 warns of — because
ignoring an undeclared field is exactly what every route does
(`run_congr_undeclared`). So the dispatcher refuses it, before the body is read
and before any handler runs, and the non-interference theorem about
`AnyRoute.run` is untouched: the field is read here, never by a route.

TheoDD-comment-required: regression theorem added — `handleAdmitted_partialPut`
(rfc9110-14.5-1), and it fails under mutation (checked: the refusal removed
from what is now `plan`). Until 2026-11-10 a PUT carrying `Content-Range` reached
its route, which ignored the undeclared field and replaced the whole resource
with the partial body. -/

/-- **A partial PUT**: a PUT carrying `Content-Range`, any value. -/
def partialPut (m? : Option Method) (contentRange : List String) : Bool :=
  m? == some .put && !contentRange.isEmpty

/-- The answer to a partial PUT: `400`, as §14.5 names. -/
def partialPutStatus : Status := .badRequest

/-- The response for a partial-PUT refusal: `400`, a fixed text. -/
def partialPutResponse : WireResponse :=
  .text partialPutStatus "a PUT with Content-Range is not supported: send the whole representation"

/-! ## A transfer coding Ndugueo does not decode is refused (RFC 9112 §6.1)

"A server that receives a request message with a transfer coding it does not
understand SHOULD respond with 501 (Not Implemented)" (rfc9112-6.1-9).
`Std.Http` decodes `chunked` and nothing else, yet admits `Transfer-Encoding:
gzip, chunked` (`TransferEncoding.Validate`, `Data/Headers/Basic.lean`, v4.35.0)
and hands the handler the de-chunked body **still gzip-coded**, as if it were
the content (`STDHTTP-UPSTREAM.md`, repro `stdhttp-unknown-transfer-coding`).
A route reading it would parse compressed bytes as its JSON or form body.

So the dispatcher refuses such a request before any route runs and before
the body is read: `501`, a fixed text. The rule is `Rfc9112.framing`'s
(formality-parse): the one transfer coding accepted is exactly `chunked`, in
one field line, case-insensitively; anything else — `gzip, chunked`, `chunked`
with a parameter, two lines — is refused. A coding `Std.Http` itself refuses
(`x-unknown` alone) is answered `400` by `Std.Http` before Ndugueo sees it:
that half of the row is upstream (`STDHTTP-UPSTREAM.md`, contribution 5).

TheoDD-comment-required: regression theorem added —
`handleAdmitted_unsupportedCoding` (the dispatcher's own output), and it fails
under mutation (checked: the refusal removed from what is now `plan`, W5). Until
2026-11-11 a request with `Transfer-Encoding: gzip, chunked` reached its route
with a body the route could not read as what it was. -/

/-- `Transfer-Encoding` (RFC 9112 §6.1), lower-case, as `Std.Http` stores it. -/
def transferEncodingFieldName : Std.Http.Header.Name := ⟨"transfer-encoding", by decide, by decide⟩

/-- **Does the request carry a transfer coding Ndugueo does not decode?** Any
`Transfer-Encoding` but one field line whose value is exactly `chunked`
(case-insensitive, RFC 9112 §7: "All transfer-coding names are
case-insensitive"). No field: no coding. -/
def unsupportedCoding (lines : List String) : Bool :=
  match lines with
  | [] => false
  | [v] => v.toLower != "chunked"
  | _ => true

/-- The answer to a transfer coding Ndugueo does not decode: `501`, as RFC 9112
§6.1 names. -/
def unsupportedCodingStatus : Status := .notImplemented

/-- The response for an unsupported-coding refusal: `501`, a fixed text. -/
def unsupportedCodingResponse : WireResponse :=
  .text unsupportedCodingStatus "transfer coding not implemented: only chunked is decoded"

/-- What a refused request is sent. **No cookie, by construction**: the envelope
is built here, its `cookies` field is empty, and `applyEnvelope` sends nothing
else that could set one (`OriginTheory.refusal_sets_no_cookie`). -/
def refusalResult : Admission → RouteResult
  | .redirect loc => { body := "null", envelope := Envelope.redirect loc .permanentRedirect }
  | .misdirected pub =>
      { body := jsonText (strObj
          [ ("status", "misdirected")
          , ("detail", s!"this server is reached at {pub}; \
              a request that changes state is not redirected there, so \
              send it there directly") ])
      , envelope := { status := some .misdirectedRequest } }
  -- RFC 9110 §7.4 (`Admission.noAuthority`): an http(s) target URI needs a
  -- host, and this one has none. Nothing of the request is echoed.
  | .noAuthority =>
      { body := jsonText (strObj
          [ ("status", "no_authority")
          , ("detail", "the request names no host: send Host") ])
      , envelope := { status := some .badRequest } }
  -- Unreachable: `gate` only refuses non-`serve` admissions. Answering it with
  -- a 500 rather than a 200 keeps a future mistake loud.
  | .serve => { body := "null", envelope := { status := some .internalServerError } }

/-- Run `serve` only when the request is admitted, and otherwise answer with
`refuse`. Polymorphic in the monad, so its behaviour is a plain equation. -/
def gate {m : Type → Type v} {α : Type} (a : Admission) (refuse : Admission → m α)
    (serve : m α) : m α :=
  match a with
  | .serve => serve
  | other => refuse other

/-! ## The dispatcher as a value (2026-11-11)

What the dispatcher does with an admitted request is a security property in its
ORDER: the head's refusals (a transfer coding not decoded, a method not run, a
path not in normal form, a partial `PUT`) before the body is read; the required
reads, then the guard — still before the body (the body-after-the-guard
rule) — then the decoder (`AnyRoute.checks`, `AnyRoute.runStaged`); one
reading of the
clocks, pinned everywhere; and a last-resort catch that keeps the typed channel
total. Until 2026-11-11 that order was the statement order of one `ContextAsync`
`do` block, `handleAdmitted`, and every theorem about it was a theorem about
that one function — a second host (a Worker, a test harness) would have
re-implemented the order and inherited none of them.

Now it is a value, in three layers, each pure:

* `plan` — the decision from the request's head alone (`RequestHead`): a fixed
  answer, the static files, or a route. No effect at all, so its theorems
  (`plan_unsupportedCoding`, `plan_methodRefusal`, `plan_nonNormalPath`,
  `plan_partialPut`, `plan_route`) are equations between values.
* `AnyRoute.checks` — the order of the checks before the handler, as a list
  (`Ndugueo.Observable`), which `prepare` runs.
* `respond` — the pipeline, **monad-generic over a `Host`**: the host supplies
  each effect (record, read the body, read the clocks, build the environment,
  call the handler, send, protect), the pipeline decides when each happens. The
  `respond_*` theorems hold for EVERY host.

`handleAdmitted` is `respond` at `nativeHost` — `ContextAsync` over `Std.Http`.
`Ndugueo.PipelineTheory` interprets the same `respond` at a pure scripted host
and states the order as a trace. What stays the native interpreter's alone is
listed at `nativeHost`. -/

section DispatcherValue
variable {Env : Type}

/-- **An admitted request, as data**: everything of `Std.Http`'s request the
pipeline decides from, except the body — a stream, and so the host's
(`Host.body`). Mirrors `WireResponse`, the response as data. -/
structure RequestHead where
  /-- The method, if Ndugueo implements it (`ofStdMethod`). -/
  method? : Option Method
  /-- The path, as `Std.Http` parsed it, printed. -/
  path : String
  /-- Every field line under a name, in order (`fieldLines`). -/
  fieldLines : Std.Http.Header.Name → List String
  /-- The query parameters, decoded (`queryParams`). -/
  query : Array (String × String)
  /-- The path and query, which is all of the request a `Location` may carry
  back (`requestTarget`, `withReturn`). -/
  target : String

/-- **What the dispatcher does with an admitted request, decided from its head.** -/
inductive Plan (Env : Type) : Type 1 where
  /-- A fixed answer: nothing else of the request is read. -/
  | answer (w : WireResponse)
  /-- No route at this path, on a `GET` or `HEAD`: the static files, else `404`. -/
  | static
  /-- The route's pipeline: the clock, the head checks, the body, the decoder,
  the handler. -/
  | route (r : AnyRoute Env)

/-- **The plan for an admitted request — every head refusal, in its order.**

1. RFC 9112 §6.1: a transfer coding `Std.Http` admitted but did not decode is
   answered `501` before anything else (`plan_unsupportedCoding`).
2. `classify`: `/openapi.json` and `/docs`; a method Ndugueo does not implement
   (`501`) or the path does not serve (`405` with `Allow`); a path not in its
   normal form (`400`); no route at all (static files on `GET`/`HEAD`, else
   `404`).
3. RFC 9110 §14.5: a partial `PUT` to a route is refused (`plan_partialPut`).

Only a `.route` plan reads the body (`respond_answer`).

`planFor` takes the `Dispatch` already computed, so that `respond` — which
records its target first — classifies a request once; `plan` is it applied to
`classify`. -/
def planFor (app : App Env) (head : RequestHead) (d : Dispatch Env) : Plan Env :=
  if unsupportedCoding (head.fieldLines transferEncodingFieldName) then
    .answer unsupportedCodingResponse
  else
  match d with
  -- the generated spec, from the same route list the server dispatches from.
  -- Rendered once per app (`App.openapi`), not per request.
  | .openapi => .answer (openapiResponse app.openapi.val.get)
  -- interactive docs, rendered from the same generated spec
  | .docs => .answer docsResponse
  | .unsupportedMethod => .answer MethodRefusal.notImplemented.response
  | .nonNormalPath => .answer nonNormalPathResponse
  | .route r =>
      if partialPut head.method? (head.fieldLines contentRangeFieldName) then
        .answer partialPutResponse
      else .route r
  -- Genuinely no route at this path: static files, then 404. A `HEAD` is
  -- answered as the `GET` would be (RFC 9110 §9.3.2); `Std.Http` drops the body.
  -- A page: the app's shell for it, nothing of the request read.
  | .page pg => .answer (shellResponse (app.pages.shell pg))
  | .unrouted m => if m == .get || m == .head then .static else .answer notFoundResponse
  -- No route for THIS method, but the path exists under another, so the honest
  -- answer is 405, not 404 -- 404 says "no such resource". The method-mismatch
  -- check used to sit after the static-file branch, so a GET to a POST-only
  -- path fell through to the file server, missed, and 404'd: the 405 branch was
  -- unreachable for exactly the method it was written for. `classify` now
  -- decides it before any file is looked at. RFC 9110 §15.5.6 makes `Allow`
  -- REQUIRED on a 405 (`MethodRefusal.allow_of_405`).
  | .methodNotAllowed allowed => .answer (MethodRefusal.notAllowed allowed).response

/-- **The plan for an admitted request** (`planFor` of its `classify`). -/
def plan (app : App Env) (head : RequestHead) : Plan Env :=
  planFor app head (classify app head.method? head.path)

/-- **A file from the app's static directory**, as the host found it: its path
relative to the directory, and its bytes. The host finds it; the pipeline plans
the response (`staticResponse`), so what a static file is sent as — its media
type, its `Date` — is the value's, at every host. -/
structure StaticFile where
  /-- The path relative to the static directory (`index.html` for `/`). -/
  path : String
  bytes : ByteArray

/-- **What a host provides the pipeline**: each effect, in a monad `m`, sending
responses as `R`. The pipeline (`respond`) decides when each is used; the host
decides only how. The native host is `nativeHost`; the model, a scripted pure
one (`Ndugueo.PipelineTheory.modelHost`).

Shaped like `Effect.Handlers m` — a record of operations in any monad, the
program generic over it — for the same reason: one program, several
interpreters, theorems about the program. -/
structure Host (Env : Type) (m : Type → Type v) (R : Type) : Type (max 1 v) where
  /-- The request's id, for its events. -/
  id : RequestId
  /-- Record what the request was dispatched to (the request event's target). -/
  target : Target → m Unit
  /-- Stamp the end of a phase. -/
  mark : Phase → m Unit
  /-- Send a diagnostic event. -/
  emit : Event → m Unit
  /-- Send a planned response. -/
  send : WireResponse → m R
  /-- The static file at this request's path, if there is one. -/
  static : m (Option StaticFile)
  /-- **The request's content**, as text bounded by the app's `maxBodySize`
  (`bodyText`), or why it is not one (`BodyRefusal`). Asked for only after
  the head checks admit the request (`AnyRoute.runStaged`):
  a host must not read a byte of the content before then — natively
  `Std.Http` pulls the body off the socket only when it is read; on a Worker
  the content is a crossing the driver answers from `request.body`. -/
  body : m (Except BodyRefusal String)
  /-- Read the clocks — once per request, whatever the plan: the pipeline calls
  it once on every path (`PipelineTheory.answersDatedSpec`). -/
  clock : m RequestTime
  /-- The environment the request runs with, refreshed at that reading. -/
  environment : RequestTime → m Env
  /-- Call a route's handler with what the checks built — the one effectful
  step of a route, interpreted with the capabilities at the reading. -/
  invoke : (r : AnyRoute Env) → Env → RequestTime → r.Deps → r.In →
    RequestContext r.reads → m (Except r.Err r.Out)
  /-- Run `body`; if it throws, run the recovery with the failure's text. -/
  protect : m R → (String → m R) → m R

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **A response planned without a route, sent dated** (RFC 9110 §6.6.1,
2026-11-11): the request's one reading of the clocks, taken here — nothing
before it read one — and the response sent with the `Date` that reading names
(`WireResponse.datedAt`). Every response `respond` and `respondGated` send but
a routed one goes through it: the fixed answers of the plan, a static file,
the `404`, the gate's refusals. -/
def sendDated (host : Host Env m R) (w : WireResponse) : m R := do
  let t ← host.clock
  host.send (w.datedAt t.now)

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **The host's body, as the route core takes it**: a `BodyRefusal` answered
through the typed channel (`BodyRefusal.response`: `413`, or `400`). -/
def readBody (host : Host Env m R) : m (Except HttpErrorResponse String) :=
  (·.mapError BodyRefusal.response) <$> host.body

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **A routed request, once the checks have been entered**: the route core
(`AnyRoute.runStaged`: the head checks, the body only if they admit, the
decoder, then the handler only if it admits), a refusal
through `errorResult` with the way back (`withReturn`), the untyped fields
counted, the response sent dated at the request's reading (`routedResponse`,
RFC 9110 §6.6.1). The region `protect` guards. -/
def answerRoute (host : Host Env m R) (head : RequestHead) (target : Target)
    (r : AnyRoute Env) (env : Env) (t : RequestTime) (raw : RawRequest) : m R := do
  let res := match ← r.runStaged host.mark (readBody host) (host.invoke r env t) env raw with
    | Except.ok res => res
    -- A refusal goes through the SAME envelope planner as a success, so its
    -- headers get the same `safeHeaders` filter (no `Set-Cookie`, no raw
    -- `Location`), the same refusal of a reserved or repeated field
    -- (`fieldsRefused`), and a redirect is only ever `location`.
    | Except.error e => errorResult (withReturn e r.method head.target)
  -- The untyped channel, counted (`Ndugueo.WireFields`): by name only.
  let untyped := untypedFieldNames res.envelope
  unless untyped.isEmpty do
    host.emit (.untypedFields host.id target untyped)
  -- Sent dated, at the request's own reading of the clock (`t`): RFC 9110
  -- §6.6.1's `Date`, in IMF-fixdate (`Ndugueo.ResponseDate`, 2026-11-11).
  -- `Std.Http` inserts its own only if absent.
  host.send (routedResponse t res)

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **The answer to a handler that threw**: the event, then `handlerThrewResponse`
— `500`, a JSON body that names nothing — dated at the reading. -/
def recover (host : Host Env m R) (target : Target) (t : RequestTime) (msg : String) : m R := do
  host.emit (.handlerThrew host.id target msg)
  host.send (handlerThrewResponse.datedAt t.now)

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **A routed request**: the one reading of the clocks, the stamped head (a
`RawRequest` with no body yet), the environment — then `answerRoute`,
protected, which reads the body only once the head checks admit.

**The body is read after the guard** (2026-11-13).
Until then this function read the body FIRST, before the reading of the
clocks, so every request a guard refused had its content pulled off the
connection (natively) or buffered whole by the driver (on a Worker) for a
caller nobody had identified. `answerRoute` now runs `AnyRoute.runStaged`,
whose `readBody` occurs only on the admitted branch
(`AnyRoute.runStaged_refused`; as a trace with the old order as its counter,
`PipelineTheory.guardBeforeBodySpec`). A body refusal (over the bound, not
UTF-8) is answered through the typed channel, dated, inside `protect`
(`BodyRefusal.response`), where it used to be a throw past it.

Query parameters, headers and cookies reach the handler through the request
context, not the typed input: a GET carries them in the URL and the header,
which the body-derived schema does not describe. Until 2026-09-27 the
dispatcher built the context itself, passing ONLY `Cookie:` lines -- every
other header was dropped, so no route could read `Authorization` -- and passing
every cookie, so a route saw cookies it never declared. Now the raw pieces go
to `prepare`, which captures exactly what the route declares (`Ndugueo.Reads`).

**The request's time** (`Ndugueo.RequestTime`, 2026-11-10): the clocks read
ONCE, here (`host.clock`), and every consumer pinned to that reading — the
context the guard and handler see (`RawRequest.stamp`, `AnyRoute.prepare_time`),
the refresh (`host.environment t`) and the program's `now`/`appNow` (`host.invoke
… t`). Forgetting the stamp leaves `raw.time = none`, and every `ctx.isBefore`
refuses: the failure this replaced (an environment's `now := 0`) accepted every
token.

**The last-resort boundary** (`protect`). A route's result is typed `Except
HttpErrorResponse`, but a host's handler call can *throw* — past that channel,
out of `handle`, into `Std.Http`, whose `onFailure` default discards the error
and closes the connection with a bodyless 500. Found 2026-09-10: a mock
  authorization server's
`/token` shelled out to an `openssl` not on the service's PATH, `rs256` threw,
and the browser got `500` with `Content-Length: 0` while both logs stayed
empty. The typed channel is only total if something makes it total; that is a
framework obligation, discharged here, once (`Ndugueo.Theory.recoverySpec` for
the value; `Ndugueo.PipelineTheory.model_threw` for this use of it). -/
def routed (host : Host Env m R) (head : RequestHead) (target : Target) (r : AnyRoute Env) :
    m R := do
  let t ← host.clock
  let raw : RawRequest := RawRequest.stamp t
    { query := head.query, fieldLines := head.fieldLines }
  let rejected := cookieRejections (head.fieldLines cookieFieldName)
  unless rejected.isEmpty do
    host.emit (.cookiesRejected host.id rejected)
  let env ← host.environment t
  host.mark .env
  host.protect (answerRoute host head target r env t raw) (recover host target t)

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **The dispatcher, for any host.** Record the target `classify` names — the
same value the request event's target is projected from — then carry out the
`plan`: send a fixed answer, try the static files, or run the route.

**Every branch reads the clocks once and sends dated** (2026-11-11): a fixed
answer, a static file and the `404` through `sendDated`, at the send; a route
in `routed`, after the body. Until 2026-11-11 only a route read them, and every
other response went out with `Std.Http`'s `Date`, in `+0000`
(`PipelineTheory.answersDatedSpec`, whose counter is that dispatcher). -/
def respond (host : Host Env m R) (app : App Env) (head : RequestHead) : m R := do
  let d := classify app head.method? head.path
  host.target d.target
  match planFor app head d with
  | .answer w => sendDated host w
  | .static =>
      match ← host.static with
      | some f => do
          host.target .static; sendDated host (staticResponse app.staticSecurity f.path f.bytes)
      | none => sendDated host notFoundResponse
  | .route r => routed host head d.target r

variable {m : Type → Type v} [Monad m] {R : Type} in
/-- **The dispatcher behind the canonical-origin gate** (`Ndugueo.Deployment`):
a request the gate does not admit is answered its refusal (`refusalResult`),
dated like every other response; an admitted one is `respond`. `handle` is
this at the native host. One reading of the clocks either way. -/
def respondGated (host : Host Env m R) (app : App Env) (a : Admission) (head : RequestHead) :
    m R :=
  gate a (fun a => sendDated host (envelopeResponse (refusalResult a))) (respond host app head)

/-! ### The plan, as equations between values -/

/-- **rfc9112-6.1-9**: a transfer coding Ndugueo does not decode is answered
`501`, whatever the path and method. -/
theorem plan_unsupportedCoding (app : App Env) (head : RequestHead)
    (h : unsupportedCoding (head.fieldLines transferEncodingFieldName) = true) :
    plan app head = .answer unsupportedCodingResponse := by
  simp only [plan, planFor, h, ite_true]

/-- A method `classify` refuses is answered with that refusal. -/
theorem plan_methodRefusal (app : App Env) (head : RequestHead) (r : MethodRefusal)
    (hte : unsupportedCoding (head.fieldLines transferEncodingFieldName) = false)
    (h : (classify app head.method? head.path).methodRefusal? = some r) :
    plan app head = .answer r.response := by
  simp only [plan, planFor, hte, Bool.false_eq_true, ite_false]
  generalize classify app head.method? head.path = d at h ⊢
  cases d <;> simp only [Dispatch.methodRefusal?, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> rfl

/-- **The cached document is the per-request rendering**: an
app's `openapi` holds exactly the text `openapiText` would write for its
`info` and routes now. -/
theorem App.openapi_eq (app : App Env) : app.openapi.val.get = openapiText app.info app.routes :=
  app.openapi.property

/-- **`/openapi.json` is answered as it was before the cache**: the document
generated from the app's routes, written by `jsonPretty` — the per-request
rendering `planFor` computed until. Every host plans with
`planFor` (`respond`), the native and the Worker host alike, so none of them
can serve another text. -/
theorem plan_openapi (app : App Env) (head : RequestHead)
    (hte : unsupportedCoding (head.fieldLines transferEncodingFieldName) = false)
    (h : classify app head.method? head.path = .openapi) :
    plan app head = .answer (openapiResponse (jsonPretty (buildDoc app.info app.routes).toJson)) := by
  simp only [plan, planFor, hte, Bool.false_eq_true, ite_false, h, App.openapi_eq, openapiText]

/-- A path not in its normal form is answered `400`. -/
theorem plan_nonNormalPath (app : App Env) (head : RequestHead)
    (hte : unsupportedCoding (head.fieldLines transferEncodingFieldName) = false)
    (h : pathNonNormal head.path = true) :
    plan app head = .answer nonNormalPathResponse := by
  have hc := (classify_nonNormalPath app head.method? _).mpr h
  simp only [plan, planFor, hte, Bool.false_eq_true, ite_false, hc]

/-- **rfc9110-14.5-1**: a partial `PUT` to a route is answered `400`. -/
theorem plan_partialPut (app : App Env) (head : RequestHead) (r : AnyRoute Env)
    (hte : unsupportedCoding (head.fieldLines transferEncodingFieldName) = false)
    (hd : classify app head.method? head.path = .route r)
    (hp : partialPut head.method? (head.fieldLines contentRangeFieldName) = true) :
    plan app head = .answer partialPutResponse := by
  simp only [plan, planFor, hte, Bool.false_eq_true, ite_false, hd, hp, ite_true]

/-- **A route is reached only past every head refusal**: no transfer coding
left undecoded, `classify` names the route (so the method and the normal-form
path are the route's), and it is not a partial `PUT`. With `respond_answer`,
the body of a request refused by its head is never read. -/
theorem plan_route (app : App Env) (head : RequestHead) (r : AnyRoute Env) :
    plan app head = .route r ↔
      unsupportedCoding (head.fieldLines transferEncodingFieldName) = false
      ∧ classify app head.method? head.path = .route r
      ∧ partialPut head.method? (head.fieldLines contentRangeFieldName) = false := by
  unfold plan planFor
  cases hte : unsupportedCoding (head.fieldLines transferEncodingFieldName) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, false_and, true_and]
  generalize classify app head.method? head.path = d
  cases d <;> simp only [reduceCtorEq, false_and, Dispatch.route.injEq]
  · rename_i r'
    cases hp : partialPut head.method? (head.fieldLines contentRangeFieldName) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq, and_true, and_false,
        Plan.route.injEq]
  · split <;> simp

/-! ### The pipeline, for every host -/

section
variable {m : Type → Type v} [Monad m] {R : Type}

/-- **An answer from the head is the target and the answer, dated — nothing
else**, at every host: no body read, no handler; the one reading of the
clocks is the `Date`'s (`sendDated`). -/
theorem respond_answer (host : Host Env m R) (app : App Env) (head : RequestHead)
    (w : WireResponse) (h : plan app head = .answer w) :
    respond host app head =
      (do host.target (classify app head.method? head.path).target; sendDated host w) := by
  simp only [plan] at h
  simp only [respond, h]

/-- **No route and a `GET` or `HEAD`: the static file, else `404`**, dated, at
every host. -/
theorem respond_static (host : Host Env m R) (app : App Env) (head : RequestHead)
    (h : plan app head = .static) :
    respond host app head =
      (do host.target (classify app head.method? head.path).target
          match ← host.static with
          | some f => do
              host.target .static; sendDated host (staticResponse app.staticSecurity f.path f.bytes)
          | none => sendDated host notFoundResponse) := by
  simp only [plan] at h
  simp only [respond, h]

/-- **A request the gate refuses is its refusal, dated** — at every host: no
target, no plan, no body, no handler. -/
theorem respondGated_refused (host : Host Env m R) (app : App Env) (a : Admission)
    (head : RequestHead) (h : a ≠ .serve) :
    respondGated host app a head = sendDated host (envelopeResponse (refusalResult a)) := by
  cases a <;> first | exact absurd rfl h | rfl

/-- **An admitted request is `respond`**, at every host. -/
theorem respondGated_serve (host : Host Env m R) (app : App Env) (head : RequestHead) :
    respondGated host app .serve head = respond host app head := rfl

/-- **A routed request is `routed`**, at every host — the body read only once
its head checks admit. -/
theorem respond_route (host : Host Env m R) (app : App Env) (head : RequestHead)
    (r : AnyRoute Env) (h : plan app head = .route r) :
    respond host app head =
      (do host.target (classify app head.method? head.path).target
          routed host head (classify app head.method? head.path).target r) := by
  simp only [plan] at h
  simp only [respond, h]

/-- **A request the head checks refuse is answered without its body and calls
no handler, at every host**: the protected region is the probe and the
refusal, sent dated — `host.body` and `host.invoke` do not occur. -/
theorem answerRoute_refused (host : Host Env m R) (head : RequestHead) (target : Target)
    (r : AnyRoute Env) (env : Env) (t : RequestTime) (raw : RawRequest) (e : HttpErrorResponse)
    (h : r.admit env raw = .error e) :
    answerRoute host head target r env t raw =
      (do let x ← (do host.mark .prepare; pure (Except.error e))
          let res := match (x : Except HttpErrorResponse RouteResult) with
            | .ok res => res
            | .error e => errorResult (withReturn e r.method head.target)
          let untyped := untypedFieldNames res.envelope
          unless untyped.isEmpty do
            host.emit (.untypedFields host.id target untyped)
          host.send (routedResponse t res)) := by
  simp only [answerRoute, AnyRoute.runStaged_refused _ _ _ _ _ _ e h]

end

end DispatcherValue

/-- How a refusal shows in the request event. -/
def Admission.refusedAs : Admission → RefusedAs
  | .redirect _ => .redirect
  | .misdirected _ => .misdirected
  | .noAuthority => .noAuthority
  | .serve => .internal

/-! ## Per-request environment

Two defects fixed together on 2026-09-08, both of the same shape: a value the
dispatcher was supposed to supply, and did not. -/

/-- An app that does not set it has no legacy hook. -/
theorem perRequest_default_none {Env : Type} (info : Info) (env : Env) (d : Deployment)
    (routes : List (AnyRoute Env)) (h : (routes.map AnyRoute.dispatchKey).Nodup) :
    ({ info := info, env := env, deployment := d, routes := routes, routesDistinct := h } : App Env).perRequest
      = none := rfl

end Ndugueo
