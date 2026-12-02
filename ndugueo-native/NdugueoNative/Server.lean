-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Url.LocalPath
public import Ndugueo.Deployment
public import Ndugueo.Event
public import Ndugueo.Status
public import Ndugueo.WireFields
public import Ndugueo.ResponseDate
import Ndugueo.Async
public import Ndugueo.Diagnostics
public import Ndugueo.Observable
public import Ndugueo.Dispatch
public import Ndugueo.RequestLine
import all Ndugueo.Effect
public import Std.Http.Server.Config
import Std.Http.Server
import all Std.Time.Time.Unit.Millisecond

/-!
# `NdugueoNative.Server` — the native host

`Std.Http`'s server, driving the dispatcher. The dispatcher itself — the
`App`, `classify`, the planned responses, `plan` and `respond` — is a value in
`Ndugueo.Dispatch`, in the package `ndugueo`, which does not import
this module or `Std.Http`'s server (`#forbid_runtime_imports` in `Ndugueo.All`,
and since 2026-11-11 a package boundary: `ndugueo` cannot import this
package at all). What is here is what only the native host does: read a
`Std.Http` request into a `RequestHead`, interpret `respond` at `ContextAsync`
(`nativeHost`, `handleAdmitted`), send a planned response on `Std.Http`'s
builder (`WireResponse.send`), serve static files, the origin gate on a live
request (`handle`), and listen (`run`, `runReady`, `serveWithPreconditions`).

**Names.** The module is `NdugueoNative.Server`, named after its package: a
reader of an import line can tell which package, and which host, it names. The
declarations keep
the `Ndugueo` namespace: most of them interpret `Ndugueo`'s own types
(`App.refreshed`, `WireResponse.send`, `MethodRefusal.send`, `RequestHead.of`),
which dot notation needs under `Ndugueo.*`, and splitting one file's
declarations across two namespaces would leave a reader asking which is which.
So `Ndugueo.runReady` is still what a `main` calls; the `import NdugueoNative`
above it is what says it is the native server.
-/
public section
@[expose] section
open Std Std.Http Std.Http.Server Std.Async

namespace Ndugueo


/-- **Run the refresh program**, with the read capabilities of the
environment it refreshes (`Effect.execSafe`: there is no write handler to
reach), at the request's time (`Effect.Caps.at`): a refresh's `now` is the
dispatcher's reading, the one the handler's context carries
(`RequestContext.time?`), not a second one. -/
def App.refreshed {Env : Type} (app : App Env) (t : RequestTime) (e : Env) :
    Std.Async.ContextAsync Env :=
  Effect.execSafe (app.capsAt e t).readHandlers Effect.refreshFootprint_noMutate (app.refresh e)

/-- The environment for one request: `app.env` put through the legacy hook,
if the app has one, then through the `refresh` program.

A named function rather than an inline call in `handle`, so a theorem can be
stated about it and the dispatcher's use of it is a single reference that
cannot be silently dropped. -/
def envFor {Env : Type} (app : App Env) (t : RequestTime) : Std.Async.ContextAsync Env :=
  match app.perRequest with
  | some f => do let e ← liftM (m := IO) (f app.env); app.refreshed t e
  | none => app.refreshed t app.env

/-! `ofStdMethod` (Std.Http's method onto ours) is `Ndugueo.RequestLine`'s: every
host reads a method the same way. -/

/-- **CONNECT is not implemented** (RFC 9110 §9.3.6: "An origin server MAY
accept a CONNECT request" — declined): it maps to no route method, so the
dispatcher answers it `501` (`handleAdmitted_methodRefusal`,
`MethodRefusal.notImplemented`), and no application can declare a CONNECT
route, since `Method` has no such constructor. -/
theorem ofStdMethod_connect : ofStdMethod .connect = none := rfl

/-- **TRACE is not implemented** (dropped because of a cross-site
tracing reflection risk nothing used). It maps to no route method, so the
dispatcher answers it `501`, and `Method` has no `trace` constructor, so no
application can declare a TRACE route.

TheoDD-comment-required: made unrepresentable — `Method.trace` removed, so a
TRACE route has no inhabitant; this theorem pins the dispatcher side (it fails
if `ofStdMethod` maps TRACE again). -/
theorem ofStdMethod_trace : ofStdMethod .trace = none := rfl

/-- Reject path segments that could escape the static directory.

A path that is not its own normal form — a dot segment, plain or encoded, or
an encoded unreserved character — is `pathNonNormal`, the one definition the
dispatcher refuses by (`classify_nonNormalPath`), so such a path never reaches
here; it is asked again because this function is where a file path is built,
and the check costs nothing. What remains is static-specific: a decoded
segment holding `/` (from `%2F`), `\` or NUL. -/
private def safeSegments (p : Std.Http.URI.Path) : Option (Array String) :=
  let segs := p.toDecodedSegments.filter (· != "")
  let bad := fun (s : String) =>
    s.contains '/' || s.contains '\\' || s.contains '\x00'
  if pathNonNormal (toString p) || segs.any bad then none else some segs

/-- The file from the app's static directory to serve, if enabled and safe —
found, not planned: the pipeline plans it (`staticResponse`, dated). -/
private def serveStatic {Env : Type} (app : App Env) (uriPath : Std.Http.URI.Path)
    : ContextAsync (Option StaticFile) := do
  match app.staticDir with
  | none => return none
  | some dir =>
    match safeSegments uriPath with
    | none => return none
    | some segs =>
      let rel := if segs.isEmpty then "index.html" else String.intercalate "/" segs.toList
      let root ← liftM (m := IO) (IO.FS.realPath (System.FilePath.mk dir))
      let candidate := root / rel
      if ← liftM (m := IO) candidate.pathExists then
        let real ← liftM (m := IO) (IO.FS.realPath candidate)
        if (real.toString ++ "/").startsWith (root.toString ++ "/") || real == root then
          -- OFF the event loop (2026-10-14, for the first app to serve its
          -- client from `staticDir`). `readBinFile` is a blocking syscall; run
          -- on a libuv loop thread it stalled every other connection that
          -- thread multiplexes. `spawnBlocking` runs it on a dedicated thread,
          -- which is what libuv's own `uv_fs_*` does.
          -- What remains: no streaming (a whole file in memory), no sendfile,
          -- and unbounded dedicated threads under load.
          -- Stated, not proved — "the event loop was not blocked" is a property
          -- of the scheduler, not of a value. Covered by the code shape (the
          -- call is `spawnBlocking`, greppable) and by an app's browser drive.
          match ← liftM (m := Async) (spawnBlocking (IO.FS.readBinFile real).toBaseIO) with
          | .error _ => return none
          | .ok bytes => return some { path := rel, bytes }
        else return none
      else return none

/-- **How the dispatcher reports what it is doing.** `mark p` stamps the end of
phase `p`; `target` records the dispatch; `meter` hands over the reading of the
request's database work; `emit` sends a diagnostic event; `id` is the request's.
The server passes one backed by a monotonic clock and `IO.Ref`s; the theorems
about `handle` quantify over every recorder. -/
structure Recorder where
  id : RequestId
  mark : Phase → ContextAsync Unit
  target : Target → ContextAsync Unit
  meter : IO (Option DbCounts) → ContextAsync Unit
  emit : Event → ContextAsync Unit

/-- A recorder that records nothing. -/
def Recorder.silent : Recorder :=
  { id := ⟨0⟩, mark := fun _ => pure (), target := fun _ => pure ()
  , meter := fun _ => pure (), emit := fun _ => pure () }

/-- **The head of a planned response, on `Std.Http`'s builder**: the status,
then every line of `WireResponse.lines`, each as `exactField?` makes it.

A line `exactField?` refuses is left off. No response Ndugueo plans has one —
`WireResponse.Disciplined.exact`, proved of every response the dispatcher
writes (`Ndugueo.ResponseTheory`) — so that branch is dead, and it is there
because `Response.Builder.header` takes a validated `Name` and `Value` and this
is where the strings become them. That it is dead is what the theorems say; that
the fold below is the one that runs is read, not proved (`ContextAsync`). -/
def WireResponse.head (w : WireResponse) : Response.Builder :=
  w.lines.foldl
    (fun b (f : String × String) =>
      match exactField? f with
      | some (n, v) => b.header n v
      | none => b)
    (Response.withStatus w.status)

/-- **Send a planned response. The one place a response meets `Std.Http`**
(since 2026-11-10): the head (`head`), then the content with `fromBytes`, which
adds no field — or, for a stream, `ResponseStream.respond`, which sends the
head and drives the stream, or sends the planned `503` when the budget is
spent — `busyFor` the streamed response, so with its `Date`
(`Ndugueo.ResponseDate`). A planned stream (`BodyPlan.events`) has no producer:
its frames are a value, so it is written frame by frame on the connection
(`.stream`, chunked) — the same writes `streamWrites` spells, and the same
bytes the Worker's host sends as its chunks (`NdugueoWorkers.Wire`). It takes
no budget slot: the body is already known, so there is nothing to hold a slot
for.

Never `Std.Http`'s `.text` / `.json` / `.html`: each sets its own
`Content-Type` with `Headers.insert`, an append, beside any already folded —
the defect `applyEnvelope` had until 2026-11-10, and before that the HTML page
that went out as `text/plain`. Every writer that used one (the method
refusals, `/docs`, `404`, the `400` refusals, the handler-threw `500`) now
plans a `WireResponse` and is sent here.

**What this trusts** (read in v4.35.0's source, not proved; `ContextAsync`):
that `Response.Builder.header` appends exactly the field it is given, that
`fromBytes` sets the body and adds no field, that `Response.Builder.stream`
adds none (`Std.Http` then writes `Date`, `Server`, the framing and
`Connection`, none of which a plan carries, `Disciplined.noLater`), and that a
`Body.Stream.send` of a chunk writes exactly its bytes — which is what
`streamtest`'s socket checks and the two hosts' differential read. -/
def WireResponse.send (w : WireResponse) : ContextAsync (Std.Http.Response Body.Any) :=
  match w.content with
  | .bytes _ text => w.head.fromBytes text.toUTF8
  | .binary _ data => w.head.fromBytes data
  | .stream s => s.respond w.head ((w.busyFor s).head.fromBytes streamBusyBody.toUTF8)
  | .events fs => w.head.stream fun out => (Ndugueo.streamWrites fs).forM fun write =>
      out.send (Chunk.ofByteArray (String.ofList write).toUTF8)

/-- **`sendDated` at the native host**: the configured environment's clocks,
read once (`Effect.Caps.readTime`), and the response sent with the `Date` the
reading names. What every response the dispatcher plans without a route is
sent by (`sendDated_native`).

`applyEnvelope`, the undated sender of a `RouteResult` that the gate's refusals
went through until 2026-11-11, is gone: no path sends a planned response
undated any more (`PipelineTheory.answersDatedSpec`), and keeping an undated
sender beside it would be keeping the defect callable. -/
@[no_expose] def sendDatedNative {Env : Type} (app : App Env) (w : WireResponse) :
    ContextAsync (Std.Http.Response Body.Any) := do
  let t ← liftM (m := IO) (app.effects app.env).readTime
  (w.datedAt t.now).send

/-- The response for a method refusal: `MethodRefusal.response`, sent dated.
Until 2026-11-10 a fold of `header!` (which panics on a bad field rather than
refusing) and `Std.Http`'s `.text`, out of sight of every theorem; until
2026-11-11 undated. -/
def MethodRefusal.send {Env : Type} (app : App Env) (r : MethodRefusal) :
    ContextAsync (Std.Http.Response Body.Any) :=
  sendDatedNative app r.response

/-- The request's query parameters, decoded: `RequestLine.queryParams` of its
line, which says why not `Std.Http.URI.Query.find?`. -/
def queryParams (req : Request Body.Stream) : Array (String × String) :=
  RequestLine.queryParams req.line

/-- Every field line the request carried under `n`, in order:
`RequestLine.fieldLines` of its line. -/
def fieldLines (req : Request Body.Stream) (n : Std.Http.Header.Name) : List String :=
  RequestLine.fieldLines req.line n

/-! ## The canonical-origin gate (`Ndugueo.Deployment`)

`handle` is `gate` applied to `handleAdmitted`. The gate is a separate
definition so that `OriginTheory.handle_refuses_unnamed_origin` can state what
`handle` returns for a refused request, and so that this file's change for the
gate is these few definitions plus one line. -/

/-- The request's path and query, which is all of it that reaches a
`Location`. The authority never does (`Ndugueo.admit`). -/
def requestTarget (req : Request Body.Stream) : String :=
  RequestLine.target req.line

/-- The authority this request names. RFC 9110 §7.1, via
`RequestHost.of?`, from the `Host` field `Std.Http` has already validated. -/
def requestHost? (req : Request Body.Stream) : Option RequestHost :=
  RequestLine.host? req.line

/-- The `400` for a path not in its normal form, sent dated. -/
def sendNonNormalPathRefusal {Env : Type} (app : App Env) : ContextAsync (Std.Http.Response Body.Any) :=
  sendDatedNative app nonNormalPathResponse

/-- The `400` for a partial `PUT`, sent dated. -/
def sendPartialPutRefusal {Env : Type} (app : App Env) : ContextAsync (Std.Http.Response Body.Any) :=
  sendDatedNative app partialPutResponse

/-- The `501` for a transfer coding Ndugueo does not decode, sent dated. -/
def sendUnsupportedCodingRefusal {Env : Type} (app : App Env) : ContextAsync (Std.Http.Response Body.Any) :=
  sendDatedNative app unsupportedCodingResponse

/-! ## The native host (`Ndugueo.Dispatch` holds the value it interprets) -/

section NativeHost
variable {Env : Type}

/-- The head of a `Std.Http` request. -/
def RequestHead.of (req : Request Body.Stream) : RequestHead :=
  { method? := ofStdMethod req.line.method
  , path := toString req.line.uri.path
  , fieldLines := Ndugueo.fieldLines req
  , query := queryParams req
  , target := requestTarget req }

/-- **The native head is the head of the request's line**, read by the one
function every host reads a head with (`Ndugueo.RequestLine`). -/
theorem RequestHead.of_eq_ofLine (req : Request Body.Stream) :
    RequestHead.of req = RequestHead.ofLine req.line := rfl

/-- **The request's content, pulled off `Std.Http` up to one byte past the
bound.** `Std.Http` reads a body from the socket only when its
stream is read (`Body.Stream.hasInterest`), so nothing of the content leaves
the connection before this runs — which `respond` does only for a request its
head checks admitted (`AnyRoute.runStaged`). It stops as soon as the bound is
passed, rather than reading on to throw as `Body.Stream.readAll` does; the
verdict is `bodyText`'s, the same function the Worker host reads its crossing
with, and `Std.Http` drains or closes what is left after the response.

Total, not `partial` (no opaque enters the trust surface): at most `fuel`
chunks are received. Every chunk `Std.Http` yields carries data, so `limit +
2` receptions reach the end or pass the bound; a stream that yields more
(empty chunks) is refused `tooLarge` — fail closed, never a truncated body
read as a whole one. -/
def readBounded (stream : Body.Stream) (limit : UInt64) :
    ContextAsync (Except BodyRefusal String) :=
  loop (limit.toNat + 2) .empty
where
  loop : Nat → ByteArray → ContextAsync (Except BodyRefusal String)
    | fuel, acc =>
      if acc.size.toUInt64 > limit then return .error (.tooLarge limit) else
      match fuel with
      | 0 => return .error (.tooLarge limit)
      | fuel + 1 => do
        match ← Body.Stream.NextChunk.nextChunk stream with
        | none => return bodyText limit acc
        | some c => loop fuel (acc ++ c.data)

/-- **The native host: `ContextAsync` over `Std.Http`.** What is this
interpreter's alone, read rather than proved (`ContextAsync` is opaque to the
logic):

* `send` is `WireResponse.send`, the one place a response meets `Std.Http`;
* `static` is `serveStatic`: the file, found off the event loop;
* `body` is `readBounded` (at most `maxBodySize + 1` bytes pulled, then
  `bodyText`, the verdict both hosts share) — asked for only once the head
  checks admit (`AnyRoute.runStaged`);
* `clock` is the configured environment's `readTime` — every capability the
  request uses is pinned to this reading, so which environment's clocks were
  read cannot make two consumers disagree;
* `environment` is `envFor` then the app's `instrument`, whose meter goes to
  the recorder;
* `invoke` is `AnyRoute.invoke` with `app.capsAt env t` (the clocks pinned, emissions to the app's sink);
* `protect` is `try`/`catch` at `ContextAsync` (`ReaderT CancellationContext
  (EAsync IO.Error)`, whose `MonadExcept IO.Error` `ReaderT` lifts). That it
  *is* a catch is this line's, not a theorem's: no property of the result can
  distinguish a call that consulted the pipeline from one that did not. What
  moved into the value is that the pipeline *asks* for it (`model_threw`). -/
@[no_expose] def nativeHost (app : App Env) (rec : Recorder) (req : Request Body.Stream) :
    Host Env ContextAsync (Std.Http.Response Body.Any) where
  id := rec.id
  target := rec.target
  mark := rec.mark
  emit := rec.emit
  send := WireResponse.send
  static := serveStatic app req.line.uri.path
  body := readBounded req.body app.maxBodySize
  clock := liftM (m := IO) (app.effects app.env).readTime
  environment t := do
    let env ← envFor app t
    let (env, meter) ← liftM (m := IO) (app.instrument env)
    rec.meter meter
    pure env
  invoke r env t := r.invoke (app.capsAt env t)
  protect body recovery := try body catch ioErr => recovery (toString ioErr)

/-- The framework's request handler, for a request the gate admitted:
**`respond` at the native host**. -/
@[no_expose] def handleAdmitted (app : App Env) (rec : Recorder) (req : Request Body.Stream) :
    ContextAsync (Std.Http.Response Body.Any) :=
  respond (nativeHost app rec req) app (RequestHead.of req)

/-- **The native `sendDated` is `sendDatedNative`** — definitional: the clock
`sendDated` reads is the host's `clock`. -/
theorem sendDated_native (app : App Env) (rec : Recorder) (req : Request Body.Stream)
    (w : WireResponse) : sendDated (nativeHost app rec req) w = sendDatedNative app w := by
  unfold sendDatedNative nativeHost; rfl

/-- **The native server is the pipeline at the native host** — definitional,
and stated so that a reader of `Ndugueo.PipelineTheory`'s model can see it is
the same program. -/
theorem handleAdmitted_eq_respond (app : App Env) (rec : Recorder) (req : Request Body.Stream) :
    handleAdmitted app rec req = respond (nativeHost app rec req) app (RequestHead.of req) := by
  unfold handleAdmitted; rfl

/-! ### The native corollaries — the theorems `handleAdmitted` had -/

/-- **A method refusal is what `handleAdmitted` sends.** When `classify` refuses
the request's method, the dispatcher records the target and sends exactly
`MethodRefusal.send` of that refusal — no route, no static file, no other
response. With `classify_405_allow` and `MethodRefusal.allow_of_405`: every
`405` the dispatcher writes carries `Allow`; with `.notImplemented`, a method
Ndugueo does not implement is answered `501`. Since 2026-11-11 the corollary of
`plan_methodRefusal` and `respond_answer`. -/
theorem handleAdmitted_methodRefusal (app : App Env) (rec : Recorder)
    (req : Request Body.Stream) (r : MethodRefusal)
    (hte : unsupportedCoding (fieldLines req transferEncodingFieldName) = false)
    (h : (classify app (ofStdMethod req.line.method) (toString req.line.uri.path)).methodRefusal?
      = some r) :
    handleAdmitted app rec req =
      (do rec.target (classify app (ofStdMethod req.line.method)
            (toString req.line.uri.path)).target
          r.send app) := by
  unfold handleAdmitted
  rw [respond_answer _ _ _ _ (plan_methodRefusal app (RequestHead.of req) r hte h)]
  rfl

/-- **No request whose path is not its own normal form reaches a handler.**
When the request path holds a dot segment or an encoded unreserved character,
`handleAdmitted` records the target `.nonNormalPath` and sends
`sendNonNormalPathRefusal` (`400`) — no route's `run`, no body read, no static
file, no other response. With `handle`'s gate in front, such a request
reaches no handler whatever its origin. -/
theorem handleAdmitted_nonNormalPath (app : App Env) (rec : Recorder)
    (req : Request Body.Stream)
    (hte : unsupportedCoding (fieldLines req transferEncodingFieldName) = false)
    (h : pathNonNormal (toString req.line.uri.path) = true) :
    handleAdmitted app rec req = (do rec.target .nonNormalPath; sendNonNormalPathRefusal app) := by
  have hc := (classify_nonNormalPath app (ofStdMethod req.line.method) _).mpr h
  unfold handleAdmitted
  rw [respond_answer _ _ _ _ (plan_nonNormalPath app (RequestHead.of req) hte h)]
  simp only [RequestHead.of, hc]
  rfl

/-- **rfc9110-14.5-1: no PUT carrying `Content-Range` reaches a handler.** When
the request is routed to a route and is a partial PUT, `handleAdmitted`
records the route's target and sends `sendPartialPutRefusal` (`400`) — no body
read, no `run`, no handler. A PUT to a path with no PUT route is answered 404
or 405 as any other method is (`classify`), so no partial PUT is applied
anywhere. Seen to fail with the refusal removed from `plan`. -/
theorem handleAdmitted_partialPut (app : App Env) (rec : Recorder)
    (req : Request Body.Stream) (r : AnyRoute Env)
    (hte : unsupportedCoding (fieldLines req transferEncodingFieldName) = false)
    (hd : classify app (ofStdMethod req.line.method) (toString req.line.uri.path) = .route r)
    (hp : partialPut (ofStdMethod req.line.method) (fieldLines req contentRangeFieldName) = true) :
    handleAdmitted app rec req = (do rec.target (Dispatch.route r).target; sendPartialPutRefusal app) := by
  unfold handleAdmitted
  rw [respond_answer _ _ _ _ (plan_partialPut app (RequestHead.of req) r hte hd hp)]
  simp only [RequestHead.of, hd]
  rfl

/-- **rfc9112-6.1-9: no request carrying a transfer coding Ndugueo does not
decode reaches a handler.** When the request's `Transfer-Encoding` is anything
but one `chunked` line, `handleAdmitted` records the target and sends
`sendUnsupportedCodingRefusal` (`501`) — no route's `run`, no body read, no
static file, no other answer, whatever the path and method. Seen to fail with
the refusal removed from `plan`. -/
theorem handleAdmitted_unsupportedCoding (app : App Env) (rec : Recorder)
    (req : Request Body.Stream)
    (hte : unsupportedCoding (fieldLines req transferEncodingFieldName) = true) :
    handleAdmitted app rec req =
      (do rec.target (classify app (ofStdMethod req.line.method) (toString req.line.uri.path)).target
          sendUnsupportedCodingRefusal app) := by
  unfold handleAdmitted
  rw [respond_answer _ _ _ _ (plan_unsupportedCoding app (RequestHead.of req) hte)]
  rfl

end NativeHost

/-- The gate's verdict on a request: its origin against the deployment. -/
def admitted {Env : Type} (app : App Env) (req : Request Body.Stream) : Admission :=
  admit app.deployment (ofStdMethod req.line.method) (requestTarget req) (requestHost? req)

/-- **The native gate reads the request's line**, as every host does. -/
theorem admitted_eq_admittedLine {Env : Type} (app : App Env) (req : Request Body.Stream) :
    admitted app req = admittedLine app req.line := rfl

/-- **The framework's request handler. Users never write this.**

The canonical-origin gate runs FIRST, before `/openapi.json`, `/docs`, static
files and every route. A request naming an origin the deployment does not serve
reaches no handler and receives no cookie. `OriginTheory` states this about
`handle`'s own output.

**`respondGated` at the native host** since 2026-11-11: the gate is part of
the value, so a refusal is sent dated like every other response
(`respondGated_refused`), and the pure host's theorems cover it. -/
def handle {Env : Type} (app : App Env) (rec : Recorder) (req : Request Body.Stream) : ContextAsync (Std.Http.Response Body.Any) :=
  respondGated (nativeHost app rec req) app (admitted app req) (RequestHead.of req)

/-- **Regression.** A `now : Nat` field on `App.env` would be frozen at startup,
because `env` is one fixed value shared by every request. Session expiry would
then be compared against the boot time, so an expired session would stay valid
indefinitely — silent, and failing open.

The fix is that the environment reaches a handler through `perRequest`, which
the server calls per dispatch.

**Two attempts at pinning this with a theorem both turned out to be
decoration**, and saying so is more useful than a third attempt that looks
better.

The first said `App.perRequest` returns the field it was given — true of the
*structure*, silent about the dispatcher. Reverting `handle` to
`r.run app.env ..` left it passing.

The second (below) says `envFor app = app.perRequest app.env`. Also true, also
passing after the same mutation, because nothing obliges `handle` to call
`envFor`.

The general fact underneath: **you cannot prove that a function is called.**
`handle` returns an `IO` action, and whether it consulted a clock on the way is
not visible in its type or its result. A property of the *result* cannot
distinguish a dispatcher that refreshed the environment from one that did not,
because with a constant hook the two results are identical.

What *is* provable is the refusal property (`run_refuses_before_handler`): that
one constrains `run`'s output, so a `run` that skipped the check produces a
different value and the proof breaks. The difference is not effort — it is
whether the property has an observable consequence.

So the honest position: `envFor` is a *convention*, enforced by review and by a
single named call site rather than by the kernel. The theorems below document
the mechanism and are worth keeping for that; they are not a guarantee that it
is used, and this note exists so nobody reads them as one.

**What the effect-typed refresh changed (2026-11-10), and what it did not.**
The refresh is now a program (`App.refresh`) interpreted with the read
capabilities only, so WHAT it can do is a theorem: it writes nothing, and it is
invisible to every request (`Ndugueo.SafeMethods.refresh_invisible`). THAT the
dispatcher calls it is still the convention above — a program that is never
run satisfies every property of programs. The second half is unchanged
because it is not a property of any value the dispatcher returns.

**What `RequestTime` changed (2026-11-10).** The clock no
longer needs to travel through the environment at all: the dispatcher reads it
once and hands it to the guard and handler in `RequestContext.time?`
(`TimeTheory.prepare_time`), with no default to fall back to. Dropping the
stamping line still cannot be pinned by a theorem — but it now fails closed
(`ctx.isBefore` refuses every deadline), where dropping the refresh line
compared with `now := 0` and accepted every token. An app that still keeps
`now` in its environment gets, through `envFor`, the same reading the context
carries (`Effect.Caps.at`). -/
theorem envFor_uses_refresh {Env : Type} (app : App Env) (t : RequestTime) (h : app.perRequest = none) :
    envFor app t = app.refreshed t app.env := by
  unfold envFor; rw [h]

/-- With the default hook, `envFor` is the configured environment — the
compatibility direction. -/
theorem envFor_default {Env : Type} (info : Info) (env : Env) (d : Deployment)
    (routes : List (AnyRoute Env)) (h : (routes.map AnyRoute.dispatchKey).Nodup)
    (t : RequestTime) :
    envFor ({ info := info, env := env, deployment := d, routes := routes, routesDistinct := h } : App Env) t = pure env := rfl

/-- Add one response header; left off if the value is not a valid field value — the `header?` discipline of `applyEnvelope`. -/
def withHeader (resp : Std.Http.Response Body.Any) (n : Header.Name) (value : String) : Std.Http.Response Body.Any :=
  match Header.Value.ofString? value with
  | some v => { resp with line := { resp.line with headers := resp.line.headers.insert n v } }
  | none => resp

/-- **One request, observed.** Mints the request id, stamps a monotonic clock
at the start and at every seam `handle` marks, and when the response is built
emits ONE `RequestEvent` to the app's sink and (unless the app turned it off)
adds the `Server-Timing` header computed from the same stamps.

The phases are consecutive differences of the stamps (`Phases.ofStamps`), so
they sum to the total exactly whenever the clock is monotone
(`durations_sum`); `IO.monoNanosNow` is `CLOCK_MONOTONIC`, whose monotonicity
is the OS's promise, stated here rather than proved.

`Server-Timing` cannot include the `respond` phase's own tail (the header is
part of the response), so it is stamped before the header is added: what is
NOT in any phase is adding one header and emitting the event. -/
def serveObserved {Env : Type} (app : App Env) (counter : IO.Ref Nat)
    (req : Request Body.Stream) : ContextAsync (Std.Http.Response Body.Any) := do
  let n ← liftM (m := IO) (counter.modifyGet fun k => (k + 1, k + 1))
  let id : RequestId := ⟨n⟩
  let t0 ← liftM (m := IO) (IO.monoNanosNow : IO Nat)
  let marks ← liftM (m := IO) (IO.mkRef ([] : List (Phase × Nat)))
  let target ← liftM (m := IO) (IO.mkRef Target.notFound)
  let meter ← liftM (m := IO) (IO.mkRef (pure none : IO (Option DbCounts)))
  let rec_ : Recorder :=
    { id
    , mark := fun p => liftM (m := IO) do
        let t ← (IO.monoNanosNow : IO Nat)
        marks.modify (· ++ [(p, t)])
    , target := fun t => liftM (m := IO) (target.set t)
    , meter := fun m => liftM (m := IO) (meter.set m)
    , emit := fun e => liftM (m := IO) (app.sink e) }
  -- A refused request never reaches `handleAdmitted`, so its target is the
  -- gate's verdict — the same pure `admitted` `handle` branches on.
  match admitted app req with
  | .serve => pure ()
  | a => rec_.target (.refused a.refusedAs)
  let resp ← handle app rec_ req
  rec_.mark .respond
  let phases := Phases.ofStamps t0 (← liftM (m := IO) marks.get)
  let db ← liftM (m := IO) (do (← meter.get))
  let resp := if app.serverTiming then withHeader resp serverTimingFieldName (serverTiming phases db) else resp
  let ev : RequestEvent :=
    { id, target := ← liftM (m := IO) target.get, status := resp.line.status.toCode.toNat, phases, db }
  liftM (m := IO) (app.sink (.request ev))
  return resp

/-! ## The `Std.Http` configuration Ndugueo serves with (RFC 9112 §3)

"A server that receives a request-target longer than any URI it wishes to
parse MUST respond with a 414 (URI Too Long) status code" (rfc9112-3-3).
`Std.Http` v4.35.0 has two limits on a request line, and with its defaults
(both 8192) which one trips depends on where a TCP read ends: `parseURI`
(`Protocol/H1/Parser.lean`) fails "uri too long" — `414` — once it has seen
`maxUriLength` bytes of target and one more; but if a read ends first,
`parseWith` (`Protocol/H1.lean`, `private`) sees an incomplete start line of
`maxStartLineLength` bytes and fails `.badMessage` — `400`. Reproduced over a
socket with a 9000-byte target (`STDHTTP-UPSTREAM.md`); fixed upstream by
#16080, not in our toolchain.

Ndugueo's answer, without waiting: a start-line limit **longer than any start
line whose target is within the URI limit** (`serverConfig_uri_limit_first`).
Then an incomplete line can only reach `maxStartLineLength` after its target
has passed `maxUriLength`, and `parseURI` has said `414` by then. That is a
fact about our configuration, proved; that `Std.Http` reads the two limits as
described is read in its source and checked on the wire (`methodtest`), not
proved (its machine is `private` and `partial`).

TheoDD-comment-required: not provable — the order in which `Std.Http`'s
`partial` H1 machine applies its limits is outside any statement this tree can
make. Covered by `serverConfig_uri_limit_first` (the configuration half,
kernel-checked) and `methodtest`'s split-read 414 check, which answers `400`
with `Std.Http`'s default configuration (checked). -/

/-- The most bytes `Std.Http`'s method parser consumes: a recognised method
(the longest, `UPDATEREDIRECTREF`, is 17) or an unrecognised token of at most
64 (`parseToken 64`), which it then refuses before reading the target. -/
def methodTokenBound : Nat := 64

/-- The longest start line whose target is within `c.maxUriLength`: the empty
lines `Std.Http` skips first (CRLF each), the method, SP, the target, SP,
`HTTP/x.y` (8 bytes: `parseHttpVersionNumber` reads one digit each side), CRLF. -/
def longestStartLine (c : Std.Http.Config) : Nat :=
  2 * c.maxLeadingEmptyLines + methodTokenBound + 1 + c.maxUriLength + 1 + 8 + 2

/-- **The `Std.Http` configuration every Ndugueo server runs with**: the
defaults, with the start-line limit one past `longestStartLine`, and no `Date`
of `Std.Http`'s own (`serverConfig_no_std_date`). -/
def serverConfig : Std.Http.Config :=
  let d : Std.Http.Config := {}
  { d with maxStartLineLength := longestStartLine d + 1, generateDate := false }

/-- **`Std.Http` writes no `Date`** (2026-11-11). Every response Ndugueo plans
carries its own (`PipelineTheory.answersDatedSpec`), so `Std.Http`'s
insert-if-absent (`prepareResponseHead`, `Server/Connection.lean:176`, v4.35.0)
could only ever fire where Ndugueo deliberately sent none — an instant past
year 9999, which no `HttpDate` names — and there it would write a date RFC
9110 §6.6.1 says a server without a capable clock MUST NOT send, in
`toRFC822String`'s `+0000` (§5.6.7 asks `GMT`). Off, every `Date` on the wire
is `Ndugueo.ResponseDate`'s; "exactly one" no longer rests on reading that
`Std.Http` inserts only if absent. `Std.Http`'s own error responses
(`closeWithError`, `handleReaderFailed`) carried none before and carry none
now. -/
theorem serverConfig_no_std_date : serverConfig.generateDate = false := rfl

/-- **A too-long target trips the URI limit before the start-line limit**: a
start line holding a target of `maxUriLength + 1` bytes and everything that may
precede it is still shorter than `maxStartLineLength`, and so is every
complete start line whose target is within the URI limit. -/
theorem serverConfig_uri_limit_first :
    2 * serverConfig.maxLeadingEmptyLines + methodTokenBound + 1 + (serverConfig.maxUriLength + 1)
      < serverConfig.maxStartLineLength ∧
    longestStartLine serverConfig < serverConfig.maxStartLineLength := by
  decide

/-- The idle cut a stream must beat (`stdIdleCutMs`) is the default's:
`serverConfig` changes the start-line limit only. -/
theorem serverConfig_lingeringTimeout :
    serverConfig.lingeringTimeout = ({} : Std.Http.Config).lingeringTimeout := rfl

/-- **`stdIdleCutMs` is `Std.Http`'s, not a copy that can drift.** If a
toolchain bump changes the default, this stops compiling. Stated here, beside
the server's `Config`, since 2026-11-11: `Ndugueo.Stream` (and so the value,
`Ndugueo.Dispatch`) no longer imports `Std.Http.Server.Config`. -/
theorem stdIdleCutMs_is_std :
    (({} : Std.Http.Config).lingeringTimeout : Std.Time.Millisecond.Offset) =
      Std.Time.Millisecond.Offset.ofNat stdIdleCutMs := by exact rfl

/-- `stdConnectionSlots` is `Std.Http`'s default connection limit
(`Config.maxConnections`). -/
theorem stdConnectionSlots_is_std : ({} : Std.Http.Config).maxConnections = stdConnectionSlots := rfl

/-- Flush stdout and stderr: what `serveOn` does before it binds.

TheoDD-comment-required: not provable — "the bytes reached the file before
the port was bound" is an ordering of two syscalls, outside Lean's logic (as
`Ndugueo.Diagnostics`' own verdict). Covered by `methodtest`'s check 10
(`test/MethodTest.lean`, `listenFlushed`): a child that prints, then
`Ndugueo.run`s with a silent sink — so nothing else flushes its stdout while
it serves — whose line must have arrived once its port accepts.
Deterministic, and it fails with this call removed (checked). -/
def flushBeforeListening : IO Unit := do
  (← IO.getStdout).flush
  (← IO.getStderr).flush

/-- The listener, given an address that has already been established.

Extracted from `run` so `run` and `runReady` share one body rather than two that
must be kept in step — the second copy is where a fix lands in one and not the
other. `origin` is passed in rather than recomputed, for the same reason
`Bind.host` is retained: the string an operator sees should be the one they
typed.

`private`, because the two public entry points differ in exactly what they
demand and offering a third that demands nothing would make the demand
optional again. -/
private def serveOn {Env : Type} (addr : Net.SocketAddress) (origin : String)
    (app : App Env) : IO Unit := do
  Async.block do
    -- `Handler.ofFn` alone inherits `onFailure := fun _ => pure ()`, which
    -- DISCARDS the error. That default is why a crashing handler produced an
    -- empty log as well as an empty body. `handle` now catches handler
    -- exceptions itself, so what reaches here is transport-level -- a broken
    -- socket, a timeout -- which is exactly what an operator needs told and
    -- previously never was.
    let counter ← IO.mkRef 0
    let handler : StatelessHandler :=
      { onRequest := serveObserved app counter
      , onFailure := fun e => liftM (m := IO) (app.sink (.transportFailure (toString e))) }
    -- **Everything the app printed before it listens is in its log when it
    -- listens.** A bound port is how a supervisor or a test harness knows a
    -- server is up, and it then reads the log. An app prints its boot lines
    -- (for instance a resource listing) with `IO.println`,
    -- block-buffered when stdout is a file (`Ndugueo.Diagnostics`); they
    -- reached the file only at the `listening` flush below — AFTER the bind.
    -- On 2026-11-18 a loaded build run read the log in that gap. So both
    -- streams are flushed
    -- BEFORE the bind: what preceded "up" is visible by the time "up" is.
    flushBeforeListening
    let server ← Server.serve addr handler serverConfig
    -- A typed event, flushed (`Sink.stdout`). `IO.println` here once left a
    -- redirected log file at zero bytes for the whole life of the server
    -- (measured, 2026-09-10), so "is it even up?" was unanswerable from the log.
    app.sink (.listening origin)
    server.waitShutdown

/-- Run the app. This is the whole of a user's `main`.

`host` was previously printed but not used — the listener always bound
`127.0.0.1`, so a caller asking for `0.0.0.0` got a server reachable only from
the same machine and a log line claiming otherwise. That is the worst kind of
bug in a bind address: it fails closed, so nothing breaks until something needs
to reach you, and then the log says it should have worked.

`127.0.0.1` stays the default. Binding every interface is a decision with
security consequences and should be typed out, not inherited.

**Prefer `runReady`.** This entry point demands no evidence that anything the
app needs is present, which is the defect `Ndugueo.Ready` exists to close — and
it demonstrates it in miniature: `host` is a `String` that this function parses
and throws on, so a caller who typed `localhost` finds out at runtime what a
`Bind` would have told them at the call site.

It is kept, not deleted, and not because of churn. API-only apps genuinely
have no preconditions beyond their address, and forcing
them through `Ready.trivial` would teach that `Ready` is a formality to satisfy
rather than a question to answer — which is how a gate becomes a rubber stamp.
The one being deprecated here is the `host : String` parameter, not the idea of
a server without preconditions. -/
@[no_expose] def run {Env : Type} (app : App Env) (port : UInt16 := 8080) (host : String := "127.0.0.1")
    : IO Unit := do
  let some ip := parseIPv4 host
    | throw (IO.userError s!"Ndugueo.run: '{host}' is not a dotted-quad IPv4 address")
  let addr : Net.SocketAddress := .v4 { addr := ip, port := port }
  serveOn addr s!"http://{host}:{port}" app

/-- **Run the app, given evidence that its preconditions held.**

The signature is the guarantee. `Ready cfg α` has a `private` constructor whose
only mint is `Ready.check`, and `Ready.check` runs the application's
precondition before it produces anything. So there is no term of this type that
was not preceded by the check, and "the server started without its checks
having run" is not a program that can be written — the made-unrepresentable
verdict rather than a proof somebody must remember to apply.

`cfg` is both the listen address and the *index* of the `Ready`, so the evidence
and the socket it was established for cannot come apart.

The evidence itself is reached by `ready.evidence`, which is the other half of
the design: an app does not check "the schema is fine" and then separately
open a connection; the check *returns* the verified connection, and the handler
uses that one. Two facts that have to match become one fact. -/
@[no_expose] def runReady {Env α : Type} (cfg : Bind) (_ready : Ready cfg α) (app : App Env)
    : IO Unit :=
  serveOn cfg.socketAddress cfg.origin app

/-- The whole of a `main`, for an app whose environment is built from the
evidence: check, refuse loudly on failure, serve on success.

This exists because the pattern it replaces is four lines that every migrated
app writes identically, and the fourth line is the one that matters — a `main`
that pattern-matches `.error`, logs it and falls through to `runReady` anyway
cannot compile (there is no `Ready` on that branch), but a `main` that matches
`.error` and *forgets to exit* would loop or fall off the end. Writing the
sequencing once removes the question.

`exitCode 1` rather than `throw`: a thrown `IO.userError` from `main` prints
`uncaught exception:` in front of the message, which puts a Lean word in front
of an operator's diagnostic. The refusal is a decision, not a crash, and the
output should say so.

**`mkApp` is pure, and that is a design statement rather than a universe
workaround** — though it began as one: `App Env` lives in `Type 1` because
`AnyRoute` quantifies over the types a route carries, so `IO (App Env)` does not
typecheck at `Type`. Forcing the signature to be pure turned out to be the
better shape. Everything an app needs to *do* before serving is a precondition,
and preconditions belong in `check`, where a failure is a `StartupError` an
operator can read. An app that does I/O while assembling its route table is
doing an unchecked precondition under another name — the exact confusion this
module exists to end. -/
def serveWithPreconditions {Env α : Type} (cfg : Bind)
    (check : IO (Except StartupError α)) (mkApp : α → App Env)
    (sink : Sink := Sink.stdout) : IO UInt32 := do
  match ← Ready.check cfg check with
  | .error e =>
      sink (.startupRefused e)
      return 1
  | .ok ready =>
      runReady cfg ready (mkApp ready.evidence)
      return 0

end Ndugueo
