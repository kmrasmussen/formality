-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Rfc9110.MediaType
public import NdugueoNative.Server
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler)
public import Std.Http.Server

public section
@[expose] section
open Std Std.Async Std.Http Std.Async.TCP Ndugueo

/-!
# `statustest` — the status a routed response goes out with, on the wire

`Ndugueo.Status` proves the decisions (`wireStatus_final`,
`wireStatus_preserves`, `generatesContent_205`); what is not a theorem — and
is checked here — is what `Std.Http` makes of them, through `WireResponse.send`:

* a route that sets a `1xx` (`103 Early Hints`) as its final status is
  answered `500`, never with an interim head that leaves the client waiting;
* a `205` goes out with no content although the route's body is not empty
  (RFC 9110 §15.3.6 — `Std.Http` alone writes it, `RFC9110-MATRIX.md`
  `15.3.6-1`);
* an ordinary final status (`202`) is sent as asked, with its content.

And the fields it goes out with (`Ndugueo.WireFields`, RFC 9110 §5.3,
2026-11-10) — the theorems pin the list `applyEnvelope` folds; this checks
what `Std.Http` makes of it:

* a route that writes `Content-Type`, `Date`, a name twice, a name it also
  sets through a typed field, or `" set-cookie"` (which `Std.Http` would trim
  to `set-cookie`) into `Envelope.headers` is answered `500`, and none of it
  reaches the wire;
* a route using the typed fields and one untyped field gets each exactly
  once, beside exactly one `Content-Type`, `Date` and `Content-Length`: no
  field name but `Set-Cookie` occurs twice in the head.

And every response outside the route table (`Ndugueo.ResponseTheory`,
2026-11-10) — the theorems pin each `WireResponse`; this checks what
`WireResponse.send` and `Std.Http` make of it:

* a JSON route's `.ok` (M6, RFC 8414 / RFC 9728 §3.2): `200`, exactly one
  `Content-Type`, `application/json`, and the codec's output as the body;
* a `405` carries `Allow`, a `501` none, `/openapi.json` is JSON, `/docs` is
  HTML, a `404` is text — each with exactly one `Content-Type` and no name
  repeated;
* a route writing `Server-Timing` (the observer's, reserved) is answered `500`.
-/

structure Thing where
  name : String
  deriving ApiType

def statusRoute (path : String) (s : Status) (hs : s ≠ .unauthorized := by intro h; cases h) :
    AnyRoute Unit :=
  anyRouteWith (fun _ => ()) (fun _ => { status := some s, challenged := fun h => absurd (Option.some.inj h) hs })
    ({ method := .get, path
       handler := fun _ (_ : NoBody) => pure (.ok { name := "widget" }) } : Route Unit NoBody Thing Empty)

def envRoute (path : String) (env : Envelope) : AnyRoute Unit :=
  anyRouteWith (fun _ => ()) (fun _ => env)
    ({ method := .get, path
       handler := fun _ (_ : NoBody) => pure (.ok { name := "widget" }) } : Route Unit NoBody Thing Empty)

/-- An ordinary JSON route: `anyRoute`, so `Envelope.plain` (M6). -/
def jsonRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .get, path := "/json"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "widget" }) } : Route Unit NoBody Thing Empty)

/-- **The request's time, as a route sees it** (`Ndugueo.RequestTime`,
2026-11-10): a program route reporting whether its context carries the
dispatcher's reading, whether the program's own `Effect.now` is that same
reading (`Effect.Caps.at`; the app's clock ticks on every read, so a second read
would differ), and whether a deadline an hour on is still ahead.
`true:true:true` is the only correct answer; the theorems pin the pure half,
this the line of `handleAdmitted` that stamps the request. -/
def timeRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .get, path := "/t/time", footprint := [.clock]
       handler := Route.noAmbient
       program := some fun _ (_ : NoBody) ctx => do
         let n ← Effect.now
         let stamped := ctx.time?.isSome
         let agree := ctx.time?.map (·.now) == some n
         return .ok { name := s!"{stamped}:{agree}:{ctx.isBefore (n + 3600)}" } }
      : Route Unit NoBody Thing Empty)

def fieldRoutes : List (AnyRoute Unit) :=
  [ envRoute "/f/content-type" { headers := [("Content-Type", "text/html")] }
  , envRoute "/f/date" { headers := [("date", "Thu, 01 Jan 1970 00:00:00 GMT")] }
  , envRoute "/f/twice" { headers := [("x-a", "1"), ("X-A", "2")] }
  , envRoute "/f/collide" { cacheControl := some .noStore, headers := [("cache-control", "public")] }
  , envRoute "/f/cache-control" { headers := [("Cache-Control", "public, max-age=31536000")] }
  , envRoute "/f/allow" { headers := [("allow", "get, post, delete")] }
  , envRoute "/f/trim" { headers := [(" set-cookie", "sid=evil")] }
  , envRoute "/f/server-timing" { headers := [("server-timing", "db;dur=1")] }
  , envRoute "/f/typed" { cacheControl := some .noStore, allow := some [.get, .post]
                          headers := [("x-request-id", "abc")] } ]

/-- **A guarded `POST` whose guard refuses every request**: its `401` must be
answered before a byte of the content is read, so a request that announces
content and never sends it is answered at once — a dispatcher that read the
body first would wait for it. -/
def guardedPost : AnyRoute Unit :=
  anyRouteGuarded
    ({ method := .post, path := "/g/locked"
       handler := fun _ (_ : Thing) => pure (.ok { name := "never" }) } : Route Unit Thing Thing Empty)
    (fun _ _ => .error (.uniform (.unauthorized (challenge "Bearer" "statustest") .null)))

/-- An open `POST` with a JSON body: its content is read, and bounded. -/
def openPost : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .post, path := "/g/open"
       handler := fun _ (t : Thing) => pure (.ok t) } : Route Unit Thing Thing Empty)

/-- The app, with a clock that ticks on every read (`tick`): so a consumer that
read the clock again, rather than taking the dispatcher's reading
(`Effect.Caps.at`), sees a different value and `/t/time` says so. -/
def app (tick : IO Nat) : App Unit :=
  { info := { title := "statustest", version := "0" }
    env := ()
    effects := fun _ => { Effect.Caps.none with clockMs := (· * 1000) <$> tick }
    deployment := .anyHost "a loopback test server"
    routes := [statusRoute "/early" .earlyHints, statusRoute "/reset" .resetContent,
               statusRoute "/accepted" .accepted, jsonRoute, timeRoute, guardedPost, openPost] ++ fieldRoutes
    staticDir := none
    -- Small, so the bound is cheap to exceed (`BodyRefusal.tooLarge`).
    maxBodySize := 64 }

/-- One request, as given, read until the server closes (or 3 s). -/
def exchangeRaw (addr : Net.SocketAddress) (request : String) : Async String := do
  let c ← Socket.Client.mk
  c.connect addr
  c.send request.toUTF8
  let deadline := (← IO.monoMsNow) + 3000
  let mut acc := ByteArray.empty
  let mut open_ := true
  while open_ do
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    let r ← Selectable.one #[
      .case (c.recvSelector 65536) (fun x => pure (some x)),
      .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure none) ]
    match r with
    | some (some bs) => acc := acc ++ bs
    | _ => open_ := false
  return String.fromUTF8! acc

/-- One request, `Connection: close`, read until the server closes (or 3 s). -/
def exchange (addr : Net.SocketAddress) (method path : String) : Async String :=
  exchangeRaw addr s!"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"

/-- The head, lowercased, and the content after it. -/
def split (raw : String) : String × String :=
  match raw.splitOn "\r\n\r\n" with
  | h :: rest => (h.toLower, "\r\n\r\n".intercalate rest)
  | [] => ("", "")

/-- The value of field `name` (lowercase) in a lowercased head. -/
def field? (head name : String) : Option String :=
  (head.splitOn "\r\n").findSome? fun l =>
    if l.startsWith s!"{name}: " then some (l.drop (name.length + 2)).toString else none

/-- The field names of a lowercased head, in order (the status line skipped). -/
def names (head : String) : List String :=
  ((head.splitOn "\r\n").drop 1).map fun l => ((l.splitOn ":").headD "").trimAscii.toString

/-- Does a name other than `set-cookie` occur twice? -/
def repeated (ns : List String) : List String :=
  (ns.filter (· != "set-cookie")).filter fun n => (ns.filter (· == n)).length > 1

def main : IO UInt32 := do
  let ticks ← IO.mkRef (1800000000 : Nat)
  let tick : IO Nat := ticks.modifyGet fun n => (n, n + 1)
  let handler : Server.StatelessHandler :=
    { onRequest := handle (app tick) .silent, onFailure := fun _ => pure () }
  -- `serverConfig`, as `Ndugueo.run` serves: `Std.Http` writes no `Date`
  -- (`serverConfig_no_std_date`), so every `Date` below is the dispatcher's.
  let server ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler serverConfig)
  let some addr := server.localAddr | IO.eprintln "no local address"; return 2
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (ok : Bool) : IO Unit := do
    if ok then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else failed.modify (·.push name); IO.println s!"  FAIL {name}"

  let (eh, _) := split (← Async.block (exchange addr "GET" "/early"))
  check "a route's 103 as final status: answered 500 (RFC 9110 §15.2)" (eh.startsWith "http/1.1 500")
  check "a route's 103: no interim head on the wire" (!eh.startsWith "http/1.1 103")

  let (rh, rb) := split (← Async.block (exchange addr "GET" "/reset"))
  check "205: sent as 205" (rh.startsWith "http/1.1 205")
  check "205: no content although the route has a body (RFC 9110 §15.3.6)" rb.isEmpty
  check "205: Content-Length, if sent, is 0"
    ((field? rh "content-length").all (· == "0"))

  let (ah, ab) := split (← Async.block (exchange addr "GET" "/accepted"))
  check "202: sent as asked" (ah.startsWith "http/1.1 202")
  check "202: with its content" (ab.length > 0)

  -- `Ndugueo.WireFields`: the untyped channel, refused rather than filtered.
  for (path, what) in [ ("/f/content-type", "Content-Type (framework-owned)")
                      , ("/f/date", "Date (the clock's)")
                      , ("/f/twice", "one name twice, in two cases")
                      , ("/f/collide", "Cache-Control in both the typed and the untyped channel")
                      , ("/f/cache-control", "Cache-Control alone (reserved 2026-11-10: the typed field is its one source)")
                      , ("/f/allow", "Allow alone (reserved 2026-11-10: the typed field is its one source)")
                      , ("/f/trim", "\" set-cookie\", which Std.Http would trim to Set-Cookie")
                      , ("/f/server-timing", "Server-Timing (the observer's)") ] do
    let (h, _) := split (← Async.block (exchange addr "GET" path))
    check s!"untyped {what}: answered 500" (h.startsWith "http/1.1 500")
    check s!"untyped {what}: no field name repeated" (repeated (names h)).isEmpty
    check s!"untyped {what}: no Set-Cookie on the wire" (field? h "set-cookie").isNone
  let (th, tb) := split (← Async.block (exchange addr "GET" "/f/typed"))
  check "typed fields: sent as 200" (th.startsWith "http/1.1 200")
  check s!"typed fields: no field name but Set-Cookie repeated ({repeated (names th)})"
    (repeated (names th)).isEmpty
  check "typed fields: Cache-Control is the typed policy" (field? th "cache-control" == some "no-store")
  check "typed fields: Allow from the typed methods" (field? th "allow" == some "get, post")
  check "typed fields: the one untyped field, as written" (field? th "x-request-id" == some "abc")
  check "typed fields: exactly one Content-Type, JSON"
    ((names th).filter (· == "content-type") == ["content-type"]
      && field? th "content-type" == some "application/json")
  check "typed fields: exactly one Date (the clock's)" ((names th).filter (· == "date") == ["date"])
  -- `Ndugueo.ResponseDate` (2026-11-11): the Date is the dispatcher's, from
  -- the request's reading of the world's clock, in IMF-fixdate. The test
  -- clock ticks from 1800000000 on every read, so the value is one of those
  -- instants, printed by `dateLines` — and never `Std.Http`'s `+0000`.
  let dated (h : String) : Bool :=
    (List.range 400).any fun k =>
      (dateLines (1800000000 + k)).head?.map (·.2.toLower) == field? h "date"
  check s!"routed Date: the request's instant, IMF-fixdate ({field? th "date"})" (dated th)
  check "routed Date: GMT, not +0000 (RFC 9110 §5.6.7)"
    ((field? th "date").any fun v => v.endsWith " gmt" && !(v.endsWith "+0000"))
  check "typed fields: the JSON body" (tb.length > 0)

  -- `Ndugueo.ResponseTheory`: every response, one discipline.
  let oneCt (h : String) (ct : String) : Bool :=
    (names h).filter (· == "content-type") == ["content-type"] && field? h "content-type" == some ct
  let (jh, jb) := split (← Async.block (exchange addr "GET" "/json"))
  check "M6 JSON .ok: 200" (jh.startsWith "http/1.1 200")
  check "M6 JSON .ok: exactly one Content-Type, application/json" (oneCt jh "application/json")
  check "M6 JSON .ok: the codec's output" (jb == "{\"name\":\"widget\"}")
  let (tth, ttb) := split (← Async.block (exchange addr "GET" "/t/time"))
  check "request time: 200" (tth.startsWith "http/1.1 200")
  check s!"request time: the context carries the dispatcher's reading, the program's now is it, and an hour on is ahead ({ttb})"
    (ttb == "{\"name\":\"true:true:true\"}")
  check s!"M6 JSON .ok: no field name repeated ({repeated (names jh)})" (repeated (names jh)).isEmpty
  let (mh, _) := split (← Async.block (exchange addr "POST" "/json"))
  check "405: sent as 405" (mh.startsWith "http/1.1 405")
  check "405: Allow lists what the path serves" (field? mh "allow" == some "get, head")
  check "405: exactly one Content-Type, text" (oneCt mh "text/plain; charset=utf-8")
  check s!"405: no field name repeated ({repeated (names mh)})" (repeated (names mh)).isEmpty
  let (uh, _) := split (← Async.block (exchange addr "TRACE" "/json"))
  check "501: sent as 501" (uh.startsWith "http/1.1 501")
  check "501: no Allow" (field? uh "allow").isNone
  check "501: exactly one Content-Type, text" (oneCt uh "text/plain; charset=utf-8")
  let (oh, ob) := split (← Async.block (exchange addr "GET" "/openapi.json"))
  check "/openapi.json: 200" (oh.startsWith "http/1.1 200")
  check "/openapi.json: exactly one Content-Type, application/json" (oneCt oh "application/json")
  check "/openapi.json: the document" (ob.startsWith "{")
  check s!"/openapi.json: no field name repeated ({repeated (names oh)})" (repeated (names oh)).isEmpty
  let (dh, _) := split (← Async.block (exchange addr "GET" "/docs"))
  check "/docs: 200" (dh.startsWith "http/1.1 200")
  check "/docs: exactly one Content-Type, HTML" (oneCt dh "text/html; charset=utf-8")
  check s!"/docs: no field name repeated ({repeated (names dh)})" (repeated (names dh)).isEmpty
  let (nh, _) := split (← Async.block (exchange addr "GET" "/nope"))
  check "404: sent as 404" (nh.startsWith "http/1.1 404")
  check "404: exactly one Content-Type, text" (oneCt nh "text/plain; charset=utf-8")
  -- Every response the dispatcher plans is dated by it, at the request's one
  -- reading (`PipelineTheory.answersDatedSpec`, 2026-11-11): a routed refusal,
  -- and every response outside the route table — until 2026-11-11 dated by
  -- `Std.Http`, in `+0000`. Exactly one `Date` each.
  let datedOnce (h : String) : Bool :=
    dated h && (names h).filter (· == "date") == ["date"]
  let (eh2, _) := split (← Async.block (exchange addr "GET" "/early"))
  check s!"routed 500 refusal: dated by the dispatcher ({field? eh2 "date"})" (datedOnce eh2)
  for (what, h) in [("404", nh), ("405", mh), ("501", uh), ("/openapi.json", oh), ("/docs", dh)] do
    check s!"{what} (unrouted): dated by the dispatcher, once, IMF-fixdate ({field? h "date"})"
      (datedOnce h)
  -- The gate's refusal (`respondGated`): an HTTP/1.0 request naming no host
  -- is answered `400` by the canonical-origin gate (rfc9110-7.4-1), dated.
  let (gh, _) := split (← Async.block (exchangeRaw addr "GET /json HTTP/1.0\r\n\r\n"))
  check "gate refusal (no authority): 400" (gh.startsWith "http/1.0 400" || gh.startsWith "http/1.1 400")
  check s!"gate refusal (no authority): dated by the dispatcher, once ({field? gh "date"})" (datedOnce gh)

  -- Refused before any body byte is read. The
  -- request announces 100000 bytes of content and sends none; the guard's 401
  -- is the answer, at once — the body is not waited for.
  let (lh, _) := split (← Async.block (exchangeRaw addr
    "POST /g/locked HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: 100000\r\nConnection: close\r\n\r\n"))
  check "guard refuses before the body: 401 with no content sent" (lh.startsWith "http/1.1 401")
  check s!"guard refuses before the body: dated by the dispatcher ({field? lh "date"})" (datedOnce lh)
  -- Over the bound: 413 Content Too Large, through the typed channel, dated —
  -- until 2026-11-13 a throw past `protect` (`Std.Http`'s bodyless 500).
  let big := String.ofList (List.replicate 100 'x')
  let (bh, _) := split (← Async.block (exchangeRaw addr
    s!"POST /g/open HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: 100\r\nConnection: close\r\n\r\n{big}"))
  check "a body over maxBodySize: 413 (BodyRefusal.tooLarge)" (bh.startsWith "http/1.1 413")
  check s!"a body over maxBodySize: dated by the dispatcher ({field? bh "date"})" (datedOnce bh)
  let (oh2, ob2) := split (← Async.block (exchangeRaw addr
    "POST /g/open HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: 13\r\nConnection: close\r\n\r\n{\"name\":\"ok\"}"))
  check "a body within the bound: read, decoded, 200" (oh2.startsWith "http/1.1 200" && ob2 == "{\"name\":\"ok\"}")

  Async.block server.shutdown

  -- The security headers on EVERY response (2026-11-14): a
  -- static file under the app's declared policy (`App.staticSecurity`), the
  -- framework's own `404` under `ResponseSecurity.locked`, a routed answer
  -- under its envelope's — each with `nosniff`, one `X-Frame-Options` and one
  -- `Content-Security-Policy`. Until 2026-11-14 the first two had none of
  -- them, and none had `nosniff`. The second server serves this package's
  -- `public/` (the demo page, which since then loads its style and script
  -- from files: the default policy runs nothing inline).
  let sapp : App Unit := { app tick with staticDir := some "public" }
  let shandler : Server.StatelessHandler :=
    { onRequest := handle sapp .silent, onFailure := fun _ => pure () }
  let sserver ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) shandler serverConfig)
  let some saddr := sserver.localAddr | IO.eprintln "no local address"; return 2
  let secured (what : String) (h : String) (csp : String) : IO Unit := do
    check s!"{what}: X-Content-Type-Options: nosniff" (field? h "x-content-type-options" == some "nosniff")
    check s!"{what}: X-Frame-Options: DENY" (field? h "x-frame-options" == some "deny")
    check s!"{what}: Content-Security-Policy as declared ({field? h "content-security-policy"})"
      (field? h "content-security-policy" == some csp.toLower)
    check s!"{what}: each security field once ({repeated (names h)})" (repeated (names h)).isEmpty
  let (sh, _) := split (← Async.block (exchange saddr "GET" "/index.html"))
  check "a static file: 200" (sh.startsWith "http/1.1 200")
  secured "a static file" sh ResponseSecurity.staticFiles.cspValue
  check "a static file: Referrer-Policy: strict-origin-when-cross-origin"
    (field? sh "referrer-policy" == some "strict-origin-when-cross-origin")
  let (jh, _) := split (← Async.block (exchange saddr "GET" "/site.js"))
  check "a static script: 200, as JavaScript (nosniff would refuse it otherwise)"
    (jh.startsWith "http/1.1 200" && (field? jh "content-type").any Rfc9110.MediaType.javascript.isNamedBy)
  secured "a static script" jh ResponseSecurity.staticFiles.cspValue
  let (nh, _) := split (← Async.block (exchange saddr "GET" "/no-such-file"))
  check "no route, no file: 404" (nh.startsWith "http/1.1 404")
  secured "the framework's 404" nh ResponseSecurity.locked.cspValue
  let (mh, _) := split (← Async.block (exchange saddr "PROPFIND" "/accepted"))
  secured "the framework's 501" mh ResponseSecurity.locked.cspValue
  let (rh2, _) := split (← Async.block (exchange saddr "GET" "/accepted"))
  check "a routed answer: 202" (rh2.startsWith "http/1.1 202")
  secured "a routed answer" rh2 "frame-ancestors 'none'"
  Async.block sserver.shutdown

  let fs ← failed.get
  Check.reportCounts "ndugueo statuses" (← passed.get) fs.size fs
