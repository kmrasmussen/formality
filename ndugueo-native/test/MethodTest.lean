-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import NdugueoNative.Server
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler)
public import Std.Http.Server

public section
@[expose] section
open Std Std.Async Std.Http Std.Async.TCP Ndugueo

/-!
# `methodtest` — what Ndugueo answers for each method, on the wire

A server on an ephemeral loopback port, driven by a raw TCP client. The
dispatch decisions are theorems (`classify_head_of_get`, `classify_405_allow`,
`MethodRefusal.allow_of_405`, `handleAdmitted_methodRefusal`); what is not a
theorem — and is checked here — is what `Std.Http` makes of them: that a
`HEAD` answered by the `GET` route goes out with the `GET`'s status and
header fields and no content (RFC 9110 §9.3.2; the body suppression is
`Std.Http`'s), that the `405` and `501` reach the client as written, and that a
path that is not its own normal form (a dot segment, an encoded unreserved
character) reaches Ndugueo undecoded and unresolved and is answered `400`.

Since 2026-11-11, three more, each the wire half of a theorem whose other half
is `Std.Http`'s (`private`, `partial`, so read rather than proved):

* `Transfer-Encoding: gzip, chunked`, which `Std.Http` admits and does not
  decode, reaches Ndugueo and is answered `501` (`handleAdmitted_unsupportedCoding`;
  rfc9112-6.1-9);
* a target over `maxUriLength` whose first read ends past the default
  start-line limit is answered `414`, not `400`, under `serverConfig`
  (`serverConfig_uri_limit_first`; rfc9112-3-3) — and `400` under the default
  configuration, which the check runs too, so it is seen to fail without the
  fix;
* an HTTP/1.0 request with no `Host` reaches Ndugueo with no authority and is
  answered `400` (`OriginTheory.handle_noAuthority`; rfc9110-7.4-1).
-/

structure Thing where
  name : String
  deriving ApiType

def thingRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .get, path := "/thing"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "widget" }) } : Route Unit NoBody Thing Empty)

def onlyPostRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .post, path := "/only"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "posted" }) } : Route Unit NoBody Thing Empty)

def thingPostRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .post, path := "/thing"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "posted" }) } : Route Unit NoBody Thing Empty)

/-- A route whose path holds an encoded slash: one segment, `a/b`. -/
def slashRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .get, path := "/a%2Fb"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "slash" }) } : Route Unit NoBody Thing Empty)

/-- A PUT route: it supports no partial PUT (no route can: `content-range` is
reserved). -/
def docPutRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .put, path := "/doc"
       handler := fun _ (_ : NoBody) => pure (.ok { name := "replaced" }) } : Route Unit NoBody Thing Empty)

def app : App Unit :=
  { info := { title := "methodtest", version := "0" }
    env := ()
    deployment := .anyHost "a loopback test server"
    routes := [thingRoute, onlyPostRoute, thingPostRoute, slashRoute, docPutRoute]
    staticDir := none }

/-- One request, `Connection: close`, read until the server closes (or 3 s).
`extra` is further field lines, each ending in CRLF. -/
def exchange (addr : Net.SocketAddress) (method path : String) (extra : String := "") : Async String := do
  let c ← Socket.Client.mk
  c.connect addr
  c.send s!"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\n{extra}Connection: close\r\n\r\n".toUTF8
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

/-- Send `parts` with a pause between them, so the server's first read ends
where the first part does; read the answer as `exchange` does. A server that
answers early and closes may reset the connection (`ECONNRESET`, unread bytes
in its buffer): what arrived before the reset is the answer. -/
def exchangeRaw (addr : Net.SocketAddress) (parts : List String) : Async String := do
  let c ← Socket.Client.mk
  c.connect addr
  let mut acc := ByteArray.empty
  for p in parts do
    try c.send p.toUTF8 catch _ => break
    let _ ← Selectable.one #[.case (← Selector.sleep (.ofNat 200)) (fun _ => pure ())]
  let deadline := (← IO.monoMsNow) + 3000
  let mut open_ := true
  while open_ do
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    let r ← try
        Selectable.one #[
          .case (c.recvSelector 65536) (fun x => pure (some x)),
          .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure none) ]
      catch _ => pure none
    match r with
    | some (some bs) => acc := acc ++ bs
    | _ => open_ := false
  return String.fromUTF8! acc

/-- A request whose target is `maxUriLength + 808` bytes, in two parts: the
first ends inside the target, past the default start-line limit (8192) and
short of the URI limit. -/
def longTargetParts : List String :=
  let first := "GET /" ++ String.ofList (List.replicate 8190 'a')
  [first, String.ofList (List.replicate 1000 'a') ++ " HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n"]

/-- The head, lowercased, and the content after it. -/
def split (raw : String) : String × String :=
  match raw.splitOn "\r\n\r\n" with
  | h :: rest => (h.toLower, "\r\n\r\n".intercalate rest)
  | [] => ("", "")

/-- The value of field `name` (lowercase) in a lowercased head. -/
def field? (head name : String) : Option String :=
  (head.splitOn "\r\n").findSome? fun l =>
    if l.startsWith s!"{name}: " then some (l.drop (name.length + 2)).toString else none

/-! ## 10. The log before the port (`Ndugueo.flushBeforeListening`)

A supervisor or a harness learns a server is up from its port, then reads its
log. On 2026-11-18 an end-to-end run read the boot lines in the gap between
the bind and the first flush: `IO.println` is block-buffered when stdout is not
a terminal, and the only flush was the
`listening` event's, after the bind. The child below prints a line, then
`Ndugueo.run`s with a sink that writes nothing — so the ONLY flush of its
stdout while it serves is `flushBeforeListening`. Without that call the line
never arrives while the child lives: the check fails every time, not
sometimes (checked by removing it). -/

def listenBootLine : String := "methodtest listen child: printed before Ndugueo.run"

/-- The child: the boot line, then serve, silently, until killed. -/
def listenChild (port : UInt16) : IO UInt32 := do
  IO.println listenBootLine
  Ndugueo.run { app with sink := fun _ => pure () } port
  return 0

/-- Whether a TCP connection to `addr` is accepted now. -/
def connects (addr : Net.SocketAddress) : IO Bool := do
  try
    Async.block do
      let c ← Socket.Client.mk
      c.connect addr
    return true
  catch _ => return false

/-- Spawn the child on a free port; once its port accepts a connection, has
its stdout delivered the boot line (within `graceMs`, the scheduling slack of
a reader thread — not a flush, which the child never does again)? Returns
(the port came up, the line had arrived). -/
def listenFlushed (handler : Server.StatelessHandler) (graceMs : Nat := 2000) : IO (Bool × Bool) := do
  -- A free port: bind one, read it, let it go.
  let probe ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler serverConfig)
  let some (.v4 a) := probe.localAddr | return (false, false)
  Async.block probe.shutdownAndWait
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #["--listen-child", toString a.port]
      stdin := .null, stdout := .piped, stderr := .null }
  let line ← IO.asTask (prio := .dedicated) child.stdout.getLine
  let addr : Net.SocketAddress := .v4 { addr := .ofParts 127 0 0 1, port := a.port }
  let deadline := (← IO.monoMsNow) + 30000
  let mut up := false
  while !up && (← IO.monoMsNow) < deadline do
    up ← connects addr
    unless up do IO.sleep 50
  let mut seen := false
  if up then
    let until_ := (← IO.monoMsNow) + graceMs
    while !(← IO.hasFinished line) && (← IO.monoMsNow) < until_ do IO.sleep 10
    seen := match (← IO.hasFinished line), line.get with
      | true, .ok l => l.trimAscii.toString == listenBootLine
      | _, _ => false
  child.kill
  discard <| child.wait
  -- The reader ends at the child's end of stream; waited for, so the process
  -- exits with no task left behind (Lean's exit waits for every dedicated task).
  discard <| IO.wait line
  return (up, seen)

def main (args : List String) : IO UInt32 := do
  if let ["--listen-child", p] := args then
    return ← listenChild (p.toNat?.getD 0).toUInt16
  let handler : Server.StatelessHandler :=
    { onRequest := handle app .silent, onFailure := fun _ => pure () }
  -- Ndugueo's own configuration, as `run` serves with (`serverConfig`).
  let server ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler serverConfig)
  let some addr := server.localAddr | IO.eprintln "no local address"; return 2
  -- The same app under `Std.Http`'s default configuration: the control for 7.
  let dflt ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) handler)
  let some dfltAddr := dflt.localAddr | IO.eprintln "no local address"; return 2
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (ok : Bool) : IO Unit := do
    if ok then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else failed.modify (·.push name); IO.println s!"  FAIL {name}"

  -- 1. HEAD to a GET route: the GET's status and fields, no content.
  let (gh, gb) := split (← Async.block (exchange addr "GET" "/thing"))
  let (hh, hb) := split (← Async.block (exchange addr "HEAD" "/thing"))
  check "GET /thing: 200 with its content" (gh.startsWith "http/1.1 200" && gb.length > 0)
  check "HEAD /thing: 200, not 405 (RFC 9110 §9.1)" (hh.startsWith "http/1.1 200")
  check "HEAD /thing: no content (RFC 9110 §9.3.2)" (hb.isEmpty)
  check "HEAD /thing: the GET's Content-Type" (field? hh "content-type" == field? gh "content-type"
    && (field? gh "content-type").isSome)

  -- 2. 405 carries Allow, HEAD included wherever GET is served.
  let (dh, _) := split (← Async.block (exchange addr "DELETE" "/thing"))
  check "DELETE /thing: 405" (dh.startsWith "http/1.1 405")
  check "DELETE /thing: Allow is GET, POST, HEAD" (field? dh "allow" == some "get, post, head")
  let (oh, _) := split (← Async.block (exchange addr "HEAD" "/only"))
  check "HEAD /only (POST-only): 405 with Allow: POST"
    (oh.startsWith "http/1.1 405" && field? oh "allow" == some "post")
  let (o2, _) := split (← Async.block (exchange addr "GET" "/only"))
  check "GET /only: 405 with Allow: POST" (o2.startsWith "http/1.1 405" && field? o2 "allow" == some "post")

  -- 3. A method Ndugueo does not implement: 501, never a 405 without Allow.
  let (ph, _) := split (← Async.block (exchange addr "PROPFIND" "/thing"))
  check "PROPFIND /thing: 501 (RFC 9110 §9.1)" (ph.startsWith "http/1.1 501")
  check "PROPFIND /thing: not a 405" (!ph.startsWith "http/1.1 405")

  -- 4. What remains of normalise-then-match (RFC 9110 §4.2.3): paths that
  -- differ in hex case alone reach one route; an encoded slash is not a
  -- separator. The decision is `classify_equivalent`; this is what `Std.Http`
  -- hands Ndugueo on the wire.
  let (s1, _) := split (← Async.block (exchange addr "GET" "/a%2Fb"))
  check "GET /a%2Fb: the /a%2Fb route" (s1.startsWith "http/1.1 200")
  let (s2, _) := split (← Async.block (exchange addr "GET" "/a%2fb"))
  check "GET /a%2fb: the /a%2Fb route (hex case only)" (s2.startsWith "http/1.1 200")
  let (s3, _) := split (← Async.block (exchange addr "GET" "/a/b"))
  check "GET /a/b: 404, not the /a%2Fb route (an encoded slash is not a separator)"
    (s3.startsWith "http/1.1 404")
  let (n3, _) := split (← Async.block (exchange addr "GET" "/x%2F..%2Fthing"))
  check "GET /x%2F..%2Fthing: not /thing (an encoded slash is not a separator)" (n3.startsWith "http/1.1 404")
  for path in ["/thing%20", "/%C3%A9", "/x%3Fy"] do
    let (rh, _) := split (← Async.block (exchange addr "GET" path))
    check s!"GET {path}: 404, not 400 (a reserved or non-ASCII encoding is normal)"
      (rh.startsWith "http/1.1 404")

  -- 5. Paths normalisation would change are refused:
  -- 400 before routing, whatever the method — including paths whose normal
  -- form is a route, `/openapi.json`, or a 405. The decision is
  -- `classify_nonNormalPath` / `handleAdmitted_nonNormalPath`; this is that
  -- `Std.Http` hands such a path through rather than refusing, decoding or
  -- resolving it itself, and that the 400 reaches the client.
  -- Encoded unreserved characters (RFC 3986 §2.3):
  for (m, path) in [("GET", "/%74hing"), ("GET", "/%6Dcp"), ("GET", "/%6dcp"), ("GET", "/%7E"),
      ("GET", "/%7euser"), ("GET", "/th%69ng"), ("HEAD", "/%74hing"), ("POST", "/%6Fnly"),
      ("GET", "/openapi%2Ejson"), ("GET", "/a%2Fb%2D"), ("PROPFIND", "/%74hing")] do
    let (uh, ub) := split (← Async.block (exchange addr m path))
    check s!"{m} {path}: 400 (an encoded unreserved character)" (uh.startsWith "http/1.1 400")
    if m != "HEAD" then
      check s!"{m} {path}: the fixed text, nothing echoed" (ub == "request path not in normal form")
  -- Dot segments, plain or percent-encoded in either case:
  for (m, path) in [("GET", "/x/../thing"), ("GET", "/x/%2E%2E/thing"), ("GET", "/x/%2e%2E/thing"),
      ("GET", "/x/.%2e/thing"), ("GET", "/./thing"), ("GET", "/thing/."), ("HEAD", "/x/../thing"),
      ("POST", "/x/../only"), ("DELETE", "/x/../thing"), ("GET", "/x/../openapi.json"),
      ("PROPFIND", "/x/../thing")] do
    let (dh, _) := split (← Async.block (exchange addr m path))
    check s!"{m} {path}: 400 (a dot segment)" (dh.startsWith "http/1.1 400")
  -- Near misses: a dot inside a segment, or under an encoded slash, is not a
  -- dot segment, so these are routed as usual (404: no such route).
  for path in ["/x/.thing", "/x/..thing", "/x/..%2Fthing"] do
    let (dh, _) := split (← Async.block (exchange addr "GET" path))
    check s!"GET {path}: 404, not 400 (no dot segment)" (dh.startsWith "http/1.1 404")

  -- 6. A partial PUT (RFC 9110 §14.5): 400 before any handler runs
  -- (`handleAdmitted_partialPut`); the same PUT without `Content-Range` is routed.
  let (w1, _) := split (← Async.block (exchange addr "PUT" "/doc" "Content-Length: 0\r\n"))
  check "PUT /doc: routed (200)" (w1.startsWith "http/1.1 200")
  let (w2, wb2) := split (← Async.block
    (exchange addr "PUT" "/doc" "Content-Range: bytes 0-1/10\r\nContent-Length: 0\r\n"))
  check "PUT /doc with Content-Range: 400 (RFC 9110 §14.5)" (w2.startsWith "http/1.1 400")
  check "PUT /doc with Content-Range: the fixed text"
    (wb2 == "a PUT with Content-Range is not supported: send the whole representation")
  let (w3, _) := split (← Async.block (exchange addr "GET" "/thing" "Content-Range: bytes 0-1/10\r\n"))
  check "GET /thing with Content-Range: 200 (only a PUT is refused)" (w3.startsWith "http/1.1 200")

  -- 7. RFC 9112 §3: an over-long target is 414 however the reads fall
  -- (`serverConfig_uri_limit_first`). The control: `Std.Http`'s defaults
  -- answer the same bytes 400 — the defect the configuration closes.
  let (lh, _) := split (← Async.block (exchangeRaw addr longTargetParts))
  check "a 9000-byte target, first read past 8192 bytes: 414 (RFC 9112 §3)" (lh.startsWith "http/1.1 414")
  -- The first part alone: the default configuration refuses it as soon as it
  -- arrives (and resets the connection if the rest is sent after the answer).
  let (ldh, _) := split (← Async.block (exchangeRaw dfltAddr (longTargetParts.take 1)))
  check "control: the same bytes under Std.Http's default configuration: 400"
    (ldh.startsWith "http/1.1 400")

  -- 8. RFC 9112 §6.1: a transfer coding Std.Http admits but does not decode
  -- is answered 501 before any route reads the body
  -- (`handleAdmitted_unsupportedCoding`); plain `chunked` is routed.
  let (t1, tb1) := split (← Async.block (exchange addr "PUT" "/doc"
    "Transfer-Encoding: gzip, chunked\r\n" ))
  check "PUT /doc with Transfer-Encoding: gzip, chunked: 501 (RFC 9112 §6.1)" (t1.startsWith "http/1.1 501")
  check "PUT /doc with Transfer-Encoding: gzip, chunked: the fixed text"
    (tb1 == "transfer coding not implemented: only chunked is decoded")
  let (t2, _) := split (← Async.block (exchangeRaw addr
    ["PUT /doc HTTP/1.1\r\nHost: 127.0.0.1\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n0\r\n\r\n"]))
  check "PUT /doc with Transfer-Encoding: chunked: routed (200)" (t2.startsWith "http/1.1 200")

  -- 9. RFC 9110 §7.4: no authority, no service — even on an `anyHost`
  -- deployment (`handle_noAuthority`).
  let (a1, _) := split (← Async.block (exchangeRaw addr ["GET /thing HTTP/1.0\r\n\r\n"]))
  check "HTTP/1.0 GET /thing without Host: 400 (RFC 9110 §7.4)" (a1.startsWith "http/1.0 400" || a1.startsWith "http/1.1 400")
  let (a2, _) := split (← Async.block (exchangeRaw addr ["GET /thing HTTP/1.0\r\nHost: 127.0.0.1\r\n\r\n"]))
  check "HTTP/1.0 GET /thing with Host: 200" (a2.startsWith "http/1.0 200" || a2.startsWith "http/1.1 200")

  -- 10. What the app printed before it listens is in its log when it does.
  let (up, seen) ← listenFlushed handler
  check "serving: the child's port came up (Ndugueo.run)" up
  check "serving: a line printed before Ndugueo.run is delivered by the time its port accepts (flushBeforeListening)" seen

  Async.block server.shutdown
  Async.block dflt.shutdown
  let fs ← failed.get
  Check.reportCounts "ndugueo methods" (← passed.get) fs.size fs
