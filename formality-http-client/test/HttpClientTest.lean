-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import HttpClient
import HttpClient.Live
import Check
import BlockOn
import Std.Async.TCP

/-!
# `httpclienttest` — the suite, and the differential harness

Three parts.

1. **Pure checks** on the policy: endpoints, audiences, rendering, the
   scripted transport's replies.
2. **The differential harness.** Each scenario of a corpus is run twice —
   through the **scripted** transport (`HttpClient.scripted`: the exchange
   program against `scriptModel`) and through the **live** one
   (`HttpClient.Live.live`: the same program at `IO`, formality-tls
   underneath) — and the two replies are compared, together with the request
   bytes the server *received* against the bytes the builder rendered.
   * **plaintext leg**: a scripted server in this process, on `127.0.0.1`,
     reached through an operator `http://127.0.0.1:<port>` endpoint — every
     scenario, request bytes compared;
   * **TLS leg**: `openssl s_server -HTTP` (which serves a file as a complete
     response) with a leaf certificate issued by a **test CA** generated for
     this run, reached through an operator
     `https://localhost:<port>` endpoint, and a peer one under
     `allowLoopback`. The client trusts the CA through `SSL_CERT_FILE`, which
     OpenSSL reads when the context is created, so this leg runs in a child
     process (`--tls-leg`). `s_server -HTTP` answers `GET` only and does not
     echo what it received: the TLS leg compares replies, not request bytes.
3. **Negative controls, run first** (CI.md: a check never seen failing is
   not a check): a live leg whose bound is one byte smaller must make the
   harness report a difference; a server that alters one byte of what it
   received must make the request-bytes comparison fail; and a TLS child that
   does *not* trust the test CA must fail to connect — so the TLS leg's
   agreement is about a verified connection.

Plus live-only checks the scripted model cannot express: the deadline against
a stalling peer, the SSRF refusal of a peer URL naming loopback, and the
loopback dial of `localhost`.

Run by hand: `FL_SCRATCH=$(mktemp -d) lake exe httpclienttest` inside
`nix develop` (the TLS leg needs the `openssl` CLI on `PATH`; it fails, not
skips, without it).
-/

open Check HttpClient Std.Async Std.Net

/-! ## The bearer a server may present, refused by type (MCP authorization,
§access-token-privilege-restriction)

The rule: "The MCP server MUST NOT pass through the token it received from the
MCP client." A token a request is read into is
`AuthHeaders.Authorization.BearerToken` (`AuthHeaders.Authorization.parse`); a
token this client may present is `HttpClient.Upstream`. The two are different
types, and these pins are the compilation failure that says so. Each was
written, run, and its message recorded — a pin whose message is never seen is
not a pin. -/

/--
error: Application type mismatch: The argument
  t
has type
  AuthHeaders.Authorization.BearerToken
but is expected to have type
  Upstream
in the application
  Material.bearer t
-/
#guard_msgs in
example (t : AuthHeaders.Authorization.BearerToken) : Material := Material.bearer t

/-! **A minted token is minted for an origin, and a credential for another
origin has no proof**: `Credential.forUpstream otherPort u` wants
`u.origin = otherPort.origin`, which is false for a token minted for
`api.example:443` (RFC 8707). -/
/-- error: Application type mismatch: The argument
  h
has type
  (Upstream.minted api.origin t).origin = api.origin
but is expected to have type
  (Upstream.minted api.origin t).origin = otherPort.origin
in the application
  Credential.forUpstream otherPort (Upstream.minted api.origin t) h
-/
#guard_msgs in
example (api otherPort : Endpoint .operator) (t : AuthHeaders.Authorization.BearerToken)
    (h : (Upstream.minted api.origin t).origin = api.origin) : Credential :=
  Credential.forUpstream otherPort (.minted api.origin t) h

/-! ## Fixtures -/

def bytesOf (s : String) : ByteArray := s.toUTF8

/-- A `GET` (its target is the endpoint's). -/
def getRequest (limits : Limits := .metadata) : Request :=
  { method := .get, limits, noCredential := by simp }

def operatorEndpoint (url : String) : Except String (Endpoint .operator) :=
  (Endpoint.parse .operator url).mapError toString

def wireFor (url : String) (r : Request) (c : Option Credential := none) : Except String Wire := do
  let e ← operatorEndpoint url
  (prepare e r c).mapError toString

/-- A reply, as text both legs can be compared by. A transport `io` error's
message differs between transports, so only its class is kept. -/
def summary : Except Failure Reply → String
  | .ok (.response r) =>
    s!"response {r.status} {r.headers.toList} {r.body.data.toList}"
  | .ok (.redirect s loc) =>
    let l := loc.map fun
      | .ok e => s!"peer {e.url}"
      | .error er => s!"refused {er}"
    s!"redirect {s} {l}"
  | .error (.refused r) => s!"refused {r}"
  | .error (.untrusted f) => s!"untrusted {f.problem}"
  | .error (.forbidden r) => s!"forbidden {r.block}"
  | .error (.notSent _) => "notSent"
  | .error (.failed (.io _)) => "failed io"
  | .error (.failed e) => s!"failed {e}"
  | .error (.malformed m) => s!"malformed {m}"
  | .error (.tooLarge n) => s!"tooLarge {n}"

/-- A live reply compared by its `summary`, and on a difference reported
WHOLE: `summary` keeps only a failure's class (two transports' `io` messages
differ), so a failing check that printed only it said `got notSent` and not
why — an hour was once spent guessing which of resolve, connect and handshake
it was. -/
def checkLive (name : String) (live : Except Failure Reply) (expected : String) : CheckM Unit :=
  if summary live == expected then pass name
  else failWith name s!"expected {expected}, got {summary live}{match live with
    | .error e => s!" ({e})" | .ok _ => ""}"

/-! ## The corpus -/

structure Scenario where
  name : String
  method : Rfc9110.Method := .get
  /-- The target, without the leading `/`; also the file name on the TLS leg. -/
  path : String
  headers : List (String × String) := []
  body : Option ByteArray := none
  limits : Limits := .metadata
  response : String
  /-- Served by `openssl s_server -HTTP` (GET only). -/
  overTls : Bool := true
  deriving Inhabited

def crlf (lines : List String) : String := String.intercalate "\r\n" lines

def corpus : List Scenario :=
  [ { name := "200 with Content-Length", path := "cl"
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 5", "Content-Type: text/plain", "", "hello"] }
  , { name := "chunked, an extension and a trailer", path := "chunked"
      response := crlf ["HTTP/1.1 200 OK", "Transfer-Encoding: chunked", "", "5;ext=1", "hello", "0", "X-T: 1", "", ""] }
  , { name := "close-delimited", path := "eof"
      response := crlf ["HTTP/1.1 200 OK", "", "until the peer closes"] }
  , { name := "a 103 before the 200", path := "interim"
      response := crlf ["HTTP/1.1 103 Early Hints", "Link: </a>", "", "HTTP/1.1 200 OK", "Content-Length: 2", "", "ok"] }
  , { name := "204", path := "nocontent", response := crlf ["HTTP/1.1 204 No Content", "", ""] }
  , { name := "404", path := "missing"
      response := crlf ["HTTP/1.1 404 Not Found", "Content-Length: 3", "", "no!"] }
  , { name := "401 with a challenge", path := "challenge"
      response := crlf ["HTTP/1.1 401 Unauthorized", "WWW-Authenticate: Bearer realm=\"x\"", "Content-Length: 0", "", ""] }
  , { name := "302, relative Location", path := "rel"
      response := crlf ["HTTP/1.1 302 Found", "Location: /next?x=1", "Content-Length: 0", "", ""] }
  , { name := "301, absolute https Location", path := "abs"
      response := crlf ["HTTP/1.1 301 Moved Permanently", "Location: https://other.example/x", "Content-Length: 0", "", ""] }
  , { name := "307, Location with a fragment", path := "frag"
      response := crlf ["HTTP/1.1 307 Temporary Redirect", "Location: https://other.example/x#f", "Content-Length: 0", "", ""] }
  , { name := "303, plaintext Location", path := "plain"
      response := crlf ["HTTP/1.1 303 See Other", "Location: http://evil.example/", "Content-Length: 0", "", ""] }
  , { name := "302 without Location", path := "noloc"
      response := crlf ["HTTP/1.1 302 Found", "Content-Length: 0", "", ""] }
  , { name := "Content-Length longer than the body", path := "short"
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 10", "", "hello"] }
  , { name := "Content-Length shorter than the body", path := "long"
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 2", "", "hello"] }
  , { name := "two Content-Length values that disagree", path := "smuggle"
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 2", "Content-Length: 3", "", "abc"] }
  , { name := "not a response", path := "garbage", response := "garbage\r\n\r\n" }
  -- `maxHeadBytes` 256, not 64: it bounds the request head too (RFC 9110
  -- §2.3), and a request head is over 64 bytes.
  , { name := "over the wire bound", path := "huge", limits := ⟨256, 64, 5000⟩
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 400", "", String.ofList (List.replicate 400 'a')] }
  , { name := "body over its bound, wire within", path := "fatbody", limits := ⟨256, 64, 5000⟩
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 100", "", String.ofList (List.replicate 100 'b')] }
  , { name := "HEAD: Content-Length, no body", method := .head, path := "head", overTls := false
      response := crlf ["HTTP/1.1 200 OK", "Content-Length: 5", "", ""] }
  , { name := "POST with a form body", method := .post, path := "token", overTls := false
      headers := [("content-type", "application/x-www-form-urlencoded")]
      body := some (bytesOf "grant_type=client_credentials")
      response := crlf ["HTTP/1.1 200 OK", "Content-Type: application/json", "Content-Length: 2", "", "{}"] } ]

def Scenario.request (s : Scenario) (limits : Limits := s.limits) : Except String Request :=
  (Request.ofStrings s.method s.headers s.body limits).mapError toString

/-! ## A scripted server, in process -/

/-- The index of `\r\n\r\n` in `b`, if any. -/
def headEnd (b : ByteArray) : Option Nat := Id.run do
  let d := b.data
  for i in [0:d.size] do
    if i + 3 < d.size && d[i]! == 13 && d[i+1]! == 10 && d[i+2]! == 13 && d[i+3]! == 10 then
      return some (i + 4)
  return none

/-- The `Content-Length` of a request head, read textually (a fixture, not a
parser under test: the client's bytes are checked against the builder's). -/
def contentLength (head : ByteArray) : Nat :=
  let text := (String.fromUTF8? head).getD ""
  let lines := text.splitOn "\r\n"
  (lines.findSome? fun l =>
    let l := l.toLower
    if l.startsWith "content-length:" then (l.drop 15).trimAscii.toString.toNat? else none).getD 0

/-- Read one request: the head, then its `Content-Length` of body. -/
partial def readRequest (c : TCP.Socket.Client) (acc : ByteArray) : IO ByteArray := do
  match headEnd acc with
  | some n =>
    if acc.size ≥ n + contentLength (acc.extract 0 n) then return acc
    else more
  | none => more
where
  more : IO ByteArray := do
    match ← (c.recv? 4096).block with
    | none => return acc
    | some chunk => readRequest c (acc ++ chunk)

structure Server where
  sock : TCP.Socket.Server
  port : UInt16

def Server.start : IO Server := do
  let s ← TCP.Socket.Server.mk
  s.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  s.listen 16
  let a ← s.getSockName
  return ⟨s, a.port⟩

/-- Serve one connection: read the request, write `answer`, optionally stall,
close. The task's value is what the server received (passed through `tamper`,
the negative control's hook). -/
def Server.serveOnce (s : Server) (answer : ByteArray) (stallMs : Nat := 0)
    (tamper : ByteArray → ByteArray := id) : IO (Task (Except IO.Error ByteArray)) :=
  IO.asTask (prio := .dedicated) do
    let c ← s.sock.accept.block
    let req ← readRequest c .empty
    (c.send answer).block
    if stallMs > 0 then IO.sleep stallMs.toUInt32
    -- Waited for, failure ignored. Was `let _ ← c.shutdown.block.toBaseIO`,
    -- which does not wait: with the result and the error both discarded the
    -- compiler deletes `block`'s pure `Task.get`, so the FIN went out
    -- whenever libuv got to it. The workspace's wait audit refuses it.
    discard <| Formality.blockOnResult c.shutdown
    return tamper req

/-- Flip the first byte: the server-side negative control. -/
def flipFirst (b : ByteArray) : ByteArray :=
  if b.size = 0 then b else b.set! 0 (b.get! 0 ^^^ 1)

/-! ## One scenario, both legs -/

/-- The scripted reply to `w` when the peer answers `response`. -/
def scriptedReply (w : Wire) (response : ByteArray) : Except Failure Reply :=
  HttpClient.send (M := Id) (scripted .publicOnly { respond := fun _ => .ok response }) w

/-- Run `s` on the plaintext leg: scripted under `scriptLimits`, live under
`liveLimits` (they differ only in the bound negative control). Returns the two
summaries, and whether the server received exactly the rendered bytes. -/
def plainLeg (srv : Server) (s : Scenario) (scriptLimits liveLimits : Limits)
    (tamper : ByteArray → ByteArray := id) : IO (Except String (String × String × Bool)) := do
  let url := s!"http://127.0.0.1:{srv.port}/{s.path}"
  let built : Except String (Wire × Wire) := do
    let rs ← s.request scriptLimits
    let rl ← s.request liveLimits
    pure (← wireFor url rs, ← wireFor url rl)
  match built with
  | .error e => return .error e
  | .ok (ws, wl) =>
    let response := bytesOf s.response
    -- A request refused at render is never dialled: waiting for the server
    -- to receive it would wait forever.
    if let .error r := wl.draft.render then
      return .error s!"the live request was refused before dialling: {r}"
    let task ← srv.serveOnce response (tamper := tamper)
    let live ← Live.send .publicOnly wl
    let received ← IO.ofExcept (← IO.wait task)
    let rendered := (wl.draft.render).toOption.getD .empty
    return .ok (summary (scriptedReply ws response), summary live, received.data == rendered.data)

/-! ## The TLS leg (child process) -/

/-- The TLS leg, run in a child whose `SSL_CERT_FILE` is the test CA.
`port` is the main server (`-servername localhost -servername_fatal`: an SNI
other than `localhost` is a fatal alert); `idPort` the identity server (no
SNI: a leaf naming only `DNS:localhost`; SNI `localhost`: an expired leaf). -/
def tlsLeg (port idPort : Nat) : CheckM Unit := do
  for s in corpus.filter (·.overTls) do
    let url := s!"https://localhost:{port}/{s.path}"
    match (do wireFor url (← s.request)) with
    | .error e => failWith s!"tls {s.name}: built" e
    | .ok w =>
      let live ← Live.send .publicOnly w
      checkLive s!"tls {s.name}: live agrees with scripted" live
        (summary (scriptedReply w (bytesOf s.response)))
  -- A peer URL naming loopback: refused by the SSRF vet in production, dialled
  -- (and verified) under the development relaxation.
  let peerUrl := s!"https://localhost:{port}/cl"
  match Endpoint.parse .peer peerUrl with
  | .ok e =>
    match prepare e (getRequest) none with
    | .ok w =>
      let refused ← Live.send .publicOnly w
      check "tls: a peer URL resolving to loopback is refused under publicOnly"
        (match refused with | .error (.forbidden _) => true | _ => false) (summary refused)
      let admitted ← Live.send (.allowLoopback "the test CA's server, this run only") w
      checkLive "tls: the same peer URL under allowLoopback agrees with scripted" admitted
        (summary (scriptedReply w (bytesOf (corpus.head!.response))))
    | .error r => failWith "tls: peer wire" (toString r)
  | .error e => failWith "tls: peer endpoint" (toString e)
  -- SNI (RFC 6066 §3). The main server sends a fatal alert for any SNI but
  -- `localhost`, so an IP literal sent as SNI — the binding before
  -- 2026-11-10 — fails this handshake; none sent, it is verified as an IP-ID
  -- against the leaf's `IP:127.0.0.1`.
  let first := corpus.head!
  match wireFor s!"https://127.0.0.1:{port}/{first.path}" (← IO.ofExcept (first.request)) with
  | .ok w =>
    checkLive "sni: https://127.0.0.1 sends no SNI and is verified as an IP-ID"
      (← Live.send .publicOnly w) (summary (scriptedReply w (bytesOf first.response)))
  | .error e => failWith "sni: ip wire" e
  -- The identity server picks its certificate by SNI, so the classification
  -- is observable both ways: no SNI for 127.0.0.1 gets the DNS-only leaf (a
  -- name mismatch, code 64); SNI `localhost` gets the expired one (code 10).
  -- A client that sent no SNI for `localhost` would get the DNS-only leaf and
  -- succeed; one that sent `127.0.0.1` would get the DNS-only leaf too.
  match wireFor s!"https://127.0.0.1:{idPort}/cl" (getRequest) with
  | .ok w =>
    checkLive "identity: a leaf without the address is a name mismatch, typed"
      (← Live.send .publicOnly w) "untrusted does not name the host"
  | .error e => failWith "identity: ip wire" e
  match wireFor s!"https://localhost:{idPort}/cl" (getRequest) with
  | .ok w =>
    checkLive "identity: SNI localhost selects the expired leaf, refused as expired"
      (← Live.send .publicOnly w) "untrusted expired"
  | .error e => failWith "identity: dns wire" e

/-- The TLS negative control, in a child that does NOT trust the test CA. -/
def tlsUntrusted (port : Nat) : CheckM Unit := do
  match wireFor s!"https://localhost:{port}/cl" (getRequest) with
  | .error e => failWith "untrusted: built" e
  | .ok w =>
    let r ← Live.send .publicOnly w
    check "untrusted: a certificate from an untrusted CA is not connected to, and is `untrusted`"
      (match r with | .error (.untrusted f) => f.problem == .untrusted | _ => false) (summary r)

/-! ## The parent's side of the TLS leg -/

def run (cmd : String) (args : Array String) (cwd : System.FilePath) : IO Unit := do
  let out ← IO.Process.output { cmd, args, cwd := some cwd }
  if out.exitCode != 0 then
    throw (IO.userError s!"{cmd} {args}: exit {out.exitCode}: {out.stderr}")

def ecKey : Array String := #["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1", "-nodes"]

/-- A leaf `<name>.pem`/`<name>.key` the test CA in `dir` issues, with
subjectAltName `san` and validity `validity` (`openssl x509` arguments). -/
def makeLeaf (dir : System.FilePath) (name san : String) (validity : Array String) : IO Unit := do
  run "openssl" (#["req"] ++ ecKey ++ #["-keyout", s!"{name}.key", "-out", s!"{name}.csr",
    "-subj", "/CN=localhost"]) dir
  IO.FS.writeFile (dir / s!"{name}.ext") s!"subjectAltName={san}\nbasicConstraints=CA:FALSE\n"
  run "openssl" (#["x509", "-req", "-in", s!"{name}.csr", "-CA", "ca.pem", "-CAkey", "ca.key",
    "-CAcreateserial", "-out", s!"{name}.pem", "-extfile", s!"{name}.ext"] ++ validity) dir

/-- A test CA, and a leaf for `localhost` and `127.0.0.1` it issued. -/
def makeCa (dir : System.FilePath) : IO Unit := do
  run "openssl" (#["req", "-x509"] ++ ecKey ++ #["-keyout", "ca.key", "-out", "ca.pem", "-days", "1",
    "-subj", "/CN=formality-http-client test CA",
    "-addext", "basicConstraints=critical,CA:TRUE", "-addext", "keyUsage=critical,keyCertSign"]) dir
  makeLeaf dir "leaf" "DNS:localhost,IP:127.0.0.1" #["-days", "1"]

/-- Read lines of `h` until `ACCEPT <host>:<port>`, which `s_server` prints
once it listens on the port the kernel chose for `-accept 127.0.0.1:0`. -/
partial def acceptedPort (h : IO.FS.Handle) : IO UInt16 := do
  let line ← h.getLine
  if line.isEmpty then throw (IO.userError "openssl s_server exited before listening")
  if line.startsWith "ACCEPT " then
    match ((line.trimAscii.toString.splitOn ":").getLast?).bind (·.toNat?) with
    | some p => return p.toUInt16
    | none => throw (IO.userError s!"openssl s_server: unexpected {line.quote}")
  else acceptedPort h

/-- Drain `h` until end of stream, so the server never blocks on a full pipe. -/
partial def drain (h : IO.FS.Handle) : IO Unit := do
  let l ← h.getLine
  unless l.isEmpty do drain h

/-- Run this executable as a child in `mode`, with `env`, and fold its counts
into ours. The child must not report to the gate itself. -/
def child (mode : String) (ports : List UInt16) (env : Array (String × Option String)) : CheckM Unit := do
  let app ← IO.appPath
  let out ← IO.Process.output
    { cmd := app.toString, args := #[mode] ++ (ports.map (toString ·.toNat)).toArray
      env := env ++ #[(Check.Outcome.envVar, none)] }
  IO.print out.stdout
  IO.eprint out.stderr
  -- The child's last line is "<mode>: <passed> passed, <failed> failed/FAILED".
  let line := ((out.stdout ++ out.stderr).splitOn "\n").reverse.find? (·.startsWith s!"{mode}:")
  match line with
  | none => failWith s!"{mode}: child reported" s!"no count line (exit {out.exitCode})"
  | some l =>
    let ws := l.splitOn " "
    let passed := (ws[1]?.bind (·.toNat?)).getD 0
    let failed := (ws[3]?.bind (·.toNat?)).getD 1
    check s!"{mode}: child ran checks" (passed > 0) l
    check s!"{mode}: child exit 0" (out.exitCode == 0 && failed == 0) l
    for _ in [0:passed] do pass s!"{mode} (child)"

def tlsParent : CheckM Unit := do
  let dir := (← Check.Scratch.dir) / "tls"
  IO.FS.createDirAll dir
  makeCa dir
  for s in corpus.filter (·.overTls) do
    IO.FS.writeFile (dir / s.path) s.response
  -- A second, unrelated CA: what the untrusted child trusts instead.
  let other := dir / "other"
  IO.FS.createDirAll other
  makeCa other
  -- The identity server's two leaves: one naming only `localhost` (no
  -- address), one for `localhost` that expired in 2020.
  makeLeaf dir "dnsonly" "DNS:localhost" #["-days", "1"]
  makeLeaf dir "expired" "DNS:localhost,IP:127.0.0.1"
    #["-not_before", "20200101000000Z", "-not_after", "20200102000000Z"]
  -- The main server: an SNI other than `localhost` is a fatal alert.
  let server ← IO.Process.spawn
    { cmd := "openssl", args := #["s_server", "-accept", "127.0.0.1:0", "-cert", "leaf.pem",
        "-key", "leaf.key", "-servername", "localhost", "-cert2", "leaf.pem", "-key2", "leaf.key",
        "-servername_fatal", "-HTTP"], cwd := some dir
      stdin := .null, stdout := .piped, stderr := .null }
  -- The identity server: its certificate is chosen by SNI.
  let idServer ← IO.Process.spawn
    { cmd := "openssl", args := #["s_server", "-accept", "127.0.0.1:0", "-cert", "dnsonly.pem",
        "-key", "dnsonly.key", "-servername", "localhost", "-cert2", "expired.pem",
        "-key2", "expired.key", "-HTTP"], cwd := some dir
      stdin := .null, stdout := .piped, stderr := .null }
  try
    let port ← acceptedPort server.stdout
    let _ ← IO.asTask (drain server.stdout) (prio := .dedicated)
    let idPort ← acceptedPort idServer.stdout
    let _ ← IO.asTask (drain idServer.stdout) (prio := .dedicated)
    -- Negative control first: trusting another CA, nothing connects.
    child "--tls-untrusted" [port] #[("SSL_CERT_FILE", some (other / "ca.pem").toString)]
    child "--tls-leg" [port, idPort] #[("SSL_CERT_FILE", some (dir / "ca.pem").toString)]
  finally
    server.kill
    idServer.kill
    let _ ← server.wait
    let _ ← idServer.wait

/-! ## The suites -/

def pureChecks : CheckM Unit := do
  -- Endpoints
  check "endpoint: peer http refused" (Endpoint.refuses .peer "http://127.0.0.1/x" (.plaintextFromPeer "127.0.0.1"))
  check "endpoint: fragment refused" (Endpoint.refuses .operator "https://a.example/#x" .fragment)
  check "endpoint: operator loopback accepted" (Endpoint.accepts .operator "http://localhost:4566/x" .http "localhost" 4566 "/x")
  -- Audience
  match operatorEndpoint "https://as.example/token", operatorEndpoint "https://rs.example/data" with
  | .ok asEp, .ok rsEp =>
    let cred := Credential.forUpstream asEp (.minted asEp.origin ⟨"s3cr3t", by decide⟩) rfl
    check "audience: attached to its own origin"
      (match prepare asEp (getRequest) (some cred) with | .ok _ => true | .error _ => false)
    check "audience: refused elsewhere, before anything is dialled"
      (match prepare rsEp (getRequest) (some cred) with | .error (.outsideAudience _) => true | _ => false)
    match prepare asEp (getRequest) (some cred) with
    | .ok w =>
      let text := ((w.draft.render).toOption.bind (String.fromUTF8? ·)).getD ""
      check "render: one Authorization field, the bearer token" ((text.splitOn "authorization: Bearer s3cr3t\r\n").length == 2) text
      match (operatorEndpoint "https://as.example:8443/token") with
      | .ok _ =>
        match Endpoint.parse .peer "https://as.example:8443/token" with
        | .ok e8443 =>
          check "redirect: a follow-up to another port carries no credential, it is refused"
            (match w.retarget e8443 with | .error (.outsideAudience _) => true | _ => false)
        | .error e => failWith "peer endpoint" (toString e)
      | .error e => failWith "endpoint" e
    | .error r => failWith "prepare" (toString r)
  | _, _ => failWith "endpoints" "did not parse"
  -- Requests
  check "request: TRACE is not sent" (match Request.ofStrings .trace [] none .metadata with | .error (.method _) => true | _ => false)
  check "request: an Authorization header is refused"
    (match Request.ofStrings .get [("Authorization", "Bearer x")] none .metadata with | .error (.http .credential) => true | _ => false)
  -- Scripted replies
  match wireFor "https://as.example/x" (getRequest) with
  | .ok w =>
    checkEq "scripted: 302 relative Location becomes a peer endpoint"
      (summary (scriptedReply w (bytesOf (crlf ["HTTP/1.1 302 Found", "Location: /y", "", ""]))))
      "redirect 302 (some (peer https://as.example:443/y))"
    checkEq "scripted: a never-connecting dial is notSent"
      (summary (HttpClient.send (M := Id) (scripted .publicOnly { dial := .error (.connect "x"), respond := fun _ => .ok .empty }) w))
      "notSent"
    -- A certificate failure: its own class, and dialled once (a refused TCP
    -- connection, by contrast, is dialled twice).
    let certScript : Script := { dial := .error (.certificate (.rejected 18 "self-signed")), respond := fun _ => .ok .empty }
    let (r, log) := (HttpClient.send (Recording.wrap (scripted .publicOnly certScript)) w).run [] |>.run
    checkEq "scripted: a certificate failure is `untrusted`, dialled once" s!"{summary r} / {log.length}"
      "untrusted not issued by a trusted CA / 1"
    -- An address refusal: its own class, and resolved and vetted once.
    let addrScript : Script := { dial := .error (.address ⟨"203.0.113.5", "special-use"⟩), respond := fun _ => .ok .empty }
    let (r, log) := (HttpClient.send (Recording.wrap (scripted .publicOnly addrScript)) w).run [] |>.run
    checkEq "scripted: an address refusal is `forbidden`, dialled once" s!"{summary r} / {log.length}"
      "forbidden special-use / 1"
    let connScript : Script := { dial := .error (.connect "refused"), respond := fun _ => .ok .empty }
    let (r, log) := (HttpClient.send (Recording.wrap (scripted .publicOnly connScript)) w).run [] |>.run
    checkEq "scripted (control): a refused connection is `notSent`, dialled twice" s!"{summary r} / {log.length}"
      "notSent / 2"
    checkEq "scripted: the peer received exactly the rendered bytes"
      ((scriptedReceived { respond := fun _ => .ok .empty } ((w.draft.render).toOption.getD .empty) w.draft.request.limits).data)
      ((w.draft.render).toOption.getD .empty).data
  | .error e => failWith "wire" e
  -- RFC 9110 §5.3: a name given twice, in any case, is refused before a wire.
  checkEq "fields: a header named twice is refused, not sent"
    (match Request.ofStrings .get [("X-Trace", "a"), ("x-trace", "b")] none .metadata with
     | .error r => toString r | .ok _ => "built")
    (toString (Refusal.http (.repeated "x-trace")))
  checkEq "fields: a caller's Accept is the only Accept"
    (match Request.ofStrings .get [("Accept", "application/json")] none .metadata with
     | .error r => toString r | .ok r => toString (Http.names r.headers))
    "[accept]"
  -- A host TLS cannot name is refused where the URL is read.
  checkEq "host: under_score.example is refused at parse"
    (match Endpoint.parse .operator "https://under_score.example/x" with
     | .error e => toString e | .ok _ => "parsed")
    (toString (Endpoint.Error.unnamable "under_score.example"))

/-- RFC 9110 §2.3: a head is rendered when it fits `maxHeadBytes` exactly,
and refused, before any dial, one byte under. -/
def headBound : CheckM Unit := do
  let big := String.ofList (List.replicate 9000 'a')
  match Request.ofStrings .get [("X-Big", big)] none .metadata with
  | .error r => failWith "head: request" (toString r)
  | .ok req =>
    match wireFor "https://as.example/x" req with
    | .error e => failWith "head: wire" e
    | .ok w =>
      check "head: a 9 KB header is refused at render under the 8 KiB metadata bound"
        (match w.draft.render with | .error (.headTooLarge n 8192) => n > 8192 | _ => false)
      checkEq "head: and refused before any dial" (summary (scriptedReply w .empty))
        (match w.draft.render with | .error r => s!"refused {r}" | .ok _ => "rendered")
  match wireFor "https://as.example/x" (getRequest) with
  | .error e => failWith "head: small wire" e
  | .ok w =>
    match w.draft.render with
    | .error r => failWith "head: small render" (toString r)
    | .ok bytes =>
      -- No body: the whole rendering is the head.
      let exact := { w.draft with request := { w.draft.request with limits := ⟨bytes.size, 0, 5000⟩ } }
      let under := { w.draft with request := { w.draft.request with limits := ⟨bytes.size - 1, 0, 5000⟩ } }
      check "head: a head of exactly maxHeadBytes is rendered" (exact.render matches .ok _)
      check "head (control): one byte over the bound is refused"
        (match under.render with | .error (.headTooLarge n l) => n == bytes.size && l + 1 == n | _ => false)

def differential : CheckM Unit := do
  let srv ← Server.start
  -- Negative controls first.
  -- The response is exactly 1028 bytes: a 38-byte head and 990 bytes after
  -- it. `maxHeadBytes` is 1024, not the 38 it was until 2026-11-10: the head
  -- bound now also holds the request head this client writes (RFC 9110 §2.3,
  -- `Draft.render_head_fits`), and a request head does not fit in 38 bytes.
  let head38 := crlf ["HTTP/1.1 200 OK", "Content-Length: 0", "", ""]
  let fits : Scenario := { name := "exactly at the bound", path := "fit", limits := ⟨1024, 0, 5000⟩
                           response := head38 ++ String.ofList (List.replicate (1028 - head38.length) 'a') }
  match ← plainLeg srv fits ⟨1024, 4, 5000⟩ ⟨1024, 3, 5000⟩ with
  | .ok (sc, lv, _) => check "negative control: a live bound one byte smaller is a difference" (sc != lv) s!"{sc} / {lv}"
  | .error e => failWith "negative control (bound)" e
  match corpus.head? with
  | some s =>
    match ← plainLeg srv s s.limits s.limits flipFirst with
    | .ok (_, _, same) => check "negative control: a server altering one byte is a difference" (!same)
    | .error e => failWith "negative control (tamper)" e
  | none => failWith "corpus" "empty"
  -- The corpus.
  for s in corpus do
    match ← plainLeg srv s s.limits s.limits with
    | .ok (sc, lv, same) =>
      IO.println s!"  {s.name}: {lv}"
      checkEq s!"plain {s.name}: live agrees with scripted" lv sc
      check s!"plain {s.name}: the server received the rendered bytes" same
    | .error e => failWith s!"plain {s.name}" e
  -- A credential on the wire, both legs.
  match operatorEndpoint s!"http://127.0.0.1:{srv.port}/token" with
  | .ok ep =>
    let cred := Credential.forUpstream ep (.minted ep.origin ⟨"t0k3n", by decide⟩) rfl
    match prepare ep (getRequest) (some cred) with
    | .ok w =>
      let answer := bytesOf (crlf ["HTTP/1.1 200 OK", "Content-Length: 0", "", ""])
      let task ← srv.serveOnce answer
      let live ← Live.send .publicOnly w
      let received ← IO.ofExcept (← IO.wait task)
      checkEq "plain credential: live agrees with scripted" (summary live) (summary (scriptedReply w answer))
      check "plain credential: the server received the rendered bytes, token included"
        (received.data == ((w.draft.render).toOption.getD .empty).data
          && (((String.fromUTF8? received).getD "").splitOn "authorization: Bearer t0k3n").length == 2)
    | .error r => failWith "credential wire" (toString r)
  | .error e => failWith "credential endpoint" e

def liveOnly : CheckM Unit := do
  let srv ← Server.start
  -- The deadline: the peer sends a head and stalls; the caller waits the deadline, not the stall.
  match wireFor s!"http://127.0.0.1:{srv.port}/slow" (getRequest ⟨8192, 8192, 300⟩) with
  | .ok w =>
    let task ← srv.serveOnce (bytesOf "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nab") (stallMs := 2500)
    let t0 ← IO.monoMsNow
    let r ← Live.send .publicOnly w
    let t1 ← IO.monoMsNow
    check "deadline: a stalling peer is a late failure" (summary r == "failed no complete response within 300 ms") (summary r)
    check "deadline: the caller waited about the deadline, not the stall" (t1 - t0 < 2000) s!"{t1 - t0} ms"
    let _ ← IO.wait task
  | .error e => failWith "deadline wire" e
  -- SSRF: a URL a peer chose, naming loopback, is never dialled in production.
  match Endpoint.parse .peer s!"https://127.0.0.1:{srv.port}/x" with
  | .ok e =>
    match prepare e (getRequest) none with
    | .ok w =>
      let r ← Live.send .publicOnly w
      check "ssrf: a peer URL naming 127.0.0.1 is refused before dialling"
        (match r with | .error (.forbidden _) => true | _ => false) (summary r)
    | .error r => failWith "ssrf wire" (toString r)
  | .error e => failWith "ssrf endpoint" (toString e)
  -- `localhost` is dialled through the every-address loopback vet.
  match wireFor s!"http://localhost:{srv.port}/lh" (getRequest) with
  | .ok w =>
    let answer := bytesOf (crlf ["HTTP/1.1 200 OK", "Content-Length: 2", "", "lh"])
    let task ← srv.serveOnce answer
    let r ← Live.send .publicOnly w
    let _ ← IO.wait task
    checkLive "loopback: localhost is dialled, every address vetted" r (summary (scriptedReply w answer))
  | .error e => failWith "localhost wire" e

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--tls-leg", port, idPort] =>
    let st ← suite "tls leg" (tlsLeg port.toNat! idPort.toNat!)
    reportCounts "--tls-leg" st.passed st.failed.size st.failed
  | ["--tls-untrusted", port] =>
    let st ← suite "tls untrusted" (tlsUntrusted port.toNat!)
    reportCounts "--tls-untrusted" st.passed st.failed.size st.failed
  | _ =>
    Check.main "httpclienttest"
      [ ("pure", pureChecks)
      , ("head bound", headBound)
      , ("differential: plaintext leg", differential)
      , ("live only", liveOnly)
      , ("differential: TLS leg", tlsParent) ]
