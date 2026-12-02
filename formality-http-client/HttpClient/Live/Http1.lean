-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
  HttpClient.Live.Http1 -- sending HTTP/1.1 over a `Tls.Transport`.
  formality-tls's `Http` until 2026-11-19; `HttpCore` below
  is `HttpClient.Http1`.

  The framing — the response reader, the one request builder, `session` and
  every spec about them — is `HttpCore`, which this module re-exports.
  What is here dials: the wire of a `Tls.Conn`, the one
  sending path (`exchangeOn`, the one mint of `Received`), and the verbs
  over a transport or a policy.
-/
public import HttpClient.Http1
public import Tls.Transport

public section
@[expose] section

namespace Http

open Rfc9112 (Field)

/-- The wire of a `Tls.Conn`, its errors as `HttpError.tls`. -/
def connWire (host : String) : Wire IO HttpError (Tls.Conn host) where
  write c b := (·.mapError .tls) <$> c.write b
  readAll c := (·.mapError .tls) <$> c.readAll
  close c := c.close

/-- **A response, and the connection to `host` it was read from.** Minted
only by `exchangeOn` (`#mints`, pinned in `PolicyAudit`), from what `session`
returned: the connection `connect` opened, and what was read over it
(`sessionSpec`). -/
structure Received (host : String) where
  private mk ::
  /-- The connection the response was read over — closed by now; held as
  evidence, never to read again. -/
  over : Tls.Conn host
  response : RawResponse

/-- **The peer this response came from is authenticated for `host`.** -/
def Received.Authenticated {host : String} (e : Received host) : Prop :=
  e.over.Authenticates

/-- Send one built request over a connection `connect` opens, and read the
whole response, as bytes, with the connection it came over. The request is
rendered **before** anything is dialled, so a refusal never opens a socket.
The one sending path: `exchange` (over a `Tls.Transport`) and
`Http.Bearer.send` (over a `Tls.Confidential`) are this function with their
connector. The one mint of `Received`. -/
@[no_expose] def exchangeOn {host : String} (connect : IO (Except Tls.TlsError (Tls.Conn host)))
    (authority : Std.Http.Header.Value) (r : Request) : IO (Except HttpError (Received host)) :=
  match r.render authority with
  | .error e => pure (.error (.refused e))
  | .ok bytes =>
    (·.map fun cr => Received.mk cr.1 cr.2) <$>
      session (connWire host) ((·.mapError .tls) <$> connect) bytes (parseResponseBytes r.method)

/-- `exchangeOn` is `session` over the connector, minting what it reports.
Private: it names the private constructor. `by rfl`, not `:= rfl` — a
term-mode `rfl` is checked at the exported level, where `exchangeOn`'s body is
not visible. -/
private theorem exchangeOn_eq {host : String} (connect : IO (Except Tls.TlsError (Tls.Conn host)))
    (authority : Std.Http.Header.Value) (r : Request) :
    exchangeOn connect authority r =
      match r.render authority with
      | .error e => pure (.error (.refused e))
      | .ok bytes =>
        (·.map fun cr => Received.mk cr.1 cr.2) <$>
          session (connWire host) ((·.mapError .tls) <$> connect) bytes
            (parseResponseBytes r.method) := by
  rfl

/-- **The response is reported with the connection `connect` returned**:
whatever `connect`'s successes satisfy, every `Received`'s `over` does. -/
theorem exchangeOn_over {host : String} {connect : IO (Except Tls.TlsError (Tls.Conn host))}
    {Q : Tls.Conn host → Prop} (h : Formality.Yields Q connect)
    (authority : Std.Http.Header.Value) (r : Request) :
    Formality.Yields (fun e : Received host => Q e.over) (exchangeOn connect authority r) := by
  rw [exchangeOn_eq]
  cases r.render authority with
  | error e => exact .error _
  | ok bytes =>
    have hc : Formality.Yields Q ((·.mapError .tls) <$> connect : IO (Except HttpError _)) :=
      .mapOk connect h _ fun res hres c hcr => by
        cases res with
        | error e => cases hcr
        | ok c' => cases hcr; exact hres _ rfl
    exact .mapOk _ (session_yields (connWire host) hc bytes _) _ fun res hres e he => by
      cases res with
      | error _ => cases he
      | ok cr => cases he; exact hres _ rfl

/-- Send one built request over `transport` and read the whole response, as
bytes, with the connection it came over. `host`/`port` are where the TCP
connection goes; `authority` is the `Host` field. They are separate because a
signed request (SigV4) covers the authority INCLUDING a non-default port,
while the connection needs the host and port apart. -/
def exchange (transport : Tls.Transport) (host : String) (port : UInt16)
    (authority : Std.Http.Header.Value) (r : Request) : IO (Except HttpError (Received host)) :=
  exchangeOn (Tls.connectVia transport host port) authority r

/-- **RFC 9110 §4.3.4, of the request: under a verifying transport, every
response `exchange` returns came over a connection whose peer is
authenticated for `host`** — a TLS connection whose certificate was checked
against `host`'s reference identity (`Tls.Authenticates`), relative to
`Tls.opensslVerifiesPeer`. The connector's half is
`Tls.connectVia_verifying_authenticates`; that the response is reported with
the connection it was read from is `exchangeOn_over` (and, for which
connection, `sessionSpec`). -/
theorem exchange_authenticated (host : String) (port : UInt16)
    (authority : Std.Http.Header.Value) (r : Request) :
    Formality.Yields Received.Authenticated
      (exchange (.tls .verifying) host port authority r) :=
  exchangeOn_over (Tls.connectVia_verifying_authenticates host port) authority r


/-- A request from strings, with the default `User-Agent`/`Accept`, addressed
to `host:port`'s own authority, read as text. What `getVia`/`postVia` are. -/
def requestVia (transport : Tls.Transport) (host : String) (port : UInt16)
    (method : Rfc9110.Method) (target : String) (headers : List (String × String))
    (body : Option ByteArray) : IO (Except HttpError Response) := do
  let built : Except Refusal (Std.Http.Header.Value × Request) := do
    let a ← authorityFor transport host port
    let r ← Request.ofStrings method target headers body
    pure (a, r.withDefaults)
  match built with
  | .error e => pure (.error (.refused e))
  | .ok (a, r) =>
    match ← exchange transport host port a r with
    | .error e => pure (.error e)
    | .ok e => pure e.response.text

/-! ## Requests over an explicit transport

The `*Via` functions below take a `Tls.Transport` — whether there is a handshake
at all — where the `*With` functions take only a `Tls.Policy`, which chooses
whether the peer is verified and always handshakes.

**None of them gives `transport` a default value, and that is deliberate.**
A defaulted transport is the one change that would reintroduce the defect this
closes: a caller who means plaintext and forgets the argument gets a TLS
handshake against a plaintext server, which (measured — see `Transport.lean`)
stalls for the whole socket timeout against a server that waits silently, and
returned nothing at all before that timeout existed. A stall is the failure mode
that reads as "the backend is down" rather than "wrong scheme", and it is why
this gap cost a day and a container.

Making the argument REQUIRED moves that failure from run time to compile time:
you cannot call `getVia` without saying which transport you mean. That is the
only part of the wrong-transport problem a type can catch, because at run time a
ClientHello meeting a silent peer is indistinguishable from a slow server.

The `*With` and plain functions are `*Via` specialised to `.tls` — by
definition now, and `getWith_is_getVia_tls` below says so. -/

/-- A GET over an explicit transport. `transport` is required: see above. -/
def getVia (transport : Tls.Transport) (host : String) (path : String)
    (port : UInt16) : IO (Except HttpError Response) :=
  requestVia transport host port .get path [] none

/-- A GET with an `Authorization` header, over an explicit transport. -/
def getWithAuthVia (transport : Tls.Transport) (host : String) (path : String)
    (authorization : String) (port : UInt16) : IO (Except HttpError Response) :=
  requestVia transport host port .get path [("authorization", authorization)] none

/-- A POST over an explicit transport. `Content-Length` is the UTF-8 byte count
of `body` — computed by the builder; it cannot be passed in `extraHeaders`,
which refuses every `reservedNames` field. -/
def postVia (transport : Tls.Transport) (host : String) (path : String) (body : String)
    (contentType : String := "application/x-www-form-urlencoded")
    (extraHeaders : Array (String × String) := #[])
    (port : UInt16) : IO (Except HttpError Response) :=
  requestVia transport host port .post path
    (("content-type", contentType) :: extraHeaders.toList) (some body.toUTF8)

/-! ### A request with any method, any headers and a BYTE body

What an S3 client needs and the functions above do not give: `PUT` and
`DELETE`, signed headers, a binary body, and a binary response. No default
`User-Agent`/`Accept` is added: a signed request sends exactly what it signed. -/

/-- Send one request with a byte body over `transport`; read the whole response
as bytes. `transport` is required, for the reason the module note gives.

`authority` is the `Host` field and `host`/`port` the connection — see
`exchange`. A bodiless method (`GET`, `HEAD`, `DELETE`, …) with an empty body
sends no `Content-Length` (RFC 9110 §8.6); with a non-empty one it is refused
(`Refusal.content`: `Request` cannot hold it, RFC 9110 §9.3). A method that
takes content sends one, `0` included. The `User-Agent` is
`UserAgent.formalityTls` unless `userAgent` names another — sent unsigned
beside a SigV4 signature, which covers only the headers it lists.

Returns the bare `RawResponse`: the `Received` evidence is dropped here, to
keep this string-taking API's existing callers unchanged — they were written
against the transport's own verbs and never had the evidence. A caller that
wants it uses `exchange`. -/
def exchangeVia (transport : Tls.Transport) (host : String) (port : UInt16)
    (authority method target : String) (headers : Array (String × String)) (body : ByteArray)
    (userAgent : UserAgent := .formalityTls)
    : IO (Except HttpError RawResponse) := do
  let built : Except Refusal (Std.Http.Header.Value × Request) := do
    let a ← match Field.value? authority with
      | some v => pure v
      | none => throw (.authority authority)
    let m ← match Rfc9110.Method.parse? method with
      | some m => pure m
      | none => throw (.method method)
    let b := if body.isEmpty && !m.allowsRequestBody then none else some body
    let r ← Request.ofStrings m target headers.toList b userAgent
    pure (a, r)
  match built with
  | .error e => pure (.error (.refused e))
  | .ok (a, r) => (·.map (·.response)) <$> exchange transport host port a r


/--
  A single verified HTTPS GET.

  `Connection: close` so the server ends the body by closing the stream,
  which is the simplest correct framing and the one `Tls.readAll` matches.
-/
def getWith (policy : Tls.Policy) (host : String) (path : String)
    (port : UInt16 := 443) : IO (Except HttpError Response) :=
  getVia (.tls policy) host path port

/-- The docstring above `getVia` has long said the `*With` functions are the
`*Via` ones at `.tls`; until 2026-10-20 nothing checked it, and each `*With`
inlined its own request string. Now it is true by definition, and stated. -/
theorem getWith_is_getVia_tls (policy : Tls.Policy) (host path : String) (port : UInt16) :
    getWith policy host path port = getVia (.tls policy) host path port := rfl

/-- A verified HTTPS GET. `getWith` under the default (verifying) policy. -/
def get (host : String) (path : String) (port : UInt16 := 443)
    : IO (Except HttpError Response) :=
  getWith Tls.Policy.default host path port

/-- A POST with an explicit content type, extra headers, and a body.

Needed for the OAuth token endpoint, which takes
`application/x-www-form-urlencoded` and may require an `Authorization: Basic`
header for `client_secret_basic`.

`Content-Length` is computed by the builder from the body's **UTF-8 byte
count**, not its character count, and cannot be supplied in `extraHeaders`. -/
def postWith (policy : Tls.Policy) (host : String) (path : String) (body : String)
    (contentType : String := "application/x-www-form-urlencoded")
    (extraHeaders : Array (String × String) := #[])
    (port : UInt16 := 443)
    : IO (Except HttpError Response) :=
  postVia (.tls policy) host path body contentType extraHeaders port

theorem postWith_is_postVia_tls (policy : Tls.Policy) (host path body ct : String)
    (extra : Array (String × String)) (port : UInt16) :
    postWith policy host path body ct extra port = postVia (.tls policy) host path body ct extra port :=
  rfl

/-- A verified HTTPS POST. `postWith` under the default (verifying) policy. -/
def post (host : String) (path : String) (body : String)
    (contentType : String := "application/x-www-form-urlencoded")
    (extraHeaders : Array (String × String) := #[])
    (port : UInt16 := 443)
    : IO (Except HttpError Response) :=
  postWith Tls.Policy.default host path body contentType extraHeaders port

/-- A GET carrying an `Authorization` header — the UserInfo endpoint with
`Authorization: Bearer <access_token>` (OIDC Core §5.3.1). -/
def getWithAuthWith (policy : Tls.Policy) (host : String) (path : String)
    (authorization : String)
    (port : UInt16 := 443) : IO (Except HttpError Response) :=
  getWithAuthVia (.tls policy) host path authorization port

/-! ## No certificate-verification-free variants

Until 2026-11-09 this section held `selfSignedTestProvider`, `postInsecure`
and `getInsecure`: an insecure policy built inside this library, so any
importer of `Http` could skip verification by typing `Insecure`. None had a
caller. They are gone with rfc9110-4.3.4-7's decision (the insecure setting is
test-only by type): an unverified request now needs a `Tls.Waiver`, which only
`Tls.Testing` mints — `getWith (Tls.Testing.insecure "…")` in a test. -/

/-- A verified GET with an `Authorization` header. `getWithAuthWith` under the
default (verifying) policy. -/
def getWithAuth (host : String) (path : String) (authorization : String)
    (port : UInt16 := 443) : IO (Except HttpError Response) :=
  getWithAuthWith Tls.Policy.default host path authorization port




end Http
