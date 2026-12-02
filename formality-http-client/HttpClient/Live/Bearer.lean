-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Bearer
public import HttpClient.Live.Http1
public import HttpClient.Live.Confidential

public section
@[expose] section

/-!
# `HttpClient.Live.Bearer` — sending a bearer token (RFC 6750 §2.1, §5)

formality-tls's `Bearer` until 2026-11-19; its pure half
(`BearerCore` below) is `HttpClient.Bearer`.

The presentation — `authorizationField`, `BearerRequest`, `presenterSpec` —
is `BearerCore`, which this module re-exports. Here is the one
function the stack sends a bearer token with, `Http.Bearer.send`, over a
`Tls.Confidential` connector, and the token-free requests beside it.
-/

namespace Http

open AuthHeaders.Authorization

/-! ## Sending -/

namespace Bearer

/-- **Present `t` with `r` to `host:port`, over `c`.** The one function the
stack sends a bearer token with. The request is rendered before anything is
dialled (`exchangeOn`), the connection is `Tls.connectConfidential c` — verifying
TLS, or loopback addresses only, with no fallback (`Tls.fallbackSpec`) — and
the bytes are `(r.present t).render`: `withToken_wire` for a token, no
`Authorization` at all without one (`withoutToken_credentials`). -/
def send (c : Tls.Confidential) (host : String) (port : UInt16) (r : BearerRequest)
    (t : Option BearerToken) : IO (Except HttpError Response) := do
  match authorityFor c.toTransport host port with
  | .error e => pure (.error (.refused e))
  | .ok a =>
    match ← exchangeOn (Tls.connectConfidential c host port) a (r.present t) with
    | .error e => pure (.error e)
    | .ok e => pure e.response.text

/-- `send` is `exchangeOn` over the confidential connector, with the
presentation `present` — stated, so a `send` that dialled another connector or
sent another request changes this equation. -/
theorem send_eq (c : Tls.Confidential) (host : String) (port : UInt16) (r : BearerRequest)
    (t : Option BearerToken) :
    send c host port r t = (do
      match authorityFor c.toTransport host port with
      | .error e => pure (.error (.refused e))
      | .ok a =>
        match ← exchangeOn (Tls.connectConfidential c host port) a (r.present t) with
        | .error e => pure (.error e)
        | .ok e => pure e.response.text) := rfl

/-- A request that carries no token, over a confidential transport — the MCP
client's metadata, registration and token requests (RFC 6750 §5.2: "the
exchanges between the client and the authorization server … MUST" be
confidential), sent the way `requestVia` sends over a `Tls.Transport`. -/
def requestVia (c : Tls.Confidential) (host : String) (port : UInt16)
    (method : Rfc9110.Method) (target : String) (headers : List (String × String))
    (body : Option ByteArray) : IO (Except HttpError Response) := do
  let built : Except Refusal (Std.Http.Header.Value × Request) := do
    let a ← authorityFor c.toTransport host port
    let r ← Request.ofStrings method target headers body
    pure (a, r.withDefaults)
  match built with
  | .error e => pure (.error (.refused e))
  | .ok (a, r) =>
    match ← exchangeOn (Tls.connectConfidential c host port) a r with
    | .error e => pure (.error e)
    | .ok e => pure e.response.text

/-- A request that carries no token, to a URL chosen by `p`
(`Tls.connectVetted`): the operator's dialled as `requestVia` dials, a peer's
only to addresses its policy admits (`Tls.vettedSpec`). The MCP client's
metadata, registration and token requests go to URLs an MCP server's documents
name, so they are `.peer`. -/
def requestFrom (p : Tls.Provenance) (c : Tls.Confidential) (host : String) (port : UInt16)
    (method : Rfc9110.Method) (target : String) (headers : List (String × String))
    (body : Option ByteArray) : IO (Except HttpError Response) := do
  let built : Except Refusal (Std.Http.Header.Value × Request) := do
    let a ← authorityFor c.toTransport host port
    let r ← Request.ofStrings method target headers body
    pure (a, r.withDefaults)
  match built with
  | .error e => pure (.error (.refused e))
  | .ok (a, r) =>
    match ← exchangeOn (Tls.connectVetted p c host port) a r with
    | .error e => pure (.error e)
    | .ok e => pure e.response.text

/-- **The operator's request is `requestVia`'s**: provenance changes only
where a peer's request may go. -/
theorem requestFrom_operator (c : Tls.Confidential) (host : String) (port : UInt16)
    (method : Rfc9110.Method) (target : String) (headers : List (String × String))
    (body : Option ByteArray) :
    requestFrom .operator c host port method target headers body =
      requestVia c host port method target headers body := rfl

/-- `GET` over a confidential transport. -/
def getVia (c : Tls.Confidential) (host path : String) (port : UInt16) :
    IO (Except HttpError Response) :=
  requestVia c host port .get path [] none

/-- `POST` over a confidential transport. -/
def postVia (c : Tls.Confidential) (host path body contentType : String)
    (extraHeaders : Array (String × String)) (port : UInt16) : IO (Except HttpError Response) :=
  requestVia c host port .post path (("content-type", contentType) :: extraHeaders.toList)
    (some body.toUTF8)

end Bearer

end Http
