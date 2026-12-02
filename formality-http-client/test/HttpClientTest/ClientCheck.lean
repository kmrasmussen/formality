-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import HttpClient.Live.Http1
import Check

/-!
# `clientcheck` — the HTTP client's response framing, offline

The decisions are theorems in `Http` (`responseFraming_head`,
`responseFraming_noContent`, `frameBody_length`, `frameBody_chunked`,
`finalHead_final`, `parseResponseBytes_framed`, `parseResponseBytes_head`).
These cases run the compiled `parseResponseBytes` on the inputs that motivated
them (RFC 9110 §6, §15.2; RFC 9112 §6.3, §8) — the `#guard` interpreter cannot
reach the parser's compiled code, so they are an executable instead.

A `module`, so that `main` runs only the run-time initializers of its imports:
as a legacy root it ran `KernelDecide`'s `meta` ones too and linked libLean.
The workspace's build graph holds it slim, as it holds formality-tls's rows.
-/

def ok? (m : Rfc9110.Method) (raw : String) (p : Http.RawResponse → Bool) : Bool :=
  match Http.parseResponseBytes m raw.toUTF8 with
  | .ok r => p r
  | .error _ => false

def refused? (m : Rfc9110.Method) (raw : String) : Bool :=
  (Http.parseResponseBytes m raw.toUTF8).toOption.isNone

public def main : IO UInt32 := do
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (ok : Bool) : IO Unit := do
    if ok then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else failed.modify (·.push name); IO.println s!"  FAIL {name}"
  check "100 Continue before the final response is skipped (RFC 9110 §15.2)"
    (ok? .post "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok"
      fun r => r.status == 200 && r.body == "ok".toUTF8)
  check "two interim responses, one with fields, then 204"
    (ok? .get ("HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nlink: </s.css>\r\n\r\n" ++
      "HTTP/1.1 204 No Content\r\n\r\n") fun r => r.status == 204 && r.body.isEmpty)
  check "HEAD: Content-Length ignored, no content (RFC 9112 §6.3 rule 1)"
    (ok? .head "HTTP/1.1 200 OK\r\ncontent-length: 1234\r\n\r\n" fun r => r.status == 200 && r.body.isEmpty)
  check "HEAD: Transfer-Encoding ignored, no content"
    (ok? .head "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n" fun r => r.body.isEmpty)
  check "the same bytes to a GET are a truncated body: an error (RFC 9112 §6.3, §8)"
    (refused? .get "HTTP/1.1 200 OK\r\ncontent-length: 1234\r\n\r\n")
  check "304 with Content-Length has no content"
    (ok? .get "HTTP/1.1 304 Not Modified\r\ncontent-length: 10\r\n\r\n" fun r => r.status == 304 && r.body.isEmpty)
  check "204 with Content-Length has no content, trailing bytes discarded"
    (ok? .delete "HTTP/1.1 204 No Content\r\ncontent-length: 3\r\n\r\nabc" fun r => r.body.isEmpty)
  check "an unrequested 101 is refused"
    (refused? .get "HTTP/1.1 101 Switching Protocols\r\nupgrade: h2c\r\n\r\n")
  check "a truncated chunked body is an error"
    (refused? .get "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nab")
  check "a complete chunked body decodes"
    (ok? .get "HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n"
      fun r => r.body == "ok".toUTF8)
  check "Content-Length: exactly that many octets, the rest ignored"
    (ok? .get "HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nokEXTRA" fun r => r.body == "ok".toUTF8)
  check "no framing field: content runs to close"
    (ok? .get "HTTP/1.1 200 OK\r\n\r\nall of it" fun r => r.body == "all of it".toUTF8)
  let fs ← failed.get
  Check.reportCounts "http-client clientcheck" (← passed.get) fs.size fs
