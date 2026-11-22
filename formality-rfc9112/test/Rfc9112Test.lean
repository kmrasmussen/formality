-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Rfc9112
public import Rfc9112.Chunked

public section

open Parse Check

/-! # formality-rfc9112's suite

Moved from formality-parse's `parsetest` with the package (slice S3 of the
parse split), unchanged but for the namespaces.
-/

def httpSuite : CheckM Unit := do
  let req := "GET /x HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n"
  checkAccepted "http: minimal request" (Rfc9112.parseRequestHead req.toUTF8)
  -- Request smuggling: both framing headers present is rejected, not resolved.
  let smug := "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n"
  checkRejectedFor "http: CL+TE is rejected, not prioritised"
    (Rfc9112.parseMessage smug.toUTF8)
    (fun | .refused (.head (.framing .bothContentLengthAndTransferEncoding)) => true | _ => false)
  -- The differential farm's findings against llhttp, 2026-11-19, on the
  -- streaming path a server runs. H3: the feeder's refusal is a constructor
  -- (`FeedError`), so each check below names the reason, not a message text.
  -- H1: a CONNECT with content is refused (RFC 9110 §9.3.6), not framed.
  checkRejectedFor "http: CONNECT with Content-Length content is refused (H1)"
    (Rfc9112.parseMessage
      "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\nContent-Length: 1\r\n\r\nx".toUTF8)
    (fun | .refused (.head .connectContent) => true | _ => false)
  checkEq "http: CONNECT without content ends at its head (H1)"
    ((Rfc9112.feedAll
      "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\n\r\ntunnel".toUTF8).buf.size) 6
  -- H2: one empty line before the request-line is ignored; a second is not.
  checkAccepted "http: one CRLF before the request-line is ignored (H2)"
    (Rfc9112.parseMessage "\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8)
  checkRejectedFor "http: two CRLFs before the request-line are refused (H2, declared)"
    (Rfc9112.parseMessage "\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8)
    (fun | .refused (.head (.parse _)) => true | _ => false)
  -- H5: an obs-text octet in the request-target is refused.
  checkRejectedFor "http: obs-text in the request-target is refused (H5)"
    (Rfc9112.parseMessage (ByteArray.mk ("GET /caf".toUTF8.data ++ #[0xE9] ++
      " HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8.data)))
    (fun | .refused (.head (.parse _)) => true | _ => false)
  -- The end of input is a constructor too.
  checkRejectedFor "http: a body cut short is a truncation, with its count"
    (Rfc9112.parseMessage "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nab".toUTF8)
    (fun | .closedInBody 3 => true | _ => false)
  -- RFC 9112 §7.1.1: chunk extensions of the grammar are ignored (BWS included,
  -- refused before 2026-11-05); bytes that are not a chunk-ext are refused
  -- (accepted before). Proved in general: `Rfc9112.Chunked`.
  let chunked (ext : String) := Rfc9112.decodeChunked
    s!"5{ext}\r\nhello\r\n0\r\n\r\n".toUTF8
  for ext in [";ext", " ; a = b ;c", ";n=\"q \\\" v\""] do
    checkEq s!"http: chunk-ext {repr ext} ignored"
      ((chunked ext).toOption.map (String.fromUTF8! ·.data)) (some "hello")
  for ext in [";;", ";a=", ";a=\"x", ";a "] do
    checkRejected s!"http: {repr ext} is not a chunk-ext" (chunked ext)


def main : IO UInt32 :=
  Check.main "formality-rfc9112"
    [ ("RFC 9112 (HTTP framing)", httpSuite) ]
