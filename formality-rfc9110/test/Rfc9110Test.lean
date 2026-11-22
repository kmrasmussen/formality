-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Rfc9110
public import Rfc9110.MediaType
public import Rfc9110.Date

public section

open Check

/-! # formality-rfc9110's suite

Moved from formality-parse's `parsetest` with the package, unchanged but for
the namespaces.
-/

def semanticsSuite : CheckM Unit := do
  -- RFC 9110 semantics. Most of this module's content is theorems; these cover
  -- the parse/render surface, where a statement about all inputs is not the
  -- shape of the claim.
  check "http: GET parses" (Rfc9110.Method.parse? "GET" == some Rfc9110.Method.get)
  check "http: lowercase method rejected (§9.1 is case-sensitive)"
    (Rfc9110.Method.parse? "get").isNone
  check "http: unknown method rejected" (Rfc9110.Method.parse? "BREW").isNone
  check "http: 200 is successful" (Rfc9110.classify 200 == some Rfc9110.StatusClass.successful)
  check "http: 404 is client error" (Rfc9110.classify 404 == some Rfc9110.StatusClass.clientError)
  check "http: 99 is not a status" (Rfc9110.classify 99).isNone
  check "http: 600 is not a status" (Rfc9110.classify 600).isNone
  check "http: 204 carries no body" (!Rfc9110.allowsResponseBody 204)
  check "http: 304 carries no body" (!Rfc9110.allowsResponseBody 304)
  check "http: 200 may carry a body" (Rfc9110.allowsResponseBody 200)
  check "http: 303 rewrites the method" (Rfc9110.preservesMethod 303 == some false)
  check "http: 307 preserves the method" (Rfc9110.preservesMethod 307 == some true)
  check "http: 302 is undefined, not assumed" (Rfc9110.preservesMethod 302).isNone
  check "http: 304 is not a redirect" (!Rfc9110.isRedirect 304)

open Rfc9110 in
/-- The received-media-type reader, run compiled. The theorems in
`Rfc9110.MediaType` are checked by the kernel's evaluator; this runs the
same vectors through the code a server executes (the `Char` match of
`lowerAscii`, the `String` boundary), plus inputs that are not literals the
kernel would be asked about. -/
def mediaTypeSuite : CheckM Unit := do
  let es := MediaType.eventStream
  check "media type: text/event-stream names the event stream" (es.isNamedBy "text/event-stream")
  check "media type: with parameters" (es.isNamedBy "text/event-stream; charset=utf-8")
  check "media type: case-insensitive (§8.3.1)" (es.isNamedBy "Text/Event-Stream")
  check "media type: text/event-streamx is another type" (!es.isNamedBy "text/event-streamx")
  check "media type: an unparsable field names nothing" (!es.isNamedBy "text/event-stream x")
  check "media type: application/json" (MediaType.json.isNamedBy "application/json")
  check "media type: text/javascript is not application/javascript"
    (!MediaType.javascript.isNamedBy "application/javascript")
  check "media type: trailing whitespace refused" (MediaType.parse? "text/html ").isNone
  check "media type: leading whitespace refused" (MediaType.parse? " text/html").isNone
  check "media type: OWS before ';' accepted" (MediaType.parse? "text/html ; charset=utf-8").isSome
  check "media type: whitespace around '=' refused"
    (MediaType.parse? "text/html; charset= utf-8").isNone
  check "media type: duplicate parameter refused (RFC 6838 §4.3)"
    (MediaType.parse? "text/plain; charset=utf-8; CHARSET=utf-8").isNone
  check "media type: a combined list is not a media type (§8.3)"
    (MediaType.parse? "text/html, text/plain").isNone
  check "media type: empty subtype refused" (MediaType.parse? "text/").isNone
  check "media type: no slash refused" (MediaType.parse? "text").isNone
  check "media type: charset folded (§8.3.2)"
    ((MediaType.parse? "text/html;charset=\"UTF-8\"").bind (·.charset?) == some "utf-8")
  check "media type: quoted-pair unescaped (§5.6.4)"
    ((MediaType.parse? "text/plain; a=\"x\\\"y\"").map (·.params) == some [("a".toList, "x\"y".toList)])
  check "media type: obs-text (non-ASCII) in a quoted-string" (MediaType.parse? "text/plain; a=\"é\"").isSome
  check "media type: non-ASCII outside quotes refused" (MediaType.parse? "text/plaín").isNone
  check "media type: render is canonical"
    ((MediaType.parse? "Text/Plain;A=\"b c\";x=Y").map (·.render) == some "text/plain; a=\"b c\"; x=Y")
  check "media type: render reads back"
    (((MediaType.parse? "text/plain; a=\"q\\\"\\\\\"").map (·.render)).bind MediaType.parse?
      == MediaType.parse? "text/plain; a=\"q\\\"\\\\\"")
  check "media type: the prefix check this replaces gets both wrong"
    (MediaType.prefixEventStream "text/event-streamx" && !MediaType.prefixEventStream "Text/Event-Stream")

open Rfc9110 in
/-- HTTP-date's two readings, run compiled (the theorems in `Rfc9110.Date` are
checked by the kernel's evaluator). F1's vectors, from now = 2026-11-09. -/
def dateSuite : CheckM Unit := do
  let now := HttpDate.example2026
  let epoch := "Thursday, 01-Jan-70 00:00:00 GMT"
  check "date: F1 epoch is refused by the default (2070-01-01 is a Wednesday)"
    (HttpDate.parse now epoch).isNone
  check "date: F1 epoch is read by the RFC reading, as 2070 with Thursday kept as data"
    ((HttpDate.parseUnrefined now epoch).map (fun u => (u.date.year, u.dayName)) == some (2070, Weekday.thu))
  check "date: the right day-name for 2070 is read by both"
    ((HttpDate.parse now "Wednesday, 01-Jan-70 00:00:00 GMT").map (·.year) == some 2070)
  check "date: Saturday, 06-Nov-15 (right for 1915) refused by default, 2015 unrefined"
    ((HttpDate.parse now "Saturday, 06-Nov-15 00:00:00 GMT").isNone
      && ((HttpDate.parseUnrefined now "Saturday, 06-Nov-15 00:00:00 GMT").map (·.date.year) == some 2015))
  check "date: wrong IMF day-name refused by default, kept by unrefined"
    ((HttpDate.parse now "Mon, 06 Nov 1994 08:49:37 GMT").isNone
      && (HttpDate.parseUnrefined now "Mon, 06 Nov 1994 08:49:37 GMT").isSome)
  check "date: the RFC's three spellings agree"
    (["Sun, 06 Nov 1994 08:49:37 GMT", "Sunday, 06-Nov-94 08:49:37 GMT", "Sun Nov  6 08:49:37 1994"].all
      fun s => (HttpDate.parse now s).map toString == some "Sun, 06 Nov 1994 08:49:37 GMT")
  check "date: an impossible day is refused by both readings"
    ((HttpDate.parseUnrefined now "Thu, 31 Feb 1994 08:49:37 GMT").isNone)

def main : IO UInt32 :=
  Check.main "formality-rfc9110"
    [ ("RFC 9110 (HTTP semantics)", semanticsSuite)
    , ("RFC 9110 §8.3.1 (received media types)", mediaTypeSuite)
    , ("RFC 9110 §5.6.7 (HTTP-date, two readings)", dateSuite) ]
