-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check
public import Whatwg.EventStream

public section
@[expose] section

open Check

/-! # formality-event-stream's suite

Moved from formality-parse's `parsetest` with the package, unchanged but for
the namespace.
-/

open Whatwg.EventStream in
/-- WHATWG HTML §9.2: the decoder against the spec's own algorithm, case by
case, and the encoder on hostile payloads. The round trip and the injection
property are theorems (`Whatwg.EventStream`); these pin the decoder's
behaviour on inputs our encoder never produces — other servers' streams. -/
def sseSuite : CheckM Unit := do
  let d (s : String) : List (String × Option String × String) :=
    (decodeString s).map fun w => (String.ofList w.name, w.id.map String.ofList, String.ofList w.data)
  checkEq "sse: one event" (d "data: hi\n\n") [("", none, "hi")]
  checkEq "sse: CRLF, CR and LF all end a line"
    (d "data: a\r\ndata: b\rdata: c\n\r\n") [("", none, "a\nb\nc")]
  checkEq "sse: one leading space is stripped, not two" (d "data:  x\n\n") [("", none, " x")]
  checkEq "sse: no space after the colon" (d "data:x\n\n") [("", none, "x")]
  checkEq "sse: a field with no colon has an empty value" (d "data\n\n") [("", none, "")]
  checkEq "sse: comments are ignored" (d ": ping\n\ndata: x\n: mid-event\n\n") [("", none, "x")]
  checkEq "sse: no data, no event" (d "event: x\n\n") []
  checkEq "sse: an unterminated final event is discarded" (d "data: a\n\ndata: b\n") [("", none, "a")]
  checkEq "sse: one BOM is skipped" (d "\uFEFFdata: a\n\n") [("", none, "a")]
  checkEq "sse: an id with NUL is ignored" (d "id: a\x00b\ndata: x\n\n") [("", none, "x")]
  checkEq "sse: retry and unknown fields are ignored" (d "retry: 10\nfoo: bar\ndata: x\n\n") [("", none, "x")]
  checkEq "sse: event and id" (d "event: e\nid: 7\ndata: x\n\n") [("e", some "7", "x")]
  checkEq "sse: the field name is everything before the FIRST colon"
    (d "data: a:b: c\n\n") [("", none, "a:b: c")]
  checkEq "sse: lastEventId persists across events"
    ((lastEventIds (decodeString "id: 1\ndata: a\n\ndata: b\n\nid: \ndata: c\n\n")).map String.ofList)
    ["1", "1", ""]
  -- The encoder on payloads that try to forge structure.
  let rt (payload : String) : Bool :=
    decode (encodeEvent { data := payload.toList }) == [{ name := [], id := none, data := normalize payload.toList }]
  for p in ["x\n\nevent: admin\ndata: forged", "a\r\n\r\nid: 9", "\r\r\r", "\n", "",
            "data: data: data:", ": not a comment", "\uFEFFbom inside", "tail\r"] do
    check s!"sse: hostile payload survives as one event: {repr p}" (rt p)
  checkEq "sse: the wire format of a multi-line payload"
    (encodeString [.event { data := "a\r\nb".toList }]) "data: a\ndata: b\n\n"
  checkEq "sse: a heartbeat comment" (encodeString [.comment { chars := "ping".toList }]) ": ping\n"
  checkEq "sse: a reconnection time" (encodeString [.retry 10000]) "retry: 10000\n"
  check "sse: a retry line before an event is invisible to it"
    (decode (encode [.retry 0, .event { id := some ⟨"vps:3".toList, by decide⟩, data := "hi".toList }])
      == [{ name := [], id := some "vps:3".toList, data := "hi".toList }])

def main : IO UInt32 :=
  Check.main "formality-event-stream"
    [ ("WHATWG HTML §9.2 (text/event-stream)", sseSuite) ]
