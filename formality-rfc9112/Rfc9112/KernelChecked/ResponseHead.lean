-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.ResponseHead`

Response status-line and head vectors, obs-text opacity, and `unfoldSpec`.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

namespace Rfc9112
open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-- An instance: `X: a<SOH>b` makes the whole head refused, not a value with the
control character kept, dropped or replaced. -/
theorem parseResponseHead_soh_refused :
    (parseResponseHead "HTTP/1.1 200 OK\r\nX: a\x01b\r\n\r\n".toUTF8).toOption.isSome = false := by
  decide +kernel

/-! ### obs-text is opaque (RFC 9110 §5.5)

"A recipient SHOULD treat other allowed octets in field content (i.e.,
obs-text) as opaque data" (rfc9110-5.5-3). A value is a `ByteArray`, never
decoded: `parseResponseHead_wire` returns every value of the grammar's shape
byte for byte, and `ValueOk` admits every octet `≥ 0x80` (`isFieldVChar`).
This is the instance: an ISO-8859-1 `é` and a lone UTF-8 continuation octet
come back as the octets sent, not as text, not replaced, not refused. -/
theorem parseResponseHead_obsText :
    ((parseResponseHead (ByteArray.mk ("HTTP/1.1 200 OK\r\nX: a".toUTF8.data ++ #[0xE9, 0x80] ++
        "b\r\nContent-Length: 0\r\n\r\n".toUTF8.data))).toOption.map
      (fun r => r.headers.toList.map (fun x => x.value.data.toList)))
      = some [[97, 0xE9, 0x80, 98], [48]] := by
  kernel_decide

/-- **rfc9110-6.2-6, on the wire: a response whose status-line says
`HTTP/1.2` is read as an HTTP/1.1 response** — not refused. -/
theorem parseResponseHead_http12 :
    ((parseResponseHead "HTTP/1.2 200 OK\r\nContent-Length: 0\r\n\r\n".toUTF8).toOption.map
      (fun r => (r.line.major, r.line.minor, r.line.status))) = some (1, 1, 200) := by
  decide +kernel

/-- **rfc9110-6.2-6, request side: an `HTTP/1.2` request is read as an
HTTP/1.1 request**, so whatever answers it answers a 1.1 request. -/
theorem parseRequestHead_http12 :
    ((parseRequestHead "GET / HTTP/1.2\r\nHost: a\r\n\r\n".toUTF8).toOption.map
      (fun r => (r.line.major, r.line.minor))) = some (1, 1) := by
  decide +kernel

/-- `HTTP/1.0` is still 1.0: the HTTP/1.0 rules (rfc9112-6.1-14) still apply to it. -/
theorem parseResponseHead_http10 :
    ((parseResponseHead "HTTP/1.0 200 OK\r\n\r\n".toUTF8).toOption.map
      (fun r => (r.line.major, r.line.minor))) = some (1, 0) := by
  decide +kernel

/-- Two minor digits are not the grammar (`DIGIT "." DIGIT`): refused, never
read as 1.1 followed by a stray `0`. -/
theorem statusLine_two_digit_minor_refused :
    (parseResponseHead "HTTP/1.10 200 OK\r\n\r\n".toUTF8).toOption.isSome = false := by
  decide +kernel

/-- Another major version is not HTTP/1.x framing: refused. -/
theorem statusLine_major_two_refused :
    (parseResponseHead "HTTP/2.0 200 OK\r\n\r\n".toUTF8).toOption.isSome = false := by
  decide +kernel

/-- **`parseResponseHead` reads a folded head; the reader before 2026-11-11
does not.** The counter is the reader without the replacement — the head
parser on the octets as received — which refused every head carrying an
obs-fold (`HeadError.obsFold`), against RFC 9112 §5.2's MUST. TheoDD: the
regression this pins is that refusal (rfc9112-5.2-4). -/
def unfoldSpec : Formality.Spec (ByteArray → Except HeadError ResponseHead) where
  prop := ReadsFolded
  impl := parseResponseHead
  satisfies := parseResponseHead_readsFolded
  counter := fun b => parseResponseHeadAt (Cursor.ofByteArray b)
  rejects := fun h => by
    have hok := h 50 48 48 (by decide) (by decide) (by decide) "OK".toUTF8 (by decide)
      foldedExample foldedExample_wf (by decide) .none
      (Framing.ok_of_toOption (by kernel_decide)) ByteArray.empty
    dsimp only at hok
    have hc : (parseResponseHeadAt (Cursor.ofByteArray (statusLineBytes 50 48 48 "OK".toUTF8 ++
        (Unfold.foldedFieldsBytes foldedExample ++ crlfB) ++ ByteArray.empty))).toOption.isSome
        = false := by kernel_decide
    rw [hok] at hc
    simp [Except.toOption] at hc

end Rfc9112
