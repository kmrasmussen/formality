-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.Request`

The differential farm's findings H1, H2, H5 on request heads, and `connectSpec`.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

namespace Rfc9112
open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-! ### The farm's findings H1, H2, H5 (2026-11-19)

The differential farm's `http1` harness against llhttp (the project's
differential-testing package) found three places where this reader departed from RFC 9112
and RFC 9110. Each fix has a general theorem in `Rfc9112`; these are the
instances on the bytes the farm sent, and the CONNECT Spec whose counter is
the reader of before. -/

/-- **The reader of before 2026-11-19, on a CONNECT**: the head read and
framed by its fields alone (RFC 9112 §6.3), with no CONNECT rule — what a
recipient that reads §6.3 without §9.3.6 does. Kept as `connectSpec`'s
counter; the request-line refusal is reported without `parseRequestHeadAt`'s
bare-LF classification, which the CONNECT question does not touch. -/
def parseRequestHeadFramedByFields (b : ByteArray) : Except HeadError RequestHead :=
  match requestLine.run (Cursor.ofByteArray b) with
  | .err e => .error (.parse e)
  | .ok rl rest =>
    match headerBlockAux maxHeaders #[] rest with
    | .error e => .error e
    | .ok (hs, rest') =>
      match framing hs with
      | .error fe => .error (.framing fe)
      | .ok f =>
        if rl.minor == 0 && f == .chunked then .error .http10TransferEncoding
        else .ok { line := rl, headers := hs, body := f, bodyStart := rest'.pos }

/-- A CONNECT carrying one octet of `Content-Length` content: the farm's
`request:end-offset:connect` shape. -/
def connectWithLength : ByteArray :=
  "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\nContent-Length: 1\r\n\r\nx".toUTF8

/-- **`parseRequestHead` reads no content after a CONNECT head; the reader
that frames by the fields alone does** — on `connectWithLength` it reads
`x` as the CONNECT's body, where llhttp (RFC 9110 §9.3.6) ends the message at
the head and takes `x` for the tunnel. TheoDD: the regression this pins is
that desync (the farm's H1). -/
def connectSpec : Formality.Spec (ByteArray → Except HeadError RequestHead) where
  prop := ConnectNoContent
  impl := parseRequestHead
  satisfies := parseRequestHead_connectNoContent
  counter := parseRequestHeadFramedByFields
  rejects := fun h => by
    have hv : (match parseRequestHeadFramedByFields connectWithLength with
        | .ok r => bytesEq r.line.method methodConnect && !r.body.noContent
        | .error _ => false) = true := by kernel_decide
    revert hv
    cases hr : parseRequestHeadFramedByFields connectWithLength with
    | error e => simp
    | ok r =>
      intro hv
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
      have := h _ r hr ((bytesEq_iff _ _).mp hv.1)
      rw [hv.2] at this
      cases this

/-- The instance: the CONNECT the farm sent is refused, with its own
constructor; a CONNECT with `Content-Length: 0` (no content) and one with
neither field are read. -/
theorem parseRequestHead_connect_vectors :
    (match parseRequestHead connectWithLength with
      | .error .connectContent => true | _ => false) = true ∧
    (match parseRequestHead
        "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\nTransfer-Encoding: chunked\r\n\r\n".toUTF8 with
      | .error .connectContent => true | _ => false) = true ∧
    (match parseRequestHead
        "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\nContent-Length: 0\r\n\r\n".toUTF8 with
      | .ok r => r.body == .contentLength 0 | _ => false) = true ∧
    (match parseRequestHead
        "CONNECT a.example:443 HTTP/1.1\r\nHost: a.example:443\r\n\r\n".toUTF8 with
      | .ok r => r.body == .none | _ => false) = true := by
  kernel_decide

/-- **rfc9112-2.2-6, the bound: one empty line is ignored, a second is not, and
a bare LF is not an empty line.** The farm's `leading-empty-line` shape (H2),
read; the two refusals are the declared bound (`afterEmptyLine`). -/
theorem parseRequestHead_emptyLine_vectors :
    (match parseRequestHead "\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8 with
      | .ok r => r.bodyStart == 29 | _ => false) = true ∧
    (parseRequestHead "\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8).toOption.isSome = false ∧
    (parseRequestHead "\nGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8).toOption.isSome = false ∧
    (parseRequestHead "\rGET / HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8).toOption.isSome = false := by
  kernel_decide

/-- **rfc9112-3.2: an obs-text octet in the request-target is refused** — the
farm's `obs-text-target` shape (H5): a raw `0xE9` in `origin-form`. The same
target percent-encoded is read. -/
theorem parseRequestHead_obsText_target_refused :
    (parseRequestHead (ByteArray.mk ("GET /caf".toUTF8.data ++ #[0xE9] ++
        " HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8.data))).toOption.isSome = false ∧
    (parseRequestHead "GET /caf%C3%A9 HTTP/1.1\r\nHost: a\r\n\r\n".toUTF8).toOption.isSome = true := by
  kernel_decide

end Rfc9112
