-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# RFC 9112, evaluated by the kernel — on the parsers that run

Every theorem here is a closed fact about this package's **real** readers
(`parseResponseHead`, `parseRequestHead`, `decodeChunked`, and the old readers
the `Formality.Spec`s keep as counters), checked by the kernel's evaluator
(`decide +kernel` / `kernel_decide`): no `native_decide`, no compiler trust.

**Plain, not a `module`**, and that is the whole reason this file exists.
Evaluating a parser in the kernel needs the body of
every `Parse.Core` combinator it is built from, and those bodies are not
exported: formality-parse exposes interface, and its combinators are reached
through `Parse.Laws`, not unfolded. The same holds of this package's own
readers: their bodies are hidden, and what they read is stated in their laws.
A module cannot evaluate a body it cannot see; a plain file imports
every body. Every *general* theorem of the package — the ones quantified over
inputs — is proved in the modules from the laws; only these closed vectors,
and the two Specs whose `rejects` is a closed evaluation of the counter, need
the bodies. Same names and namespaces as before the move. `Rfc9112.All`, the
census root, imports this file, so the library builds it and the census
counts it. formality-rfc8259's `Rfc8259/KernelChecked.lean` and formality-url's
`Url/QueryKernel.lean` are the same arrangement.

What would let these return to the modules: either a proof of each from the
laws (a symbolic run over a concrete input — possible, and long), or a
deep-embedded parser whose interpreter is exposed. Proposed, not done.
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

/-- **rfc9110-5.4-2, the option to discard or truncate declined: a head with
more field lines than the client processes is refused whole.** One field line
past `maxHeaders` and the response is an error (`HeadError.tooManyHeaders`),
never the first hundred fields with the rest dropped. Together with
`parseResponseHead_wire` — every field of a head within the bound is returned,
whole, whatever its length — no field line is ever discarded or cut short. -/
theorem parseResponseHead_too_many_refused :
    (parseResponseHead (statusLineBytes 50 48 48 ByteArray.empty ++
      ⟨(List.replicate (maxHeaders + 1) "a: b\r\n".toUTF8.data.toList).flatten.toArray⟩ ++ crlfB)).toOption.isSome
      = false := by
  decide +kernel

/-- …and a head of exactly `maxHeaders` field lines is read. -/
theorem parseResponseHead_max_read :
    (parseResponseHead (statusLineBytes 50 48 48 ByteArray.empty ++
      ⟨(List.replicate maxHeaders "a: b\r\n".toUTF8.data.toList).flatten.toArray⟩ ++ crlfB)).toOption.isSome
      = true := by
  decide +kernel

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

namespace Rfc9112.Chunked
open Parse Parse.Parser Rfc9112
open Rfc9110 (isTChar isFieldVChar)

/-- **`decodeChunked` reads every size of the grammar; the canonical-only
decoder does not** — it refuses `05\r\nhello\r\n0\r\n\r\n`, a body a
conforming server may send. TheoDD: the regression this pins is the refusal of
`1*HEXDIG` sizes with a leading zero, and of a last chunk `000`
(rfc9112-6.1-1 and rfc9112-7.1-2, client side). -/
def sizesSpec : Formality.Spec (ByteArray → Except ChunkError ChunkedBody) where
  prop := DecodesGrammar
  impl := decodeChunked
  satisfies := decodeChunked_decodesGrammar
  counter := decodeChunkedCanonical
  rejects := fun h => by
    have hok := h [leadingZeroChunk] zeroB zeroB_run [] crlfB #[] trailerReads_crlf
      (by intro ch hch; rw [List.mem_singleton.mp hch]; exact leadingZeroChunk_wf) (by simp)
      (by decide) (by kernel_decide)
    have hc : (decodeChunkedCanonical (bodyWireZ [leadingZeroChunk] zeroB [] crlfB)).toOption.isSome
        = false := by kernel_decide
    rw [hok] at hc
    simp [Except.toOption] at hc

/-- A last chunk `000` is read as the last chunk, by the decoder; the
canonical-only decoder refused it. -/
theorem decodeChunked_last_zeros :
    (match decodeChunked "5\r\nhello\r\n000\r\n\r\n".toUTF8 with
      | .ok b => bytesEq b.data "hello".toUTF8
      | .error _ => false) = true ∧
    (decodeChunkedCanonical "5\r\nhello\r\n000\r\n\r\n".toUTF8).toOption.isSome = false := by
  kernel_decide

/-- A size with more significant digits than `maxChunkSize` has is refused as
too large, however many leading zeros precede the digits; leading zeros alone
are free. -/
theorem decodeChunked_digit_bound :
    (match decodeChunked "123456789\r\nhello\r\n0\r\n\r\n".toUTF8 with
      | .error (.chunkTooLarge _ _) => true | _ => false) = true ∧
    (match decodeChunked "00000000000000000000000000000005\r\nhello\r\n0\r\n\r\n".toUTF8 with
      | .ok b => bytesEq b.data "hello".toUTF8
      | .error _ => false) = true := by
  kernel_decide

end Rfc9112.Chunked

namespace Rfc9112.Trailers
open Parse Rfc9112 Rfc9112.Chunked

/-! ## Examples, kernel-checked -/

/-- One data chunk, one trailer field: the field comes back, name lowercased. -/
theorem decodeChunked_one_trailer :
    (match decodeChunked "5\r\nhello\r\n0\r\nX-Checksum: abc\r\n\r\n".toUTF8 with
      | .ok b => bytesEq b.data "hello".toUTF8 && b.trailers.size == 1 &&
          bytesEq b.trailers[0]!.name "x-checksum".toUTF8 &&
          bytesEq b.trailers[0]!.value "abc".toUTF8
      | .error _ => false) = true := by
  kernel_decide

/-- A forbidden name in the trailer section is refused, not merged or dropped. -/
theorem decodeChunked_forbidden_trailer :
    (match decodeChunked "5\r\nhello\r\n0\r\nContent-Length: 9\r\n\r\n".toUTF8 with
      | .error .forbiddenTrailer => true | _ => false) = true := by
  kernel_decide

end Rfc9112.Trailers

namespace Rfc9112.Framing
open Parse Rfc9112

/-! ## `Rfc9112.Framing`'s Specs

Each `rejects` runs `framing` (through its counter) on a literal field block,
so it needs `framing`'s body: they moved here from `Rfc9112/Framing.lean`,
names unchanged. -/

/-- **`framing` keeps every reader's answer the same; taking the first
`Content-Length` does not.** On `clConflict` the counter frames 5 bytes while
the second line says 6. -/
def framingSpec : Formality.Spec (Headers → Except FramingError BodyFraming) where
  prop := ReaderIndependent
  impl := framing
  satisfies := framing_readerIndependent
  counter := framingFirstContentLength
  rejects := fun h => by
    -- The second line, by a closed proof, so the goal stays closed for the kernel.
    have := (h clConflict _ (ok_of_toOption (by kernel_decide : (framingFirstContentLength clConflict).toOption
      = some (.contentLength 5)))).2 5 rfl _
      (Array.getElem_mem (xs := clConflict.getAll nmContentLength) (i := 1) (by kernel_decide))
    revert this
    kernel_decide

/-- **`framing` reads `05` as 5; the canonical-only reader refuses it.**
TheoDD: the regression this pins is the refusal of a valid `1*DIGIT` length
(rfc9112-6.3-4, client side). -/
def lengthSpec : Formality.Spec (Headers → Except FramingError BodyFraming) where
  prop := ReadsEveryLength
  impl := framing
  satisfies := framing_readsEveryLength
  counter := framingCanonical
  rejects := fun h => by
    have hok := h clLeadingZero "05".toUTF8 (by kernel_decide) (by kernel_decide) (by kernel_decide)
      (by kernel_decide)
    have hc : (framingCanonical clLeadingZero).toOption = none := by kernel_decide
    rw [hok] at hc
    simp [Except.toOption] at hc

/-- **TE-wins is not reader-independent**: on `clAndTe` it frames by chunks a
message a `Content-Length` reader frames as 5 bytes. -/
theorem transferEncodingWins_not_readerIndependent :
    ¬ ReaderIndependent framingTransferEncodingWins := by
  intro h
  have hrun : framingTransferEncodingWins clAndTe = .ok .chunked :=
    ok_of_toOption (by kernel_decide)
  have hboth : (clAndTe.getAll nmContentLength).size > 0 ∧
      (clAndTe.getAll nmTransferEncoding).size > 0 := by kernel_decide
  exact (h clAndTe _ hrun).1 hboth

end Rfc9112.Framing
