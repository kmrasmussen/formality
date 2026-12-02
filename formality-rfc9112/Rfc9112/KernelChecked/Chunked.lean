-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.Chunked`

`sizesSpec` and the chunk-size vectors.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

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
