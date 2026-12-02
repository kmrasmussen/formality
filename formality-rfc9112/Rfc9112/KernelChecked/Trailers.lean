-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.Trailers`

Trailer examples.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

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
