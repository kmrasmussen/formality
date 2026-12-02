-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide
import Rfc9112.KernelChecked.HeadTooMany

/-!
# `Rfc9112.KernelChecked.HeadMaxRead`

A head of exactly `maxHeaders` field lines is read.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

namespace Rfc9112
open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-- …and a head of exactly `maxHeaders` field lines is read.

**Proved from the general `parseResponseHead_wire`**, like its converse
`parseResponseHead_too_many_refused` (same reason: the closed evaluation of the
100-line head needed 8 GiB). The only closed evaluation left is `framing` on the
hundred field lines, which has to answer (not refuse). -/
theorem parseResponseHead_max_read :
    (parseResponseHead (statusLineBytes 50 48 48 ByteArray.empty ++
      ⟨(List.replicate maxHeaders "a: b\r\n".toUTF8.data.toList).flatten.toArray⟩ ++ crlfB)).toOption.isSome
      = true := by
  rw [replicate_line_eq_fieldsBytes, ByteArray.append_assoc]
  have hok : (framing ((List.replicate maxHeaders ("a".toUTF8, "b".toUTF8)).map toHeaderL).toArray).toOption.isSome
      = true := by decide +kernel
  cases hf : framing ((List.replicate maxHeaders ("a".toUTF8, "b".toUTF8)).map toHeaderL).toArray with
  | error e => rw [hf] at hok; simp [Except.toOption] at hok
  | ok f =>
    have := parseResponseHead_wire (d1 := 50) (d2 := 48) (d3 := 48) (by decide) (by decide)
      (by decide) ByteArray.empty (by decide)
      (List.replicate maxHeaders ("a".toUTF8, "b".toUTF8))
      (by
        intro g hg
        rw [List.eq_of_mem_replicate hg]
        show NameTok "a".toUTF8 ∧ ValueOk "b".toUTF8
        unfold NameTok ValueOk
        decide +kernel)
      (by simp) f hf ByteArray.empty
    rw [ByteArray.append_empty] at this
    rw [this]
    rfl

end Rfc9112
