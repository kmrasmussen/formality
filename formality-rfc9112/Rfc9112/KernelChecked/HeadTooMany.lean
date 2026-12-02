-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.HeadTooMany`

A head of `maxHeaders + 1` field lines is refused whole.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

namespace Rfc9112
open Parse Parse.Parser
open Rfc9110 (isTChar isFieldVChar)

/-- The wire bytes the instance below sends, as `fieldsBytes` writes them: `n`
copies of the field line `a: b` and its CRLF. A closed fact about two short
literals, general in the count. -/
theorem replicate_line_eq_fieldsBytes (n : Nat) :
    (⟨(List.replicate n "a: b\r\n".toUTF8.data.toList).flatten.toArray⟩ : ByteArray)
      = fieldsBytes (List.replicate n ("a".toUTF8, "b".toUTF8)) := by
  have hL : "a: b\r\n".toUTF8.data.toList
      = (fieldBytes "a".toUTF8 "b".toUTF8 ++ crlfB).data.toList := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' : (List.replicate n "a: b\r\n".toUTF8.data.toList).flatten
        = (fieldsBytes (List.replicate n ("a".toUTF8, "b".toUTF8))).data.toList :=
      congrArg (fun x : ByteArray => x.data.toList) ih
    apply Unfold.bytes_ext
    simp only [List.replicate_succ, List.flatten_cons, fieldsBytes, ByteArray.data_append,
      Array.toList_append, ByteArray.append_assoc]
    rw [ih', hL]
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]

/-- **rfc9110-5.4-2, the option to discard or truncate declined: a head with
more field lines than the client processes is refused whole.** One field line
past `maxHeaders` and the response is an error (`HeadError.tooManyHeaders`),
never the first hundred fields with the rest dropped. Together with
`parseResponseHead_wire` — every field of a head within the bound is returned,
whole, whatever its length — no field line is ever discarded or cut short.

**Proved from the general `parseResponseHead_too_many`**, not by evaluating the
101-line head: the kernel's evaluation of the parser on those 606 octets peaked
at over 8 GiB (the former single `KernelChecked` was killed by the executors'
memory guard), because it unfolds the whole run with nothing shared. The
statement is unchanged. -/
theorem parseResponseHead_too_many_refused :
    (parseResponseHead (statusLineBytes 50 48 48 ByteArray.empty ++
      ⟨(List.replicate (maxHeaders + 1) "a: b\r\n".toUTF8.data.toList).flatten.toArray⟩ ++ crlfB)).toOption.isSome
      = false := by
  rw [replicate_line_eq_fieldsBytes, ByteArray.append_assoc]
  have := parseResponseHead_too_many (d1 := 50) (d2 := 48) (d3 := 48) (by decide) (by decide)
    (by decide) ByteArray.empty (by decide)
    (List.replicate (maxHeaders + 1) ("a".toUTF8, "b".toUTF8))
    (by
      intro f hf
      rw [List.eq_of_mem_replicate hf]
      show NameTok "a".toUTF8 ∧ ValueOk "b".toUTF8
      unfold NameTok ValueOk
      decide +kernel)
    (by simp) ByteArray.empty
  rw [ByteArray.append_empty] at this
  rw [this]
  rfl

end Rfc9112
