-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Chunked
import Rfc9112.Response
import Rfc9112.Trailers
import Rfc9112.Framing
import KernelDecide

/-!
# `Rfc9112.KernelChecked.Framing`

`framingSpec`, `lengthSpec` and the TE-wins refutation.

One slice of what was a single `Rfc9112.KernelChecked`, split on 2026-12-02 so that no
one elaboration holds all the kernel evaluations at once (its peak was 8.2 GiB,
over the executors' per-action guard). Names and namespaces are unchanged.
Plain, not a `module`, for the reason `Rfc9112/KernelChecked.lean` gives.
-/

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
