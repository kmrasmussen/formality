-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Url.Query

/-! Theorems of `Url` about its real parser, evaluated by the kernel
(`decide +kernel`: no `native_decide`, no compiler trust). Until 2026-11-05
they were `native_decide` (this file was `Rfc3986Native`), on the belief that
`Parse.Core`'s `manyAux` does not reduce in the kernel; it does — a
well-founded definition with a `Nat` measure unrolls through
`WellFounded.Nat.fix` (measured: `Rfc8259.KernelChecked`'s header).
Plain, not a `module`: `decide +kernel` unfolds bodies a module importing them
may not, so this file is imported by `Url.All` (the audit root); same names,
same namespace. -/

open Parse.Parser

set_option maxRecDepth 100000

namespace Url
open Parse

/-- The form and generic-URI rules genuinely differ, witnessed on `+`.

Stated because the two are otherwise identical and a reader may reasonably
wonder whether `parseFormBody` is a pointless alias. It is not: this is the case
that would silently corrupt a value. -/
theorem formBody_differs_from_query :
    (parseFormBody "q=a+b".toUTF8).toOption
      ≠ (parseQueryPairs "q=a+b".toUTF8 .literal).toOption := by
  decide +kernel

theorem roundTrip_all_single_bytes : roundTripsOnAllBytes = true := by decide +kernel

theorem roundTrip_corpus : roundTripCheck = true := by decide +kernel

theorem overEncoded_key_found : overEncodedKeyIsFound = true := by decide +kernel

theorem plain_key_found : plainKeyIsFound = true := by decide +kernel

theorem bad_escape_rejected : badEscapeRejected = true := by decide +kernel

end Url
