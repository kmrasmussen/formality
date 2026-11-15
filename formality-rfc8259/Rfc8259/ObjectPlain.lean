-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Object

/-! Theorems of `Rfc8259.Object` whose proofs reduce bodies a module does not
export; they live in this plain file, imported by `Rfc8259.All` (the audit root). -/

open Parse Parse.Parser
open Lean (Json JsonNumber)

namespace Rfc8259
open Parse

/-- **A two-member object round-trips, up to `Equiv`.** -/
theorem parse_printD_obj_two :
    ∃ j', parse (printD (Json.obj (rebuildMap [("a", Json.null), ("b", Json.bool true)])))
        = .ok j'
      ∧ Equiv j' (Json.obj (rebuildMap [("a", Json.null), ("b", Json.bool true)])) := by
  refine parse_printD_obj _ _ (wf_ofInserts _) ?_ rfl
  decide

/-- **An object whose values include a string and a fractional number.** -/
theorem parse_printD_obj_scalars :
    ∃ j', parse (printD (Json.obj (rebuildMap
        [("k", Json.str "a\"b"), ("n", Json.num ⟨15, 1⟩)]))) = .ok j'
      ∧ Equiv j' (Json.obj (rebuildMap
        [("k", Json.str "a\"b"), ("n", Json.num ⟨15, 1⟩)])) := by
  refine parse_printD_obj _ _ (wf_ofInserts _) ?_ rfl
  decide

end Rfc8259
