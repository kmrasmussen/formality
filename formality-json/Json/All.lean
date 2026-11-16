-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Json
import Json.Refinement
import Json.LeanBridge

/-!
# `Json.All` — everything formality-json declares, for audits of the whole package

`Json` is the run-time umbrella (a `module`, Lean-free at run time). This plain
file adds what does not belong there: `Json.Refinement` (a plain file, because
formality-rfc8259's grammar development is not yet a `module`) and
`Json.LeanBridge` (the transitional bridge, which imports `Lean.Data.Json` at
run time). The audit imports this file so its census covers both.
-/
