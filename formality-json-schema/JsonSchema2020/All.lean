-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import JsonSchema2020
import ImportGuard

/-!
# `JsonSchema2020.All`: the audit root

Plain, not a `module`: the import audits refuse to run inside one. The census
(`fl-audit`) is rooted here; the trust root is `JsonSchema2020`.

**What the package needs at run time, pinned.** Every run-time module carries
`#lean_free_at_runtime` (its own initializer, the compiler's rule). The checks
below say it of the whole run-time closure of the umbrella: no `Lean*` module
(so `Lean.Json`, `Lean.Elab`, the fork's whole substrate, are compile-time at
most), and nothing of the fork (`JsonSchema.*`), which this package replaces
and must not quietly come to depend on.
-/

/-- info: run-time import closure of JsonSchema2020 clear of [Lean, JsonSchema] -/
#guard_msgs in
#forbid_runtime_imports from JsonSchema2020 : Lean JsonSchema

/-- info: run-time import closure of JsonSchema2020.Derive clear of [Lean, JsonSchema] -/
#guard_msgs in
#forbid_runtime_imports from JsonSchema2020.Derive : Lean JsonSchema
