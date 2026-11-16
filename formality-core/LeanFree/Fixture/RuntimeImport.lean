-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The line `lake shake --fix` once added to a database package's module: a
-- PRIVATE run-time import of a `Lean*` module. Refused in the module itself.
import Lean.Exception
meta import LeanFree

/-! Negative control: `#lean_free_at_runtime` fails on a module with a
run-time `Lean*` import. Its emitted C calls `lean_initialize()`. -/

/--
error: this module's initializer would call `lean_initialize()`, linking libLean into every executable that reaches it at run time.
Its own run-time `Lean*` imports: [Lean.Exception].
A metaprogram's Lean imports belong behind `meta import` (formality-core/LeanFree.lean).
-/
#guard_msgs in
#lean_free_at_runtime
