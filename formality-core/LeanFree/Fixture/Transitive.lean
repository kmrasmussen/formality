-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- No `Lean*` import of its own: it reaches `Lean.Exception` through
-- `Exports`' public import, so its initializer calls `lean_initialize()` too.
import LeanFree.Fixture.Exports
meta import LeanFree

/-! Negative control for the indirect case: the message names the module the
dependency enters through, not a list of `Lean` modules. -/

/--
error: this module's initializer would call `lean_initialize()`, linking libLean into every executable that reaches it at run time.
Its run-time imports reach `Lean` through [LeanFree.Fixture.Exports], each of which imports a `Lean*` module at run time.
A metaprogram's Lean imports belong behind `meta import` (formality-core/LeanFree.lean).
-/
#guard_msgs in
#lean_free_at_runtime
