-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- A PUBLIC run-time import of a `Lean*` module: re-exported to importers.
public import Lean.Exception
meta import LeanFree

/-! Negative control, and the module `Transitive` reaches `Lean` through. -/

/--
error: this module's initializer would call `lean_initialize()`, linking libLean into every executable that reaches it at run time.
Its own run-time `Lean*` imports: [Lean.Exception].
A metaprogram's Lean imports belong behind `meta import` (formality-core/LeanFree.lean).
-/
#guard_msgs in
#lean_free_at_runtime
