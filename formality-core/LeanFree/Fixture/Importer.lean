-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import LeanFree.Fixture.RuntimeImport
meta import LeanFree

/-! The per-module limit, pinned. A `module` importer does not load
`RuntimeImport`'s private `import Lean.Exception`, so THIS module's
environment is Lean-free at run time and the check passes here — correctly
for this module's own initializer (its emitted C calls
`lean_initialize_runtime_module()`), while the initializer it calls,
`RuntimeImport`'s, calls `lean_initialize()`. This is why the check must sit in
the module it protects, and why an executable-level check (`#forbid_runtime_imports`) walks the
import graph instead of reading the root's environment. -/

#lean_free_at_runtime
