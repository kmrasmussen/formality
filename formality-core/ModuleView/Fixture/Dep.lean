-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-!
# Module fixture: a dependency imported PRIVATELY by `ModuleView.Fixture.Mint`

Part of the module-system negative controls (FP-196). In an environment built
at the exported level from `Mint`, this module is not loaded at all, so it is
absent from `env.header.moduleNames` — which is what `#forbid_imports` reads.

This file must stay a `module` (pinned in `BuildGraph.Tree`'s manifest row for
formality-core): converting it back would make the control prove nothing.
-/

/-- A value `Mint` uses inside a body that is not exported. -/
public def Formality.ModuleView.Fixture.depVal : Nat := 7
