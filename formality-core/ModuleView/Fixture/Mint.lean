-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import ModuleView.Fixture.Dep

/-!
# Module fixture: a capability whose mints are all inside hidden bodies

Part of the module-system negative controls (FP-196). `Token`'s constructor is
applied in `Token.issue`, a public `def` that is not `@[expose]`d, and
`Token.reissue` calls `issue`. In an environment built at the exported level,
both arrive as axioms with no value, so a walk over values — `#mints Token`,
`#uses Token.issue` — finds nothing. At the private level it finds both.

The import of `ModuleView.Fixture.Dep` above is deliberately NOT `public`:
it is the private import that an exported-level `#forbid_imports` cannot see.

This file must stay a `module` (pinned in `BuildGraph.Tree`'s manifest row for
formality-core).
-/

namespace Formality.ModuleView.Fixture

/-- A capability protected by `private mk ::`. -/
public structure Token where
  private mk ::
  n : Nat

/-- The honest mint. Its body is not exported. -/
public def Token.issue : Token := ⟨depVal⟩

/-- A caller of the mint. Its body is not exported either. -/
public def Token.reissue : Token := Token.issue

end Formality.ModuleView.Fixture
