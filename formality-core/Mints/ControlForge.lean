-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Mints.Control

/-!
# The planted forgeries for the `Mints` negative control

Each declaration below builds a `Minted` from outside its module, by a route
`private mk ::` does not stop in Lean 4.33. `fl-audit` refuses to judge a
package until `Formality.Mints.crossModule` has found every one of them here
(`Formality.Mints.selfCheck`), because a forgery detector never seen to detect
a forgery is not yet a detector.

The refused routes are pinned in `Mints.SelfTest`, next to the measurement.
-/

namespace Formality.Mints.ControlForge

open Formality.Mints.Control

/-- Route 1: the `constructor` tactic does not consult `private`. -/
def viaConstructor : Minted := by constructor; exact "forged"

/-- Route 2: a structure extending the private one builds its parent through
the structure-instance elaborator, which does not consult `private` either. -/
structure Wrapped extends Minted where
  extra : Nat

def viaExtends : Wrapped := { secret := "forged", extra := 0 }

/-- Route 3: reading a PRIVATE FIELD. `private` hides the projection
`Sealed.inner`, but `Sealed.casesOn` is generated public, so this is plain term
notation — no tactic at all. -/
def viaCasesOn (s : Sealed) : String := Sealed.casesOn s (fun inner => inner)

/-- Not a forgery: using the honest mint. Must NOT be reported, or the check
flags every caller of every capability and is ignored within a week. -/
def honest : Minted := Minted.issue

end Formality.Mints.ControlForge
