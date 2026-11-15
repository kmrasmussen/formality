-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Mints
import Mints.ControlForge
import ModuleView.Fixture.Mint

/-!
# The measurement behind `Mints`, and the check that the check can fail

Two jobs, both pinned with `#guard_msgs` so a Lean release that changes any of
them fails this build rather than silently changing what the tree relies on.

1. **What `private mk ::` does and does not stop** in Lean 4.33, written from
   outside `Mints.Control` — the measurement first made on `agent-principal`
   (`LeanProbe/PrivateCtor.lean`), repeated here beside the tool it motivates.
2. **That `#mints` and `crossModule` see the bypasses.** The listing below must
   show both planted forgeries as `CROSS-MODULE`; if it stops doing so, the
   detector has gone blind and this file stops building.
-/

namespace Formality.Mints.SelfTest

open Formality.Mints.Control

/-! ## 1. Refused: every term-mode route -/

/-- error: Invalid `⟨...⟩` notation: Constructor for `Formality.Mints.Control.Minted` is marked as private -/
#guard_msgs in
example : Minted := ⟨"x"⟩

/-- error: invalid {...} notation, constructor for `Minted` is marked as private -/
#guard_msgs in
example : Minted := { secret := "x" }

/-- error: invalid {...} notation, constructor for `Minted` is marked as private -/
#guard_msgs in
example (m : Minted) : Minted := { m with secret := "x" }

/-- error: Unknown constant `Formality.Mints.Control.Minted.mk` -/
#guard_msgs in
example : Minted := Minted.mk "x"

/-! ## 2. Accepted: the bypasses (planted in `Mints.ControlForge`)

The forged values are real values. -/

/-- info: "forged" -/
#guard_msgs in
#eval Formality.Mints.ControlForge.viaConstructor.secret

/-- info: "forged" -/
#guard_msgs in
#eval Formality.Mints.ControlForge.viaExtends.toMinted.secret

/-! ### And a private FIELD is not private from `casesOn`

The projection is refused; the eliminator Lean generates beside it is public. -/

/-- error: Field `inner` from structure `Formality.Mints.Control.Sealed` is private -/
#guard_msgs in
example (s : Sealed) : String := s.inner

/-- info: "the field" -/
#guard_msgs in
#eval Formality.Mints.ControlForge.viaCasesOn (Sealed.seal "the field")

/-! ## 3. A proof field closes the hole for what is decidable

`Checked` carries `pos : 0 < n`. The `constructor` tactic still runs — it does
not consult `private` — but it only turns the field into a goal, and a forger
who wants `n = 0` must prove `0 < 0`. -/

/--
error: unsolved goals
case pos
⊢ 0 < 0
-/
#guard_msgs in
example : Checked := by constructor; case n => exact 0

/-! ## 4. The detector sees both bypasses

The listing is the complete mint set of `Minted` in this environment: its one
honest mint, plus everything `Mints.ControlForge` forged — each marked. -/

/--
info: mints of Formality.Mints.Control.Minted (constructor private to Mints.Control):
  Formality.Mints.Control.Minted.issue
  Formality.Mints.ControlForge.Wrapped.mk._flat_ctor  -- CROSS-MODULE, from Mints.ControlForge
  Formality.Mints.ControlForge.viaConstructor  -- CROSS-MODULE, from Mints.ControlForge
  Formality.Mints.ControlForge.viaExtends  -- CROSS-MODULE, from Mints.ControlForge
-/
#guard_msgs in
#mints Formality.Mints.Control.Minted

-- What `fl-audit` would report for the forging module: all three routes, each
-- with its kind, and nothing for the honest caller.
/--
info: forge  Formality.Mints.ControlForge.Wrapped.mk._flat_ctor applies Formality.Mints.Control.Minted.mk (private)
unwrap  Formality.Mints.ControlForge.viaCasesOn applies Formality.Mints.Control.Sealed.casesOn
forge  Formality.Mints.ControlForge.viaConstructor applies Formality.Mints.Control.Minted.mk (private)
forge  Formality.Mints.ControlForge.viaExtends applies Formality.Mints.Control.Minted.mk (private)
-/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM Unit from do
  for b in Formality.Mints.crossModule (← Lean.getEnv) #[`Mints.ControlForge] do
    IO.println s!"{b.kind.label}  {Formality.Mints.display b.decl} applies {Formality.Mints.display b.ctor}"

/-- info: #[] -/
#guard_msgs in
#eval show Lean.Elab.Command.CommandElabM _ from do
  return Formality.Mints.selfCheck (← Lean.getEnv)

/-! ## 5. Inside a `module`, `#mints` and `#uses` refuse (FP-196)

A `module` file is elaborated at the exported level, where `Token.issue` and
`Token.reissue` — public, not `@[expose]`d — have no value. The listings would
be `(none)`, and a `#guard_msgs` pin would record that as the truth.

The commands are run below by their own elaborators (`elabMints`,
`elabUses`) in an environment Lean assembled at that level from the real
`module` fixture `ModuleView.Fixture.Mint`. Each must refuse. Delete the
`refuseInModule` line from either elaborator and its block here shows the
silent under-report instead — that was done once, and is recorded in
`studies/module-system/NOTES.md` §13.

The private-level listing comes first, so the refusal is not passing because
the fixture has nothing to find. -/

/--
info: mints of Formality.ModuleView.Fixture.Token (constructor private to ModuleView.Fixture.Mint):
  Formality.ModuleView.Fixture.Token.issue
-/
#guard_msgs in
#mints Formality.ModuleView.Fixture.Token

/--
info: uses of Formality.ModuleView.Fixture.Token.issue (declarations whose value applies it; theorems excluded):
  Formality.ModuleView.Fixture.Token.reissue  [ModuleView.Fixture.Mint]
-/
#guard_msgs in
#uses Formality.ModuleView.Fixture.Token.issue

/--
error: #mints refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and a mint or a call inside such a body is invisible to the walk; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #mints module-aware first and lift this refusal in the same change (FP-196).
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  let stx ← `(command| #mints $(Lean.mkIdent `Formality.ModuleView.Fixture.Token))
  Formality.ModuleView.withEnvironment env (elabMints stx)

/--
error: #uses refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and a mint or a call inside such a body is invisible to the walk; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #uses module-aware first and lift this refusal in the same change (FP-196).
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  let stx ← `(command| #uses $(Lean.mkIdent `Formality.ModuleView.Fixture.Token.issue))
  Formality.ModuleView.withEnvironment env (elabUses stx)

end Formality.Mints.SelfTest
