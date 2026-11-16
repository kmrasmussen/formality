-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import ModuleView
import ModuleView.Fixture.Mint

/-!
# `ModuleView`, seen deciding both ways, and the gaps it exists for

A check never seen to fail is not yet a check. Everything below runs against
environments **Lean assembled** from the `module` fixtures in
`ModuleView/Fixture/` — at the exported level, as a `module` importing them is
elaborated, and at the private level, as this file and an audit executable see them.

1. The bit itself: `seesEverything` is false at the exported level and true at
   the private one.
2. The two gaps, measured rather than asserted, so that if a Lean release
   closes one this file fails and says the refusal may be liftable:
   a non-exposed `def` has no value, and a private import is not in
   `moduleNames`.
3. `requireFullView`, the executables' half (an audit that reads `.olean`s): refuses
   the exported environment, accepts the private one.
-/

open Lean Elab Command Formality.ModuleView

/-! ## 1. The bit -/

/-- info: exported: seesEverything=false · private: seesEverything=true -/
#guard_msgs in
#eval show IO Unit from do
  let m ← importAsModule #[`ModuleView.Fixture.Mint]
  let l ← importAsLegacy #[`ModuleView.Fixture.Mint]
  IO.println s!"exported: seesEverything={seesEverything m} · private: seesEverything={seesEverything l}"

/-- info: this file: seesEverything=true -/
#guard_msgs in
#eval show CommandElabM Unit from do
  logInfo m!"this file: seesEverything={seesEverything (← getEnv)}"

/-! ## 2. The gaps the refusals prevent

`Token.issue` is a public, non-exposed `def` whose body applies `Token.mk`;
`ModuleView.Fixture.Dep` is imported by `Mint` without `public`. -/

/--
info: exported: issue has a value: false · Dep in moduleNames: false
private:  issue has a value: true · Dep in moduleNames: true
-/
#guard_msgs in
#eval show IO Unit from do
  for (label, env) in [("exported:", ← importAsModule #[`ModuleView.Fixture.Mint]),
                       ("private: ", ← importAsLegacy #[`ModuleView.Fixture.Mint])] do
    let hasValue := ((env.find? `Formality.ModuleView.Fixture.Token.issue).map (·.hasValue)).getD false
    let dep := env.header.moduleNames.contains `ModuleView.Fixture.Dep
    IO.println s!"{label} issue has a value: {hasValue} · Dep in moduleNames: {dep}"

/-! ## 3. The executables' guard -/

/--
info: exported: refused — audit: the environment it built is at the exported level
private: accepted
-/
#guard_msgs in
#eval show IO Unit from do
  let verdict (env : Environment) : String :=
    match requireFullView "audit" env with
    | .ok () => "accepted"
    | .error e => s!"refused — {(e.splitOn ", so").head!}"
  IO.println s!"exported: {verdict (← importAsModule #[`ModuleView.Fixture.Mint])}"
  IO.println s!"private: {verdict (← importAsLegacy #[`ModuleView.Fixture.Mint])}"
