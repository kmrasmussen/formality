-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Mints.Analysis
public meta import ModuleView
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The commands run only while a file elaborates, so their analysis is a `meta`
-- import and this module's initializer does not call `lean_initialize()`.
-- Until FP-vqdaxvrk it was also imported at run time, for fl-audit, which
-- calls `crossModule` from its own executable: every file pinning `#mints`
-- (mock-op's `Mock`, gittest's `ZlibTest`, passkeytest, policyaudit) then
-- linked libLean. A run-time caller imports `Mints.Analysis` itself.
#lean_free_at_runtime

public section

/-! The `#uses` and `#mints` commands. Their analysis is `Mints.Analysis`,
imported `meta` (the commands run it while a file elaborates). Code that runs
the analysis in an executable — fl-audit's `crossModule` and `selfCheck` —
imports `Mints.Analysis` directly, which is where its libLean belongs. -/
open Lean

namespace Formality.Mints

/--
`#uses f` — every declaration in the current environment whose value applies
the constant `f`, with its module. The same walk as `#mints`, for the other
half of a capability's story: a public mint such as `Git.Writable.unsafeMk`
that is safe only while it has the callers its docstring names. Pinned under
`#guard_msgs`, "it has one caller" becomes a build-checked fact rather than a
sentence that is true on the day it was written.

**Refuses inside a `module`** (FP-196), for the reason `hiddenInModule` gives.
-/
syntax (name := usesCmd) "#uses " ident : command

open Elab Command in
/-- The elaborator of `#uses`, named so a negative control can run it against
an environment Lean assembled at the exported level (`Mints.SelfTest` §5). -/
@[command_elab usesCmd] meta def elabUses : CommandElab := fun stx => do
  ModuleView.refuseInModule "#uses" hiddenInModule
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  logInfo (String.intercalate "\n" (describeUses (← getEnv) c).toList)

/--
`#mints T` — list every declaration in the current environment whose value
applies `T`'s constructor, marking any that live outside `T`'s module.

Pin it with `#guard_msgs` in a file that imports the whole package (a file
without a `module` header: see below). A new
mint — a forgery by `constructor`, a structure extending `T`, or an honest
new smart constructor nobody reviewed — then changes the output and stops the
build, and the diff names it.

**Refuses inside a `module`** (FP-196): there, the bodies it walks are not in
the environment, and the listing would come out short — `(none)` for a type
whose every mint is in an unexposed `def` — which a `#guard_msgs` pin would
record as the truth. The refusal stays until the walk can read the private
level itself.
-/
syntax (name := mintsCmd) "#mints " ident : command

open Elab Command in
/-- The elaborator of `#mints`, named for the same reason as `elabUses`. -/
@[command_elab mintsCmd] meta def elabMints : CommandElab := fun stx => do
  ModuleView.refuseInModule "#mints" hiddenInModule
  let t ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let env ← getEnv
  let ctors := ctorsOf env t
  if ctors.isEmpty then throwError "#mints: `{t}` is not an inductive type"
  let mut lines : Array String := #[]
  for c in ctors do lines := lines ++ describe env t c
  logInfo (String.intercalate "\n" lines.toList)

end Formality.Mints
