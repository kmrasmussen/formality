-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import ImportGuard.Analysis
public meta import ModuleView
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The commands run only while a file elaborates, so their analysis is a `meta`
-- import. Until FP-vqdaxvrk it was also imported at run time, beside a
-- `lake shake`-shaped `import Lean.Exception`, so every audit root and test
-- importing `ImportGuard` (bearertest's `BearerToy`) linked libLean.
#lean_free_at_runtime

public section

/-! The `#forbid_imports` and `#forbid_runtime_imports` commands. Their analysis
is `ImportGuard.Analysis`, imported `meta`, as in `Mints`; code that runs it in
an executable imports `ImportGuard.Analysis` directly. -/
namespace ImportGuard

open Lean Elab Command

/-- `#forbid_imports R₁ R₂ …` — fail unless no module in this file's import
closure is under any `Rᵢ`. Refuses inside a `module` (see the header). -/
syntax (name := forbidImportsCmd) "#forbid_imports " ident+ : command

/-- The elaborator, named so a negative control can run it against an
environment Lean assembled at the exported level (`ImportGuard.SelfTest`). -/
@[command_elab forbidImportsCmd] meta def elabForbidImports : CommandElab := fun stx => do
  Formality.ModuleView.refuseInModule "#forbid_imports" hiddenInModule
  let roots := stx[1].getArgs.map (·.getId)
  let bad := offenders (← getEnv).header.moduleNames roots
  unless bad.isEmpty do
    throwError m!"layering violation: this module's import closure contains \
{bad.toList}, under forbidden root(s) {roots.toList}"
  logInfo m!"import closure clear of {roots.toList}"

/-- `#forbid_runtime_imports from M : R₁ R₂ …` — fail unless no module in
`M`'s **run-time** import closure (`runtimeClosure`: every import that is not
`meta`, followed from `M`) is under any `Rᵢ`.

For a boundary inside a package — "this module is the value, that one the
native server" — where `#forbid_imports` cannot answer: the file's whole
closure contains every module a metaprogram's `meta import` loads.

What it does not say: Lake's link line is phase-blind — an executable's
`.rsp` lists the objects of `meta`-imported modules and `-lLean` too
(measured 2026-11-11, ndugueo's `methodtest.rsp`), and the linker's
`--gc-sections` drops what nothing reaches (`LeanFree.lean`). So the claim is
what the module's code NEEDS at run time, not what a given link line names.

Refuses inside a `module`, as `#forbid_imports` does; fails, rather than
passes, when a reached module's header is not loaded or the walk runs out. -/
syntax (name := forbidRuntimeImportsCmd)
  "#forbid_runtime_imports " "from " ident " : " ident+ : command

/-- The elaborator, named as `elabForbidImports` is. -/
@[command_elab forbidRuntimeImportsCmd] meta def elabForbidRuntimeImports : CommandElab :=
  fun stx => do
  Formality.ModuleView.refuseInModule "#forbid_runtime_imports" hiddenInModuleRuntime
  let env ← getEnv
  let root := stx[2].getId
  let roots := stx[4].getArgs.map (·.getId)
  if (env.getModuleIdx? root).isNone then
    throwError m!"#forbid_runtime_imports: {root} is not imported here, so its \
closure cannot be walked; import it"
  let edges (m : Name) : Option (Array Import) := do
    let idx ← env.getModuleIdx? m
    let data ← env.header.moduleData[idx.toNat]?
    return data.imports
  let w := runtimeClosure edges root (env.header.moduleNames.size + 1)
  unless w.unseen.isEmpty && !w.exhausted do
    throwError m!"#forbid_runtime_imports: the walk from {root} could not see \
every header (not loaded: {w.unseen.toList}; ran out: {w.exhausted}), so its \
answer would be an under-report"
  let bad := offenders (w.reached.map (·.1)) roots
  unless bad.isEmpty do
    -- The path to the first one reached (breadth-first, so a shortest one):
    -- the import to remove or to make `meta` is on it.
    let first := bad[0]!
    throwError m!"layering violation: the run-time import closure of {root} \
contains {bad.toList}, under forbidden root(s) {roots.toList}; the first is \
reached as {" → ".intercalate ((w.path first).map toString)}"
  logInfo m!"run-time import closure of {root} clear of {roots.toList}"

end ImportGuard
