-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Command
public meta import Lean.Compiler.LCNF.EmitUtil

public section

/-!
# `#lean_free_at_runtime` — this module does not pull libLean into an executable

## The rule, and where it comes from

Since Lean 4.34 every module's emitted initializer decides for itself whether
to call `lean_initialize()` (the whole compiler: ~75 MB of libLean linked, and
~55 ms and ~57 MB RSS at every start) or only
`lean_initialize_runtime_module()`. The decision is one line of the C emitter
(Lean 4.35, `Lean/Compiler/LCNF/EmitC.lean`, `emitInitFn`):

    usesModuleFrom env `Lean && !(`Lean).isPrefixOf modName

where `usesModuleFrom env p` (`Lean/Compiler/LCNF/EmitUtil.lean`) asks whether
any module in the environment's header, at an IR phase other than `comptime`,
is under `p`. A `meta import` is `comptime`; a plain or `public` import, or a
module reached through one, is not.

`#lean_free_at_runtime` evaluates **that same function on the environment of
the module it sits in** — the environment the compiler uses for that module's
initializer — and fails if it is true. So "this module's initializer calls
`lean_initialize()`" becomes a compile error *in the module*, at the moment
someone (or `lake shake --fix`, FP-7c2mqw2p) adds a run-time `Lean*` import.

## Why it must sit IN the module, not in a test that imports it

An importer's environment is not the module's. A `module` importer loads only
a module's `public` imports, so a private `import Lean.Exception` — exactly
the line `lake shake --fix` added to `Orm.Table` (af4e3242) — is invisible to
it, while the module's own initializer still calls `lean_initialize()`. A
legacy (non-`module`) importer loads everything at every phase, `meta`
imports included — so its OWN initializer calls `lean_initialize()` as soon as
any module it reaches imports `Lean*` at all, meta or not (measured
2026-11-11, NOTES). That is true of the importer and says nothing about the
module. Only the module's own header is the compiler's input for the module. `LeanFree/Fixture/*` pins both: a private run-time
`Lean.Exception` is refused in the module itself, and the same module imported
from a `module` importer passes that importer's check.

## What it does not say

* **It is about one module's initializer, not an executable.** An executable
  carries libLean if ANY module its root reaches through run-time imports
  calls `lean_initialize()`; that is FP-194's gate check ("slim stays slim"),
  which walks the import graph from each root. This command is the per-module
  half: it pins the modules a fix made Lean-free, so they stay so.
* **It reads the compiler's rule; it does not re-derive it.** If a later Lean
  changes `emitInitFn`'s rule, this follows only as far as `usesModuleFrom`
  does. The fixtures' verdicts were checked against their emitted C
  (formality-core/NOTES.md, "`#lean_free_at_runtime`"); that comparison is
  where a divergence would show.
* **Lake's link line is phase-blind** (it links `meta` imports too); such
  modules are dropped by `--gc-sections`. So "Lean-free at run time" is about
  what runs, not what is on the link line.

Use it with `meta import LeanFree`: the command is a compile-time check and
has no business in the module's run-time closure.
-/

namespace Formality.LeanFree

open Lean Elab Command

/-- `#lean_free_at_runtime` — fail unless no `Lean*` module is in this
module's environment at a run-time IR phase, i.e. unless this module's
initializer calls `lean_initialize_runtime_module()` rather than
`lean_initialize()`. -/
syntax (name := leanFreeAtRuntime) "#lean_free_at_runtime" : command

/-- The modules of this environment, outside `Lean`, held at a run-time phase
and themselves importing a `Lean*` module at run time: where an indirect
`Lean` dependency enters. Read from each module's own header (`moduleData`),
so a private import counts — it does reach that module's initializer. -/
meta def runtimeLeanEntries (env : Environment) : Array Name :=
  env.header.modules.filterMap fun m => do
    guard (m.irPhases != .comptime && !(`Lean).isPrefixOf m.module)
    let idx ← env.getModuleIdx? m.module
    let data ← env.header.moduleData[idx.toNat]?
    guard (data.imports.any fun i => !i.isMeta && (`Lean).isPrefixOf i.module)
    return m.module

@[command_elab leanFreeAtRuntime] meta def elabLeanFreeAtRuntime : CommandElab := fun _ => do
  let env ← getEnv
  -- The verdict is the compiler's own predicate; the lists below only explain it.
  unless Lean.Compiler.LCNF.usesModuleFrom env `Lean do
    return
  let direct := (env.imports.filter fun i => !i.isMeta && (`Lean).isPrefixOf i.module).map (·.module)
  -- The explanation names this module's own imports, or the modules the
  -- dependency enters through — never the `Lean` modules themselves, whose
  -- number and order are the toolchain's and would churn a pinned message.
  let why :=
    if direct.isEmpty then
      m!"Its run-time imports reach `Lean` through {(runtimeLeanEntries env).toList}, each of which imports a `Lean*` module at run time."
    else
      m!"Its own run-time `Lean*` imports: {direct.toList}."
  throwError m!"this module's initializer would call `lean_initialize()`, linking \
libLean into every executable that reaches it at run time.\n{why}\n\
A metaprogram's Lean imports belong behind `meta import` (formality-core/LeanFree.lean)."

end Formality.LeanFree

#lean_free_at_runtime
