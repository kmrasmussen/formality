#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-core's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of `LeanFree` (globbed: its fixtures `LeanFree.Fixture.*` pin the check
# failing, passing and its per-module limit under `#guard_msgs`) or
# `KernelDecide` (which ends its header with `#lean_free_at_runtime`), or
# `ImportGuard` (globbed: `ImportGuard.SelfTest` and its fixtures pin
# `#forbid_runtime_imports` failing and passing). Run
# inside `nix develop`, under a memory cap (CLAUDE.md, "Cap build memory").
# The driver, its exit codes (0 / 1 survived / 2 stale) and `retire` are
# tool/mutation-driver.sh's (this package's own); the gate runs `--check`
# (formality-lake's fl-mutations).
#
# Started 2026-11-11 (FP-jkv304xf, agent-mutation-tables) with
# `#lean_free_at_runtime` (FP-vpemghft) and the run-time import guard it puts
# on `KernelDecide` (FP-qrw8q3zx). The package's earlier hand-run mutations
# (Spec, Mints, ModuleView, ImportGuard) are recorded in NOTES.md and not yet
# transcribed here.
# `Spec`, `Check`, `Mints` and `CoreAll` since FP-vqdaxvrk (the run-time pins).
# `BlockOn` and `DiscardedWait` since FP-jj8f20rr (the discarded-wait check).
MUT_LIBS=(LeanFree KernelDecide ImportGuard Mints Spec Check CoreAll BlockOn DiscardedWait)
mutations() {
# --- the check (`LeanFree.lean`) — the compiler's own predicate, and its message
mutate "L1 the check never fails (the verdict ignored) — Fixture.RuntimeImport's #guard_msgs" \
  LeanFree.lean \
  '  unless Lean.Compiler.LCNF.usesModuleFrom env `Lean do' \
  '  unless false do' breaks
mutate "L2 the rule re-derived from the module's own imports (an indirect dependency missed) — Fixture.Transitive" \
  LeanFree.lean \
  '  unless Lean.Compiler.LCNF.usesModuleFrom env `Lean do' \
  '  unless env.imports.any (fun i => !i.isMeta && (`Lean).isPrefixOf i.module) do' breaks
mutate "L3 the rule re-derived phase-blind (a meta import counted as run time) — Fixture.MetaOnly, and LeanFree's own check" \
  LeanFree.lean \
  '  unless Lean.Compiler.LCNF.usesModuleFrom env `Lean do' \
  '  unless env.imports.any (fun i => (`Lean).isPrefixOf i.module) do' breaks
mutate "L4 the explanation names the Lean modules, not where the dependency enters — Fixture.Transitive's pinned message" \
  LeanFree.lean \
  '    guard (m.irPhases != .comptime && !(`Lean).isPrefixOf m.module)' \
  '    guard (m.irPhases != .comptime)' breaks
# --- the guard on a module (`KernelDecide.lean`) — the FP-qrw8q3zx regression
mutate "K1 KernelDecide's tactic import made run-time again (libLean in every executable reaching it)" \
  KernelDecide.lean \
  'public meta import Lean.Elab.Tactic.Basic' \
  'public import Lean.Elab.Tactic.Basic' breaks
# --- the run-time import walk (`ImportGuard.runtimeClosure`, 2026-11-11,
# agent-ndugueo-dispatch-module); fixtures `ImportGuard/Fixture/*`
mutate "I1 the run-time walk follows meta imports (every metaprogram's Lean counted) — Fixture.MetaOnly" \
  ImportGuard/Analysis.lean \
  'if i.isMeta || seen.contains i.module then' \
  'if seen.contains i.module then' breaks
mutate "I2 the run-time walk skips private imports (moduleNames' blind spot) — Fixture.Via" \
  ImportGuard/Analysis.lean \
  'if i.isMeta || seen.contains i.module then' \
  'if i.isMeta || !i.isExported || seen.contains i.module then' breaks
mutate "I3 a reached module with no header treated as a leaf (an under-report that reads like a pass)" \
  ImportGuard/Analysis.lean \
  '            | none => (next, seen, { w with unseen := w.unseen.push m })' \
  '            | none => (next, seen, w)' breaks
mutate "I4 the fuel running out returns a smaller closure" \
  ImportGuard/Analysis.lean \
  '      | 0 => { w with exhausted := true }' \
  '      | 0 => w' breaks
# --- the commands' analyses are `meta` only (FP-vqdaxvrk, 2026-11-12): every
# `#mints`/`#forbid_imports` pin file, mock-op's server among them, linked
# libLean through the run-time half. Killed by the module's own guard.
mutate "M1 Mints' analysis imported at run time again (for fl-audit's convenience)" \
  Mints.lean \
  'public meta import Mints.Analysis' \
  $'public import Mints.Analysis\npublic meta import Mints.Analysis' breaks
mutate "G1 lake shake's run-time import Lean.Exception back in ImportGuard" \
  ImportGuard.lean \
  'public meta import ModuleView' \
  $'public meta import ModuleView\nimport Lean.Exception' breaks
# --- the replacement waits (`BlockOn.lean`, FP-jj8f20rr): each given Std's
# wait back — `@[inline]` and the pure `Task.get` — loses its wait in a caller
# that discards; coretest's "still waiting 200 ms later" kills it. Both halves
# are needed (formality-tls NOTES, P2: a `Task.get` that is not inlined is the
# function's own return value and survives).
mutate "B1 blockOnResult waits with Std's inlined Task.get — coretest 'discard <| blockOnResult x'" \
  BlockOn.lean \
  $'def blockOnResult (x : EAsync ε α) (prio := Task.Priority.default) :\n    BaseIO (Except ε α) := do\n  match ← (x.asTask (prio := prio)).toBaseIO with\n  | .ok t => IO.wait t' \
  $'@[inline] def blockOnResult (x : EAsync ε α) (prio := Task.Priority.default) :\n    BaseIO (Except ε α) := do\n  match ← (x.asTask (prio := prio)).toBaseIO with\n  | .ok t => pure t.get' suite:coretest
mutate "B2 blockOnTask waits with Std's inlined Task.get — coretest 'discard <| (blockOnTask t).toBaseIO'" \
  BlockOn.lean \
  $'def blockOnTask (t : ETask ε α) : EIO ε α := do\n  match ← IO.wait t with' \
  $'@[inline] def blockOnTask (t : ETask ε α) : EIO ε α := do\n  match t.get with' suite:coretest
# --- the walk (`DiscardedWait/Analysis.lean`); `DiscardedWait.SelfTest` pins
# each planted shape reported and each kept one not
mutate "D1 toBaseIO not an absorber (FP-vef71xc2's own line passes) — SelfTest's reported list" \
  DiscardedWait/Analysis.lean \
  'def toExcept : Array Name := #[``EIO.toBaseIO, ``EIO.toIO'"'"', ``observing]' \
  'def toExcept : Array Name := #[``EIO.toIO'"'"', ``observing]' breaks
mutate "D2 an error skipping bind's continuation not counted (Keep.nested reported) — SelfTest's kept list" \
  DiscardedWait/Analysis.lean \
  '      arg (ctx.map fun c => { used := readsArg k, errOut := c.errOut || !trivialCont k }) args 4' \
  '      arg (ctx.map fun c => { used := readsArg k, errOut := c.errOut }) args 4' breaks
mutate "D3 a Unit result counted as consumed (try x.block catch _ => pure () passes) — SelfTest" \
  DiscardedWait/Analysis.lean \
  '  | .const n _ => n == ``Unit || n == ``PUnit' \
  '  | .const _ _ => false' breaks
mutate "D4 a function the walk does not model trusted to keep the error (viaQuietly passes) — SelfTest" \
  DiscardedWait/Analysis.lean \
  'def Ctx.handed : Ctx := { strict := { used := false, errOut := false }, lenient := .escapes }' \
  'def Ctx.handed : Ctx := { strict := .escapes, lenient := .escapes }' breaks
mutate "D5 inline attributes ignored (an inlined alias of block passes) — SelfTest" \
  DiscardedWait/Analysis.lean \
  '    if inlined then (waitersIn v).map' \
  '    if false then (waitersIn v).map' breaks
mutate "D6 the gate's control drifts from what Lean elaborates — SelfTest's 'control matches'" \
  DiscardedWait/Analysis.lean \
  '  let ioC := Expr.const ``IO []' \
  '  let ioC := io' breaks
# --- every run-time module an app reaches, pinned. W-*: a private run-time
# `import Lean.Exception` in a module with NO guard of its own (`Spec`, `Check`:
# their all-phase closure is Lean-free, and the guard's `meta import LeanFree`
# would make every legacy importer — ostest's root, measured — link libLean).
# A private import is invisible to importers, so only `CoreAll`'s
# `#forbid_runtime_imports` walk, which reads every header, can kill it.
local walk="-- Run-time Lean-free: pinned by \`CoreAll\`'s \`#forbid_runtime_imports\` walk"
local m
for m in Spec Spec/Yields Check Check/Outcome Check/Scratch Check/Race; do
  mutate "W-${m//\//.} a run-time import Lean.Exception in ${m//\//.} (CoreAll's walk)" \
    "$m.lean" "$walk" $'import Lean.Exception\n'"$walk" breaks
done
}
. "$(dirname "$0")/mutation-driver.sh"
mutation_main "$@"
