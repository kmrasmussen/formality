-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Cleanup
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.SyntheticMVars
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- This module's `Lean` imports are `meta` only, so its initializer does not
-- call `lean_initialize()`. `kernel_decide` runs only at compile time. This
-- module once also had a run-time `public import Lean.Elab.Tactic.Basic`,
-- which made every executable reaching it link libLean. The check below is the
-- compiler's own rule, run on this module's environment (`LeanFree`); a
-- run-time `Lean*` import fails it here.
#lean_free_at_runtime

public section

/-!
# `kernel_decide` — decide by kernel reduction, and nothing else

`kernel_decide` proves a closed decidable proposition the way `decide +kernel`
does: it builds `of_decide_eq_true (Eq.refl true)` and hands it to the kernel
as an auxiliary lemma. The difference is **what happens when the proposition is
false**:

* `decide +kernel` (Lean 4.35, `Lean/Elab/Tactic/Decide.lean`, `doKernel`)
  explains the failure by reducing the same `Decidable` instance again — with
  `whnf` in `MetaM` — and then re-reducing it with diagnostics on. On a
  decision procedure that is cheap for the kernel and expensive for `whnf` (an
  RFC 3986 parser on a 22-character literal) that explanation took one Lean
  process to 23 GB on 2026-11-07 and the kernel's OOM killer took every process
  in its session with it. A heartbeat bound does not help: the
  explanation passes 4 GB before 20 000 heartbeats, while a successful kernel
  check of a long literal already needs more than 1 000.
* `kernel_decide` reports the kernel's own error and stops. A false literal is
  a compile error that costs what the kernel spent finding it false.

It is a **mitigation of an upstream defect**, not a replacement for `decide`:
the defect is that `decide +kernel`'s lazy diagnosis is unbounded in memory.
In Lean 4.35 (`Lean/Elab/Tactic/Decide.lean`, `doKernel`), when the kernel
rejects the decision, the error message is built by reducing the same
`Decidable` instance again with `whnf` in `MetaM`. For a decision procedure the
kernel evaluates in milliseconds (an RFC 3986 parser on a 22-character
literal) that reduction passed 4 GB before 20 000 heartbeats and 16 GB within
two minutes, measured under a memory cap; `maxHeartbeats` is no fix, since the
kernel's own check of a long literal already needs more than 1 000. A minimal
reproduction needs only a decidable predicate whose `whnf` is expensive and
kernel evaluation cheap, stated false and proved by `decide +kernel`. When
Lean bounds it, this tactic should be deleted and its call
sites return to `decide +kernel`.

Use it where a `decide +kernel` is meant to FAIL on some inputs — a default
argument that checks a literal (a redirect URI written in source), a negative
pin under `#guard_msgs`. Where the proposition is always true, `decide
+kernel` is the same proof.
-/

namespace Formality.KernelDecide

open Lean Elab Tactic Meta

/-- `kernel_decide`: close a closed decidable goal by kernel reduction alone. On
failure, the kernel's error — never an elaborator-side re-reduction. -/
syntax (name := kernelDecide) "kernel_decide" : tactic

@[tactic kernelDecide] meta def evalKernelDecide : Tactic := fun _ =>
  closeMainGoalUsing `kernel_decide fun expectedType _ => do
    let expectedType ← instantiateMVars expectedType
    let expectedType ← if expectedType.hasFVar then zetaReduce expectedType else pure expectedType
    if expectedType.hasFVar || expectedType.hasMVar then
      throwError "`kernel_decide`: the goal must be closed{indentExpr expectedType}"
    let pf ← mkDecideProof expectedType
    let levelsInType := (collectLevelParams {} expectedType).params
    let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
    try
      let lemmaName ← withOptions (Elab.async.set · false) do
        mkAuxLemma lemmaLevels expectedType pf
      return mkConst lemmaName (lemmaLevels.map .param)
    catch ex =>
      throwError m!"`kernel_decide`: the kernel did not reduce the proposition to `true`\
        {indentExpr expectedType}\n\
        (it is false, or not decidable by reduction; no elaborator-side diagnosis is attempted)\
        {indentD ex.toMessageData}"

end Formality.KernelDecide
