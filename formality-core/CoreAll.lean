-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Spec
import Spec.Yields
import BoundedId
import Check
import Check.Race
import Check.Invocation
import Check.Reads
import KernelDecide
import LeanFree
import Mints
import ImportGuard
import BlockOn
import DiscardedWait

/-!
# `CoreAll`: what formality-core costs an executable at run time, pinned

formality-core is required by every package, and most executables in the tree
reach `Spec` and `Check` at run time. The macros — `kernel_decide`,
`#lean_free_at_runtime`, `#mints`/`#uses`, `#forbid_imports`/
`#forbid_runtime_imports` — run only while a file elaborates. So none of these
may put a `Lean*` (or `Lake*`) module in an executable's run-time closure: one
would link libLean (~75 MB, ~55 ms and ~57 MB RSS at every start, measured)
into everything above it.

The walks below follow every run-time import from each module's own header,
private ones included. `KernelDecide`, `LeanFree`, `Mints` and `ImportGuard`
also carry `#lean_free_at_runtime` (the compiler's own rule, on their own
environment). `Spec` and `Check` deliberately do not: their closure is
Lean-free in every phase, and the guard's `meta import LeanFree` would change
that — a legacy (non-`module`) importer holds its imports at every phase, so
its initializer would call `lean_initialize()`. Measured: with the guard in
`Check`, one package's suite executable with a legacy root went from 7.4 MB
to 126 MB. For them these walks are the only pin, and are seen failing (W-* in
tool/mutations.sh).

Plain on purpose: `#forbid_runtime_imports` refuses inside a `module`, where
it would see only the exported level of a module's imports and under-report.

`BlockOn` is run-time code every package may call, so it is
pinned like `Spec` and `Check`; `DiscardedWait` (the command) carries
`#lean_free_at_runtime` and is pinned like `Mints`.

**Not here, by design: the run-time halves of the analyses.** `ModuleView`,
`Mints.Analysis`, `ImportGuard.Analysis`, `DiscardedWait.Analysis` and
`DiscardedWait.Olean` are functions of Lean's own data (an `Environment`, a
`ConstantInfo`, a `ModuleData`); their run-time callers are audit executables, whose job is reading
`.olean`s and which need libLean anyway.
-/

/-- info: run-time import closure of Spec clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Spec : Lean Lake

/-- info: run-time import closure of Spec.Yields clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Spec.Yields : Lean Lake

/-- info: run-time import closure of BoundedId clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from BoundedId : Lean Lake

/-- info: run-time import closure of Check clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Check : Lean Lake

/-- info: run-time import closure of Check.Race clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Check.Race : Lean Lake

/-- info: run-time import closure of Check.Invocation clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Check.Invocation : Lean Lake

/-- info: run-time import closure of Check.Reads clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Check.Reads : Lean Lake

/-- info: run-time import closure of KernelDecide clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from KernelDecide : Lean Lake

/-- info: run-time import closure of LeanFree clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from LeanFree : Lean Lake

/-- info: run-time import closure of Mints clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from Mints : Lean Lake

/-- info: run-time import closure of ImportGuard clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from ImportGuard : Lean Lake

/-- info: run-time import closure of BlockOn clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from BlockOn : Lean Lake

/-- info: run-time import closure of DiscardedWait clear of [Lean, Lake] -/
#guard_msgs in #forbid_runtime_imports from DiscardedWait : Lean Lake
