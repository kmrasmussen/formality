-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259
import Rfc8259.Theory
import Rfc8259.Equiv
import Rfc8259.RoundTrip
import Rfc8259.Number
import Rfc8259.NumberRT
import Rfc8259.NumberText
import Rfc8259.StringRT
import Rfc8259.ContainerRT
import Rfc8259.ScalarRT
import Rfc8259.Integer
import Rfc8259.Array
import Rfc8259.Object
import Rfc8259.MkObj
import Rfc8259.LeanPrint
import Rfc8259.Size
import Rfc8259.ValueRoundTrip
import Rfc8259.Pretty
import Rfc8259.PrettyRoundTrip
import Rfc8259.Depth
import Rfc8259.ListJsonRoundTrip
import Rfc8259.JsonText
import Rfc8259.KernelChecked
import Rfc8259.ObjectPlain
import Rfc8259.Sound
import Rfc8259.ListJsonGrammar
import Rfc8259.ListJsonDenote
import Rfc8259.ValueGrammar
import Rfc8259.PrettyGrammar
import Rfc8259.DepthSpec
import Rfc8259.LeanGrammar
import Rfc8259.NoControl
import Rfc8259.NoControlSpec
import Rfc8259.Bounded
import ImportGuard

/-!
# `Rfc8259.All` — everything formality-rfc8259 declares, for the gate's audit

The census root. `Rfc8259` (the umbrella) is a module and cannot import a
plain file; the grammar development (`Grammar`, `Accept`, `Sound`,
`Complete`, `Generator` and the `*Grammar`/`*Denote` files built on them) and
the kernel-evaluated vectors (`KernelChecked`) are plain files, because
`decide +kernel` and the grammar proofs unfold bodies a module importing them
may not. This file imports all of it, so the census covers every declaration.

Moved with the package from formality-parse's `Parse.All` (slice S1 of the
parse split, FP-q4qxw1zn).
-/

/-! ## The JSON umbrella links no `Lean` (FP-5rptb5z3)

Until 2026-11-12 the umbrella re-exported the `Lean.Json` view (`LeanJson`,
`LeanBridge`), so every module importing the umbrella, and every executable
reaching it, linked libLean. The walk names the import path if a run-time
`Lean*` import comes back anywhere under it. Not `#lean_free_at_runtime` in the
umbrella itself: its closure reaches `Lean` only at run time or not at all,
never through a `meta` import, so `meta import LeanFree` would put
`Lean.Elab.Command` in every legacy importer's closure (formality-core NOTES,
"The guard is not free for a module whose closure is Lean-free"). -/

/-- info: run-time import closure of Rfc8259 clear of [Lean, Lake] -/
#guard_msgs in
#forbid_runtime_imports from Rfc8259 : Lean Lake
