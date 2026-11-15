-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Lake
open Lake DSL

/-!
# formality-parse — total, proof-carrying parser combinators

Pure Lean: no C, no FFI, so none of the native-toolchain configuration a
package with an `extern_lib` needs.
-/

package «formality-parse» where
  description := "Total, proof-carrying parser combinators: the parser type indexed by consumption, its theory, round-trip laws"
  keywords := #["parser", "combinators", "verification"]
  license := "Apache-2.0"
  licenseFiles := #["LICENSE"]
  leanOptions := #[⟨`autoImplicit, false⟩]


-- `Check`, the shared test harness: this package's suites report their counts
-- to the CI gate as a typed `Check.Outcome` (`Check.report`/`reportCounts`), not a log line.
require «formality-core» from ".." / "formality-core"


@[default_target]
lean_lib Parse where
  roots := #[`Parse]

/-- Test suite: unit vectors, round-trip properties, and hostile inputs.
    Exits non-zero on any failure. -/
@[default_target]
lean_exe parsetest where
  root := `ParseTest
  srcDir := "test"

/-! ## The proof-side gates live in the gate, not in `lake build`

Until 2026-10-22 this file declared two audit executables (`axiomaudit`, a
`sorry`/`native_decide` check, and `counttheorems`, a theorem census) and a
`check_proofs` default target that ran both on every `lake build`. They made a
no-op build cost ~140 CPU-s, once hung a merge gate for 9 h 45 min
(FP-j546v797), and were weaker copies of `fl-audit`, which the CI gate runs
on this package after its build: they skipped every `private` declaration.

Retired (FP-6kfs42k6, FP-b1aj7408; Kasper: "Retire them; fl-audit only"). A
build is now a pure compile. What they enforced is in this package's manifest
row (`formality-lake/BuildGraph/Tree.lean`): the census floor, the
`native_decide` ceiling, and the kernel's three axioms only. The row is the one
copy of those numbers; `fl-sched`'s audit stage turns it into fl-audit's
arguments, so run the gate (`agent-check`) rather than retyping them.
-/
