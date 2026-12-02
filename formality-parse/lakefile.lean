import Lake
open Lake DSL

/-!
# formality-parse — total, proof-carrying parser combinators

Pure Lean: no C, no FFI, so none of the native-toolchain configuration a
package with an `extern_lib` needs. A release adds the package's `version`,
`license` and `licenseFiles` fields, the same in every released package.
-/

package «formality-parse» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "Total, proof-carrying parser combinators: the parser type indexed by consumption, its theory, round-trip laws"
  keywords := #["parser", "combinators", "verification"]
  -- Warnings are errors: a lint entry would embed the absolute build path in
  -- the .olean, making its outputs depend on where it was built.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]


-- `Check`, the shared test harness: this package's suites report their counts
-- to the runner as a typed `Check.Outcome` (`Check.report`/`reportCounts`), not a log line.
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

/-! ## The proof-side checks are not part of `lake build`

A build is a pure compile: a broken proof fails it, and nothing else runs. The
checks over the proofs — the kernel's three axioms only, no `native_decide`,
no `sorry`, and a theorem census floor — are an audit run after the build,
which computes each declaration's axioms from its body, `private` ones
included (README.md, "Axioms"). An audit declared here as a default target
would run on every build (it once cost a no-op build ~140 CPU-s), and the
earlier ones skipped every `private` declaration.
-/
