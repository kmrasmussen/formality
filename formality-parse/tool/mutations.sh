#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-parse's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Parse` library, where the theorems that
# rule it out are stated. Run under a memory cap (CLAUDE.md, "Cap build
# memory"). The driver, its exit codes (0 / 1 survived / 2 stale) and `retire`
# are formality-core/tool/mutation-driver.sh's.
#
# Started 2026-11-11 with the Lean-free JSON value (FP-3zqf1b9n,
# branch agent-json-value): `JsonValue.parse_print`, the propositional round
# trip, and `JsonValue.parse_eq_listJson`, the simulation that carries the
# grammar theorems over. The package's earlier hand-run mutations are recorded
# in NOTES.md (ListJson, Size, Distinct, Request.Distinct) and not yet
# transcribed here. H1–H12 (RFC 9112's recipient MUSTs) were added 2026-11-11.
# R1 (the elaborator split, FP-vpemghft) was added 2026-11-11.
MUT_LIBS=(Parse)
mutations() {
# E1 — `rx%`'s elaborator (`Parse/Text/RegexElab.lean`, FP-vpemghft): its `Lean`
# imports are meta-only, so `Parse.Text`, which re-exports it, costs an
# executable no libLean. Killed by the module's own `#lean_free_at_runtime`
# (formality-core/LeanFree.lean).
mutate "E1 RegexElab's elaborator import made run-time again (the pre-FP-vpemghft header)" Parse/Text/RegexElab.lean \
  'public meta import Lean.Elab.Term' \
  'public import Lean.Elab.Term
public meta import Lean.Elab.Term' breaks
# H1–H12 and S3–S4 moved to formality-rfc9112, S1–S2 to formality-rfc9110,
# with their modules (slice S3 of the parse split, FP-4c4rb0ds); S5 to
# formality-rfc8259 and S6 retired at S1 (FP-q4qxw1zn). E1 is the core's.
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
