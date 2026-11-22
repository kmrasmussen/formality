#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-parse's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Parse` library, where the theorems that
# rule it out are stated. Run it under a memory cap: a mutant can make Lean's
# memory use grow without bound. The driver, its exit codes (0 / 1 survived /
# 2 stale / 3 duplicate label) and `retire` are formality-core/tool/mutation-driver.sh's.
#
# The mutations of the grammars that used to live in this package (JSON, HTTP)
# moved with them to their own packages' tables.
MUT_LIBS=(Parse)
mutations() {
# E1 — `rx%`'s elaborator (`Parse/Text/RegexElab.lean`): its `Lean`
# imports are meta-only, so `Parse.Text`, which re-exports it, costs an
# executable no libLean. Killed by the module's own `#lean_free_at_runtime`
# (formality-core/LeanFree.lean).
mutate "E1 RegexElab's elaborator import made run-time again" Parse/Text/RegexElab.lean \
  'public meta import Lean.Elab.Term' \
  'public import Lean.Elab.Term
public meta import Lean.Elab.Term' breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
