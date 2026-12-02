#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-api-compat's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `ApiCompat` library (roots `ApiCompat` and `ApiCompat.All`), where the
# theorems that rule it out are stated. Run under a memory cap (CLAUDE.md,
# "Cap build memory"). The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label)
# and `retire` are formality-core/tool/mutation-driver.sh's; the gate runs
# `--check`.
#
# Moved from the web framework's table with the model (2026-11-19), unchanged
# but for the paths.
MUT_LIBS=(ApiCompat)
mutations() {
# --- Publication: requests closed, responses open -----------
# (`ApiCompat.Theory.publicationSpec`)
mutate "P1 opening leaves an object's own refusal in place" ApiCompat/Shape.lean \
  "  | .obj fs _ => .obj fs.opened .open" \
  "  | .obj fs ex => .obj fs.opened ex" breaks
mutate "P2 a response published as validated (closed)" ApiCompat/Shape.lean \
  "  | .response, s => s.opened" \
  "  | .response, s => s" breaks
mutate "P3 a request published open (the guardrail advertised away)" ApiCompat/Shape.lean \
  "  | .request, s => s
  | .response, s => s.opened" \
  "  | .request, s => s.opened
  | .response, s => s.opened" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
