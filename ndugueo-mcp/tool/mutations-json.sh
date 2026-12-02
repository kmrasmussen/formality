#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-json.sh — the binding's share of MCP on the stack's JSON,
# repeatable.
#
# L:<module>: a `Lean` import in each run-time module of the binding, refused
# by that module's own `#lean_free_at_runtime` (built alone, so the module's
# own pin is what answers). The closure pins are test/McpNdugueoGuards.lean's.
# Run from ndugueo-mcp/ inside `nix develop`, under a memory cap.
#
#   tool/mutations-json.sh           preflight, baseline build, every mutation
#   tool/mutations-json.sh --check   preflight only (seconds, no build)
#   ONLY='L:*' tool/mutations-json.sh   just the L:<module> entries (exact
#                                       labels: quote the glob)
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's; `--check` is cheap enough to run
# before every build.
MUT_LIBS=(McpNdugueo McpNdugueoGuards)
PIN='meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)'
mutations() {
# L:<module>: each run-time module's own pin.
for f in McpNdugueo/Http.lean McpNdugueo/Http/Introspection.lean McpNdugueo/Http/Push.lean \
    McpNdugueo/Authz.lean; do
  m=${f%.lean}; m=${m//\//.}
  mutate "L:$m a Lean import in $m" "$f" "$PIN" "public import Lean.Data.Json.Basic
$PIN" breaks ".:$m"
done
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
