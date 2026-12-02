#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-cancel.sh — cancellation's hand mutations (the protocol review's
# F3 row; 2026-11-12), repeatable.
#
# X1–X2 (wrong transport DECISIONS) are retired: the machine is Ndugueo's since
# 2026-11-21 (ndugueo's tool/mutations.sh E1–E6). X3 is the dispatcher's,
# refused by `Mcp.Cancel`'s theorem. X4–X7 are
# wrong WIRING in `McpHttp.respondLive`, which no theorem can see ("you cannot
# prove a function is called"): they build, and `mcptest`'s cancellation
# checks (test/McpCancelChecks.lean) must fail. Run from formality-mcp/ inside
# `nix develop`, under a memory cap.
#
#   tool/mutations-cancel.sh           preflight, baseline build, every mutation
#   tool/mutations-cancel.sh --check   preflight only (seconds, no build)
#   ONLY=X4 tool/mutations-cancel.sh   just X4
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's; the gate runs `--check`.
# Split 2026-11-20: X4–X7, the wiring in `McpHttp.respondLive`
# that only the binding's suite sees, are ndugueo-mcp's
# tool/mutations-cancel.sh.
MUT_LIBS=(Mcp)
mutations() {
retire "X1 a close in flight does not cancel the work" "2026-11-21: the transport's machine moved to Ndugueo (Ndugueo.EventsThen.step); the same mutant is ndugueo's tool/mutations.sh E5, refused by Ndugueo.EventsThen.run_in_flight_closed"
retire "X2 closeSpec's counter is the real machine" "2026-11-21: closeSpec moved to Ndugueo.EventsThenTheory; the same mutant is ndugueo's tool/mutations.sh E6"
# X3: mkCall before cancellation existed — progress never asks.
mutate "X3 a cancelled request's progress is handed to the transport" Mcp/Server.lean \
  '        if ← scope.cancelled then pure ()
        else scope.emit (progressNotification tok p t msg)' \
  '        scope.emit (progressNotification tok p t msg)' breaks:mkCall_cancelled_silent
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
