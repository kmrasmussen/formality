#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-cancel.sh — cancellation's hand mutations (MCP 2026-07-28,
# "Cancellation"), repeatable.
#
# X1–X3 are wrong DECISIONS (the framework's and the dispatcher's, in their own
# tables). X4–X7 are
# wrong WIRING in `Ndugueo.EventsThen.answer` and `McpHttp.respondLive`, which no theorem can see ("you cannot
# prove a function is called"): they build, and `mcpndugueotest`'s cancellation
# checks (test/McpCancelChecks.lean) must fail. Run from ndugueo-mcp/ inside
# `nix develop`, under a memory cap.
#
#   tool/mutations-cancel.sh           preflight, baseline build, every mutation
#   tool/mutations-cancel.sh --check   preflight only (seconds, no build)
#   ONLY=X4 tool/mutations-cancel.sh   just X4
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's; `--check` is cheap enough to run
# before every build.
MUT_LIBS=(McpNdugueo)
mutations() {
# The wiring is Ndugueo's `EventsThen.answer`
# and `McpHttp.respondLive`'s scope; the entries follow it there.
# X4: the hand-over waits for the transport only. A handler inside
# its send when the client leaves is never released (the thread leak).
mutate "X4 the hand-over waits for the transport only" ../ndugueo/Ndugueo/EventsThen.lean \
  '  let _ ← IO.waitAny [Task.map (sync := true) (fun _ => ()) sent, Task.map (sync := true) (fun _ => ()) left]' \
  '  let _ ← IO.wait sent' suite:mcpndugueotest
# X5: the machine decides to cancel; the transport does not do it.
mutate "X5 the cancelWork action is not performed" ../ndugueo/Ndugueo/EventsThen.lean \
  '      | .cancelWork => liftM (m := BaseIO) do gone.cancel .cancel; work.cancel .cancel' \
  '      | .cancelWork => pure ()' suite:mcpndugueotest
# X6: the handler is never told.
mutate "X6 the request's scope is never cancelled" McpNdugueo/Http.lean \
  '      let scope : Scope IO := { emit := fun n => emit (encodeNotification n).val, cancelled := ctx.isCancelled }' \
  '      let scope : Scope IO := { emit := fun n => emit (encodeNotification n), cancelled := pure false }' suite:mcpndugueotest
# X7: a client that leaves before the first item: the close never reaches the machine.
mutate "X7 a close before the first item is not fed to the machine" ../ndugueo/Ndugueo/EventsThen.lean \
  '    | none => observe .closed' \
  '    | none => pure []' suite:mcpndugueotest
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
