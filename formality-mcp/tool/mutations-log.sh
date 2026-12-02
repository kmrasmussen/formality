#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-log.sh — logging's hand mutations (the protocol review's `log/`
# clauses; 2026-11-22), repeatable.
#
# L1–L3 are wrong DECISIONS in `Mcp.mkCall`'s binding — a message's
# eligibility — each refused by a theorem in `Mcp.Log` (`levelSpec`'s counter
# is L1's whole family). L4 is the WIRING that carries the server's declaration
# to that binding: it looks like the kind of call site no theorem can see
# ("you cannot prove a function is called"), and it is NOT — `Mcp.Dispatch`'s
# `serve_toolsCall` states the dispatcher's answer as the handler applied to
# `mkCall ... s.logging`, so passing `true` is refused by that equation. The
# socket-level witness is ndugueo-mcp's `McpLoggingChecks` (a server
# with `logging := false`), which the library never gets to run.
# Run from formality-mcp/ inside `nix develop`, under a memory cap.
#
#   tool/mutations-log.sh           preflight, baseline build, every mutation
#   tool/mutations-log.sh --check   preflight only (seconds, no build)
#   ONLY=L1 tool/mutations-log.sh   just L1
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's; the gate runs `--check`.
MUT_LIBS=(Mcp)
mutations() {
# L1: the level filter dropped — every message a handler logs is sent, at
# whatever level, to a request that asked for any level. The pre-2026-07-28
# `sendLoggingMessage`; `levelSpec`'s counter `mkCallUnfiltered` is its model.
mutate "L1 a message below the requested level is sent" Mcp/Server.lean \
  '          if !requested.admits level then pure ()' \
  '          if false then pure ()' breaks:mkCall_log_below
# L2: a request that asked for nothing is treated as having asked for the
# message's own level — the first thing a session-wide logger gets wrong.
mutate "L2 a request with no _meta.logLevel receives messages" Mcp/Server.lean \
  '        | none => pure ()' \
  '        | none => scope.emit (logNotification level logger data)' breaks:mkCall_log_no_level
# L3: the capability gate dropped — a server that never declared `logging`
# emits anyway (the "Servers that emit … MUST declare" clause).
mutate "L3 a server that declares no logging capability emits" Mcp/Server.lean \
  '      if !logs then pure ()' \
  '      if false then pure ()' breaks:mkCall_log_undeclared
# L4 (re-targeted 2026-12-02: the dispatcher is a plan, the call is `.call (.tool ..)`): the dispatcher never reads the server's declaration — every server can
# emit, whatever `server/discover` advertises. Refused by the dispatcher's own
# equation for a tools/call, not only by the socket check.
mutate "L4 the dispatcher passes `true` for the server's logging declaration" Mcp/Server.lean \
  '                .call (.tool t input (mkCall scope caps rs st s.logging)) fun o =>' \
  '                .call (.tool t input (mkCall scope caps rs st true)) fun o =>' breaks:serve_toolsCall
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
