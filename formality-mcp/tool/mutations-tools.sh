#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-tools.sh — the tool surface's hand mutations (slice S4;
# `McpToolSurface`, 2026-11-10), repeatable.
#
# Each mutation is a plausible wrong implementation of the compatibility
# relation on tool surfaces; each must BREAK the build of the libraries that
# state the theorems ruling it out. Run from formality-mcp/ inside
# `nix develop`, under a memory cap.
#
#   tool/mutations-tools.sh           preflight, baseline build, every mutation
#   tool/mutations-tools.sh --check   preflight only (seconds, no build)
#   ONLY=T1 tool/mutations-tools.sh   just T1
#
# The driver, its exit codes and `retire` are formality-core/tool/mutation-driver.sh's;
# the gate runs `--check` (the workspace gate's mutations step, declared in this
# package's own row).
MUT_LIBS=(Mcp McpToolSurface McpAuthz)
mutations() {
# T1: results read by a bare decoder, not a validating client — an added
# result field becomes "compatible" even for a release that published its
# result schemas closed. `added_result_field_breaks_closed_era`, `carries_refl`.
mutate "T1 structuredContent read by a bare decoder (Reader.client), not a validating client" McpToolSurface.lean \
  'def resultReader : Reader := .server' \
  'def resultReader : Reader := .client' breaks
# T2: a cached tool the served list lacks is skipped. `breaks_sound`.
mutate "T2 a removed tool is not a break" McpToolSurface.lean \
  '    | none => [.removed c.name]' \
  '    | none => []' breaks
# T3: the argument direction swapped (the served schema checked against the
# cached one — "the new server accepts less" read as "more").
# `compatible_refuses_retyping`, `breaks_sound`.
mutate "T3 arguments compared served -> cached" McpToolSurface.lean \
  '  wireBreaks c.name .arguments argumentReader c.input s.input ++' \
  '  wireBreaks c.name .arguments argumentReader s.input c.input ++' breaks
# T4: a served tool that dropped its outputSchema passes. `entryBreaks_nil`.
mutate "T4 a dropped outputSchema is not a break" McpToolSurface.lean \
  '   | some _, none => [.resultDropped c.name]' \
  '   | some _, none => []' breaks
# T5: the ledger rule checks only the newest release (results do not
# compose, so older cached lists must be checked too). `problems_nil_serves`.
mutate "T5 the ledger protects only the newest release" McpToolSurface.lean \
  '  l.unretired.flatMap fun r => (breaks r.surface now).map (r.name, ·)' \
  '  l.unretired.getLast?.toList.flatMap fun r => (breaks r.surface now).map (r.name, ·)' breaks
# T6: the Spec's counter made the real checker — `rejects` must fail. The
# refusal is `compatibleSpec`'s own `rejects` field (a proof that "same names"
# is unsound cannot prove the real checker is), in the mutated declaration —
# so the killer is named (formality-core's mutation driver calls that the
# named-killer rule; the same shape appears in the sign-in glue's table). VACUOUS as a
# bare `breaks` until 2026-11-12.
mutate "T6 compatibleSpec's counter is the real checker" McpToolSurface.lean \
  '  counter := sameNames' \
  '  counter := compatible' breaks:compatibleSpec
# T7: a trust widening is not a break — the relation before annotations were
# recorded (2026-11-10). `widening_breaks`, `trustSpec`, `hintBreaks_nil`.
mutate "T7 a widened annotation is not a break" McpToolSurface.lean \
  '    if permitsServed served p && !permitsCached cached p then some (.widened tool p cached.isSome)' \
  '    if false then some (.widened tool p cached.isSome)' breaks
# T8: an absent readOnlyHint read as true — the spec's default is false, so a
# tool that never claimed read-only would count as one. `unannotated_permits_all`.
mutate "T8 an absent readOnlyHint read as read-only" McpToolSurface.lean \
  '  | .modifies => !(h.readOnly.getD false)' \
  '  | .modifies => !(h.readOnly.getD true)' breaks
# T9: the cached release's publication ignored — results judged against the
# closed emitted shape even when it published them open (the publication rule
# undone in the relation). `added_result_field_forward`, `added_result_field_rollback`.
mutate "T9 an open-published result schema judged as closed" McpToolSurface.lean \
  '    | .open => w.opened' \
  '    | .open => w' breaks
# T10: the descriptor publishes the result's schema as a request's (closed).
# `Mcp.descriptor_directions`.
mutate "T10 a tool's outputSchema published closed" Mcp/Tool.lean \
  '    outputSchema := t.outputSchema?.map ApiCompat.Direction.response.publish' \
  '    outputSchema := t.outputSchema?.map ApiCompat.Direction.request.publish' breaks
# T11: the descriptor publishes the arguments' schema as a response's (open):
# the server refuses arguments the published schema admits. `Mcp.descriptor_directions`.
mutate "T11 a tool's inputSchema published open" Mcp/Tool.lean \
  '    inputSchema := ApiCompat.Direction.request.publish t.inputSchema' \
  '    inputSchema := ApiCompat.Direction.response.publish t.inputSchema' breaks
# T16: a page serves `limit + 1` elements -- `page_items` (and so
# every page-length theorem) is about `rest.take limit`, and says so.
mutate "T16 a page is one element longer than its limit" Mcp/Page.lean \
  '      | some rest => .ok (rest.take limit, nextOf key rest limit)' \
  '      | some rest => .ok (rest.take (limit + 1), nextOf key rest limit)' breaks
# T17: the cursor names the page's FIRST element, so the next page
# starts inside this one -- `chain_flatten` (the pages are the listing, once)
# and `nextOf_eq_some` refuse it.
mutate "T17 the next cursor names the page's first element" Mcp/Page.lean \
  '  if rest.length ≤ limit then none else (rest.take limit).getLast?' \
  '  if rest.length ≤ limit then none else (rest.take limit).head?' breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
