#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-client-schema.sh — the client's schema checks (the protocol
# review's M5b row; 2026-11-12), repeatable.
#
# C1, C2, C4 are wrong DECISIONS, refused by `Mcp.Client`'s theorems. C3 and
# C5 are wrong WIRING — `Connection.send` building its message, or reading its
# result, around the checks — which no theorem can see ("you cannot prove a
# function is called"): the `#uses` pins in test/McpGuards.lean refuse them.
# C6 (retired) and C7 are behaviour only `mcptest`'s client checks see
# (test/McpClientSchemaChecks.lean). Run from formality-mcp/ inside
# `nix develop`, under a memory cap.
#
#   tool/mutations-client-schema.sh           preflight, baseline build, every mutation
#   tool/mutations-client-schema.sh --check   preflight only (seconds, no build)
#   ONLY=C3 tool/mutations-client-schema.sh   just C3
#
# P1–P12 (2026-11-12) are the
# listing and the re-listing (`Mcp.ClientListing`): P1–P9 wrong decisions,
# refused by its theorems and Specs; P10 wrong wiring, refused by the `#uses`
# pin of `relistOnce`; P11, P12 behaviour `mcptest`'s listing checks see.
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's.
MUT_LIBS=(Mcp McpGuards)
mutations() {
mutate "C1 a tools/call is built without checking it (the client before)" Mcp/Client.lean \
  '  if method = .toolsCall then
    match callOf params with' \
  '  if False then
    match callOf params with' breaks:outgoing_toolsCall
mutate "C2 arguments that fail the inputSchema are sent anyway" Mcp/Client.lean \
  '    | .error e => .error (.argumentsInvalid name e)' \
  '    | .error _ => .ok ()' breaks:outgoing_toolsCall
mutate "C3 Connection.send builds its message around outgoing" Mcp/Client.lean \
  '  let req ← match Core.outgoing t id method rm params with' \
  '  let req ← match (Except.ok (Core.request id method rm params) : Except ClientError JsonValue) with' breaks
mutate "C4 structuredContent that fails the outputSchema is returned as a result" Mcp/Client.lean \
  '    | .error e => .error (.outputInvalid tool.name e)' \
  '    | .error _ => .ok ()' breaks:checkResult_conforms
mutate "C5 Connection.send returns a tools/call result unchecked" Mcp/Client.lean \
  '          match Core.checkResult tool res with' \
  '          match (Except.ok () : Except ClientError Unit) with' breaks
retire "C6 x-mcp-header not stripped (every tool that mirrors an argument refused)" \
  "since 2026-11-16 formality-json-schema reads a name no 2020-12 vocabulary defines as an annotation (2020-12 §6.5), so x-mcp-header no longer refuses a tool and stripMirrors, which existed only to dodge that refusal, is gone; MCP's placement rule is Http.headerParams' (mcptest's x-mcp-header checks)"
mutate "C7 a call before any listing is sent against the empty table (refused as notListed)" Mcp/Client.lean \
  '      unless (← c.tools.get).knows name do' \
  '      unless true do' suite:mcptest
mutate "P1 nextCursor ignored: the first page is the list (the client before)" Mcp/ClientListing.lean \
  '      match page.next with
      | none => pure (.ok [page.result])' \
  '      match (none : Option String) with
      | none => pure (.ok [page.result])' breaks:go_chain
mutate "P2 a cursor seen twice is followed again (a looping server is read to the page bound)" Mcp/ClientListing.lean \
  '        if sent.contains c then pure (.error (lift (.cursorRepeated c)))' \
  '        if false then pure (.error (lift (.cursorRepeated c)))' breaks:go_requests
mutate "P3 an empty nextCursor read as the end of the list" Mcp/ClientListing.lean \
  '  | some (.str c) => .ok ⟨result, some c⟩' \
  '  | some (.str c) => .ok ⟨result, if c.isEmpty then none else some c⟩' breaks:ToolsPage.read_string
mutate "P4 the table is the last page's" Mcp/ClientListing.lean \
  '  ToolTable.ofDescriptors (pages.flatMap descriptorsOf)' \
  '  ToolTable.ofDescriptors ((pages.getLast?.map descriptorsOf).getD [])' breaks:ToolTable.ofPages_complete
mutate "P5 a refused call is retried twice after the re-listing" Mcp/ClientListing.lean \
  '      | .ok () => call' \
  '      | .ok () => do let _ ← call; call' breaks:relistOnce_trace
mutate "P6 every refusal sends the client back to tools/list" Mcp/ClientListing.lean \
  '  | .error e =>
    if relistsOn e then
      match ← relist with
      | .ok () => call' \
  '  | .error e =>
    if true then
      match ← relist with
      | .ok () => call' breaks:relistOnce_relists_iff
mutate "P7 HeaderMismatch (-32020) not re-listed for" Mcp/Client.lean \
  '  | .peer c _ _ => c == ErrorCode.headerMismatch.toInt || c == ErrorCode.invalidParams.toInt' \
  '  | .peer c _ _ => c == ErrorCode.invalidParams.toInt' breaks:relistsOn_iff
mutate "P8 pagesSpec's counter is the real lister" Mcp/ClientListing.lean \
  '  counter := firstPageOnly' \
  '  counter := fun srv maxPages => listPages (m := Id) id srv maxPages' breaks:pagesSpec
mutate "P9 relistOnceSpec's counter bounded at one round (it is the real driver then)" Mcp/ClientListing.lean \
  '  counter := untilAccepted 1000' \
  '  counter := untilAccepted 1' breaks:relistOnceSpec
mutate "P10 Connection.call sends a tools/call around relistOnce (no re-listing)" Mcp/Client.lean \
  '    Listing.relistOnce Core.relistsOn (c.sendVersioned method params) c.relist' \
  '    c.sendVersioned method params' breaks
mutate "P11 the table learned from the first page only" Mcp/Client.lean \
  '  | .ok pages => c.learn pages; return .ok pages' \
  '  | .ok pages => c.learn (pages.take 1); return .ok pages' suite:mcptest
mutate "P12 the caller handed the first page as the list" Mcp/Client.lean \
  '    if params.isEmpty then return (← c.listTools).map (.complete ∘ joinPages)' \
  '    if params.isEmpty then return (← c.listTools).map (.complete ∘ fun ps => ps.headD .null)' suite:mcptest
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
