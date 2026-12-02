#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-json.sh — MCP on the stack's JSON, repeatable.
#
# U1–U6: the protocol layer's `json-unique-names` rules and the decoders that
# moved from `Lean.Json` to formality-json, each refused by the theorem that
# states it. L0: a `Lean` import in a leaf library whose own pin was removed,
# refused by test/McpGuards.lean's `#forbid_runtime_imports` (the closure
# check, which no per-module pin then reaches first). L:<module>: a `Lean`
# import in each run-time module, refused by that module's own
# `#lean_free_at_runtime` (built alone, so the module's own pin is what
# answers). Run from formality-mcp/ inside `nix develop`, under a memory cap.
#
#   tool/mutations-json.sh           preflight, baseline build, every mutation
#   tool/mutations-json.sh --check   preflight only (seconds, no build)
#   ONLY=U1 tool/mutations-json.sh   just U1
#
# The driver, its exit codes and its expectation words are
# formality-core/tool/mutation-driver.sh's; the gate runs `--check`.
MUT_LIBS=(Mcp McpGuards McpKernelChecked)
PIN='meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)'
mutations() {
# U1: the dispatcher reads params whose names repeat (what `Lean.Json`'s map left).
mutate "U1 params naming a member twice reach the dispatcher" Mcp/Server.lean \
  '  if let some (path, k) := req.params.bind Json.repeatIn then
    throw (.invalidParams s!"params name the member {k} more than once{repeatAt path}")' \
  '  -- (no repeated-name check)' breaks:serve_repeated_params
# U2: refusesRepeatsSpec's counter made the real dispatcher — its `rejects` must refuse it.
mutate "U2 refusesRepeatsSpec's counter is the real dispatcher" test/McpKernelChecked.lean \
  '    counter := collapsingServe' \
  '    counter := fun s now fresh req => serve s now fresh noEmit req' breaks:refusesRepeatsSpec
# U3: an envelope naming a member twice is read anyway.
mutate "U3 a repeated envelope member is read" Mcp/Wire.lean \
  '    match Parse.firstRepeated (Json.names kvs) with
    | some k => .invalid none (.invalidRequest s!"the message names the member {k} more than once")' \
  '    match (none : Option String) with
    | some k => .invalid none (.invalidRequest s!"the message names the member {k} more than once")' \
  breaks:decodeIncoming_repeated
# U4: the client hands up a response with a repeated name deep inside it.
mutate "U4 a response repeating a name deep inside is handed up" Mcp/Client.lean \
  '        match _root_.Json.repeatIn j with' \
  '        match (none : Option (List _root_.Json.Step × String)) with' breaks:decodeResponse_unique
# U5: the client sends params naming a member twice.
mutate "U5 params naming a member twice are sent" Mcp/Client.lean \
  '  match paramsProblem? params with' \
  '  match (none : Option String) with' breaks:outgoing_distinct
# U6: the old `isError`: anything but a boolean read as absent (false).
mutate "U6 an ill-typed isError is read as false" Mcp/Types.lean \
  '             isError := (← Json.Reader.field (α := Option Bool) "isError" ms).getD false }' \
  '             isError := ((Json.Reader.field (α := Option Bool) "isError" ms).toOption.bind id).getD false }' \
  breaks:callToolResult_isError_illTyped
# U7: framing substituted for the message's own text (`""` for a value the
# printer refuses). `frame` takes a `Mcp.Message`, whose depth is the type's, so
# the only plausible mutation left is the empty-line fallback: `frame_parse`
# (the text reads back as the message) refuses it. Until then the killer was
# `frame_eq_print`, and before that `frameText`'s line check.
mutate "U7 an empty line for a message the printer refuses" Mcp/Wire.lean \
  '  m.print' \
  '  (JsonValue.print m.val).getD ""' breaks:frame_parse
# S1–S3 (S3 retired), H1, K1–K3: the HTTP binding's standards-defined pieces.
# S1: the SSE renderer leaves the last event unterminated (events joined by a
# blank line) — a WHATWG reader discards it, and in MCP it is the response.
mutate "S1 the last SSE event left undispatched (parseSse_renderLines)" Mcp/Http.lean \
  '  Whatwg.EventStream.encodeString (lines.map sseFrameOf)' \
  '  String.ofList ("\n\n".toList.intercalate ((lines.map sseFrameOf).map fun f => (Whatwg.EventStream.encodeFrame f).dropLast.dropLast))' \
  breaks:parseSse_renderLines
# S2: renderLinesSpec's counter made the real renderer — its `rejects` must refuse it.
mutate "S2 renderLinesSpec's counter is the real renderer" Mcp/Http.lean \
  '  counter := separatedLines' \
  '  counter := renderLines' breaks:renderLinesSpec
# S3 (retired 2026-11-15): the frame check forgot CR.
retire "S3 a framed message may hold a CR (frameText_no_eol)" \
  "frameText, the CR/LF re-scan it weakened, was deleted: frame is formality-rfc8259's printer alone, and frame_no_eol cites JsonValue.print?_no_eol. A CR in a framed message is now a slip in the printer, owned by rfc8259: print?_noControl states it for every control (CR included), N1 shows lineSafeSpec has teeth and N2 kills a raw LF. Neither mutates CR; a raw-CR escape was measured by hand (2026-11-15) and is refused first by the read-back lemma runs_stringChar_return (Rfc8259/StringRT.lean)."
# S4–S6 (retired 2026-11-22; S7, the JSON body side, was retired with them in
# ndugueo-mcp's mutations-auth.sh): a message `frame` refused was answered with
# the `internal` error carrying its id, the same line on every delivery. `frame`
# is total now and a `Mcp.Message` cannot be unframeable, so the renderer has
# nothing to drop (S4), the `CarriesEach` Spec has no false renderer to exhibit
# (S5), and the stand-in error has no place to be forgotten (S6). The property
# they protected is `Mcp.Http.parseSse_renderSse`, which is now unconditional.
retire "S4 an unframeable message left out of the stream" \
  "made unrepresentable: renderSse takes List Mcp.Message; parseSse_renderSse is unconditional"
retire "S5 carriesEachSpec's counter is the real renderer" \
  "made unrepresentable: a Message frames by its type, so there is no dropping renderer over messages"
retire "S6 the stand-in error without the request's id" \
  "made unrepresentable: frameOrError and unframeable are deleted; a Message is framed as itself"
# H1: an x-mcp-header value that is not an RFC 9110 token is mirrored.
mutate "H1 a non-token x-mcp-header mirrored (annotationOf_token)" Mcp/Http.lean \
  '    else if !Rfc9110.isToken h.toList then .error s!"x-mcp-header '"'"'{h}'"'"' is not an HTTP token"' \
  '    else if false then .error s!"x-mcp-header '"'"'{h}'"'"' is not an HTTP token"' \
  breaks:annotationOf_token
# K1: a _meta prefix label read as a DNS host label (may start with a digit).
mutate "K1 a _meta label may start with a digit (labelOk_iff)" Mcp/Meta.lean \
  '    c.isAlpha && (l.getLast?.map Char.isAlphanum).getD false' \
  '    c.isAlphanum && (l.getLast?.map Char.isAlphanum).getD false' breaks:labelOk_iff
# K2: keyGrammarSpec's counter made the real checker.
mutate "K2 keyGrammarSpec's counter is the real checker" Mcp/Meta.lean \
  '  counter := hostValidChars' \
  '  counter := validChars' breaks:keyGrammarSpec
# K3: the reserved check reads the FIRST label (`mcp.example/` reserved,
# `io.modelcontextprotocol/` not).
mutate "K3 reserved by the first label (reservedChars_prefixed)" Mcp/Meta.lean \
  '  | some (some (_ :: second :: _), _) =>' \
  '  | some (some (second :: _), _) =>' breaks:reservedChars_prefixed
# L0: the closure check itself — a leaf library's pin removed and `Lean` imported.
mutate "L0 a Lean import where the module's own pin was removed (McpDelegation)" McpDelegation.lean \
  "$PIN

-- No \`Lean*\` module at run time, here or below.
#lean_free_at_runtime" \
  'public import Lean.Data.Json.Basic' breaks
# L:<module>: each run-time module's own pin. (The binding's modules —
# `McpNdugueo.Http`, `.Http.Introspection`, `.Http.Push`, `.Authz` — are
# ndugueo-mcp's tool/mutations-json.sh.)
for f in Mcp.lean Mcp/JsonRpc.lean Mcp/Message.lean Mcp/Meta.lean Mcp/Error.lean Mcp/Types.lean Mcp/Mrtr.lean \
    Mcp/Tool.lean Mcp/State.lean Mcp/Server.lean Mcp/Principal.lean Mcp/PrincipalAead.lean \
    Mcp/Dispatch.lean Mcp/Cancel.lean Mcp/Wire.lean Mcp/Stdio.lean Mcp/Legacy.lean Mcp/Channel.lean \
    Mcp/StdioLegacy.lean Mcp/ClientSchema.lean Mcp/Client.lean Mcp/Http.lean Mcp/Theory.lean \
    McpHttpClient.lean \
    McpHttpClient/Url.lean McpHttpClient/Discovery.lean McpHttpClient/AuthMachine.lean \
    McpHttpClient/Auth.lean McpHttpClient/Response.lean McpAuthz/Core.lean McpAuthz/Surface.lean \
    McpToolSurface.lean McpDelegation.lean; do
  m=${f%.lean}; m=${m//\//.}
  mutate "L:$m a Lean import in $m" "$f" "$PIN" "public import Lean.Data.Json.Basic
$PIN" breaks ".:$m"
done
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
