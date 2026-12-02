#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-http-client's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the target it names, where the theorem that rules it out is stated. Run
# inside `nix develop`, under a memory cap. The driver, its exit codes
# (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's.
#
# These entries were formality-tls's until 2026-11-19, when the HTTP/1.1
# client moved here: C1–C5 (RFC 9112's client chunked rows and obs-fold), T6
# and E1–E6 (the trust
# boundary carried into the exchange). Labels, patterns and killers are
# unchanged; the files are their new paths — `HttpCore.lean` is
# `HttpClient/Http1.lean`, `Http.lean` `HttpClient/Live/Http1.lean`,
# `Confidential.lean` and `Fetch.lean` under `HttpClient/Live/` — and the
# audit they were built at, formality-tls's `policyaudit`, is
# `HttpClientAudit` here. This package's earlier hand-run mutations (M1–M7 and
# the rest) are not yet transcribed.
MUT_LIBS=(HttpClientLive HttpClientKernelChecked)
# `HttpClientLive` builds the pure `HttpClient` modules it imports (the
# reader, the builder and `session` are `HttpClient.Http1`).
# `HttpClientKernelChecked` holds `parseResponseBytes_obsFold`, the closed
# kernel run of the reader; C5 must build it too.
mutations() {
# RFC 9112 §6.1/§7.1 — "A recipient MUST be able to parse and decode the
# chunked transfer coding." Only the completeness theorem
# (`parseResponseBytes_chunked`) refuses C1: the soundness one
# (`frameBody_chunked`) holds vacuously of a client that never returns a
# chunked body.
mutate "C1 the client refuses every chunked response (chunked unsupported)" HttpClient/Http1.lean \
  '      | .ok cb => .ok cb.data' \
  '      | .ok _ => .error (.decode "chunked transfer coding not supported")' breaks
mutate "C2 the framing decision reads chunked as close-delimited (the coding left on the content)" HttpClient/Http1.lean \
  '    | .contentLength n => .length n
    | .chunked => .chunked' \
  '    | .contentLength n => .length n
    | .chunked => .untilClose' breaks
mutate "C3 chunkedSpec's implementation is the undecoding reader (the Spec must refuse it)" HttpClient/Http1.lean \
  '  impl := parseResponseBytes' \
  '  impl := undecodingReader' breaks:chunkedSpec
mutate "C4 finalHead hands back the whole input, head included, as the body" HttpClient/Http1.lean \
  '      else .ok (head, rest)' \
  '      else .ok (head, raw)' breaks
# RFC 9112 §5.2 — "A user agent … MUST replace each received obs-fold with one
# or more SP octets prior to interpreting the field value." (row `5.2-4`).
# The client reading heads as received
# is the client before 2026-11-11, which refused every folded response.
mutate "C5 the client reads a response head as received (obs-fold refused, as before)" HttpClient/Http1.lean \
  '    match Rfc9112.parseResponseHead raw with' \
  '    match Rfc9112.parseResponseHeadAt (Parse.Cursor.ofByteArray raw) with' breaks
# T6 (and E1, E4 below) are refused by TYPE: the connection a pinned dial
# returns is indexed by the name its certificate was checked against, so
# checking the address instead does not elaborate where the name is owed.
# `unrepresentable` since 2026-11-12: as `breaks` it ran VACUOUS under the
# driver, which does not count an error at the edit as a property refusing it.
mutate "T6 a peer's pinned dial checks the certificate against the address, not the name" HttpClient/Live/Confidential.lean \
  '    match ← connectPinnedWith .verifying (showAddr a) host port with' \
  '    match ← connectPinnedWith .verifying (showAddr a) (showAddr a) port with' unrepresentable .:HttpClientAudit
# The evidence, carried into the exchange (2026-11-11). A response
# is a `Received host` holding the `Tls.Conn host` it was read over, and a
# fetched document a `Fetched p.tls host` holding its `ConnectionTo`. E1 and E4
# are the counter the dispatch named — an exchange that dials one host and
# reports another — and are killed by TYPE; E2 is the remaining freedom (which
# of a host's connections is reported), killed by `sessionSpec`.
mutate "E1 an exchange dials another host than the one it reports" HttpClient/Live/Http1.lean \
  '  exchangeOn (Tls.connectVia transport host port) authority r' \
  '  exchangeOn (Tls.connectVia transport "evil.example" port) authority r' unrepresentable
mutate "E2 sessionSpec's implementation reads over a second connection and reports the first" HttpClient/Http1.lean \
  '  impl := @session' \
  '  impl := redialingSession' breaks:sessionSpec
mutate "E3 a session reports the connection without having read over it (reads over a redial)" HttpClient/Http1.lean \
  '      let got ← w.readAll c
      w.close c' \
  '      let got ← (do match ← connect with | .ok c2 => w.readAll c2 | .error e => pure (.error e))
      w.close c' breaks
mutate "E4 a fetch checks the certificate against the address it dialled, not the URL's host" HttpClient/Live/Fetch.lean \
  '          Tls.connectPinnedWith p.tls (showAddr addr) t.host t.port)' \
  '          Tls.connectPinnedWith p.tls (showAddr addr) (showAddr addr) t.port)' unrepresentable .:HttpClientAudit
mutate "E5 a second mint of Fetched: a document from a cache, labelled as fetched" HttpClient/Live/Fetch.lean \
  "/-- **A document fetched under a verifying policy" \
  "private def Fetched.ofCache {tls : Tls.Policy} {host : String} (k : Tls.ConnectionTo tls host) (body : String) : Fetched tls host := ⟨k, body, none, \"cache\"⟩

/-- **A document fetched under a verifying policy" breaks .:HttpClientAudit
# P1 (MCP authorization, §access-token-privilege-restriction — "The MCP server
# MUST NOT pass through the token it received from the MCP client"). The
# plausible wrong chooser is the identity: spend whichever token is in hand,
# the caller's included. `spendMinted_minted` is the property's own impl proof,
# so the mutant dies there (the Spec's `satisfies` field is that theorem).
mutate "P1 the outbound bearer chooser forwards the inbound one (spend whatever is in hand)" HttpClient/Credential.lean \
  'def spendMinted (h : Held) : Option Held := (h.upstream?).map Held.minted' \
  'def spendMinted (h : Held) : Option Held := some h' breaks:spendMinted_minted
mutate "E6 Received is minted outside exchangeOn: a response wrapped with any connection" HttpClient/Live/Http1.lean \
  "/-- **The peer this response came from is authenticated for \`host\`.** -/" \
  "private def Received.wrap {host : String} (k : Tls.Conn host) (r : RawResponse) : Received host := ⟨k, r⟩

/-- **The peer this response came from is authenticated for \`host\`.** -/" breaks .:HttpClientAudit
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
