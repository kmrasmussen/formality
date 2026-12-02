import Lake
open Lake DSL

require «formality-parse» from ".." / "formality-parse"
require «formality-url» from ".." / "formality-url"
require «formality-rfc8259» from ".." / "formality-rfc8259"
-- RFC 3986 (2026-10-30): the client's endpoint URL is parsed and
-- checked by `Rfc3986.Uri.dereference`; the Origin loopback filter compares
-- host values (`Rfc3986.Authority.hostValue`), not spellings.
require «formality-rfc3986» from ".." / "formality-rfc3986"
require «formality-core» from ".." / "formality-core"
-- The client reads each tool's received `inputSchema`/`outputSchema` and
-- validates calls and results against them: the reader and
-- validator are formality-json-schema's; `Json.LeanBridge.ofLean` (formality-json)
-- carries the client's `Lean.Json` to the reader's `JsonValue`.
require «formality-json» from ".." / "formality-json"
require «formality-json-schema» from ".." / "formality-json-schema"
-- The API-compatibility model: `Direction.publish` (the publication rule,
-- how a tool's schemas are published) and the shapes `McpToolSurface` compares
-- releases by. Below any web framework, so the protocol core needs no Ndugueo.
require «formality-api-compat» from ".." / "formality-api-compat"
require «formality-crypto-openssl» from ".." / "formality-crypto-openssl"
-- The native token check (`OauthOpenssl.Rfc.Rfc9068`, OpenSSL): `McpAuthorityChecks` mints real RS256
-- tokens through it. It reached this package through formality-authz's requires until the
-- authorization model became C-free; required directly now, and for the TESTS only (no library of
-- the protocol core imports it: `McpGuards` pins that). It leaves with the suites when the OpenSSL
-- host of MCP is split out.
require «formality-oauth-openssl» from ".." / "formality-oauth-openssl"
-- Server-sent events (`Mcp.Http`'s SSE framing): the WHATWG
-- event-stream encoder, required directly so the framing does not depend on a
-- module another package happens to bring in.
require «formality-event-stream» from ".." / "formality-event-stream"
-- Authorization (2026-10-15): the RS's token types and the Bearer
-- challenge (formality-oauth), and the PEP tools run under (formality-authz,
-- used only by `McpAuthz.Core`; the protocol core imports neither).
require «formality-jose» from ".." / "formality-jose"
require «formality-oauth» from ".." / "formality-oauth"
require «formality-authz» from ".." / "formality-authz"
-- RFC 9396 `authorization_details` as the client sends it: the
-- typed entries, through the base's extension slot; used only by
-- `McpHttpClient.Auth`.
require «formality-rfc9396» from ".." / "formality-rfc9396"
-- The client over Streamable HTTP (`McpHttpClient`): the declared `http.fetch`
-- and the live HTTP/1.1 client.
require «formality-http-client» from ".." / "formality-http-client"
-- `Mcp.EffectTool` (2026-11-28): a tool's footprint and its hints computed from
-- it are `Effects.Program`/`Effects.Safety`'s; the protocol core imports only
-- those two (no `Lean*` module, the audit module `Effects.Audit` stays out).
require «formality-effects» from ".." / "formality-effects"
-- `Effects.Doc`: the effects document an `EffectTool` publishes under
-- `_meta["formality/effects"]`, the one Ndugueo publishes as
-- `x-formality-effects` (Kasper K4, 2026-11-28).
require «formality-effects-doc» from ".." / "formality-effects-doc"

-- NO web framework (2026-11-20): this package is the protocol and
-- its authorization core, and requires neither `ndugueo` nor `ndugueo-native`
-- nor the sign-in glue (a separate package). The workspace's package audit
-- refuses all three, and `McpGuards` pins every root's import closure clear of
-- them. The Ndugueo binding — the HTTP
-- endpoint as a route, the endpoint as a program, the PEP's program and native
-- host, the demo and conformance servers — is ndugueo-mcp, which
-- requires this package.

package «formality-mcp» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "The Model Context Protocol, revision 2026-07-28: client and server over stdio and Streamable HTTP"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

/-- **The protocol core** — message types, tools, dispatcher, client — names no
web framework: its types derive formality-json's and
formality-json-schema's classes, its endpoint takes a clock, its tool schemas
are published through formality-api-compat, and `McpGuards` pins its run-time
import closure clear of a web framework's modules. -/
@[default_target]
lean_lib Mcp where

/-- The delegated-write contract: what "an agent acts on the
owner's behalf" must mean, stated before the grant and client-identity types
exist, with its teeth proved. Imports only `Spec`. -/
@[default_target]
lean_lib McpDelegation where

/-- MCP tools whose effects run only through formality-authz's PEP: the tools,
their compilation against a PEP, the listing and its refusals, and the PEP over
`PepOps` (`McpAuthz.Core`), and the tool surface in the API model
(`McpAuthz.Surface`). Names no framework: the PEP as a Ndugueo program, the
native host over SQLite and the PEP for the sign-in glue's admitted evidence are
ndugueo-mcp's (`McpNdugueo.Authz*`, namespace `McpAuthz`).
Separate from `Mcp`: only a server that authorizes per call links the
authorization model. -/
@[default_target]
lean_lib McpAuthz where
  roots := #[`McpAuthz.Core, `McpAuthz.Protected, `McpAuthz.Served, `McpAuthz.Surface]

/-- An MCP server's tool surface, recorded per release: the
compatibility relation both ways (`Serves`, proved sound), the files, and the
gate executable an application wires its tool list into. Separate from `Mcp`
so the protocol core does not link the compatibility checker; it names no
framework either (formality-api-compat's model, pinned in `McpGuards`). -/
@[default_target]
lean_lib McpToolSurface where
  -- `McpToolSurface.Gate`, the gate executable's `main`, imports the suite
  -- harness, so the surface module does not; built here.
  roots := #[`McpToolSurface, `McpToolSurface.Gate]

/-- The client over Streamable HTTP, via formality-http-client. Separate so the
core does not link OpenSSL's TLS. -/
@[default_target]
lean_lib McpHttpClient where

/-- **The audit's census root**: imports every library above, so
the census and the trust walk see the whole package — `Mcp`, `McpHttpClient`,
`McpAuthz.Core`, `McpToolSurface` and `McpDelegation` — rather than `Mcp`
alone. -/
@[default_target]
lean_lib McpAll where
  roots := #[`Mcp.All]

/-- Runtime checks: the production AEAD seal, end-to-end MRTR through the line
handler, wire rules, framing on hostile strings, both eras over Streamable
HTTP, the tool surface, the client's schema checks and pagination. Exits
non-zero on failure and on zero checks. The Ndugueo binding's checks are
ndugueo-mcp's `mcpndugueotest`. -/
@[default_target]
lean_exe mcptest where
  root := `McpTest
  srcDir := "test"

/-- The fixtures `mcptest` and ndugueo-mcp's `mcpndugueotest` share
(a tally, the test tools and server, the JSON builders). A library so both
suites can import it. -/
lean_lib McpTestKit where
  srcDir := "test"

/-- The attacks on delegated authority `mcptest` runs: real
RS256 tokens minted into `McpDelegation.Authority`, each attack refused by the
shipped path and let through by its Spec's counter. A library only so that
`mcptest` can import it. -/
lean_lib McpAuthorityChecks where
  srcDir := "test"

/-- The client's schema checks `mcptest` runs: a real
`Connection` over an in-process channel, watching what reaches it. A library
only so that `mcptest` can import it. -/
lean_lib McpClientSchemaChecks where
  srcDir := "test"

/-- The kernel runs of the dispatcher on closed requests: the Specs whose
`rejects` evaluates a counter, and the decoders' closed verdicts. A PLAIN file
(it evaluates formality-json's and formality-parse's procedures, whose bodies
are not exported); a library because building it IS running it. -/
@[default_target]
lean_lib McpKernelChecked where
  srcDir := "test"

/-- Compile-time refusals pinned with `#guard_msgs`, the axiom footprint of
the load-bearing theorems, and the import-closure pins that keep this package
framework-free. A library because building it IS running it. -/
@[default_target]
lean_lib McpGuards where
  srcDir := "test"

/-- Compile-time refusals of effect tools, pinned with `#guard_msgs`: a body
that performs outside its footprint does not elaborate, and a tool that writes
lists `readOnlyHint := some false`. A library because building it IS running it. -/
@[default_target]
lean_lib McpEffectToolChecks where
  srcDir := "test"

/-- The formality-mcp client driving a reference server (the Python SDK) over
stdio and Streamable HTTP; run by ndugueo-mcp's `interop/run.sh`. Not
a default target: it needs the reference SDK installed, and it REFUSES (exit
1) rather than passes when it ran zero checks. -/
lean_exe «mcp-interop-client» where
  root := `McpInteropClient
  srcDir := "test"

/-- The client under the official conformance suite (ndugueo-mcp's
`interop/conformance.sh`). -/
lean_exe «mcp-conformance-client» where
  root := `McpConformanceClient
  srcDir := "test"

/-- The client of the live authorization drive (a deployment's end-to-end
script drives it against a running authorization server). -/
lean_exe «mcp-auth-drive-client» where
  root := `McpAuthDriveClient
  srcDir := "test"
