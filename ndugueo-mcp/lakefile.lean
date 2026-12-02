import Lake
open Lake DSL

-- The protocol and its authorization core, which name no web framework.
require «formality-mcp» from ".." / "formality-mcp"
require ndugueo from ".." / "ndugueo"
-- The native host: serving an app over Lean's own `Std.Http` is `ndugueo-native`.
require «ndugueo-native» from ".." / "ndugueo-native"
-- The resource-server role: the bearer guard, introspection and RFC 9728
-- metadata are `Oauth.ResourceServer.*` in `formality-oauth-rs`. Only the MCP
-- envelope and the principal binding are here. A sign-in layer is NOT
-- required: an MCP server is a resource server, not a relying party to a
-- provider.
require «formality-oauth-rs» from ".." / "formality-oauth-rs"
-- The resource server's native host: the OpenSSL bearer check, the
-- introspection client and the admission. The Ndugueo half of the role — the
-- guard, the DPoP route, the drive test — is served from here
-- (`OauthRsNdugueo`, `rstest`), because it is a route.
require «formality-oauth-rs-openssl» from ".." / "formality-oauth-rs-openssl"
require «formality-oauth» from ".." / "formality-oauth"
-- The policy-enforcement point's native host runs its SQL over an `Orm.Conn`.
require «formality-authz» from ".." / "formality-authz"
-- The SQLite instance of the PEP's store (the store binding and `toStore`): the
-- native host interprets the PEP over an `Orm.Conn`. `formality-mcp` itself
-- names no database.
require «formality-authz-sqlite» from ".." / "formality-authz-sqlite"
require «formality-jose» from ".." / "formality-jose"
require «formality-jose-openssl» from ".." / "formality-jose-openssl"
require «formality-crypto-openssl» from ".." / "formality-crypto-openssl"
-- Signed introspection: the introspecting admission asks the
-- authorization server through the declared `http.fetch`
-- (`HttpClient.Declared`), the one outbound primitive both hosts perform.
require «formality-http-client» from ".." / "formality-http-client"
require «formality-core» from ".." / "formality-core"

package «ndugueo-mcp» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "The Model Context Protocol on the web framework: the endpoint as a route and as a program, and the per-tool PEP's host"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

/-- **The Ndugueo binding of the protocol**. Module root `McpNdugueo` (the
package's own: two packages cannot share a root); the namespaces are
`McpHttp` (the Streamable HTTP endpoint as a Ndugueo
route: `McpNdugueo.Http*`), `McpProgram` (the endpoint as a Ndugueo program a
Worker serves, its guarded route and the Worker's admissions:
`McpNdugueo.Program*`), `McpAuthz` (the PEP as a Ndugueo program, the PEP for
the admitted evidence the resource server mints, and the native host over
SQLite: `McpNdugueo.Authz*`). `McpNdugueo` itself imports them all: the audit's
census root. The run-time closures a Worker links are pinned per module in
`McpNdugueoGuards`, not by library boundaries. -/
@[default_target]
lean_lib McpNdugueo where
  globs := #[.andSubmodules `McpNdugueo]

/-- **The OAuth resource-server role's Ndugueo half**: the bearer guard at the
request's time, the native token guard, the introspection admission as a
route's guard, the RFC 9449 §7 route. A module root of its own,
`OauthRsNdugueo`, not `McpNdugueo.*`: none of it is MCP, and the authorization
server's example fence (the AS reaches no MCP, `McpNdugueo` forbidden) imports
it. A root of its own also makes a later package of its own a file move.
Namespace `Oauth.ResourceServer`. -/
@[default_target]
lean_lib OauthRsNdugueo where
  globs := #[.andSubmodules `OauthRsNdugueo]

/-- Runtime checks of the binding: the endpoint as a program, the guarded
route's Origin screen, cancellation in process and over a socket, the program
route against the native route. Exits non-zero on failure and on zero checks. -/
@[default_target]
lean_exe mcpndugueotest where
  root := `McpNdugueoTest
  srcDir := "test"

/-- The cancellation checks `mcpndugueotest` runs: the fixture tool,
`McpHttp.respondLive` in process, and a real socket a client closes. A library
only so that `mcpndugueotest` can import it. -/
lean_lib McpCancelChecks where
  srcDir := "test"

/-- The progress checks `mcpndugueotest` runs: a tool that reports progress,
served natively, read by `formality-mcp`'s own HTTP client. A library only so
that `mcpndugueotest` can import it. -/
lean_lib McpProgressChecks where
  srcDir := "test"

/-- The logging checks `mcpndugueotest` runs: a tool that logs, served natively,
read by `formality-mcp`'s own HTTP client — the level filter, the capability,
the unknown level and two streams at once. A library only so that
`mcpndugueotest` can import it. -/
lean_lib McpLoggingChecks where
  srcDir := "test"

/-- The program-route differential `mcpndugueotest` runs. A library only so that
`mcpndugueotest` can import it. -/
lean_lib McpProgramDriveChecks where
  srcDir := "test"

/-- The binding's axiom audit and run-time closure pins (`#guard_msgs`,
`#forbid_runtime_imports`, `#uses`, the positive control that the closure walk
sees the framework). A library because building it IS running it. -/
@[default_target]
lean_lib McpNdugueoGuards where
  srcDir := "test"

/-- The resource-server role end to end on a PLAIN Ndugueo route (no MCP): real
RS256 tokens over loopback, the RFC 6750 refusals, the RFC 9728 document, the
DPoP route, the two-stage introspection admission, and the pinned axiom audit
of `Oauth.ResourceServer`. Offline. -/
@[default_target]
lean_exe rstest where
  root := `BearerToy
  srcDir := "test"

/-- The guarded program route against the native route, byte for byte: both
served side by side on ephemeral loopback ports, one corpus, every response
compared. Exits non-zero on any difference beyond the one stated (progress:
streamed natively, JSON as a program). A default target, so the build includes
(and module-lints) its root; `mcpndugueotest` runs the same drive. -/
@[default_target]
lean_exe «mcp-program-drive» where
  root := `McpProgramDrive
  srcDir := "test"

/-- The Worker's introspecting admission beside the native introspection door:
both served on leased loopback ports, configured from the same pinned
authorization-server documents, for a driver to run against a local
authorization server. A default target, so the build includes it. -/
@[default_target]
lean_exe «mcp-introspect-drive» where
  root := `McpIntrospectDrive
  srcDir := "test"

/-- The demonstration servers' tools, written as a Ndugueo application writes
them (`deriving Ndugueo.ApiType`). -/
lean_lib McpDemoServer where
  srcDir := "examples"

/-- The demonstration server over stdio. -/
lean_exe «mcp-demo» where
  root := `McpDemo
  srcDir := "examples"

/-- The demo server over Streamable HTTP. -/
lean_exe «mcp-http-demo» where
  root := `McpDemoHttp
  srcDir := "examples"

/-- The fixture server for the official conformance suite, over Streamable
HTTP. -/
lean_exe «mcp-conformance-server» where
  root := `McpConformanceServer
  srcDir := "examples"
