-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp
public import McpAuthz.Core
public import McpAuthz.Protected
public import McpAuthz.Served
public import McpAuthz.Surface
public import McpHttpClient
public import McpToolSurface
public import McpDelegation

/-!
# `Mcp.All` — every library of formality-mcp, for the audit

The census root the workspace's audit row names for this package: it
imports every library the package builds, so the census and the trust walk
cover the protocol core (`Mcp`), the authorization core (`McpAuthz.Core`,
`McpAuthz.Surface`), the client over Streamable HTTP (`McpHttpClient`), the
tool surface (`McpToolSurface`) and the delegation contract (`McpDelegation`).
Nothing imports it; an application imports the library it uses.
-/
