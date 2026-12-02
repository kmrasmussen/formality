-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRsNdugueo
public import McpNdugueo.Http
public import McpNdugueo.Http.Metadata
public import McpNdugueo.Http.Origin
public import McpNdugueo.Http.Reply
public import McpNdugueo.Http.Introspection
public import McpNdugueo.Http.Push
public import McpNdugueo.Http.Program
public import McpNdugueo.Program
public import McpNdugueo.Program.Certified
public import McpNdugueo.Program.Route
public import McpNdugueo.Program.Unauthenticated
public import McpNdugueo.Http.Local
public import McpNdugueo.Program.Worker
public import McpNdugueo.Program.Introspecting
public import McpNdugueo.Authz
public import McpNdugueo.Authz.Certified
public import McpNdugueo.Authz.Program
public import McpNdugueo.Authz.DelegatedWrite
public import McpNdugueo.Protected
public import McpNdugueo.Program.Protected

/-!
# `McpNdugueo` — the Model Context Protocol on Ndugueo

formality-mcp is the protocol and its authorization core, naming no web
framework; this package is its **Ndugueo binding**: the
Streamable HTTP endpoint as a Ndugueo route
(`McpNdugueo.Http`, namespace `McpHttp`), the endpoint as a Ndugueo program a
Worker serves (`McpNdugueo.Program`, namespace `McpProgram`), and the PEP's
Ndugueo program and native host (`McpNdugueo.Authz`, namespace `McpAuthz`).

The module root is the package's own (two packages cannot share one); the
namespaces are the ones these modules have, so a caller names a namespace and
not a module root. This module imports every module of the
library: it is the audit's census root.
-/
