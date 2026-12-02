-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRsOpenssl
public import OauthRsNdugueo.Guard
public import OauthRsNdugueo.Verified
public import OauthRsNdugueo.Introspection
public import OauthRsNdugueo.DPoP

/-!
# `OauthRsNdugueo` — the resource-server role on Ndugueo

Everything an Ndugueo app needs to accept an access token, under one import:
the pure role (`OauthRs`), its native host (`OauthRsOpenssl`), and the
Ndugueo half —
the guard at the request's time and the RFC 6750 table as Ndugueo's
(`…Guard`), the native token guard (`…Verified`), the introspection admission
as a route's guard (`…Introspection`) and the RFC 9449 §7 route (`…DPoP`).
Namespace `Oauth.ResourceServer` throughout. Module root `OauthRsNdugueo`, a
library of ndugueo-mcp's
beside `McpNdugueo`: none of it is MCP, and an authorization server may import
it, under a fence that forbids it every `McpNdugueo` module. `test/BearerToy.lean`
(`rstest`) drives it on a plain Ndugueo route, no MCP.
-/
