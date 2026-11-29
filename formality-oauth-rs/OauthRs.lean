-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs.Bearer
public import OauthRs.Certified
public import OauthRs.Introspected

/-!
# `OauthRs` — the resource-server role's rules, pure

`Oauth.ResourceServer`'s types and decisions, with no host and no framework:
the endpoint and its RFC 9728 document (`Endpoint`, `Endpoint.metadata`), the
RFC 6750 bearer decision over a classified `Authorization` field (`admit`,
`presented`, `Endpoint.unstamped`), RFC 9068's judge over a signature check's
result (`judgeBearer`), RFC 7662's judge over an introspection answer
(`judgeIntrospected`), and the certificate a caller is admitted under
(`Trust`, `Certified`).

This package requires only `formality-oauth` (and `formality-core` for
`Formality.Spec`). A native host (an OpenSSL signature check, an introspection
client, a local admission) and a web framework's guard, DPoP route and drive
test are layered ABOVE it, in other packages, and are not reachable from here.
`OauthRs.All` pins the direction.
-/
