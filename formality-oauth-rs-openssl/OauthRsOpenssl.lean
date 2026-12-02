-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs
public import OauthRsOpenssl.Verified
public import OauthRsOpenssl.Introspection

/-!
# `OauthRsOpenssl` — the resource server's native host

What the pure role (`OauthRs`, formality-oauth-rs) leaves to a host: the
bearer check under OpenSSL (`VerifiedAccess.verifyPublishedBearer`, proved to
be the pure `judgeBearer` over `Jose.verify` — `verifyPublishedBearer_judge`),
the RFC 7662 introspection client that dials the authorization server
(`IntrospectionClient.ask`, over `HttpClient.Live`), and the admission that
chooses between them (`Admission`, `Pending.establish`). No web framework:
`#forbid_imports Ndugueo` in `OauthRsOpenssl.All`. Namespace
`Oauth.ResourceServer`, module root `OauthRsOpenssl` (two packages cannot
share a root — the `JoseOpenssl`/`OauthOpenssl` precedent).
-/
