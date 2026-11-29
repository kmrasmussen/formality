-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7662.Core

/-!
# `Oauth.Rfc7662` — token introspection, the C-free half

`Oauth.Rfc.Rfc7662.Core` — the request side, the answer readers, the policy,
`checkVerified` and `IntrospectedAccess`, stated over a `Jose.VerifiedJwt`. The
native check and mint (`Jose.verify`) are `OauthOpenssl.Rfc.Rfc7662`, in the
host package, since 2026-11-19.
-/
