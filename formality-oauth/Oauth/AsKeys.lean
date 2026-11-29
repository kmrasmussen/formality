-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.AsKeys.Core

/-!
# `Oauth.AsKeys` — the authorization server's published keys, the C-free half

`Oauth.AsKeys.Core` — the keys, indexed by the expected issuer, and the
resource server's `VerifiedAccess` over them. The native
`VerifiedAccess.verifyPublished` (through `Jose.verify`) is
`OauthOpenssl.AsKeys`, in the host package, since 2026-11-19.
-/
