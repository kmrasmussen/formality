-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core

/-!
# `Oauth.Rfc9068` — JWT access tokens (RFC 9068), the C-free half

`Oauth.Rfc.Rfc9068.Core` — the claims, the policy, `accessOf` and the
certificate `VerifiedAccess`, stated over a `Jose.VerifiedJwt`, so it names no
host. The token-string check and the native mint `VerifiedAccess.verify`
(`Jose.verify`, OpenSSL in process) are `OauthOpenssl.Rfc.Rfc9068`, in the host
package. Import this module where only the
certificate's type or the policy is needed — an authorization layer, a Worker.
-/
