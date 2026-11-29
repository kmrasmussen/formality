-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.AsKeys.Core
public import OauthOpenssl.Rfc.Rfc9068

public section
@[expose] section

/-!
# `Oauth.AsKeys.Openssl` — verifying under the authorization server's keys, natively

`VerifiedAccess.verifyPublished`: `VerifiedAccess.verify` (OpenSSL, through
`Oauth.Rfc.Rfc9068.Openssl`) under an `AsKeys x.issuer`. The other half of
the split `Oauth.AsKeys.Core` states. A Worker
mints the same certificate through `Jose.verifyByPrim` and
`VerifiedAccess.ofJwt` instead.
-/

namespace Oauth.AccessToken

namespace VerifiedAccess

/-- **Verify with the authorization server's published keys.** The keys'
index is the expected issuer, so they are that issuer's by type. -/
def verifyPublished (x : Expected) (k : AsKeys x.issuer) (tok : String) (now : Nat) :
    Except AccessTokenError (VerifiedAccess k.keys x) :=
  verify k.keys x tok now

end VerifiedAccess

end Oauth.AccessToken
