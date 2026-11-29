-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import OauthOpenssl
import Mints

/-!
# `OauthOpenssl.All` — the native host's audits

Plain on purpose: `#mints` refuses inside a `module`, and `OauthOpenssl` is a
module. This file imports the host, so it is the package's audit root.

The OAuth package's certificates are minted in the C-free package
(`Oauth.AccessToken.VerifiedAccess.ofJwt`,
`Oauth.Introspection.IntrospectedAccess.ofJwtResult`,
`Oauth.ClientAssertion.VerifiedAssertion.ofVerified`,
`Oauth.DPoP.verifyBy`, `Oauth.DPoP.DPoPAccess.ofVerified`), and their pins
are `formality-oauth`'s `Oauth.All`. This file pins the two refusals the host
can see: a `DPoPAccess` assembled without §7.1's proofs, and the axioms the
native path rests on.
-/

/-! `DPoPAccess` cannot be assembled without §7.1's proofs. The constructor is
public — a `private mk` is not the guarantee here, since the `constructor`
tactic crosses it — so the discipline is the fields: `presented` says the
request's `ath` is the hash of a token an access certificate verified,
`sameInstant` and `bound` tie the two certificates together. A `by
constructor` that supplies none of them arrives at an obligation it cannot
discharge; `ofVerified` is the mint every host shares. -/

/--
error: unsolved goals
case presented
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
a : Oauth.AccessToken.VerifiedAccess jwks x
req : Oauth.DPoP.Request
pr : Oauth.DPoP.VerifiedDPoP p req
⊢ ∃ vj, Oauth.AccessToken.accessOf x vj a.verifiedAt = Except.ok a.claims ∧ req.ath = some (Oauth.DPoP.athOf vj.token)

case sameInstant
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
a : Oauth.AccessToken.VerifiedAccess jwks x
req : Oauth.DPoP.Request
pr : Oauth.DPoP.VerifiedDPoP p req
⊢ pr.checkedAt = a.verifiedAt

case bound
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
a : Oauth.AccessToken.VerifiedAccess jwks x
req : Oauth.DPoP.Request
pr : Oauth.DPoP.VerifiedDPoP p req
⊢ a.claims.cnf = some pr.jkt
-/
#guard_msgs in
example [Crypto.Sha256.Backend] (jwks : Jose.JwkSet) (x : Oauth.AccessToken.Expected)
    (p : Oauth.DPoP.Policy) (a : Oauth.AccessToken.VerifiedAccess jwks x)
    (req : Oauth.DPoP.Request) (pr : Oauth.DPoP.VerifiedDPoP p req) :
    Oauth.DPoP.DPoPAccess jwks x p := by
  constructor
  case access => exact a
  case request => exact req
  case proof => exact pr

/-! ## The trust the native mint names

`DPoPAccess.verify` is `VerifiedAccess.verify` (RS256/ES256), `DPoP.verify`
(the same, under the header's key) and the pure certificate constructors. The
axioms are `print`ed so a regression that makes one of these rest on something
else fails the build here rather than at a release. -/

#print axioms Oauth.DPoP.DPoPAccess.verify
#print axioms Oauth.DPoP.DPoPAccess.verify_eq
#print axioms Oauth.DPoP.verify
#print axioms Oauth.AccessToken.VerifiedAccess.verifyBearer
#print axioms Oauth.ClientAssertion.VerifiedAssertion.verify
