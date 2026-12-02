-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs.Bearer
public import OauthOpenssl
public import Oauth.AsKeys
public import Oauth.Rfc.Rfc9449.Resource

public section
@[expose] section

/-!
# `OauthRsOpenssl.Verified` — the native bearer check is the pure judge

The resource server's bearer decision is `judgeBearer` (formality-oauth-rs,
`OauthRs.Bearer`): RFC 9068's policy and RFC 9449 §7.2's refusal of a bound
token, over a signature check's result however it was produced. The native
host produces it with `Jose.verify` (OpenSSL), through
`VerifiedAccess.verifyPublishedBearer`. The theorem below says the two are
one function, so a Worker that judges `Jose.verifyByPrim`'s result applies
the native policy, not a copy of it.

Split out of `OauthRs.Verified` on 2026-11-22: the Ndugueo guard `verified`
went to ndugueo-mcp (`OauthRsNdugueo.Verified`); this theorem names OpenSSL
and no framework, so it is the host's.
-/

open Oauth Oauth.AccessToken

namespace Oauth.ResourceServer

/-- **Regression theorem: the native bearer check IS the judge over the native
signature check** (`judgeBearer`, `OauthRs.Bearer`) — so a Worker that
judges `Jose.verifyByPrim`'s result applies the native policy, not a copy of
it; a change to either side that makes them differ breaks this. -/
theorem verifyPublishedBearer_judge (x : Expected) (k : AsKeys x.issuer) (tok : String) (now : Nat) :
    VerifiedAccess.verifyPublishedBearer x k tok now = judgeBearer x (Jose.verify k.keys tok) now := by
  simp only [VerifiedAccess.verifyPublishedBearer, VerifiedAccess.verifyBearer, VerifiedAccess.verify, judgeBearer]
  cases Jose.verify k.keys tok with
  | error _ => rfl
  | ok vj => rfl

end Oauth.ResourceServer
