-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import OauthRsOpenssl
import ImportGuard
import Mints

/-!
# `OauthRsOpenssl.All` — the native host's audits, census root and pins

Plain on purpose: `#forbid_imports` and `#guard_msgs` over elaboration errors
refuse or misbehave inside a `module`.

## No web framework (2026-11-22)

This package does not require `ndugueo`: the guard as a route — the request's
time, the refusal, the RFC 6750 table as Ndugueo's — is ndugueo-mcp's
(`OauthRsNdugueo`). The missing `require` is the strong fact; the
pin is the loud second belt.
-/

/-- info: import closure clear of [Ndugueo, NdugueoNative, McpNdugueo, Mcp, Auth, Oidc] -/
#guard_msgs in
#forbid_imports Ndugueo NdugueoNative McpNdugueo Mcp Auth Oidc

/-! ## RFC 9068 §4: the local admission verifies with ITS authorization server's keys

`Oauth.ResourceServer.Admission.localGrant k` takes `k : AsKeys x.issuer` —
keys bound to the issuer the endpoint expects. Keys published by
`https://other.example`, handed to an admission for `https://as.example`, do
not elaborate. Mutation R14 (`tool/mutations.sh`) relaxes the index. Moved here
from `OauthRs.All` with its subject; the same pin for the Ndugueo
guard `verified` is ndugueo-mcp's (`McpNdugueoGuards`). -/

namespace OauthRsOpenssl.AsKeysPin
/-- The issuers and resource the pin below is stated at. -/
def asIssuer : Oauth.Issuer := .ofLiteral "https://as.example"
def otherIssuer : Oauth.Issuer := .ofLiteral "https://other.example"
def resource : Oauth.ResourceIndicator := .ofLiteral "https://rs.example"
end OauthRsOpenssl.AsKeysPin

/--
error: Application type mismatch: The argument
  k
has type
  Oauth.AccessToken.AsKeys OauthRsOpenssl.AsKeysPin.otherIssuer
but is expected to have type
  Oauth.AccessToken.AsKeys
    (Oauth.AccessToken.Expected.ofRemote OauthRsOpenssl.AsKeysPin.asIssuer OauthRsOpenssl.AsKeysPin.resource).issuer
in the application
  Oauth.ResourceServer.Admission.localGrant k
-/
#guard_msgs in
example {D : Type} (dec : Oauth.Introspection.DetailsDecoder D)
    (k : Oauth.AccessToken.AsKeys OauthRsOpenssl.AsKeysPin.otherIssuer) :
    Oauth.ResourceServer.Admission dec
      (.ofRemote OauthRsOpenssl.AsKeysPin.asIssuer OauthRsOpenssl.AsKeysPin.resource) :=
  .localGrant k

/-! ## Who may make a `Certified`, in this closure

The pure package's pin lists the mints in its own closure; this one adds the
host's: the local admission's pure stage (`Admission.guard`) applies `.verified`
to a `VerifiedAccess`, which needs a minted `Jose.VerifiedJwt`. -/

/--
info: mints of Oauth.ResourceServer.Certified (constructor PUBLIC: any module may apply it, so this list is not a closed set):
  Oauth.ResourceServer.Admission.guard  -- CROSS-MODULE, from OauthRsOpenssl.Introspection
  Oauth.ResourceServer.Certified.ctorElimType
mints of Oauth.ResourceServer.Certified (constructor PUBLIC: any module may apply it, so this list is not a closed set):
  Oauth.ResourceServer.Certified.ctorElimType
  Oauth.ResourceServer.judgeIntrospected  -- CROSS-MODULE, from OauthRs.Introspected
-/
#guard_msgs in
#mints Oauth.ResourceServer.Certified

/-! ## The anchors, and the axioms they rest on -/

/-- info: 'Oauth.ResourceServer.Admission.localIssuer?_eq_issuer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oauth.ResourceServer.Admission.localIssuer?_eq_issuer

/--
info: 'Oauth.ResourceServer.verifyPublishedBearer_judge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Crypto.Prim.Openssl.es256Verify_standard,
 Crypto.Prim.Openssl.rs256Verify_standard]
-/
#guard_msgs in
#print axioms Oauth.ResourceServer.verifyPublishedBearer_judge
