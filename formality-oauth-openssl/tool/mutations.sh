#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-oauth-openssl's hand mutations, repeatable.
#
# The native host of formality-oauth. The properties
# here are the ones whose killer, or whose target, is a native declaration:
# O20 (the keys verify only their issuer's tokens), R4 (the bearer certificate
# ignores cnf) and P19/P20 (RFC 3986 normalisation, only a suite can see it).
# They moved here from formality-oauth's table when the native mints did; the
# pure package's table keeps the mutations of the pure code.
MUT_LIBS=(OauthOpenssl)
mutations() {
# RFC 9068 §4 — the RS verifies with the keys the AS provides.
mutate "O20 the keys verify tokens of an issuer other than the one that published them" OauthOpenssl/AsKeys.lean \
  'def verifyPublished (x : Expected) (k : AsKeys x.issuer) (tok : String) (now : Nat) :' \
  'def verifyPublished {i : String} (x : Expected) (k : AsKeys i) (tok : String) (now : Nat) :' breaks
# RFC 9449 §7.2 — the bearer certificate's check refuses a bound token.
# The check is the generic rule
# (`Oauth.SenderConstraint.refuseBound`, mutated by formality-oauth's R1);
# what is this package's is the projection it reads the binding through.
mutate "R4 the bearer certificate's check reads no binding" OauthOpenssl/Rfc/Rfc9449/Resource.lean \
  '  SenderConstraint.refuseBound (fun v => v.claims.cnf) .boundToKey (verify jwks x tok now)' \
  '  SenderConstraint.refuseBound (fun _ => (none : Option JwkThumbprint)) .boundToKey (verify jwks x tok now)' breaks:verifyBearer_eq
mutate "SC12 the DPoP mint compares the token's binding with nothing it read" OauthOpenssl/Rfc/Rfc9449/Resource.lean \
  '  match hm : SenderConstraint.matchBinding (fun v : VerifiedAccess jwks x => v.claims.cnf)' \
  '  match hm : SenderConstraint.matchBinding (fun _ : VerifiedAccess jwks x => (none : Option JwkThumbprint))' unrepresentable
# RFC 9449 §4.3 — run-time facts no theorem can see: RFC 3986 normalisation
# and the default port, tested against the RFC's own vectors by `authtest`.
mutate "P19 htu compared without RFC 3986 normalisation (§4.3's SHOULD dropped)" ../formality-oauth/Oauth/Rfc/Rfc9449.lean \
  '  ({ c with query := none, fragment := none } : Rfc3986.Components).normalize.schemeNormal httpDefaultPort' \
  '  ({ c with query := none, fragment := none } : Rfc3986.Components)' suite:authtest
mutate "P20 https has no default port (https://h:443/ is not https://h/)" ../formality-oauth/Oauth/Rfc/Rfc9449.lean \
  '  if scheme = "http" then some 80 else if scheme = "https" then some 443 else none' \
  '  if scheme = "http" then some 80 else none' suite:authtest
# The token response's two readings. The same
# mutations are O49/O50/O51 in formality-oauth's table; they are re-stated here
# because the farm bodies that pin them are `authtest`'s, and the library
# theorem kills them before the suite runs (measured: the build
# fails at `ofLookup_members` / `ofLookup_readsOnly`). The suite's own
# assertions were seen to fail by changing one expectation by hand (the
# regression test is not vacuous); the theorem is simply the stronger check.
mutate "O46 expires_in read by spelling again (3600.0 malformed)" ../formality-oauth/Oauth/Rfc/Rfc6749.lean \
  '              expiresIn := .read get "expires_in" JsonValue.asIntegralNat?' \
  '              expiresIn := .read get "expires_in" JsonValue.asNat?' breaks
mutate "O47 a malformed error_description read as absent (the farm body)" ../formality-oauth/Oauth/Rfc/Rfc6749.lean \
  '      (.read get "error_description" JsonValue.asString?)' \
  '      (.collapsing get "error_description" JsonValue.asString?)' breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
