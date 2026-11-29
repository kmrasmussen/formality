-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module
public import Oauth
public import CryptoOpenssl.TimingSafeEq

public import OauthOpenssl.AsKeys
public import OauthOpenssl.Rfc.Rfc7523
public import OauthOpenssl.Rfc.Rfc7662
public import OauthOpenssl.Rfc.Rfc9068
public import OauthOpenssl.Rfc.Rfc9449
public import OauthOpenssl.Rfc.Rfc9449.Resource

public section

/-!
# formality-oauth-openssl — the native host of formality-oauth

Every module of the OAuth layer that evaluates a signature primitive in
process: the token-string checks (`Rfc9068`, `Rfc7662`, `Rfc7523`), the DPoP
proof (`Rfc9449`) and the resource server's DPoP admission
(`Rfc9449.Resource`), and the authorization server's published keys
(`AsKeys`). Each is the pure module's check at `Jose.verify`
(`Jose.verifyBy` with `opensslCheck`) and formality-crypto's
`TimingSafeEq.openssl`; every name is where the pure package used to declare
it, and every certificate is the pure package's mint.

`#mints Oauth.DPoP.DPoPAccess` is pinned in `formality-oauth`'s `Oauth.All`
(the certificate's fields are the discipline; the host's `All` pins the
forgery); the other certificates' mints are pure
(`Oauth.AccessToken.VerifiedAccess.ofJwt`,
`Oauth.Introspection.IntrospectedAccess.ofJwtResult`,
`Oauth.ClientAssertion.VerifiedAssertion.ofVerified`) and pinned in
`formality-oauth`'s `Oauth.All`.
-/
