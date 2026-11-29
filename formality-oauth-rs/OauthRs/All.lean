-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import OauthRs
import ImportGuard
import Mints

/-!
# `OauthRs.All` — the pure role's audits, its census root and its closure pins

Plain on purpose: `#forbid_imports`, `#forbid_runtime_imports` and `#mints`
refuse inside a `module`. This file imports the whole package, so
every pin below is a statement about what the pure resource-server role can
reach.

## The dependency direction, as a build-time fact

`formality-oauth-rs` requires only `formality-oauth` and `formality-core`: not
a web framework, not any OpenSSL host, not an HTTP client, not the sign-in
glue, OIDC or MCP. So a framework import does not resolve here at all — the
missing `require` is the strong fact; the pins below are the loud second belt
for the day a downstream build populates a shared `LEAN_PATH`. The framework
guard and the native host are separate packages above this one.
-/

/--
info: import closure clear of [Auth,
 Oidc,
 Mcp,
 McpNdugueo,
 Ndugueo,
 NdugueoNative,
 OauthOpenssl,
 OauthRsOpenssl,
 JoseOpenssl,
 CryptoOpenssl,
 HttpClient,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_imports Auth Oidc Mcp McpNdugueo Ndugueo NdugueoNative OauthOpenssl OauthRsOpenssl
  JoseOpenssl CryptoOpenssl HttpClient Tls SQLite

-- The control: the pin above is not vacuous — the same command over a root
-- this file does import is refused.
/-- error: layering violation: this module's import closure contains [Oauth -/
#guard_msgs (substring := true) in
#forbid_imports Oauth

/-! ## What a Worker can link

`OauthRs.Bearer` — the endpoint, its challenges, the pure bearer stage, the
RFC 6750 table, the RFC 9728 document — and `OauthRs.Certified` — the evidence
a guarded route admits — and `OauthRs.Introspected`, the judge of an
introspection answer, reach no native verifier (`OauthRsOpenssl.Verified`, a host package's
module), no introspection client (TLS), no
relying-party flow (`Oauth.State`, PKCE, the CSPRNG), no OpenSSL module at all,
no SQLite and no `Lean`. -/

/--
info: run-time import closure of OauthRs.Bearer clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Tls,
 SQLite,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from OauthRs.Bearer : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  CryptoOpenssl.Token CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Tls SQLite Lean

/--
info: run-time import closure of OauthRs.Certified clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Tls,
 SQLite,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from OauthRs.Certified : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  CryptoOpenssl.Token CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Tls SQLite Lean

/--
info: run-time import closure of OauthRs.Introspected clear of [OauthRsOpenssl.Verified,
 OauthRsOpenssl.Introspection,
 OauthOpenssl,
 Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead.Openssl,
 CryptoOpenssl.Prim.Openssl,
 Tls,
 SQLite,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from OauthRs.Introspected : OauthRsOpenssl.Verified OauthRsOpenssl.Introspection
  OauthOpenssl Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749 Oauth.Rfc.Rfc9207
  JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  CryptoOpenssl.Token CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl Tls SQLite Lean

/-! ## Who may make a `Certified`

`Certified` has exactly two constructors, each taking a minted certificate:
`.verified v` a `VerifiedAccess` (whose `VerifiedJwt` has a private constructor
and one mint, `Jose.verifyBy`), `.introspected i` an `IntrospectedAccess` (same
witness). A `Certified` built from claims has no representation; the pin below
lists every declaration in this closure that applies a constructor, so one
added anywhere here changes the output and stops the build. The width is this
closure: a `def` in another package that built one from an
`IntrospectedAccess` byte-for-byte would not appear — it would still need a
minted certificate to hold, so authority does not change, but the *fact* about
who admits is only as wide as the pin. -/

/--
info: mints of Oauth.ResourceServer.Certified (constructor PUBLIC: any module may apply it, so this list is not a closed set):
  Oauth.ResourceServer.Certified.ctorElimType
mints of Oauth.ResourceServer.Certified (constructor PUBLIC: any module may apply it, so this list is not a closed set):
  Oauth.ResourceServer.Certified.ctorElimType
  Oauth.ResourceServer.judgeIntrospected  -- CROSS-MODULE, from OauthRs.Introspected
-/
#guard_msgs in
#mints Oauth.ResourceServer.Certified

/-! ## The anchors, and the axioms they rest on

The package's theorem population is audited by the gate's theorem audit of the
`Oauth.ResourceServer` namespace. These
three are pinned here, in a file the gate always builds, because they are the
guard's decision theorems and the metadata document's statement: a change that
made them rest on anything but Lean's three axioms is a change in what the role
assumes. -/

/-- info: 'Oauth.ResourceServer.admit_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oauth.ResourceServer.admit_ok

/-- info: 'Oauth.ResourceServer.judgeBearer_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oauth.ResourceServer.judgeBearer_unbound
