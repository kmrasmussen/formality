-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Authz
import Authz.Core
import ImportGuard

/-!
# `Authz.All` — the package's audits, and the gate's census root

Plain on purpose: `#forbid_imports` refuses inside a `module`, and
`Authz` is a module. This file imports the whole package, and `Authz.Core`
(plain for the same reason: it holds the generic core's `#forbid_imports`).
-/

/-! ## The layering, as a build-time fact

An authorization model is OAuth: it takes the resource server's certificate
(`Oauth.AccessToken.VerifiedAccess`) and never an identity. Nothing here may
reach OpenID Connect or the sign-in glue (a recorded design decision). -/

/-- info: import closure clear of [Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oidc Auth

/-! ## What a Worker can link: the whole model, with no database and no native check

An MCP server's admission reaches this package through `Authz.Pep.Introspected`
(the RFC 9701 certificate) and, for the SQL path, through the separate SQLite
package. Neither needs a token to be *verified* here — they take the certificates
(`VerifiedAccess`, `IntrospectedAccess`) — so since 2026-11-12 the
model imports the certificates' core modules and reaches no module that
evaluates an OpenSSL primitive: not the native mints of formality-jose and
formality-oauth (the `…Openssl` modules), not OpenSSL's SHA-256/HMAC, signing,
randomness, tokens, AEAD or TLS. Since 2026-11-22 (the protocol packages run on
Workers, so the protocol release links no C) it also reaches no SQL at all: the
SQL binding, family revocation, the first application's binding and the
differential oracle are that separate package's, and this
package's manifest requires neither a SQL package nor an OpenSSL host. What it
still reaches of OpenSSL is formality-jose's wall (the RSA and P-256 key types,
pinned in `Jose.All`), which is types and no foreign call.

The pin below is the whole package's IMPORT closure — `meta` imports included,
the strongest form — clear of every module that names a foreign symbol or a
database. It is the second belt, behind the manifest: none of the forbidden
modules resolves from this package at all (its `lakefile.toml` requires none of
their packages), so a planted import dies of "unknown module" before it reaches
the pin. It has therefore NOT been seen failing here; the same command, in a
package where the modules do resolve, was seen failing. -/

/-- info: import closure clear of [Orm, SQLite, CryptoOpenssl, JoseOpenssl, OauthOpenssl, Tls.Native] -/
#guard_msgs in
#forbid_imports Orm SQLite CryptoOpenssl JoseOpenssl OauthOpenssl Tls.Native

/--
info: run-time import closure of Authz.Pep.Introspected clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 OauthOpenssl.Rfc.Rfc9068,
 OauthOpenssl.Rfc.Rfc7662,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite,
 OrmSqlite.Run]
-/
#guard_msgs in
#forbid_runtime_imports from Authz.Pep.Introspected : JoseOpenssl.Rfc.Rfc7515.Openssl
  CryptoOpenssl.Sha256.Openssl OauthOpenssl.Rfc.Rfc9068 OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Hmac
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite OrmSqlite.Run
