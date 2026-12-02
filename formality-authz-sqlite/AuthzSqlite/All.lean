-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import AuthzSqlite
import ImportGuard

/-!
# `AuthzSqlite.All` — the package's audits, and the gate's census root

Plain on purpose: `#forbid_imports` refuses inside a `module` (a module cannot run it), and
`AuthzSqlite` is a module.
-/

/-! ## The layering, as a build-time fact

The same fact `Authz.All` pins for the model: an authorization model is OAuth.
Nothing here may reach OpenID Connect or the sign-in glue,
and — the point of the split — none of the native token machinery either. -/

/-- info: import closure clear of [Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oidc Auth

/-! ## What a Worker can link: the PEP's SQL, without the native token check

An MCP server's admission reached the SQL path through `Authz.Sql` (the grant
row, the ledger and the PEP's decision in one `Orm.Txn`) before the split, and
these pins moved with it from `Authz.All`: `Authz.Sql` builds `Orm.Txn`
*values*; running them over a connection is `OrmSqlite.Run`, reached only by the
differential oracle (`AuthzSqlite.SqlDiff`) and the native hosts. Seen failing
before passing (`formality-authz`'s `tool/mutations.sh` P1, P2, which put the
native check back on the PEP's own closure, and which this closure contains). -/

/--
info: run-time import closure of AuthzSqlite.Sql clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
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
#forbid_runtime_imports from AuthzSqlite.Sql : JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  OauthOpenssl.Rfc.Rfc9068 OauthOpenssl.Rfc.Rfc7662 CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite OrmSqlite.Run
