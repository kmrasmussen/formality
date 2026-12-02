-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9396
import ImportGuard

/-!
# `Rfc9396.All` — the gate's census root, and the layering guard

Plain on purpose: `#forbid_imports` refuses inside a `module`. This
file imports the whole package, so every module is in the axiom audit, and
states the two layering facts the design asks to be *facts of the build*
rather than of a reviewer's reading:

* nothing here reaches HTML, the ORM, routes or a platform's grant model — the
  boundary between the RFC and the application is data and JSON;
* nothing here reaches OpenSSL. The package is pure.
-/

/-- info: import closure clear of [Html, Orm, Authz, Ndugueo, Auth, NdugueoDb] -/
#guard_msgs in
#forbid_imports Html Orm Authz Ndugueo Auth NdugueoDb

/-- info: import closure clear of [CryptoOpenssl, JoseOpenssl, OauthOpenssl, OidcOpenssl] -/
#guard_msgs in
#forbid_imports CryptoOpenssl JoseOpenssl OauthOpenssl OidcOpenssl
