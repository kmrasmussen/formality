-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Jose.Pure
import Jose.Rfc.Rfc7515.Sign
import Jose.Rfc.Rfc7515.SignLeanJson
import Jose.LeanJson
import Mints
import ImportGuard

/-!
# `Jose.PureAll` — the audit root of formality-jose (the pure half)

Plain on purpose: `#mints` and `#forbid_imports` refuse inside a `module`. The full audit — `VerifiedJwt`'s mint set over every module that can
build one, the signer pins, the closure pins on the native modules — is
`Jose.All`, in the native JOSE host package, where the whole family is in scope. This
file is what the pure package can say alone, and the package boundary is the
first lock on it (this package does not require the OpenSSL host package, so a
native module cannot be imported); the pins below are the second, against a
future edit that adds the `require`.
-/

/-- info: import closure clear of [Oauth, Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oauth Oidc Auth

/-- info: import closure clear of [CryptoOpenssl, JoseOpenssl] -/
#guard_msgs in
#forbid_imports CryptoOpenssl JoseOpenssl
