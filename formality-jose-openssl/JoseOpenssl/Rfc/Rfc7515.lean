-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core
public import JoseOpenssl.Rfc.Rfc7515.Openssl

/-!
# JWS signature verification (RFC 7515 §5.2)

Both halves: `Jose.Rfc.Rfc7515.Core` — the specification (`verifyCompact`), the
certificate (`VerifiedJwt`) and its one mint (`verifyBy`, the primitive's
evaluator an argument) — and `Jose.Rfc.Rfc7515.Openssl`, the native mint
`Jose.verify`. Import `.Core` where only the certificate's type is needed.
-/
