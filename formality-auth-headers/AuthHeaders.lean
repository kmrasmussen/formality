-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization
public import AuthHeaders.Presentation
public import AuthHeaders.WwwAuthenticate

/-!
# formality-auth-headers

The HTTP authentication headers (RFC 9110 §11): `Authorization` credentials —
`Basic` (RFC 7617), `Bearer` (RFC 6750 §2.1), `DPoP` (RFC 9449 §7.1) — and
`WWW-Authenticate` challenges, parsed and rendered with their round trips.
-/
