-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section

/-!
# `Crypto.TokenPayload` — what an opened token says

A verified token's contents: the application's payload and its expiry. Shared
by the two token formats — signed (`Crypto.Token`, HMAC) and sealed
(`Crypto.Sealed.Core`, AEAD) — and moved out of `Crypto.Token` on 2026-11-13
so that the sealed format's opener, which a Worker runs
to read a cookie, does not import the signed format's module and with it
OpenSSL's HMAC. Data; imports nothing. The name is unchanged.
-/

namespace Crypto

/-- A verified token's contents. -/
structure TokenPayload where
  /-- The application's payload string (e.g. a user id, or JSON). -/
  payload : String
  /-- Expiry as Unix seconds; the token is invalid at or after this instant. -/
  expiresAt : Nat
  deriving Repr, @[expose] DecidableEq, Inhabited

end Crypto
