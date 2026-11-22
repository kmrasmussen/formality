-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.Fips180_4
public import Crypto.Sha256
public import Crypto.TimingSafeEq
public import Crypto.HmacSha256
public import Crypto.HmacSha256.Secret
public import Crypto.Random
public import Crypto.Hkdf
public import Crypto.MacKey
public import Crypto.RootKey.InProcess
public import Crypto.SealKey
public import Crypto.Sealed.Core
public import Crypto.Sealed.Prim
public import Crypto.Aead.Core
public import Crypto.Purpose
public import Crypto.RsaKey
public import Crypto.Es256Key
public import Crypto.Es256Sig
public import Crypto.P256
public import Crypto.Sign
public import Crypto.TokenPayload
public import Crypto.BigEndian
public import Crypto.Prim.Core

public section

/-!
# `Crypto.Pure` — formality-crypto, the interface and its specifications

Every module of this package that a program needs, and none that links C: the
package has no OpenSSL, no `@[extern]` and no discovery in its lakefile. What
is in it:

* **The interface**: `Crypto.Prim.Core` — the operations a host answers
  (`Op`, `Answers`), each answer carrying the proof it is the specification's.
* **The specifications**: `Crypto.Fips180_4` (SHA-256 as a definition),
  `Crypto.HmacSha256` (RFC 2104 over it), `Crypto.Hkdf` (RFC 5869),
  `Crypto.Sha256` (a backend is a function with the proof it is the
  definition; `Backend.pure` runs anywhere).
* **The key types**: `Crypto.RsaKey`, `Crypto.Es256Key`, `Crypto.P256`,
  `Crypto.MacKey`/`SealKey` (purpose-bound, derived from a `RootKey`),
  `Crypto.Sign` (signers, with private constructors).
* **The formats over a host's AEAD**: `Crypto.Sealed.Core`, `Crypto.Aead.Core`.

**What it does not hold**: whoever answers the interface natively. That is
the OpenSSL host package (`Crypto` — the umbrella that imports this one and the
native modules, so `import Crypto` means what it always did); on a Worker it is
WebCrypto. The trust in a host is in that host's axioms, not here: nothing in
this package states an axiom about C.
-/
