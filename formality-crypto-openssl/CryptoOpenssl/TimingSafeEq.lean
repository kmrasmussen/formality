-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Crypto.TimingSafeEq
public import CryptoOpenssl.Prim.Openssl

public section

/-!
# `Crypto.TimingSafeEq`, natively: OpenSSL's `CRYPTO_memcmp`

`Crypto.TimingSafeEq.Backend.openssl` is `Crypto.constantTimeEq` — the
`@[extern "lean_constant_time_eq"]` binding to `CRYPTO_memcmp` — with the
equality law derived from the host's named axioms, not assumed:
`constantTimeEq_standard` says OpenSSL's answer is the specification's
(`Crypto.Prim.standard`), and `standard_lawful.timingSafeEqual_iff` says the
specification's answer is equality's.

The *timing* claim is not here and not in the type: it is
`Crypto.constantTimeEq`'s docstring (equal lengths compared in time independent
of their contents; the lengths themselves leak), as before this module existed.
-/

namespace Crypto

/-- **The native backend**: OpenSSL's `CRYPTO_memcmp`, lawful by the host's
axiom. -/
@[instance_reducible] def TimingSafeEq.openssl : TimingSafeEq :=
  ⟨Crypto.constantTimeEq, by
    intro a b
    rw [Crypto.Prim.Openssl.constantTimeEq_standard]
    exact Crypto.Prim.standard_lawful.timingSafeEqual_iff a b⟩

end Crypto
