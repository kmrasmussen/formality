-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Sign
public import JoseOpenssl.Rfc.Rfc7515.Openssl

public section
@[expose] section

/-!
# What the native relying party mints from what we sign

`Jose.Rfc.Rfc7515.Sign` states, for every JWS it builds, that the relying
party's *specification* accepts it (`Jws.checkSignature_accepts`,
`Jws.verifyCompact_accepts`). The two statements about the native mint
`Jose.verify` live here, every name unchanged, so that the producer's module
does not import the native verifier: a Worker's module builds a JWS without
linking OpenSSL. They are the same round trip, through the function every
relying party on a native host calls.
-/

namespace Jose

universe u

variable {a : Alg} {M : Type → Type u}

namespace Jws

variable {k : SigningKey M a}

/-- **`Jose.verify` mints a `VerifiedJwt` from every JWS we sign** — the
producer's round trip through the one consumer every relying party on this
stack runs: under any key set holding the signer's key under our `kid`, the
token verifies, its header names the signer's algorithm and our `kid`, and its
claims are what our payload's bytes read as. -/
theorem verify_accepts (j : Jws k) (jwks : JwkSet)
    (hk : ⟨j.header.kid, k.verificationKey⟩ ∈ jwks.keys) :
    ∃ v : VerifiedJwt jwks, verify jwks j.compact = .ok v ∧ v.header.alg = a.wire ∧
      v.header.kid = j.header.kid ∧
      ∃ str, String.fromUTF8? j.payload = some str ∧ Json.parse str = some v.claims := by
  obtain ⟨jwt, hr, hc⟩ := j.verifyCompact_accepts jwks hk
  have hv := verify_claims jwks j.compact
  rw [hc] at hv
  cases hver : verify jwks j.compact with
  | error e => rw [hver] at hv; cases hv
  | ok v =>
    rw [hver] at hv
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨hh, hcl⟩ := hv
    refine ⟨v, rfl, by rw [hh, hr.alg], by rw [hh, hr.kid], ?_⟩
    rw [hcl]; exact hr.payload

/-- …and `Jose.verify` mints a `VerifiedJwt` from it under that set. -/
theorem verify_published (k : SigningKey M a) (kid : String) (j : Jws k)
    (hkid : j.header.kid = some kid) :
    ∃ v : VerifiedJwt (PublishedJwks.mk [k.publicJwk kid]).toJwkSet,
      verify _ j.compact = .ok v ∧ v.header.alg = a.wire := by
  obtain ⟨v, hv, halg, -⟩ := verify_accepts j (PublishedJwks.mk [k.publicJwk kid]).toJwkSet
    (by simp [SigningKey.publicJwk_toVerifierKey, hkid])
  exact ⟨v, hv, halg⟩

end Jws

end Jose
