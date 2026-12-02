-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Sign
public import Jose.Rfc.Rfc7515.HeaderJwk
-- `PublicJwk.parseJwk_reads_back`, `passes_own_parser`: proofs only. Not a
-- `public import`, so a module that states its theorems over this one's does
-- not inherit the theory's closure.
import Jose.Theory
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section

/-!
# A JWS that carries its signer's key verifies under it (RFC 7515 §4.1.3, the producer's half)

`Jose.Rfc.Rfc7515.HeaderJwk` is the receiver: it verifies a JWS under the key
its own header carries (`verifyWithHeaderJwkSpec`). This module is the
symmetric statement for the producer, written 2026-11-29 for the DPoP client
(RFC 9449 §4.2, W5): **a `Jws k` whose `jwk` header parameter is `k`'s own
published key is accepted by that receiver, for every allow-list holding `k`'s
algorithm, and the key it accepts under is `k.verificationKey`**
(`Jws.verifyWithHeaderJwkSpec_accepts`).

The links, each already a theorem of this package:

* the header the receiver reads is the header we wrote, whole
  (`Jws.readsBack`, `ReadsBack.raw`);
* its `jwk` member is `PublicJwk.toJsonValue` — the rendering a JWK Set uses
  (`JwsHeader.lookup_jwk`);
* that value has no private member (`Jose.Theory.PublicJwk.passes_own_parser`)
  and the JWK reader reads it back as the verifier key
  (`Jose.Theory.PublicJwk.parseJwk_reads_back`), which is the signing key's
  `verificationKey` (`SigningKey.publicJwk_toVerifierKey`);
* the signature verifies under it over the signing input the compact form
  carries (`Jws.verifies`), and its algorithm is the index
  (`SigningKey.verificationKey_alg`).

**What "embeds its signer" is not, by type.** `JwsHeader.jwk` is any public
key; RFC 7515 §4.1.3's "corresponds to the key used to digitally sign" is the
hypothesis `Jws.EmbedsSigner` here, discharged by the producer that builds the
header from the key (`Oauth.DPoP.proofHeader`). A producer that wrote another
key would build a JWS this theorem says nothing about — and the receiver
refuses it (`badSignature`), so the defect is a liveness failure, never an
acceptance.
-/

universe u

namespace Jose

/-- **The header's `jwk` member is the published key's JSON value** — the
rendering a JWK Set carries, not a second one. -/
theorem JwsHeader.lookup_jwk (a : Alg) {h : JwsHeader} {j : PublicJwk} (hj : h.jwk = some j) :
    (h.value a).lookup "jwk" = some j.toJsonValue := by
  obtain ⟨typ, kid, jwk⟩ := h
  simp only at hj
  subst hj
  cases typ <;> cases kid <;>
    simp [JwsHeader.value, JwsHeader.members, JwsHeader.opt, JwsHeader.optJwk,
      JsonValue.lookup, JsonValue.lookup.go]

/-- **The receiver reads an embedded published key back as its verifier
key**, for every header that carries one. -/
theorem JwsHeader.readHeaderJwk_of (a : Alg) {h : JwsHeader} {j : PublicJwk} (hj : h.jwk = some j)
    {hdr : JoseHeader} (hraw : hdr.raw = h.value a) :
    readHeaderJwk hdr = .ok j.toVerifierKey.key := by
  have hl := JwsHeader.lookup_jwk a hj
  have hp := Theory.PublicJwk.passes_own_parser j
  have hr := Theory.PublicJwk.parseJwk_reads_back j
  unfold readHeaderJwk
  rw [hraw, hl]
  simp only [PublicJwk.toJsonValue] at hp hr ⊢
  simp [hp, hr]

variable {M : Type → Type u} {a : Alg} {k : SigningKey M a}

/-- **A JWS that carries its signer's own published key** in its `jwk`
header parameter — RFC 7515 §4.1.3's correspondence, as a proposition about
the value. -/
@[expose] def Jws.EmbedsSigner (j : Jws k) : Prop := ∃ kid, j.header.jwk = some (k.publicJwk kid)

/-- **The receiver reads the signer's verification key from the header** of
every JWS that embeds it. -/
theorem Jws.readHeaderJwk_signer (j : Jws k) (he : j.EmbedsSigner) {jwt : UnverifiedJwt}
    (hr : j.ReadsBack jwt) : readHeaderJwk jwt.header = .ok k.verificationKey := by
  obtain ⟨kid, hj⟩ := he
  rw [JwsHeader.readHeaderJwk_of a hj hr.raw, SigningKey.publicJwk_toVerifierKey]

/-- **Every JWS that embeds its signer's key is accepted by the `jwk`-header
verifier**, under every allow-list holding the signer's algorithm, and the
key it is accepted under is the signer's verification key — the producer's
half of RFC 9449 §4.3 steps 5–7. -/
theorem Jws.verifyWithHeaderJwkSpec_accepts (j : Jws k) (he : j.EmbedsSigner) {allowed : List Alg}
    (ha : a ∈ allowed) :
    ∃ jwt, j.ReadsBack jwt ∧ verifyWithHeaderJwkSpec allowed jwt = .ok k.verificationKey := by
  obtain ⟨jwt, hr⟩ := j.readsBack
  refine ⟨jwt, hr, ?_⟩
  rw [verifyWithHeaderJwkSpec_ok_iff]
  refine ⟨a, by rw [hr.alg]; exact Alg.ofWire?_wire a, ha, j.readHeaderJwk_signer he hr,
    SigningKey.verificationKey_alg k, ?_⟩
  rw [hr.signingInput, hr.signature]
  exact j.verifies

end Jose
