-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JoseOpenssl.Rfc.Rfc7515.HeaderJwk
import Jose.Theory
public import CryptoOpenssl.Hmac

public section
@[expose] section

/-!
# `Jose.Theory.HeaderJwk` — what is proved of verifying under the header's own key

* `verifyWithHeaderJwk_ok_iff` — acceptance, exactly: the header names an
  algorithm the caller allows, its `jwk` reads as a key bound to that
  algorithm, and the signature verifies under it.
* `readHeaderJwk_ok` — an accepted `jwk` is an object with no private member
  that `parseJwk` reads as that key.
* `verifyWithHeaderJwk_none`, `verifyWithHeaderJwk_hs256` — `none` and the
  MAC are refused whatever the caller allows.
* `symmetricAlgSpec : Formality.Spec HeaderJwsDecider` — counter: a verifier
  that, for `HS256`, MACs with the `jwk`'s own `k`. Refuted by the forgery
  anyone can make: a proof whose "key" is a secret the forger chose.
-/

namespace Jose.Theory.HeaderJwk

open Jose

/-- **Acceptance, exactly** (RFC 9449 §4.3 steps 5–7, of the JWS layer): the
specification's statement (`verifyWithHeaderJwkSpec_ok_iff`), by
`verifyWithHeaderJwk_eq`. -/
theorem verifyWithHeaderJwk_ok_iff {allowed : List Alg} {jwt : UnverifiedJwt} {k : VerificationKey} :
    verifyWithHeaderJwk allowed jwt = .ok k ↔
      ∃ a, Alg.ofWire? jwt.header.alg = some a ∧ a ∈ allowed ∧ readHeaderJwk jwt.header = .ok k ∧
        k.alg = a ∧ k.verify jwt.signingInput jwt.signature = true := by
  rw [verifyWithHeaderJwk_eq]
  exact verifyWithHeaderJwkSpec_ok_iff

/-- **An accepted header key is an object with no private member**, read by
`parseJwk` (RFC 9449 §4.2, §4.3 step 7). -/
theorem readHeaderJwk_ok {h : JoseHeader} {k : VerificationKey} (hk : readHeaderJwk h = .ok k) :
    ∃ fields, h.raw.lookup "jwk" = some (.obj fields) ∧
      (JsonValue.obj fields).hasPrivateMember = false ∧ ∃ j, parseJwk (.obj fields) = .usable j ∧ j.key = k := by
  unfold readHeaderJwk at hk
  split at hk
  · cases hk
  · rename_i fields hl
    split at hk
    · cases hk
    · rename_i hp
      split at hk
      · rename_i j hj
        cases hk
        exact ⟨fields, hl, by simpa using hp, j, hj, rfl⟩
      · cases hk
      · cases hk
  · cases hk

/-- `none` is refused, whatever the caller allows (RFC 9449 §4.2). -/
theorem verifyWithHeaderJwk_none (allowed : List Alg) (jwt : UnverifiedJwt) (h : jwt.header.alg = "none") :
    verifyWithHeaderJwk allowed jwt = .error (.unsupportedAlgorithm "none") := by
  rw [verifyWithHeaderJwk_eq]
  exact verifyWithHeaderJwkSpec_none allowed jwt h

/-- A MAC is refused, whatever the caller allows (RFC 9449 §4.2). -/
theorem verifyWithHeaderJwk_hs256 (allowed : List Alg) (jwt : UnverifiedJwt) (h : jwt.header.alg = "HS256") :
    verifyWithHeaderJwk allowed jwt = .error (.unsupportedAlgorithm "HS256") := by
  rw [verifyWithHeaderJwk_eq]
  exact verifyWithHeaderJwkSpec_hs256 allowed jwt h

/-! ## The Spec: a MAC is never a proof of possession

RFC 9449 §4.2: `alg` "MUST NOT be none or an identifier for a symmetric
algorithm (Message Authentication Code (MAC))". The plausible wrong verifier
is the generic one: a JOSE library that dispatches on the header's `alg` and
hands each primitive "the key" — for `HS256`, the `jwk`'s `k`. It accepts a
proof from anyone, for any key they care to name: the forger picks the secret,
puts it in the header, and MACs the proof with it. Nothing has been
possessed that was not just made up, and the thumbprint of that `jwk` binds an
access token to nobody. -/

/-- A header-key JWS verifier, observed at its verdict. -/
abbrev HeaderJwsDecider := UnverifiedJwt → Bool

/-- **The property (RFC 9449 §4.2, §4.3 steps 5–7)**: every acceptance is by
an allowed asymmetric algorithm, under the header's `jwk` read as a public key
bound to it. -/
def AsymmetricHeaderKey (allowed : List Alg) (d : HeaderJwsDecider) : Prop :=
  ∀ jwt, d jwt = true → ∃ a ∈ allowed, a.wire = jwt.header.alg ∧
    ∃ k, readHeaderJwk jwt.header = .ok k ∧ k.alg = a ∧ k.verify jwt.signingInput jwt.signature = true

/-- The real one. -/
def headerKeyDecider (allowed : List Alg) : HeaderJwsDecider := fun jwt =>
  (verifyWithHeaderJwk allowed jwt).toBool

/-- The `jwk`'s symmetric key, as a library that "supports `oct` keys" reads it. -/
def octSecret (h : JoseHeader) : ByteArray :=
  ((h.raw.lookup "jwk" >>= (·.lookup "k") >>= JsonValue.asString?) >>=
    Rfc4648.decode .base64urlUnpadded).getD .empty

/-- The plausible wrong one: **dispatch on the header**, `HS256` included, its
key the `jwk`'s `k`. -/
def macTrustingDecider (allowed : List Alg) : HeaderJwsDecider := fun jwt =>
  if jwt.header.alg = "HS256" then Crypto.hmacSha256 (octSecret jwt.header) jwt.signingInput == jwt.signature
  else (verifyWithHeaderJwk allowed jwt).toBool

/-- A header naming `HS256` and carrying a symmetric `jwk` — a secret the
forger chose. -/
def forgedHeader : JoseHeader :=
  { alg := "HS256", kid := none, typ := some "dpop+jwt"
  , raw := .obj [("typ", .str "dpop+jwt"), ("alg", .str "HS256"),
      ("jwk", .obj [("kty", .str "oct"), ("k", .str "c2VjcmV0")])] }

/-- **The forgery**: anyone can compute its signature. -/
def macForgery : UnverifiedJwt :=
  { header := forgedHeader, payloadJson := .obj [], signingInput := .empty
  , signature := Crypto.hmacSha256 (octSecret forgedHeader) .empty }

theorem macTrustingDecider_accepts (allowed : List Alg) : macTrustingDecider allowed macForgery = true := by
  simp only [macTrustingDecider, macForgery, forgedHeader, ite_true]
  exact byteArray_beq_self _

/-- **RFC 9449 §4.2's Spec**: `headerKeyDecider` is `AsymmetricHeaderKey`
(`verifyWithHeaderJwk_ok_iff`); the MAC-trusting verifier accepts
`macForgery`, whose `HS256` is no allowed algorithm's name. -/
def symmetricAlgSpec (allowed : List Alg) : Formality.Spec HeaderJwsDecider where
  prop := AsymmetricHeaderKey allowed
  impl := headerKeyDecider allowed
  satisfies := by
    intro jwt h
    unfold headerKeyDecider at h
    cases hv : verifyWithHeaderJwk allowed jwt with
    | error e => rw [hv] at h; cases h
    | ok k =>
      obtain ⟨a, ha, hm, hk, hka, hver⟩ := verifyWithHeaderJwk_ok_iff.mp hv
      exact ⟨a, hm, (Alg.ofWire?_eq_some.mp ha), k, hk, hka, hver⟩
  counter := macTrustingDecider allowed
  rejects := by
    intro h
    obtain ⟨a, -, hw, -⟩ := h _ (macTrustingDecider_accepts allowed)
    cases a <;> simp [Alg.wire, macForgery, forgedHeader] at hw

end Jose.Theory.HeaderJwk
