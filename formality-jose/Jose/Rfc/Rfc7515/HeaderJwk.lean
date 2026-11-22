-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7515.Core

public section
@[expose] section

/-!
# A JWS verified under the key its own header carries (RFC 7515 §4.1.3) — the decision

RFC 7515 §4.1.3: the `jwk` Header Parameter "is the public key that
corresponds to the key used to digitally sign the JWS." A JWS that carries its
own key proves exactly one thing when it verifies: **whoever made it holds the
private half of that key.** It does not say who that is — any key verifies a
signature its owner made — so this module is never a way to authenticate a
*party*; `Jose.verify` (keys from an issuer's JWK Set) is. What it is for is
**proof of possession**: RFC 9449's DPoP proof (`Oauth.DPoP`), whose key is
then bound to an access token by its thumbprint (`Jose.VerificationKey.thumbprint`,
RFC 7638), so a later proof under the same key shows the same holder.

## The rules, each of which a DPoP proof needs (RFC 9449 §4.2, §4.3)

1. **The algorithm is an asymmetric one this package verifies, and one the
   caller allows** (`allowed`). `none`, `HS256`, `PS256` have no `Jose.Alg`
   constructor and are refused before the key is read
   (`unsupportedAlgorithm`); an `Alg` outside the caller's list is
   `algorithmNotAllowed`. RFC 9449 §4.2: `alg` "MUST NOT be none or an
   identifier for a symmetric algorithm (Message Authentication Code (MAC))".
   The MAC case is the one that matters here: with a MAC, "the key in the
   header" is the secret, so anyone can make a valid proof for any key they
   name — `Jose.Theory.HeaderJwk.symmetricAlgSpec` refutes that verifier.
2. **The `jwk` is a public key, and holds no private member.** A `jwk` with a
   member RFC 7518 §7.5 registers as Private for its `kty` (`d`, …; `k` for
   `oct`, which is how a symmetric key would arrive) is refused as
   `privateKey` (RFC 9449 §4.2: "It MUST NOT contain a private key"; §4.3
   step 7) — the reader is `JsonValue.hasPrivateMember`, the one the key-set reader uses
   for whole JWK Sets, reading every `kty`. Otherwise it is read by the JWK
   Set reader's own `parseJwk`: RSA ≥ 2048 bits with a fit exponent, or a
   point of P-256 — by type (`VerificationKey.fit`).
3. **The key is bound to the header's algorithm** (RFC 8725 §3.1, as in
   `Jose.Rfc7515`): an `ES256` header over an RSA `jwk` is
   `keyAlgorithmMismatch`, never a verification under some other primitive.
4. **The signature verifies under that key, with that key's algorithm**
   (RFC 9449 §4.3 step 6), by `VerificationKey.verify` — formality-crypto's
   specification.

Nothing else in the header is read here: `typ` and the claims are the
protocol's (`Oauth.DPoP`).

## Pure since 2026-11-19, and why

Until the oauth/oidc release split this module was the native one: the
decision and `verifyOpenssl`, in one file in `JoseOpenssl`. The decision names
no host — only `VerificationKey.verify`, an uninterpreted specification
constant — so it lives here, and the native evaluator
(`JoseOpenssl.Rfc.Rfc7515.HeaderJwk`) is `verifyWithHeaderJwkSpec` with
OpenSSL answering the primitive. `verifyWithHeaderJwkBy` is the mint over any
`SigCheck`, the same shape as `Jose.verifyBy`: an answer carries the proof it
is the specification's, so the decision below cannot be told a lie.
-/

namespace Jose

/-- Why a header's `jwk` is not a usable public key. No key bytes. -/
inductive HeaderJwkError where
  /-- No `jwk` Header Parameter. -/
  | absent
  /-- `jwk` is not a JSON object. -/
  | notObject
  /-- `jwk` carries a member RFC 7518 §7.5 registers as Private for its
      `kty` — a private key, or (`k`) a symmetric one (RFC 9449 §4.2). -/
  | privateKey
  /-- Not a key this package verifies with: another `kty` or curve, `use`
      other than `sig`, an `alg` member other than the key type's. -/
  | unsupportedKey
  /-- A key of a type we verify, but defective (`JwkRefusal`: a short RSA
      modulus, a point off the curve, a repeated member, …). -/
  | refused (reason : JwkRefusal)
  deriving Repr, DecidableEq, Inhabited

def HeaderJwkError.toString : HeaderJwkError → String
  | .absent => "no jwk header parameter"
  | .notObject => "the jwk header parameter is not a JSON object"
  | .privateKey => "the jwk header parameter carries private key material"
  | .unsupportedKey => "the jwk header parameter is not an RS256 or ES256 signature key"
  | .refused r => s!"the jwk header parameter is refused: {r}"

instance : ToString HeaderJwkError := ⟨HeaderJwkError.toString⟩

/-- **Read the header's `jwk` as a verification key** (RFC 7515 §4.1.3). A
private member anywhere in it refuses it (RFC 9449 §4.2); otherwise
`parseJwk`, the JWK Set reader's own rule for one key, decides. -/
def readHeaderJwk (header : JoseHeader) : Except HeaderJwkError VerificationKey :=
  match header.raw.lookup "jwk" with
  | none => .error .absent
  | some (.obj fields) =>
    if (JsonValue.obj fields).hasPrivateMember then .error .privateKey
    else match parseJwk (.obj fields) with
      | .usable j => .ok j.key
      | .ignored => .error .unsupportedKey
      | .refused r => .error (.refused r.reason)
  | some _ => .error .notObject

/-- Why a JWS did not verify under the key its header carries. -/
inductive HeaderJwsError where
  /-- The header's `alg` names no algorithm this package verifies — `none`,
      every MAC, every algorithm without a `Jose.Alg` constructor. -/
  | unsupportedAlgorithm (found : String)
  /-- An algorithm this package verifies, but not one the caller allows. -/
  | algorithmNotAllowed (alg : Alg)
  /-- The `jwk` is not a usable public key. -/
  | key (e : HeaderJwkError)
  /-- The `jwk` is a key bound to another algorithm than the header names. -/
  | keyAlgorithmMismatch (header : Alg)
  /-- The signature does not verify under the `jwk`. -/
  | badSignature
  deriving Repr, DecidableEq, Inhabited

def HeaderJwsError.toString : HeaderJwsError → String
  | .unsupportedAlgorithm found => s!"unsupported JWS alg {found} (RS256 and ES256 are verified)"
  | .algorithmNotAllowed a => s!"JWS alg {a} is not allowed here"
  | .key e => e.toString
  | .keyAlgorithmMismatch a => s!"JWS alg {a} is not the algorithm of the jwk it carries"
  | .badSignature => "JWS signature verification under the jwk failed"

instance : ToString HeaderJwsError := ⟨HeaderJwsError.toString⟩

/-- **The decision, the signature answered by a crypto host**: `verifyBy`'s
shape one level down. A `SigCheck Id` answers a `SigVerdict` — a `Bool` with
the proof that it is `VerificationKey.verify`'s — so the key is accepted only
if the specification accepts it. -/
def verifyWithHeaderJwkBy (check : SigCheck Id) (allowed : List Alg)
    (jwt : UnverifiedJwt) : Except HeaderJwsError VerificationKey :=
  match Alg.ofWire? jwt.header.alg with
  | none => .error (.unsupportedAlgorithm jwt.header.alg)
  | some alg =>
    if alg ∉ allowed then .error (.algorithmNotAllowed alg)
    else match readHeaderJwk jwt.header with
      | .error e => .error (.key e)
      | .ok k =>
        if k.alg ≠ alg then .error (.keyAlgorithmMismatch alg)
        else if (check k jwt.signingInput jwt.signature).val then .ok k
        else .error .badSignature

/-- **The specification's verdict**: `VerificationKey.verify`, whose proof is
`rfl` (it *is* the function the verdict states). -/
noncomputable def specCheck : SigCheck Id := fun k m s => ⟨k.verify m s, rfl⟩

/-- **Verify `jwt` under the key its own header carries**, for an algorithm in
`allowed` — the specification, over `VerificationKey.verify` (formality-crypto's
uninterpreted constant). The order: the algorithm (no key read for `none` or a
MAC), the allow-list, the key, the binding, the signature.

`verifyWithHeaderJwkBy specCheck` is the same decision written once; the host's
evaluator is that decision with a proof-carrying verdict, so
`verifyWithHeaderJwkBy_eq` is "any two lawful verdicts are the same verdict".
`noncomputable` because the signature's verdict is the specification's, which
no host may execute (`Crypto.Prim.standard`). -/
noncomputable def verifyWithHeaderJwkSpec (allowed : List Alg) (jwt : UnverifiedJwt) :
    Except HeaderJwsError VerificationKey :=
  verifyWithHeaderJwkBy specCheck allowed jwt

/-- **The mint decides exactly the specification** — any two lawful verdicts
are the same verdict (`specCheck` is `VerificationKey.verify` with its `rfl`
law), so the decision, which reads only the verdict's `Bool`, cannot tell a
host from the specification. Exported so the certificates above this layer
(DPoP's `VerifiedDPoP`) can state their fields over the specification and mint
through the equation. -/
theorem verifyWithHeaderJwkBy_eq (check : SigCheck Id) (allowed : List Alg)
    (jwt : UnverifiedJwt) :
    verifyWithHeaderJwkBy check allowed jwt = verifyWithHeaderJwkSpec allowed jwt := by
  have h : check = specCheck := by
    funext k m s
    exact Subtype.ext ((check k m s).property)
  unfold verifyWithHeaderJwkSpec
  subst h
  rfl

/-- **Acceptance, exactly** (RFC 9449 §4.3 steps 5–7, of the JWS layer). -/
theorem verifyWithHeaderJwkSpec_ok_iff {allowed : List Alg} {jwt : UnverifiedJwt}
    {k : VerificationKey} :
    verifyWithHeaderJwkSpec allowed jwt = .ok k ↔
      ∃ a, Alg.ofWire? jwt.header.alg = some a ∧ a ∈ allowed ∧
        readHeaderJwk jwt.header = .ok k ∧ k.alg = a ∧
        k.verify jwt.signingInput jwt.signature = true := by
  unfold verifyWithHeaderJwkSpec verifyWithHeaderJwkBy
  constructor
  · intro h
    split at h
    · cases h
    · rename_i a ha
      split at h
      · cases h
      · rename_i hm
        split at h
        · cases h
        · rename_i k' hk
          split at h
          · cases h
          · rename_i hka
            split at h
            · rename_i hv
              cases h
              exact ⟨a, ha, Classical.not_not.mp hm, hk, Classical.not_not.mp hka, hv⟩
            · cases h
  · rintro ⟨a, ha, hm, hk, hka, hv⟩
    simp [ha, hm, hk, hka, hv, specCheck]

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
theorem verifyWithHeaderJwkSpec_none (allowed : List Alg) (jwt : UnverifiedJwt)
    (h : jwt.header.alg = "none") :
    verifyWithHeaderJwkSpec allowed jwt = .error (.unsupportedAlgorithm "none") := by
  unfold verifyWithHeaderJwkSpec verifyWithHeaderJwkBy
  simp [h, Alg.ofWire?_none_alg]

/-- A MAC is refused, whatever the caller allows (RFC 9449 §4.2). -/
theorem verifyWithHeaderJwkSpec_hs256 (allowed : List Alg) (jwt : UnverifiedJwt)
    (h : jwt.header.alg = "HS256") :
    verifyWithHeaderJwkSpec allowed jwt = .error (.unsupportedAlgorithm "HS256") := by
  unfold verifyWithHeaderJwkSpec verifyWithHeaderJwkBy
  simp [h, Alg.ofWire?_hs256]

end Jose
