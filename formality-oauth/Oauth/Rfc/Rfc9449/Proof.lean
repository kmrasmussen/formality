-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449
public import Jose.Rfc.Rfc7515.Sign
public import Jose.Rfc.Rfc7638
-- `length_encodeString_of_unpadded`: a `jti` of sixteen random octets is
-- twenty-two characters, within §11.1's bound, by a theorem.
import Rfc4648.Encoding
import Rfc4648.Codec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A client making DPoP proofs links no libLean at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc9449.Proof` — making a DPoP proof (RFC 9449 §4.1, §4.2): the client's half

`Oauth.Rfc9449` is the server's check of a proof. This module is the
client's construction of one, written 2026-11-29 (v0.6.1, W5 of
`RFC9449-MATRIX.md`): until then no client of the stack made a proof, and the
tests assembled them by string.

A proof is built from **one value describing the request it accompanies**
(`Outgoing`: method, target URI, the access token presented with it, the
nonce the server last gave), a `jti` and the time. Every §4.2 member is a
function of those; none is a string a caller writes:

| §4.2 | member | from |
|---|---|---|
| header | `typ` | the constant `dpop+jwt` (`proofHeader`) |
| header | `alg` | the signing key's index (`Jose.JwsHeader.members`) — never a value beside the key |
| header | `jwk` | the signing key's own public half, a `Jose.PublicJwk` — the type has no field for private material, so "MUST NOT contain a private key" is unrepresentable |
| claim | `jti` | a `Jti`: at most 256 characters by type; `Jti.ofOctets` from sixteen CSPRNG octets |
| claim | `htm` | `Outgoing.method` |
| claim | `htu` | `Outgoing.target` without its query (`Rfc3986.AbsoluteUri.withoutQuery`; an absolute URI has no fragment): "without query and fragment parts" by construction |
| claim | `iat` | the time the caller read, whole seconds |
| claim | `ath` | `athOf` of `Outgoing.accessToken` — present exactly when a token is |
| claim | `nonce` | `Outgoing.nonce` — present exactly when the server gave one |

**What is proved of it** (`Oauth.Rfc9449.ProofTheory`, a proof-side module so
this one's run-time closure stays small): the server's own check accepts
every proof this module makes, for the request it describes
(`Proof.verifyProofSpec_accepts`). That is the client and the server agreeing
by a theorem rather than by a shared test vector: a change to either side that
breaks the agreement stops the build.

**The `kid` of the embedded key** is the key's RFC 7638 thumbprint — the
`jkt` the server will bind (§6.1). RFC 9449 does not ask for one; `PublicJwk`
always names its key, and the thumbprint is the one name a party can
recompute from the key itself (RFC 7638 §1), so it carries no information of
its own.
-/

universe u

namespace Oauth.DPoP

open Jose

/-! ## The `jti` -/

/-- **A proof's `jti`** (§4.2): "a negligible probability that the same value
will be assigned to any other DPoP proof". At most `maxJtiLength` characters
by type, so a proof we make is never refused as `jtiTooLong` (§11.1). -/
structure Jti where
  value : String
  short : value.length ≤ maxJtiLength

/-- Sixteen octets spell in at most 128 characters in ANY alphabet of at
least one bit per character (`sig k m` is ⌈8m / k⌉): so the bound below does
not depend on reading the base64url alphabet's width. -/
theorem sig_sixteen_le (k : Nat) : Rfc4648.sig k 16 ≤ maxJtiLength := by
  rw [Rfc4648.sig_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact Nat.le_trans (Nat.div_le_of_le_mul (by omega : 8 * 16 + k - 1 ≤ k * 128)) (by decide)

/-- **A `jti` from sixteen octets** — 128 bits, base64url (22 characters).
The caller draws them from a CSPRNG (`Crypto.randomOctets 16`), which is what
makes a collision negligible; this function only spells them. -/
def Jti.ofOctets (b : ByteArray) (hb : b.size = 16) : Jti where
  value := Rfc4648.encodeString .base64urlUnpadded b
  short := by
    rw [Rfc4648.length_encodeString_of_unpadded rfl, hb]
    exact sig_sixteen_le _

/-! ## The request a proof is made for -/

/-- **What the client knows of the request it is about to send** — the one
value every claim of the proof is computed from. -/
structure Outgoing where
  /-- The request method, as it will be sent (RFC 9110 §9.1). -/
  method : String
  /-- The target URI of the request (RFC 9110 §7.1). Its query, if any, is not
      written into `htu` (§4.2). -/
  target : Rfc3986.AbsoluteUri
  /-- The access token presented with the proof (`Authorization: DPoP`, §7.1),
      or `none` — a proof at the token endpoint carries none (§5). -/
  accessToken : Option String := none
  /-- The nonce the server last provided in `DPoP-Nonce` (§8, §9), or `none`
      if it has provided none. -/
  nonce : Option String := none

/-- **The server's view of the same request** — what `Oauth.DPoP.verify` is
asked about. `ath` is the presented token's hash, as `Request.presenting`
computes it. -/
def Outgoing.request [Crypto.Sha256.Backend] (o : Outgoing) : Request :=
  { method := o.method, target := o.target, ath := o.accessToken.map athOf }

/-- **`htu`** (§4.2): the target URI without query and fragment parts. -/
def Outgoing.htu (o : Outgoing) : String := o.target.withoutQuery.toString

/-! ## The proof's header and claims -/

/-- **The protected header** (§4.2): `typ` `dpop+jwt`, and `jwk` the signing
key's own published public half, named by its thumbprint. `alg` is written by
the signer from its index (`Jose.JwsHeader.members`). -/
def proofHeader [Crypto.Sha256.Backend] {M : Type → Type u} {a : Alg} (k : SigningKey M a) : JwsHeader :=
  { typ := some "dpop+jwt", jwk := some (k.publicJwk k.verificationKey.thumbprint.wire) }

/-- An optional string claim: present iff the value is. -/
def optClaim (name : String) : Option String → List (String × JsonValue)
  | none => []
  | some v => [(name, .str v)]

/-- **The claims** (§4.2), in the order the RFC lists them. -/
def proofMembers [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) :
    List (String × JsonValue) :=
  [("jti", .str jti.value), ("htm", .str o.method), ("htu", .str o.htu),
    ("iat", .num (.ofNat iat))] ++ optClaim "ath" (o.accessToken.map athOf) ++ optClaim "nonce" o.nonce

theorem proofMembers_deepDistinct [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) :
    (JsonValue.obj (proofMembers o jti iat)).DeepDistinct := by
  obtain ⟨method, target, tok, nonce⟩ := o
  cases tok <;> cases nonce <;> simp [proofMembers, optClaim]

theorem proofMembers_depth [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) :
    (JsonValue.obj (proofMembers o jti iat)).depth ≤ Rfc8259.defaultMaxDepth := by
  obtain ⟨method, target, tok, nonce⟩ := o
  cases tok <;> cases nonce <;>
    simp [proofMembers, optClaim, Rfc8259.JsonValue.depth, Rfc8259.JsonValue.depthMembers,
      Rfc8259.defaultMaxDepth]

/-- The claims set, as the typed value the signer takes. -/
def proofClaims [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) : JwtClaims :=
  JwtClaims.ofMembers (proofMembers o jti iat) (proofMembers_deepDistinct o jti iat)
    (proofMembers_depth o jti iat)

/-! ## The proof -/

/-- **A DPoP proof for the request `o`, signed by `k`**: a JWS that is exactly
`proofHeader k` over `proofClaims o jti iat` (`Jose.JwsOf`), with the `jti`
and the time it was made at. Every value of this type is accepted by the
server's check for `o.request` while it is fresh and unseen
(`Proof.verifyProofSpec_accepts`). -/
structure Proof [Crypto.Sha256.Backend] {M : Type → Type u} {a : Alg} (k : SigningKey M a) (o : Outgoing) where
  jti : Jti
  iat : Nat
  jws : JwsOf k (proofHeader k) (proofClaims o jti iat)

/-- **The proof as sent**, the value of the `DPoP` header field (§4.1). -/
def Proof.compact [Crypto.Sha256.Backend] {M : Type → Type u} {a : Alg} {k : SigningKey M a} {o : Outgoing}
    (p : Proof k o) : String :=
  p.jws.val.compact

/-- **Make a proof** for `o`, with `jti` and the time `iat`, under `k` — in
the signer's monad (natively `IO`, on a Worker the crypto effect's). Refuses
only when the signer does (`Jose.ClaimsSignError`): a closed failure, no
proof sent. -/
def makeProofBy [Crypto.Sha256.Backend] {M : Type → Type u} [Monad M] {a : Alg} (k : SigningKey M a) (o : Outgoing)
    (jti : Jti) (iat : Nat) : M (Except ClaimsSignError (Proof k o)) := do
  return (← signClaimsOfBy k (proofHeader k) (proofClaims o jti iat)).map fun j => ⟨jti, iat, j⟩

end Oauth.DPoP
