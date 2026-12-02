-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Proof
public import Oauth.Rfc.Rfc9449.Theory
public import Jose.Rfc.Rfc7515.SignHeaderJwk
public import Jose.Theory.Time

public section

/-!
# `Oauth.Rfc9449.ProofTheory` — the server's check accepts the client's proof

**The agreement theorem** (`Proof.verifyProofSpec_accepts`): every proof
`Oauth.Rfc9449.Proof` makes for a request `o`, under a key whose algorithm
the server's policy allows, is accepted by the server's own §4.3 check
(`verifyProofSpec`, the specification `Oauth.DPoP.verify` is proved equal to)
— for every server request that agrees with `o` on method, normalised target
and presented token, at every instant within the proof's window, against
every replay log that has not seen its `jti`, under every nonce rule the
proof's nonce satisfies — and the result is the signer's verification key
and exactly the claims the client wrote.

This is the producer/consumer agreement the project asks for at each layer
boundary: a change to the client's builder or to the server's check that
breaks it stops the build. It is the client's grade for RFC 9449 §4.2's
MUSTs: the claims and header the RFC requires are not a list a reviewer
checks against the builder, but the conditions under which the stack's own
checker — whose clauses are each proved exact (`Oauth.Rfc9449.Theory`) —
accepts what the builder made.

The hypotheses are exactly the things the CLIENT cannot control: the
server's policy (`ha`, `NonceGiven`), its clock (`hold`, `hnew`), its replay
log (`hfresh`), and the request it reconstructs (`hm`, `ht`, `hath`).
Nothing about the proof's own bytes is assumed.
-/

namespace Oauth.DPoP

open Jose

universe u

/-! ## The pieces -/

/-- **`htu` reads back** as the target without its query: a URI, with no
query and no fragment (§4.2), through the server's own reader. -/
theorem readHtu_htu (o : Outgoing) : readHtu o.htu = .ok o.target.withoutQuery.toComponents := by
  have hq : o.target.withoutQuery.toComponents.query = none := by
    rw [Rfc3986.AbsoluteUri.withoutQuery_components]
  have hf := o.target.withoutQuery.fragment_none
  simp [readHtu, Outgoing.htu, Rfc3986.AbsoluteUri.toString, Rfc3986.Uri.parse?_toString, hq, hf]

/-- **Removing the query does not move the comparison key** — `htuKey` drops
the query itself. -/
theorem htuKey_withoutQuery (t : Rfc3986.AbsoluteUri) :
    htuKey t.withoutQuery.toComponents = htuKey t.toComponents := rfl

/-- **The claims the server reads from a proof we made** — the members we
wrote, typed. -/
def Outgoing.claimsOf [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) : ProofClaims :=
  { jti := jti.value, htm := o.method, htu := o.htu, iat := .ofNat iat,
    ath := o.accessToken.map athOf, nonce := o.nonce }

theorem readProofClaims_proofMembers [Crypto.Sha256.Backend] (o : Outgoing) (jti : Jti) (iat : Nat) :
    readProofClaims (.obj (proofMembers o jti iat)) = .ok (o.claimsOf jti iat) := by
  obtain ⟨method, target, tok, nonce⟩ := o
  cases tok <;> cases nonce <;>
    simp [readProofClaims, requiredString, optionalString, requiredDate, proofMembers, optClaim,
      JsonValue.lookup, JsonValue.lookup.go, Jose.Theory.Time.asNumericDate?_nat,
      Outgoing.claimsOf, bind, Except.bind, pure, Except.pure]

/-- **The nonce the client sends satisfies the server's rule**: nothing to
satisfy when the server requires none; otherwise the client sends a nonce
the server still accepts (§8, §11.3). The client's half is to send the
LATEST nonce it was given (§8.2); whether that one is still in the server's
window is the server's. -/
def NonceGiven : NonceRule → Option String → Prop
  | .notRequired, _ => True
  | .required recent, n => ∃ v, n = some v ∧ v ∈ recent

theorem checkNonce_of_given {rule : NonceRule} {o : Outgoing} {jti : Jti} {iat : Nat}
    [Crypto.Sha256.Backend] (h : NonceGiven rule o.nonce) : checkNonce rule (o.claimsOf jti iat) = .ok () := by
  cases rule with
  | notRequired => rfl
  | required recent =>
    obtain ⟨v, hv, hm⟩ := h
    simp [checkNonce, Outgoing.claimsOf, hv, hm]

/-! ## The agreement -/

variable [Crypto.Sha256.Backend] {M : Type → Type u} {a : Alg} {k : SigningKey M a} {o : Outgoing}

/-- The key a proof is remembered by, on the server that reconstructs `r`. -/
abbrev Proof.replayKeyAt (pf : Proof k o) (r : Request) : ReplayKey :=
  ⟨htuKey r.target.toComponents, pf.jti.value⟩

/-- **The server's check accepts every proof we make** (RFC 9449 §4.3, every
step, against §4.2's construction): for a server request `r` that is `o`'s —
same method (`hm`), same normalised target (`ht`), the same presented token's
hash (`hath`) — at an instant within the window (`hold`, `hnew`), with an
allowed algorithm (`ha`), a nonce the rule accepts, and a log that has not
seen this `jti` at this target (`hfresh`): the verdict is the signer's
verification key, the claims we wrote, and the log with this proof recorded. -/
theorem Proof.verifyProofSpec_accepts (pf : Proof k o) {p : Policy} (ha : a ∈ p.algs)
    (hnonce : NonceGiven p.nonce o.nonce) {r : Request} (hm : r.method = o.method)
    (ht : htuKey r.target.toComponents = htuKey o.target.toComponents)
    (hath : r.ath = o.accessToken.map athOf) {now : Nat}
    (hold : now ≤ pf.iat + p.window.maxAge) (hnew : pf.iat ≤ now + p.window.leeway.seconds)
    {log : ReplayLog} (hfresh : log.seen (pf.replayKeyAt r) now = false) :
    verifyProofSpec p r now log pf.compact =
      .ok (k.verificationKey, o.claimsOf pf.jti pf.iat,
        log.record (pf.replayKeyAt r) (pf.iat + p.window.maxAge) now) := by
  obtain ⟨jti, iat, ⟨j, hh, hc⟩⟩ := pf
  simp only [Proof.replayKeyAt] at hold hnew hfresh ⊢
  -- The JWS layer: parsed, and verified under the key its header carries.
  have he : j.EmbedsSigner := ⟨_, by rw [hh]; rfl⟩
  obtain ⟨jwt, hr, hv⟩ := j.verifyWithHeaderJwkSpec_accepts he ha
  obtain ⟨jwt', hr', hpay⟩ := j.readsBackClaims
  have hjj : jwt' = jwt := by
    have := hr'.parsed.symm.trans hr.parsed
    exact Except.ok.inj this
  subst hjj
  have hpayload : jwt'.payloadJson = .obj (proofMembers o jti iat) := by
    rw [hpay, hc]; rfl
  have htyp : jwt'.header.typ = some "dpop+jwt" := by rw [hr.typ, hh]; rfl
  -- Each claim check.
  have hTyp : checkTyp jwt'.header = .ok () := by
    simp [checkTyp, htyp, TypHeader.is_self]
  have hJti : checkJti (o.claimsOf jti iat) = .ok () := by
    simp [checkJti, Outgoing.claimsOf, jti.short]
  have hHtm : checkHtm r (o.claimsOf jti iat) = .ok () := by
    simp [checkHtm, Outgoing.claimsOf, hm]
  have hHtu : checkHtu r (o.claimsOf jti iat) = .ok () := by
    simp only [checkHtu, Outgoing.claimsOf, readHtu_htu, htuKey_withoutQuery, ht, bind, Except.bind]
    simp
  have hIat : checkIat p.window now (o.claimsOf jti iat) = .ok () := by
    have h1 : ¬ ((now : Int) > (iat : Int) + p.window.maxAge) := by omega
    have h2 : ¬ ((iat : Int) > (now : Int) + p.window.leeway.seconds) := by omega
    simp [checkIat, Outgoing.claimsOf, Jose.Theory.Time.NumericDate.floor_ofNat,
      Jose.Theory.Time.NumericDate.ceil_ofNat, h1, h2]
  have hAth : checkAth r (o.claimsOf jti iat) = .ok () := by
    cases htok : o.accessToken <;> simp [checkAth, Outgoing.claimsOf, hath, htok]
  have hNonce : checkNonce p.nonce (o.claimsOf jti iat) = .ok () := checkNonce_of_given hnonce
  have hUnseen : checkUnseen log (replayKey r (o.claimsOf jti iat)) now = .ok () := by
    simp only [checkUnseen, replayKey, Outgoing.claimsOf]
    simp [hfresh]
  have hUntil : acceptableUntil p.window (o.claimsOf jti iat) = (iat : Int) + p.window.maxAge := by
    simp [acceptableUntil, Outgoing.claimsOf, Jose.Theory.Time.NumericDate.floor_ofNat]
  -- The whole check.
  unfold verifyProofSpec
  rw [show (⟨jti, iat, ⟨j, hh, hc⟩⟩ : Proof k o).compact = j.compact from rfl, hr.parsed]
  simp only [Except.mapError, bind, Except.bind, hv]
  unfold checkClaims
  rw [hpayload]
  simp only [bind, Except.bind, hTyp, readProofClaims_proofMembers, hJti, hHtm, hHtu, hIat, hAth,
    hNonce, hUnseen, hUntil, pure, Except.pure]
  rfl

end Oauth.DPoP
