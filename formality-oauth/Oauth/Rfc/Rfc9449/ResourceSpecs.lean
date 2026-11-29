-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Resource
public import Oauth.Rfc.Rfc9449.Specs
public import Oauth.SenderConstraint.Specs
public import Spec

public section
@[expose] section

/-!
# `Oauth.DPoP.ResourceSpecs` — the resource server's three slips, each refuted

One `Formality.Spec` per mistake a resource server adding DPoP would plausibly
make. Each counter is the real decision with one line removed
or loosened, refuted on witnesses the kernel evaluates: the token and proof
checks are parameters (`TokenCheck`, `ProofCheck`), so no RSA, ECDSA or
SHA-256 is run.

| Spec | the property | the counter (the slip) |
|---|---|---|
| `downgradeSpec` | a token admitted as `Bearer` carries no `cnf` (§7.2) | the bearer path as it was until 2026-11-12: the token check alone |
| `keyBindingSpec` | a token admitted under `DPoP` is bound to the proof's key (§7.1, §6) | the proof checked, `cnf` never compared — "the RS ignores `cnf`" |
| `athBindingSpec` | the proof was checked for the request presenting THIS token (§7, §4.3 step 12) | the proof checked for a request with no token, so `ath` is never read |
-/

namespace Oauth.DPoP.ResourceSpecs

open Jose Oauth.AccessToken Oauth.DPoP

/-! ## Witnesses -/

/-- A thumbprint; its value is never computed with. -/
def jkt₀ : JwkThumbprint := ⟨"k0"⟩

/-- Claims a token check accepted: unbound, and bound to `jkt₀`. -/
def unboundClaims : AccessClaims := (sampleDecoded atJwtTyp "https://rs.example/mcp").claims
def boundClaims : AccessClaims := { unboundClaims with cnf := some jkt₀ }

/-- A token check that accepts every token, with these claims. -/
def acceptsAs (c : AccessClaims) : TokenCheck := fun _ _ => .ok c

/-! ## §7.2: a bound token is never admitted as `Bearer` -/

/-- A bearer decision: the token check, the token, the instant, to the claims
admitted. -/
abbrev BearerDecider := TokenCheck → String → Nat → Except AccessTokenError AccessClaims

/-- **The property**: what is admitted as `Bearer` the token check accepted,
and it is bound to nothing. -/
def AdmitsOnlyUnbound (decide : BearerDecider) : Prop :=
  ∀ check tok now c, decide check tok now = .ok c → c.cnf = none ∧ check tok now = .ok c

/-- **The slip**: the bearer path as it was until 2026-11-12 — the token check
alone, `cnf` never read. Conforming only while no token is bound; the day
one is, a stolen bound token is a bearer token again (§7.2: "MUST reject a
DPoP-bound access token received as a bearer token"). -/
def bearerIgnoringCnf : BearerDecider := fun check tok now => check tok now

/-- **§7.2, with teeth.** TheoDD-comment-required: regression theorem added
— `downgradeSpec` and `bearerWith_ok`; deleting `bearerWith`'s `cnf` match
breaks `satisfies` (mutation R1 in `tool/mutations.sh`, checked). -/
def downgradeSpec : Formality.Spec BearerDecider where
  prop := AdmitsOnlyUnbound
  impl := bearerWith
  satisfies := fun _ _ _ _ h => ⟨(bearerWith_ok h).2, (bearerWith_ok h).1⟩
  counter := bearerIgnoringCnf
  rejects := by
    intro h
    have := (h (acceptsAs boundClaims) "t" 0 boundClaims rfl).1
    cases this

/-! ## §7.1: a token admitted under `DPoP` is bound to the proof's key -/

/-- A `DPoP`-scheme decision, as `boundWith`. -/
abbrev Decider :=
  TokenCheck → ProofCheck → String → Rfc3986.AbsoluteUri → Nat → ReplayLog → String → String →
    Except ResourceError (AccessClaims × JwkThumbprint × ReplayLog)

/-- **The slip "the RS ignores `cnf`"**: the token checked, the proof checked
for the request presenting the token — and the comparison of the token's
`cnf.jkt` with the proof's key left out. Any valid proof under any key then
accompanies any token: an attacker holding a stolen bound token signs proofs
with a key of their own. -/
def boundIgnoringCnf [Crypto.Sha256.Backend] : Decider := fun check pc m u now log tok proof =>
  match check tok now with
  | .error e => .error (.token e)
  | .ok c => match pc (.presenting m u tok) now log proof with
    | .error e => .error (.proof e)
    | .ok (j, l) => .ok (c, j, l)

/-- A proof check that accepts every proof, under `jkt₀`. -/
def acceptsUnder (j : JwkThumbprint) : ProofCheck := fun _ _ log _ => .ok (j, log)

/-- **§7.1's key binding, with teeth.** TheoDD-comment-required: regression
theorem added — `keyBindingSpec`, `boundWith_ok` and `DPoPAccess.bound`
(a field: a certificate without the binding has no inhabitant); removing
`boundWith`'s comparison breaks `satisfies` (mutation R2, checked). -/
def keyBindingSpec [Crypto.Sha256.Backend] : Formality.Spec Decider where
  prop := AdmitsOnlyBound
  impl := boundWith
  satisfies := boundWith_admitsOnlyBound
  counter := boundIgnoringCnf
  rejects := by
    intro h
    have := (h (acceptsAs unboundClaims) (acceptsUnder jkt₀) "GET" Specs.target₀ 0 {} "t" "p"
      unboundClaims jkt₀ {} rfl).2.2
    cases this

/-! ## §7, §4.3 step 12: the proof names the presented token -/

/-- **The slip "the RS skips the `ath` check"**: the proof checked for the
request without its token — the request the token endpoint builds (§5) — so
step 12's `ath` is never compared. A proof made for one of the client's
tokens then accompanies another (§7: "a captured signature applied to AT1
could be replayed with AT2"). -/
def boundSkippingAth [Crypto.Sha256.Backend] : Decider := fun check pc m u now log tok proof =>
  boundWith check (fun r => pc { r with ath := none }) m u now log tok proof

/-- A proof check that, like §4.3 step 12, refuses a request presenting a
token when the proof carries no `ath` — this witness's proof carries none. -/
def refusesWithToken : ProofCheck := fun r _ log _ =>
  match r.ath with
  | none => .ok (jkt₀, log)
  | some _ => .error .athMissing

/-- **§4.3 step 12 at the resource server, with teeth.** TheoDD-comment-required:
regression theorem added — `athBindingSpec` and `DPoPAccess.ath` (the
certificate's `presented` field); checking the proof for
`Request.withoutToken` breaks `satisfies` (mutation R3, checked). -/
def athBindingSpec [Crypto.Sha256.Backend] : Formality.Spec Decider where
  prop := AdmitsOnlyBound
  impl := boundWith
  satisfies := boundWith_admitsOnlyBound
  counter := boundSkippingAth
  rejects := by
    intro h
    have := (h (acceptsAs boundClaims) refusesWithToken "GET" Specs.target₀ 0 {} "t" "p"
      boundClaims jkt₀ {} rfl).2.1
    simp [refusesWithToken, Request.presenting] at this

/-! ## The generic Specs, at DPoP

`Oauth.SenderConstraint.Specs` states SC-1 and SC-3 for every constraint;
here they are applied to DPoP's, on the witnesses above. The three Specs
before this section keep their own statements (over `ProofCheck`, so
`athBindingSpec` can say "for the request presenting this token"); these say
the same two properties hold of DPoP as an instance of the interface. -/

/-- SC-1 at `jkt`. -/
def downgradeSpecGeneric : Formality.Spec (SenderConstraint.Specs.UnconstrainedDecider JwkThumbprint) :=
  SenderConstraint.Specs.downgradeSpec unboundClaims jkt₀

/-- SC-3 at `senderConstraint`. -/
def keyBindingSpecGeneric : Formality.Spec senderConstraint.Decider :=
  SenderConstraint.Specs.keyBindingSpec senderConstraint unboundClaims rfl jkt₀ ⟨"GET", Specs.target₀⟩ {} "p"

end Oauth.DPoP.ResourceSpecs
