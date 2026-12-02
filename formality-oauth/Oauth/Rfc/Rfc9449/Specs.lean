-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449.Theory
public import Spec
import KernelDecide

public section
@[expose] section

/-!
# `Oauth.Rfc9449.Specs` — each check of §4.3 is necessary

One `Formality.Spec` per plausible slip. Each property is over a **claims
checker** — the function a server runs on a signature-checked proof's header
and claims set — and each counter is `checkClaims` with one line removed or
loosened: the refactor someone would actually make. Each is refuted on a
concrete proof that the counter accepts, evaluated by the kernel.

| Spec | the slip | refuted on |
|---|---|---|
| `typSpec` | no `typ` check: any JWT signed by any key is a proof | an ID token's `typ: JWT` |
| `htuQuerySpec` | `htu` compared after stripping its query | `htu` `…/token?x=1` |
| `htuTargetSpec` | `htu` compared by path only (a proof for another host accepted) | `htu` `https://evil.example/token` at `https://as.example/token` |
| `athSpec` | `ath` not checked | an access token presented, no `ath` |
| `replaySpec` | the store is consulted but the `jti` never recorded | the same proof, twice |
| `Jose.Theory.HeaderJwk.symmetricAlgSpec` | `HS256` with the `jwk`'s `k` | a MAC under a secret the forger chose |

The algorithm's Spec is at the JWS layer because that is where the
algorithm is decided (`Jose.verifyWithHeaderJwk`); `symmetricAlgSpec` there is
stated for every allow-list, so for every `Policy.algs`.
-/

namespace Oauth.DPoP.Specs

open Jose Oauth.DPoP

/-- A claims checker, as the server runs it on a signature-checked proof. -/
abbrev ClaimsChecker :=
  Policy → Request → Nat → ReplayLog → JoseHeader → JsonValue → Except DPoPError (ProofClaims × ReplayLog)

/-! ## What `readProofClaims` read is what the claims set says -/

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem requiredString_ok {cl : JsonValue} {n s : String} (h : requiredString cl n = .ok s) :
    cl.lookup n = some (.str s) := by
  unfold requiredString at h
  split at h <;> simp_all

theorem optionalString_ok {cl : JsonValue} {n s : String} (h : optionalString cl n = .ok (some s)) :
    cl.lookup n = some (.str s) := by
  unfold optionalString at h
  split at h <;> simp_all

/-- The `htu` read is the claims set's `htu` string. -/
theorem readProofClaims_htu {cl : JsonValue} {c : ProofClaims} (h : readProofClaims cl = .ok c) :
    cl.lookup "htu" = some (.str c.htu) := by
  unfold readProofClaims at h
  simp only [bind_eq_ok] at h
  obtain ⟨_, -, _, -, u, hu, _, -, _, -, _, -, hret⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  exact requiredString_ok hu

/-- An `ath` read is the claims set's `ath` string. -/
theorem readProofClaims_ath {cl : JsonValue} {c : ProofClaims} (h : readProofClaims cl = .ok c)
    {a : String} (ha : c.ath = some a) : cl.lookup "ath" = some (.str a) := by
  unfold readProofClaims at h
  simp only [bind_eq_ok] at h
  obtain ⟨_, -, _, -, _, -, _, -, at', hat, _, -, hret⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  subst ha
  exact optionalString_ok hat

/-! ## The witnesses -/

/-- A policy: ES256 proofs, a minute old at most. -/
def policy₀ : Policy := { algs := [.es256], window := { maxAge := 60 } }

/-- A token endpoint's target URI. -/
def target₀ : Rfc3986.AbsoluteUri :=
  (Rfc3986.AbsoluteUri.parse? "https://as.example/token").get (by kernel_decide)

/-- A token request: `POST`, no access token. -/
def request₀ : Request := .withoutToken "POST" target₀

/-- A proof's header, typed. -/
def header₀ : JoseHeader := { alg := "ES256", kid := none, typ := some "dpop+jwt", raw := .obj [] }

/-- A proof's claims for `request₀` at second 1000, with `htu` as given. -/
def claimsWith (htu : String) : JsonValue :=
  .obj [("jti", .str "j"), ("htm", .str "POST"), ("htu", .str htu), ("iat", .num ⟨1000, 0⟩)]

/-- The proof's claims, conforming. -/
def claims₀ : JsonValue := claimsWith "https://as.example/token"

private theorem except_ok_of_toBool {ε α : Type} {x : Except ε α} (h : x.toBool = true) : ∃ a, x = .ok a := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl⟩

/-! ## §4.3 step 4: `typ` -/

/-- **The property: an accepted proof's header is typed `dpop+jwt`.** -/
def TypChecked (chk : ClaimsChecker) : Prop :=
  ∀ p r now log h cl x, chk p r now log h cl = .ok x → TypHeader.is "dpop+jwt" h.typ = true

/-- The slip: no `typ` check. Then any JWT a client's key ever signed — an ID
token, a client assertion — is a proof (RFC 8725 §3.11, explicit typing, is
why §4.2 types it). -/
def checkClaimsNoTyp : ClaimsChecker := fun p r now log _ claims => do
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtu r c
  checkIat p.window now c
  checkAth r c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)

/-- A header typed as an ID token is. -/
def jwtHeader : JoseHeader := { header₀ with typ := some "JWT" }

/-- **§4.3 step 4's Spec.** -/
def typSpec : Formality.Spec ClaimsChecker where
  prop := TypChecked
  impl := checkClaims
  satisfies := fun _ _ _ _ _ _ _ h => (checkClaims_ok_iff.mp h).typ
  counter := checkClaimsNoTyp
  rejects := fun h => by
    obtain ⟨x, hx⟩ := except_ok_of_toBool
      (show (checkClaimsNoTyp policy₀ request₀ 1000 {} jwtHeader claims₀).toBool = true by kernel_decide)
    exact absurd (h _ _ _ _ _ _ _ hx) (by kernel_decide)

/-! ## §4.2, §4.3 step 9: `htu` without a query -/

/-- **The property: an accepted proof's `htu` has no query.** -/
def HtuWithoutQuery (chk : ClaimsChecker) : Prop :=
  ∀ p r now log h cl x, chk p r now log h cl = .ok x →
    ∀ s, cl.lookup "htu" = some (.str s) → ∀ u : Rfc3986.Uri, Rfc3986.Uri.parse? s = some u →
      u.toComponents.query = none

/-- The slip: strip the claim's query too, "ignoring any query" read as
applying to both sides. -/
def checkHtuLax (r : Request) (c : ProofClaims) : Except DPoPError Unit :=
  match Rfc3986.Uri.parse? c.htu with
  | none => .error .htuNotUri
  | some u => if htuKey u.toComponents = htuKey r.target.toComponents then .ok () else .error .htu

def checkClaimsLaxHtu : ClaimsChecker := fun p r now log h claims => do
  checkTyp h
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtuLax r c
  checkIat p.window now c
  checkAth r c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)

/-- **§4.2's Spec**: the real checker refuses an `htu` with a query; the lax
one accepts `https://as.example/token?x=1` for `https://as.example/token`. -/
def htuQuerySpec : Formality.Spec ClaimsChecker where
  prop := HtuWithoutQuery
  impl := checkClaims
  satisfies := by
    intro p r now log h cl x hx s hs u hu
    obtain ⟨c, l⟩ := x
    have hp := checkClaims_ok_iff.mp hx
    have hc := readProofClaims_htu hp.read
    rw [hs] at hc
    cases hc
    obtain ⟨u', hu', -⟩ := hp.htu
    obtain ⟨v, hv, rfl, hq, -⟩ := readHtu_ok.mp hu'
    rw [hu] at hv
    cases hv
    exact hq
  counter := checkClaimsLaxHtu
  rejects := fun h => by
    obtain ⟨x, hx⟩ := except_ok_of_toBool
      (show (checkClaimsLaxHtu policy₀ request₀ 1000 {} header₀
        (claimsWith "https://as.example/token?x=1")).toBool = true by kernel_decide)
    have hu : (Rfc3986.Uri.parse? "https://as.example/token?x=1").isSome = true := by kernel_decide
    obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.mp hu
    have hq := h _ _ _ _ _ _ _ hx "https://as.example/token?x=1" rfl u hu'
    have : (Rfc3986.Uri.parse? "https://as.example/token?x=1").map (·.toComponents.query) = some (some "x=1") := by
      kernel_decide
    rw [hu'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [hq] at this
    cases this

/-! ## §4.3 step 9: `htu` is THIS request's URI (a proof for another URL) -/

/-- **The property: an accepted proof names the request's own target** — its
`htu`, read as a URI, has the comparison key of the URI the server
reconstructed (§4.3 step 9). Written 2026-11-29 (v0.6.1) for the slip
`htuQuerySpec` does not catch: a proof made for ANOTHER URL. -/
def HtuIsTarget (chk : ClaimsChecker) : Prop :=
  ∀ p r now log h cl c l, chk p r now log h cl = .ok (c, l) →
    ∃ u, readHtu c.htu = .ok u ∧ htuKey u = htuKey r.target.toComponents

/-- The slip: compare the PATH only — what a server behind a proxy that
rewrites the host, or one that reads the request line and not its own
configuration, is tempted to write. A proof captured at
`https://evil.example/token` is then accepted at `https://as.example/token`:
§4.3 step 9's binding of the proof to the server it was made for is gone. -/
def checkHtuPathOnly (r : Request) (c : ProofClaims) : Except DPoPError Unit :=
  match Rfc3986.Uri.parse? c.htu with
  | none => .error .htuNotUri
  | some u => if u.toComponents.path = r.target.toComponents.path then .ok () else .error .htu

def checkClaimsPathOnly : ClaimsChecker := fun p r now log h claims => do
  checkTyp h
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtuPathOnly r c
  checkIat p.window now c
  checkAth r c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)

/-- The `htu` a checker accepted, as a value the kernel compares (`Except`
has no decidable equality). -/
def acceptedHtu? : Except DPoPError (ProofClaims × ReplayLog) → Option String
  | .ok (c, _) => some c.htu
  | .error _ => none

/-- Whether a read `htu` has the witness request's comparison key. -/
def keyIsRequest₀ : Except DPoPError Rfc3986.Components → Bool
  | .ok u => decide (htuKey u = htuKey request₀.target.toComponents)
  | .error _ => false

/-- **§4.3 step 9's Spec**: the real checker accepts a proof only for its own
target; the path-only one accepts `https://evil.example/token`'s proof for
`https://as.example/token`. -/
def htuTargetSpec : Formality.Spec ClaimsChecker where
  prop := HtuIsTarget
  impl := checkClaims
  satisfies := fun _ _ _ _ _ _ _ _ hx => (checkClaims_ok_iff.mp hx).htu
  counter := checkClaimsPathOnly
  rejects := fun h => by
    obtain ⟨⟨c, l⟩, hx⟩ := except_ok_of_toBool
      (show (checkClaimsPathOnly policy₀ request₀ 1000 {} header₀
        (claimsWith "https://evil.example/token")).toBool = true by kernel_decide)
    obtain ⟨u, hu, hk⟩ := h _ _ _ _ _ _ _ _ hx
    have hr : acceptedHtu? (checkClaimsPathOnly policy₀ request₀ 1000 {} header₀
        (claimsWith "https://evil.example/token")) = some "https://evil.example/token" := by
      kernel_decide
    rw [hx] at hr
    simp only [acceptedHtu?, Option.some.injEq] at hr
    rw [hr] at hu
    have hne : keyIsRequest₀ (readHtu "https://evil.example/token") = false := by kernel_decide
    rw [hu] at hne
    simp [keyIsRequest₀, hk] at hne

/-! ## §4.3 step 12: `ath` -/

/-- **The property: when an access token is presented, an accepted proof's
`ath` is its hash.** -/
def AthBound (chk : ClaimsChecker) : Prop :=
  ∀ p r now log h cl x, chk p r now log h cl = .ok x →
    ∀ t, r.ath = some t → cl.lookup "ath" = some (.str t)

/-- The slip: no `ath` check. A proof made for one access token then
accompanies any other the client holds (§7: "a captured signature applied to
AT1 could be replayed with AT2"). -/
def checkClaimsNoAth : ClaimsChecker := fun p r now log h claims => do
  checkTyp h
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtu r c
  checkIat p.window now c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)

/-- A resource request presenting an access token, whose hash is `"h"` (a
literal, so the kernel need not run SHA-256). -/
def resourceRequest : Request := { request₀ with ath := some "h" }

/-- **§4.3 step 12's Spec**: the real checker requires `ath`; the one without
the step accepts a proof with none. -/
def athSpec : Formality.Spec ClaimsChecker where
  prop := AthBound
  impl := checkClaims
  satisfies := by
    intro p r now log h cl x hx t ht
    obtain ⟨c, l⟩ := x
    have hp := checkClaims_ok_iff.mp hx
    exact readProofClaims_ath hp.read (hp.ath t ht)
  counter := checkClaimsNoAth
  rejects := fun h => by
    obtain ⟨x, hx⟩ := except_ok_of_toBool
      (show (checkClaimsNoAth policy₀ resourceRequest 1000 {} header₀ claims₀).toBool = true by kernel_decide)
    have := h _ _ _ _ _ _ _ hx "h" rfl
    have hn : claims₀.lookup "ath" = none := by kernel_decide
    rw [hn] at this
    cases this

/-! ## §11.1: a proof is used once -/

/-- **The property: a proof a checker accepted is refused when checked again
against the log the acceptance returned, at any time.** -/
def ReplayRefused (chk : ClaimsChecker) : Prop :=
  ∀ p r now log h cl c l, chk p r now log h cl = .ok (c, l) →
    ∀ now' x, chk p r now' l h cl ≠ .ok x

/-- The slip: the store is consulted, and the new `jti` never written to it —
the insert left to "the caller", who does not. -/
def checkClaimsNoRecord : ClaimsChecker := fun p r now log h claims => do
  checkTyp h
  let c ← readProofClaims claims
  checkJti c
  checkHtm r c
  checkHtu r c
  checkIat p.window now c
  checkAth r c
  checkNonce p.nonce c
  checkUnseen log (replayKey r c) now
  return (c, log)

/-- **§11.1's Spec**: the real checker records what it accepts
(`checkClaims_replay`); the one that does not accepts the same proof twice. -/
def replaySpec : Formality.Spec ClaimsChecker where
  prop := ReplayRefused
  impl := checkClaims
  satisfies := fun _ _ _ _ _ _ _ _ h now' x => checkClaims_replay h now' x
  counter := checkClaimsNoRecord
  rejects := fun h => by
    have h₁ : (checkClaimsNoRecord policy₀ request₀ 1000 {} header₀ claims₀).toOption.map (·.2.entries) =
        some [] := by kernel_decide
    cases e : checkClaimsNoRecord policy₀ request₀ 1000 {} header₀ claims₀ with
    | error => rw [e] at h₁; cases h₁
    | ok x =>
      obtain ⟨c, l⟩ := x
      rw [e] at h₁
      simp only [Except.toOption, Option.map_some, Option.some.injEq] at h₁
      have hl : l = {} := by cases l; simp_all
      subst hl
      obtain ⟨y, hy⟩ := except_ok_of_toBool
        (show (checkClaimsNoRecord policy₀ request₀ 1000 {} header₀ claims₀).toBool = true by kernel_decide)
      exact h _ _ _ _ _ _ _ _ e 1000 y hy

end Oauth.DPoP.Specs
