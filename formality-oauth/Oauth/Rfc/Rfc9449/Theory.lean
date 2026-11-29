-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9449
public import Jose.Rfc.Rfc7515.HeaderJwk
public import Jose.Theory.Time

public section
@[expose] section

/-!
# `Oauth.Rfc9449.Theory` — what is proved of the DPoP proof check

* **Each check, exactly** — `checkTyp_ok`, `checkHtm_ok`, `checkHtu_ok`,
  `checkIat_ok`, `checkAth_ok`, `checkNonce_ok`, `checkJti_ok`, `readHtu_ok`.
* **`checkClaims_ok_iff`, `verifyProof_ok_iff`** — acceptance is exactly every
  check passing (`ClaimsPassed`, `ProofPassed`): the conjunction is the
  function, in both directions.
* **`VerifiedDPoP.passed`**, and one theorem per §4.3 step over every value of
  the certificate: `alg_allowed`, `jwk_public`, `signed`, `typ`, `htm`,
  `htu`, `htu_no_query`, `fresh_enough`, `not_future`, `ath`, `nonce`,
  `unseen`, `recorded`.
* **Replay** — `checkClaims_replay`, `VerifiedDPoP.replay`: a proof accepted
  once is refused when checked again against the log its acceptance produced,
  at any time; `ReplayLog.seen_record_of_seen`: recording other proofs later
  forgets it only once it could not be accepted on age anyway;
  `VerifiedDPoP.replay_of_mem`: any log holding its entry refuses it — the
  form a persistent store is proved against (an authorization server's
  DPoP proof store).
* **The Specs**, one per plausible slip, each counter the real check with one
  line removed or loosened: `typSpec` (accepts `typ: JWT`), `htuQuerySpec`
  (accepts an `htu` with a query), `athSpec` (skips `ath`), `replaySpec`
  (does not record the `jti`), and — at the JWS layer, where the algorithm is
  decided — `Jose.Theory.HeaderJwk.symmetricAlgSpec` (accepts a MAC).
-/

namespace Oauth.DPoP

open Jose

/-! ## `Except` plumbing -/

private theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem mapError_eq_ok {ε ε' α : Type} {x : Except ε α} {g : ε → ε'} {a : α} :
    x.mapError g = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-! ## Each check, exactly -/

theorem checkTyp_ok {h : JoseHeader} : checkTyp h = .ok () ↔ TypHeader.is "dpop+jwt" h.typ = true := by
  unfold checkTyp; split <;> simp_all

theorem checkJti_ok {c : ProofClaims} : checkJti c = .ok () ↔ c.jti.length ≤ maxJtiLength := by
  unfold checkJti; split <;> simp_all

theorem checkHtm_ok {r : Request} {c : ProofClaims} : checkHtm r c = .ok () ↔ c.htm = r.method := by
  unfold checkHtm; split <;> simp_all

/-- **An accepted `htu` is a URI with neither query nor fragment** (§4.2). -/
theorem readHtu_ok {s : String} {u : Rfc3986.Components} :
    readHtu s = .ok u ↔ ∃ v : Rfc3986.Uri, Rfc3986.Uri.parse? s = some v ∧ v.toComponents = u ∧
      u.query = none ∧ u.fragment = none := by
  unfold readHtu
  constructor
  · intro h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · cases h
      · rename_i hq
        cases h
        simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, not_or, Decidable.not_not] at hq
        exact ⟨v, hv, rfl, hq.1, hq.2⟩
  · rintro ⟨v, hv, rfl, hq, hf⟩
    simp [hv, hq, hf]

theorem checkHtu_ok {r : Request} {c : ProofClaims} :
    checkHtu r c = .ok () ↔ ∃ u, readHtu c.htu = .ok u ∧ htuKey u = htuKey r.target.toComponents := by
  unfold checkHtu
  rw [bind_eq_ok]
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    split at h
    · assumption
    · cases h
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, by simp [h]⟩

theorem checkIat_ok {w : ProofWindow} {now : Nat} {c : ProofClaims} :
    checkIat w now c = .ok () ↔
      (now : Int) ≤ c.iat.floor + w.maxAge ∧ c.iat.ceil ≤ (now : Int) + w.leeway.seconds := by
  unfold checkIat
  split
  · rename_i h; simp only [reduceCtorEq, false_iff, not_and, Int.not_le]; intro h'; omega
  · split
    · rename_i h₁ h₂; simp only [reduceCtorEq, false_iff, not_and, Int.not_le]; intro _; omega
    · rename_i h₁ h₂; simp only [true_iff]; omega

theorem checkAth_ok {r : Request} {c : ProofClaims} :
    checkAth r c = .ok () ↔ ∀ t, r.ath = some t → c.ath = some t := by
  unfold checkAth
  split
  · rename_i h; simp [h]
  · rename_i t h
    split
    · rename_i ha; simp [h, ha]
    · rename_i a ha
      split
      · rename_i he; simp [h, ha, he]
      · rename_i he; simp [h, ha, he]

theorem checkUnseen_ok {log : ReplayLog} {k : ReplayKey} {now : Nat} :
    checkUnseen log k now = .ok () ↔ log.seen k now = false := by
  unfold checkUnseen; split <;> simp_all

theorem checkNonce_ok {rule : NonceRule} {c : ProofClaims} :
    checkNonce rule c = .ok () ↔ ∀ recent, rule = .required recent → ∃ n, c.nonce = some n ∧ n ∈ recent := by
  unfold checkNonce
  split
  · simp
  · rename_i recent
    split
    · rename_i n hn
      split
      · rename_i hm; simp [hn, hm]
      · rename_i hm; simp [hn, hm]
    · rename_i hn; simp [hn]

/-! ## Acceptance is every check -/

/-- **Every DPoP rule over a header and claims set, as a proposition** (§4.3
steps 3, 4, 8–12; §11.1). -/
structure ClaimsPassed (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (h : JoseHeader)
    (claims : JsonValue) (c : ProofClaims) (log' : ReplayLog) : Prop where
  /-- Step 4. -/
  typ : TypHeader.is "dpop+jwt" h.typ = true
  /-- Step 3: the claims read are the claims set's. -/
  read : readProofClaims claims = .ok c
  /-- §11.1: not an unnecessarily large `jti`. -/
  jti : c.jti.length ≤ maxJtiLength
  /-- Step 8. -/
  htm : c.htm = r.method
  /-- Step 9. -/
  htu : ∃ u, readHtu c.htu = .ok u ∧ htuKey u = htuKey r.target.toComponents
  /-- Step 11, the age bound. -/
  notTooOld : (now : Int) ≤ c.iat.floor + p.window.maxAge
  /-- Step 11, the future bound. -/
  notFuture : c.iat.ceil ≤ (now : Int) + p.window.leeway.seconds
  /-- Step 12, first half. -/
  ath : ∀ t, r.ath = some t → c.ath = some t
  /-- Step 10. -/
  nonce : ∀ recent, p.nonce = .required recent → ∃ n, c.nonce = some n ∧ n ∈ recent
  /-- §11.1: not seen before. -/
  unseen : log.seen (replayKey r c) now = false
  /-- …and now remembered. -/
  recorded : log' = log.record (replayKey r c) (acceptableUntil p.window c) now

/-- **`checkClaims` accepts exactly when every rule holds**, and returns the
claims read and the log with the proof recorded. -/
theorem checkClaims_ok_iff {p : Policy} {r : Request} {now : Nat} {log : ReplayLog} {h : JoseHeader}
    {claims : JsonValue} {c : ProofClaims} {log' : ReplayLog} :
    checkClaims p r now log h claims = .ok (c, log') ↔ ClaimsPassed p r now log h claims c log' := by
  constructor
  · -- Step by step: each step's failure is shown to make the whole check fail,
    -- so a step missing from `checkClaims` leaves its branch unsolved (an
    -- obligation the mutant owes), not a name error.
    intro hok
    unfold checkClaims at hok
    cases e1 : checkTyp h with
    | error _ => simp [e1, bind, Except.bind] at hok
    | ok _ =>
    cases e2 : readProofClaims claims with
    | error _ => simp [e1, e2, bind, Except.bind] at hok
    | ok c' =>
    cases e3 : checkJti c' with
    | error _ => simp [e1, e2, e3, bind, Except.bind] at hok
    | ok _ =>
    cases e4 : checkHtm r c' with
    | error _ => simp [e1, e2, e3, e4, bind, Except.bind] at hok
    | ok _ =>
    cases e5 : checkHtu r c' with
    | error _ => simp [e1, e2, e3, e4, e5, bind, Except.bind] at hok
    | ok _ =>
    cases e6 : checkIat p.window now c' with
    | error _ => simp [e1, e2, e3, e4, e5, e6, bind, Except.bind] at hok
    | ok _ =>
    cases e7 : checkAth r c' with
    | error _ => simp [e1, e2, e3, e4, e5, e6, e7, bind, Except.bind] at hok
    | ok _ =>
    cases e8 : checkNonce p.nonce c' with
    | error _ => simp [e1, e2, e3, e4, e5, e6, e7, e8, bind, Except.bind] at hok
    | ok _ =>
    cases e9 : checkUnseen log (replayKey r c') now with
    | error _ => simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, bind, Except.bind] at hok
    | ok _ =>
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨checkTyp_ok.mp e1, e2, checkJti_ok.mp e3, checkHtm_ok.mp e4, checkHtu_ok.mp e5,
      (checkIat_ok.mp e6).1, (checkIat_ok.mp e6).2, checkAth_ok.mp e7, checkNonce_ok.mp e8,
      checkUnseen_ok.mp e9, rfl⟩
  · intro hp
    unfold checkClaims
    simp only [bind_eq_ok]
    exact ⟨(), checkTyp_ok.mpr hp.typ, c, hp.read, (), checkJti_ok.mpr hp.jti, (), checkHtm_ok.mpr hp.htm,
      (), checkHtu_ok.mpr hp.htu, (), checkIat_ok.mpr ⟨hp.notTooOld, hp.notFuture⟩, (),
      checkAth_ok.mpr hp.ath, (), checkNonce_ok.mpr hp.nonce, (), checkUnseen_ok.mpr hp.unseen,
      by rw [hp.recorded]; rfl⟩

/-- **Every rule of §4.3 this module decides, over a proof string.** -/
def ProofPassed (p : Policy) (r : Request) (now : Nat) (log : ReplayLog) (proof : String)
    (key : VerificationKey) (c : ProofClaims) (log' : ReplayLog) : Prop :=
  ∃ jwt, Jose.parseJwt proof = .ok jwt ∧ Jose.verifyWithHeaderJwkSpec p.algs jwt = .ok key ∧
    ClaimsPassed p r now log jwt.header jwt.payloadJson c log'

/-- **`verifyProofSpec` accepts exactly when every rule holds.** -/
theorem verifyProof_ok_iff {p : Policy} {r : Request} {now : Nat} {log : ReplayLog} {proof : String}
    {key : VerificationKey} {c : ProofClaims} {log' : ReplayLog} :
    verifyProofSpec p r now log proof = .ok (key, c, log') ↔ ProofPassed p r now log proof key c log' := by
  unfold verifyProofSpec ProofPassed
  simp only [bind_eq_ok, mapError_eq_ok]
  constructor
  · rintro ⟨jwt, hj, k, hk, ⟨c', l'⟩, hc, hret⟩
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl, rfl⟩ := hret
    exact ⟨jwt, hj, hk, checkClaims_ok_iff.mp hc⟩
  · rintro ⟨jwt, hj, hk, hc⟩
    exact ⟨jwt, hj, key, hk, (c, log'), checkClaims_ok_iff.mpr hc, rfl⟩

/-! ## The certificate: every value passed every check -/

namespace VerifiedDPoP

variable {p : Policy} {r : Request}

/-- **The certificate implies every check passed**, for every value of the
type, however obtained: it is the field. -/
theorem passed (v : VerifiedDPoP p r) :
    ProofPassed p r v.checkedAt v.before v.proof v.key v.claims v.after :=
  verifyProof_ok_iff.mp v.certified

/-- The parsed proof the rules below are about. -/
theorem parsed (v : VerifiedDPoP p r) :
    ∃ jwt, Jose.parseJwt v.proof = .ok jwt ∧ Jose.verifyWithHeaderJwkSpec p.algs jwt = .ok v.key ∧
      ClaimsPassed p r v.checkedAt v.before jwt.header jwt.payloadJson v.claims v.after :=
  v.passed

/-- **Steps 5 and 6**: the proof's header names an algorithm the policy
allows, the key is bound to it, and the signature verifies under that key
with it. -/
theorem signed (v : VerifiedDPoP p r) :
    ∃ jwt, Jose.parseJwt v.proof = .ok jwt ∧ ∃ a ∈ p.algs, a.wire = jwt.header.alg ∧ v.key.alg = a ∧
      v.key.verify jwt.signingInput jwt.signature = true := by
  obtain ⟨jwt, hj, hk, -⟩ := v.passed
  obtain ⟨a, ha, hm, -, hka, hv⟩ := Jose.verifyWithHeaderJwkSpec_ok_iff.mp hk
  exact ⟨jwt, hj, a, hm, Alg.ofWire?_eq_some.mp ha, hka, hv⟩

/-- **Step 7**: the key is the header's `jwk`, an object with no private
member. -/
theorem jwk_public (v : VerifiedDPoP p r) :
    ∃ jwt, Jose.parseJwt v.proof = .ok jwt ∧ ∃ fields, jwt.header.raw.lookup "jwk" = some (.obj fields) ∧
      (JsonValue.obj fields).hasPrivateMember = false := by
  obtain ⟨jwt, hj, hk, -⟩ := v.passed
  obtain ⟨_, _, _, hr, _, _⟩ := Jose.verifyWithHeaderJwkSpec_ok_iff.mp hk
  obtain ⟨fields, hl, hp, -⟩ := Jose.readHeaderJwk_ok hr
  exact ⟨jwt, hj, fields, hl, hp⟩

/-- **Step 4.** -/
theorem typ (v : VerifiedDPoP p r) :
    ∃ jwt, Jose.parseJwt v.proof = .ok jwt ∧ TypHeader.is "dpop+jwt" jwt.header.typ = true := by
  obtain ⟨jwt, hj, -, hc⟩ := v.passed
  exact ⟨jwt, hj, hc.typ⟩

/-- **Step 8.** -/
theorem htm (v : VerifiedDPoP p r) : v.claims.htm = r.method := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.htm

/-- **Step 9**: `htu` is the request's URI, after normalisation, ignoring the
request's query. -/
theorem htu (v : VerifiedDPoP p r) :
    ∃ u, readHtu v.claims.htu = .ok u ∧ htuKey u = htuKey r.target.toComponents := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.htu

/-- **§4.2**: the `htu` accepted names no query and no fragment. -/
theorem htu_no_query (v : VerifiedDPoP p r) :
    ∃ u : Rfc3986.Uri, Rfc3986.Uri.parse? v.claims.htu = some u ∧ u.toComponents.query = none ∧
      u.toComponents.fragment = none := by
  obtain ⟨c, hc, -⟩ := v.htu
  obtain ⟨u, hu, rfl, hq, hf⟩ := readHtu_ok.mp hc
  exact ⟨u, hu, hq, hf⟩

/-- **Step 11, the age bound**: checked no later than `maxAge` seconds after
its `iat` (rounded down). -/
theorem fresh_enough (v : VerifiedDPoP p r) : (v.checkedAt : Int) ≤ v.claims.iat.floor + p.window.maxAge := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.notTooOld

/-- **Step 11, the future bound.** -/
theorem not_future (v : VerifiedDPoP p r) : v.claims.iat.ceil ≤ (v.checkedAt : Int) + p.window.leeway.seconds := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.notFuture

/-- **Step 12, first half**: with an access token presented, `ath` is the
hash the request carries… -/
theorem ath (v : VerifiedDPoP p r) {t : String} (ht : r.ath = some t) : v.claims.ath = some t := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.ath t ht

/-- …which, for the request a resource server builds, is the presented
token's hash (`athOf`). -/
theorem ath_presenting [Crypto.Sha256.Backend] {m : String} {u : Rfc3986.AbsoluteUri} {tok : String}
    (v : VerifiedDPoP p (Request.presenting m u tok)) : v.claims.ath = some (athOf tok) :=
  v.ath rfl

/-- **Step 10, §11.3**: when the server requires a nonce, the proof carries
one it accepts. -/
theorem nonce (v : VerifiedDPoP p r) {recent : List String} (hn : p.nonce = .required recent) :
    ∃ n, v.claims.nonce = some n ∧ n ∈ recent := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.nonce recent hn

/-- **§11.1**: the proof had not been accepted before, by the log it was
checked against… -/
theorem unseen (v : VerifiedDPoP p r) : v.before.seen (replayKey r v.claims) v.checkedAt = false := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.unseen

/-- …and the log it hands back remembers it. -/
theorem recorded (v : VerifiedDPoP p r) :
    v.after = v.before.record (replayKey r v.claims) (acceptableUntil p.window v.claims) v.checkedAt := by
  obtain ⟨_, _, _, hc⟩ := v.passed
  exact hc.recorded

/-- The thumbprint is the key's. -/
theorem jkt_eq [Crypto.Sha256.Backend] (v : VerifiedDPoP p r) : v.jkt = v.key.thumbprint := rfl

end VerifiedDPoP

/-! ## Replay (§11.1) -/

/-- Recording a key makes it seen, until its expiry. -/
theorem ReplayLog.seen_record_self (log : ReplayLog) (k : ReplayKey) {e : Int} (now t : Nat)
    (ht : (t : Int) ≤ e) : (log.record k e now).seen k t = true := by
  simp [ReplayLog.record, ReplayLog.seen, ht]

/-- **Recording other proofs forgets a seen one only once it has expired**: a
key seen at `t` is still seen at `t` after any record made at a time no later
than `t`. -/
theorem ReplayLog.seen_record_of_seen {log : ReplayLog} {k k' : ReplayKey} {e : Int} {now t : Nat}
    (h : log.seen k t = true) (hnow : now ≤ t) : (log.record k' e now).seen k t = true := by
  simp only [ReplayLog.seen, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Prod.exists] at h
  obtain ⟨k₁, e₁, hm, rfl, he⟩ := h
  simp only [ReplayLog.record, ReplayLog.seen, List.any_cons, List.any_eq_true, List.mem_filter,
    decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, Prod.exists, Bool.or_eq_true]
  right
  exact ⟨k₁, e₁, ⟨hm, by omega⟩, rfl, he⟩

/-- **A log after a record holds nothing that had expired when it was
made** — the new entry, and entries still live at `now`. With
`VerifiedDPoP.expiry_le` this bounds a store: after any admission it holds
only proofs accepted in the last `maxAge + leeway` seconds. -/
theorem ReplayLog.record_live (log : ReplayLog) (k : ReplayKey) (e : Int) (now : Nat) :
    ∀ ent ∈ (log.record k e now).entries, ent = (k, e) ∨ (now : Int) ≤ ent.2 := by
  intro ent h
  simp only [ReplayLog.record, List.mem_cons, List.mem_filter, decide_eq_true_eq] at h
  rcases h with h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- `⌊d⌋ ≤ ⌈d⌉`. -/
theorem numericDate_floor_le_ceil (d : Jose.NumericDate) : d.floor ≤ d.ceil :=
  Int.le_of_mul_le_mul_right
    (Int.le_trans (Jose.Theory.Time.NumericDate.floor_le d) (Jose.Theory.Time.NumericDate.le_ceil d))
    (Jose.Theory.Time.NumericDate.scale_pos d)

/-- **An accepted proof is remembered for at most `maxAge + leeway` seconds
after it was accepted** (≤ 360 s by type, `maxAgeBound` and `Jose.Leeway`):
its entry's expiry, `acceptableUntil`, is `⌊iat⌋ + maxAge`, and `iat` was
not more than the leeway ahead (step 11). -/
theorem VerifiedDPoP.expiry_le {p : Policy} {r : Request} (v : VerifiedDPoP p r) :
    acceptableUntil p.window v.claims ≤ (v.checkedAt : Int) + p.window.maxAge + p.window.leeway.seconds := by
  have h1 := VerifiedDPoP.not_future v
  have h2 := numericDate_floor_le_ceil v.claims.iat
  unfold acceptableUntil
  omega

/-- **A proof accepted once is refused when checked again against the log
its acceptance returned — at any time.** If the second check is within the
proof's age, the log has it (`unseen` fails); if it is not, the age bound
does. -/
theorem checkClaims_replay {p : Policy} {r : Request} {now : Nat} {log : ReplayLog} {h : JoseHeader}
    {claims : JsonValue} {c : ProofClaims} {log' : ReplayLog}
    (hok : checkClaims p r now log h claims = .ok (c, log')) (now' : Nat) :
    ∀ x, checkClaims p r now' log' h claims ≠ .ok x := by
  intro ⟨c₂, l₂⟩ h₂
  have hp := checkClaims_ok_iff.mp hok
  have hp₂ := checkClaims_ok_iff.mp h₂
  have hc : c₂ = c := by
    have := hp₂.read.symm.trans hp.read
    cases this; rfl
  subst hc
  have hseen : log'.seen (replayKey r c₂) now' = true := by
    rw [hp.recorded]
    exact ReplayLog.seen_record_self _ _ _ _ hp₂.notTooOld
  rw [hp₂.unseen] at hseen
  cases hseen

/-- **The certificate's own proof cannot be accepted again** against the log
it produced, by the same policy, for the same request, at any time. -/
theorem VerifiedDPoP.replay {p : Policy} {r : Request} (v : VerifiedDPoP p r) (now' : Nat) :
    ∀ x, verifyProofSpec p r now' v.after v.proof ≠ .ok x := by
  intro ⟨k, c, l⟩ h
  obtain ⟨jwt, hj, hk, hc⟩ := v.passed
  obtain ⟨jwt₂, hj₂, -, hc₂⟩ := verifyProof_ok_iff.mp h
  rw [hj] at hj₂
  cases hj₂
  exact checkClaims_replay (checkClaims_ok_iff.mpr hc) now' (c, l) (checkClaims_ok_iff.mpr hc₂)

/-- **A log that remembers a proof refuses it — whatever else it holds.** If
`log` has the certificate's entry (`replayKey r v.claims`) with an expiry no
earlier than the one its acceptance recorded, the proof is refused against
`log` by the same policy, for the same request, at any time: within its age
because `log` has it, after because the age bound refuses it.

`VerifiedDPoP.replay` is the case `log = v.after`. This is the form a
persistent store needs: an authorization server keeps the
proofs it accepted in a table, reads the rows for its endpoint back into a
`ReplayLog`, and that log is not `v.after` — other proofs come and go, and
expired ones are pruned — but it holds the row the acceptance inserted. -/
theorem VerifiedDPoP.replay_of_mem {p : Policy} {r : Request} (v : VerifiedDPoP p r) {log : ReplayLog}
    {e : Int} (hmem : (replayKey r v.claims, e) ∈ log.entries) (he : acceptableUntil p.window v.claims ≤ e)
    (now' : Nat) : ∀ x, verifyProofSpec p r now' log v.proof ≠ .ok x := by
  intro ⟨k, c, l⟩ h
  obtain ⟨jwt, hj, -, hc⟩ := v.passed
  obtain ⟨jwt₂, hj₂, -, hc₂⟩ := verifyProof_ok_iff.mp h
  rw [hj] at hj₂
  cases hj₂
  have hcl : c = v.claims := by
    have := hc₂.read.symm.trans hc.read
    cases this; rfl
  subst hcl
  have hage := hc₂.notTooOld
  have hseen : log.seen (replayKey r v.claims) now' = true := by
    simp only [ReplayLog.seen, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Prod.exists]
    exact ⟨_, e, hmem, rfl, by unfold acceptableUntil at he; omega⟩
  rw [hc₂.unseen] at hseen
  cases hseen

end Oauth.DPoP
