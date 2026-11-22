-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7519
public import Jose.Emit
public import Spec
import Rfc4648.Encoding
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Jose.Json
import all Jose.Rfc.Rfc7519

public section

/-!
# `Jose.Theory.Time` — RFC 7519's time window, proved (JOSE rung T5)

What `Jose.checkTime` (`Jose/Rfc/Rfc7519.lean`) guarantees, for every claims
set, every `now` and every policy:

* **`check_window`** — acceptance means `nbf - leeway ≤ now < exp + leeway`,
  with `exp` rounded down and `nbf` (and `iat`) rounded up — RFC 7519 §4.1.4
  and §4.1.5 with §4.1.4's "small leeway". **`check_window_exact`** says the
  same of the *exact* NumericDates, with no rounding in the statement: the
  whole second `[now, now + 1)` lies before `exp + leeway`, and `nbf` is at
  most `now + leeway`.
* **`check_exp_absent`** / **`check_exp_required`** — a token without `exp`
  is accepted only under `ExpRule.optional`.
* **`check_mono`** — valid at `now` means valid at every earlier `now'` that
  is still at or after the not-befores (`nbf`, and `iat` by D-T5).
* **`check_eq_of_rounded`** — the decision sees `exp` only as `⌊exp⌋` and
  `nbf`, `iat` only as `⌈·⌉`: a validator holding whole seconds decides
  exactly as one holding the exact NumericDates.
* **`checkTime_congr`** — the verdict depends on `exp`, `nbf` and `iat` and on
  nothing else in the claims set (RFC 7519 §4: "all claims that are not
  understood by implementations MUST be ignored").
* **`nbfSpec`** (counter: the `exp`-only check every validator on the stack
  ran until 2026-11-10) and **`expRoundingSpec`** (counter: `exp` rounded
  up), each a `Formality.Spec` over time checks.
* **`asNumericDate?_nat`** — an integer value reads as that integer, so
  every token the stack's issuers mint (`Decimal.ofNat`, printed `Nat.repr`)
  reads as it did.

No `sorry`. The axiom audit is `Jose.All`'s `#print axioms` block.
-/

/-! ## What is exposed here, and why

The Props the Specs are about (`HonoursNbf`, `NeverOutlivesExp`); counters and
witnesses are hidden. The readers' laws a client computes with are here:
`readTimeClaim_none`, `readTimeClaim_some`, `readTimeClaims_of` (new),
`readTimeClaims_eq`, `checkTime_ok_iff`, `check_ok_iff`. -/

namespace Jose.Theory.Time

open Jose

/-! ## NumericDate arithmetic: what the two roundings mean -/

namespace NumericDate

theorem scale_pos (d : Jose.NumericDate) : 0 < d.scale :=
  Int.pow_pos (by decide)

/-- `k ≤ ⌊d⌋` iff `k ≤ d`, exactly. -/
theorem le_floor_iff (d : Jose.NumericDate) (k : Int) :
    k ≤ d.floor ↔ k * d.scale ≤ d.mantissa :=
  Int.le_ediv_iff_mul_le (scale_pos d)

/-- `⌈d⌉ ≤ k` iff `d ≤ k`, exactly. -/
theorem ceil_le_iff (d : Jose.NumericDate) (k : Int) :
    d.ceil ≤ k ↔ d.mantissa ≤ k * d.scale := by
  unfold Jose.NumericDate.ceil
  rw [Int.neg_le_iff, Int.le_ediv_iff_mul_le (scale_pos d), Int.neg_mul, Int.neg_le_neg_iff]

/-- Rounding down never rounds up: `⌊d⌋ ≤ d`. -/
theorem floor_le (d : Jose.NumericDate) : d.floor * d.scale ≤ d.mantissa :=
  (le_floor_iff d d.floor).mp (Int.le_refl _)

/-- Rounding up never rounds down: `d ≤ ⌈d⌉`. -/
theorem le_ceil (d : Jose.NumericDate) : d.mantissa ≤ d.ceil * d.scale :=
  (ceil_le_iff d d.ceil).mp (Int.le_refl _)

@[simp] theorem scale_ofNat (n : Nat) : (Jose.NumericDate.ofNat n).scale = 1 := rfl

@[simp] theorem floor_ofNat (n : Nat) : (Jose.NumericDate.ofNat n).floor = n := by
  simp [Jose.NumericDate.floor, Jose.NumericDate.ofNat, Jose.NumericDate.scale]

@[simp] theorem ceil_ofNat (n : Nat) : (Jose.NumericDate.ofNat n).ceil = n := by
  simp [Jose.NumericDate.ceil, Jose.NumericDate.ofNat, Jose.NumericDate.scale]

end NumericDate

/-! ## Reading a NumericDate -/

/-- **An integer reads as that integer.** Every NumericDate this stack's
issuers write is `Decimal.ofNat` of a `Nat` (an OpenID Provider's
`IdClaims.num`, the OAuth layer's `AccessClaims.toJson`). Until 2026-11-11 the
value held the spelling `Nat.repr n` and this was a theorem about re-parsing
it (`Rfc8259.parse_printD_int`); the value is now the number, so it is
a renaming of fields — and that the printed text reads back as this value is
formality-rfc8259's `JsonValue.parse_print`, for every value. -/
theorem asNumericDate?_nat (n : Nat) :
    JsonValue.asNumericDate? (.num (Rfc8259.Decimal.ofNat n)) = some (.ofNat n) := (rfl)

/-- **The two readers agree on every integer an issuer writes**:
`asNumericDate?` reads `.ofNat n` as `n` exactly where the integer reader
it replaced, `JsonValue.asNat?`, did (below 10²⁰, `asNat?`'s bound). So on the
tokens the stack mints, adopting it changes no reading. -/
theorem asNumericDate?_eq_asNat?_ofNat {n : Nat} (h : n < 10 ^ 20) :
    JsonValue.asNumericDate? (.num (Rfc8259.Decimal.ofNat n)) =
      (JsonValue.asNat? (.num (Rfc8259.Decimal.ofNat n))).map Jose.NumericDate.ofNat := by
  rw [asNumericDate?_nat, JsonValue.asNat?_ofNat h]; rfl

/-- **What `asNumericDate?` reads, exactly**: a number, as the very value it
is — mantissa and scale both, no rounding, no float. A reader that dropped the
scale (reading `1300819380.5` as `13008193805` seconds) or rounded at read
time is refused here (mutation J30); the rounding is `checkTime`'s, per claim
(`exp` down, `nbf`/`iat` up), and nowhere else. -/
theorem asNumericDate?_eq_some_iff {v : JsonValue} {d : Jose.NumericDate} :
    JsonValue.asNumericDate? v = some d ↔ v = .num ⟨d.mantissa, d.exponent⟩ := by
  constructor
  · intro h
    match v, h with
    | .num ⟨m, e⟩, h =>
      simp only [JsonValue.asNumericDate?, Option.some.injEq] at h
      subst h; rfl
  · rintro rfl; rfl

/-- Not a JSON number, not a NumericDate. -/
theorem asNumericDate?_str (s : String) : JsonValue.asNumericDate? (.str s) = none := (rfl)

/-! ## Reading the time claims: exactly `exp`, `nbf`, `iat` -/

/-- `readTimeClaim`'s value, when it has one: the claim, read as a NumericDate. -/
theorem readTimeClaim_ok {c : JsonValue} {k : TimeClaim} {o : Option Jose.NumericDate}
    (h : readTimeClaim c k = .ok o) : o = (c.lookup k.name >>= JsonValue.asNumericDate?) := by
  unfold readTimeClaim at h
  split at h
  · next hl => cases h; simp [hl]
  · next v hl =>
    split at h
    · next d hd => cases h; simp [hl, hd]
    · cases h

/-- **A present time claim that is not a NumericDate is refused** — never
read as absent: `"exp": "never"` is malformed, not "no expiry". -/
theorem readTimeClaim_malformed {c : JsonValue} {k : TimeClaim} {v : JsonValue}
    (hv : c.lookup k.name = some v) (hn : v.asNumericDate? = none) :
    readTimeClaim c k = .error (.malformed k) := by
  simp [readTimeClaim, hv, hn]

/-- `readTimeClaims` succeeds exactly when each of the three reads does, and
then holds what they read. -/
theorem readTimeClaims_eq {c : JsonValue} {t : TimeClaims} (h : readTimeClaims c = .ok t) :
    readTimeClaim c .exp = .ok t.exp ∧ readTimeClaim c .nbf = .ok t.nbf ∧
      readTimeClaim c .iat = .ok t.iat := by
  unfold readTimeClaims at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next e he =>
  split at h
  · cases h
  next n hn =>
  split at h
  · cases h
  next i hi =>
  cases h
  exact ⟨he, hn, hi⟩

/-! The readers' *existence* half — what a client cites to compute
`readTimeClaims` on claims it holds, the bodies being hidden. -/

/-- An absent claim is read as absent. -/
theorem readTimeClaim_none {c : JsonValue} {k : TimeClaim} (h : c.lookup k.name = none) :
    readTimeClaim c k = .ok none := by
  simp [readTimeClaim, h]

/-- A present claim that is a NumericDate is read as it. -/
theorem readTimeClaim_some {c : JsonValue} {k : TimeClaim} {v : JsonValue} {d : NumericDate}
    (h : c.lookup k.name = some v) (hd : v.asNumericDate? = some d) :
    readTimeClaim c k = .ok (some d) := by
  simp [readTimeClaim, h, hd]

/-- `readTimeClaims` holds the three reads, when each succeeds (the converse
of `readTimeClaims_eq`). -/
theorem readTimeClaims_of {c : JsonValue} {e n i : Option NumericDate}
    (he : readTimeClaim c .exp = .ok e) (hn : readTimeClaim c .nbf = .ok n)
    (hi : readTimeClaim c .iat = .ok i) : readTimeClaims c = .ok ⟨e, n, i⟩ := by
  simp [readTimeClaims, he, hn, hi, bind, Except.bind, pure, Except.pure]

/-- What `readTimeClaims` read is what the claims set's three names hold. -/
theorem readTimeClaims_ok {c : JsonValue} {t : TimeClaims} (h : readTimeClaims c = .ok t) :
    t.exp = (c.lookup "exp" >>= JsonValue.asNumericDate?) ∧
    t.nbf = (c.lookup "nbf" >>= JsonValue.asNumericDate?) ∧
    t.iat = (c.lookup "iat" >>= JsonValue.asNumericDate?) := by
  obtain ⟨he, hn, hi⟩ := readTimeClaims_eq h
  exact ⟨readTimeClaim_ok he, readTimeClaim_ok hn, readTimeClaim_ok hi⟩

/-! ## The decision: what acceptance means -/

private theorem bind_unit_ok_iff {ε : Type} {a b : Except ε Unit} :
    (a >>= fun _ => b) = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a with
  | error e => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

theorem checkExp_ok_iff (p : TimePolicy) (now : Nat) (o : Option Jose.NumericDate) :
    checkExp p now o = .ok () ↔
      (o = none → p.exp = .optional) ∧
      (∀ e, o = some e → (now : Int) < e.floor + p.leeway.seconds) := by
  cases o with
  | none => cases hp : p.exp <;> simp [checkExp, hp]
  | some e =>
    unfold checkExp
    by_cases hlt : (now : Int) < e.floor + p.leeway.seconds <;> simp [hlt]

theorem checkNotBefore_ok_iff (l : Leeway) (now : Nat) (err : Int → TimeError)
    (o : Option Jose.NumericDate) :
    checkNotBefore l now err o = .ok () ↔
      ∀ b, o = some b → b.ceil ≤ (now : Int) + l.seconds := by
  cases o with
  | none => simp [checkNotBefore]
  | some b =>
    unfold checkNotBefore
    by_cases hle : b.ceil ≤ (now : Int) + l.seconds <;> simp [hle]

/-- **The decision, exactly.** `TimeClaims.check` accepts iff `exp` is
present unless the policy makes it optional, `now` is before `exp` (rounded
down) plus the leeway, and `nbf` and `iat` (rounded up) are at most `now`
plus the leeway. Nothing else. -/
theorem check_ok_iff (p : TimePolicy) (now : Nat) (t : TimeClaims) :
    t.check p now = .ok () ↔
      (t.exp = none → p.exp = .optional) ∧
      (∀ e, t.exp = some e → (now : Int) < e.floor + p.leeway.seconds) ∧
      (∀ b, t.nbf = some b → b.ceil ≤ (now : Int) + p.leeway.seconds) ∧
      (∀ i, t.iat = some i → i.ceil ≤ (now : Int) + p.leeway.seconds) := by
  unfold TimeClaims.check
  simp only [bind_unit_ok_iff, checkExp_ok_iff, checkNotBefore_ok_iff, and_assoc]

/-- **RFC 7519 §4.1.4 and §4.1.5, with the leeway** — the theorem the rows
`4.1.4/exp-*` and `4.1.5/nbf-*` cite: an accepted token has
`nbf - leeway ≤ now < exp + leeway`, `exp` rounded down, `nbf` rounded up;
and (D-T5) `iat - leeway ≤ now`, `iat` rounded up. -/
theorem check_window {p : TimePolicy} {now : Nat} {t : TimeClaims}
    (h : t.check p now = .ok ()) :
    (∀ e, t.exp = some e → (now : Int) < e.floor + p.leeway.seconds) ∧
    (∀ b, t.nbf = some b → b.ceil - p.leeway.seconds ≤ (now : Int)) ∧
    (∀ i, t.iat = some i → i.ceil - p.leeway.seconds ≤ (now : Int)) := by
  obtain ⟨-, he, hb, hi⟩ := (check_ok_iff p now t).mp h
  exact ⟨he, fun b hb' => by have := hb b hb'; omega, fun i hi' => by have := hi i hi'; omega⟩

/-- **The same, of the exact NumericDates** — no rounding in the statement.
`exp`: the whole second `[now, now + 1)` lies before `exp + leeway` — the
clock is read to the second, so `now` stands for any instant of that second,
and a token is never used after it said it expired. `nbf`: `nbf ≤ now +
leeway` — a token is never used before it said it starts. Each in integers,
`mantissa / scale` cross-multiplied. -/
theorem check_window_exact {p : TimePolicy} {now : Nat} {t : TimeClaims}
    (h : t.check p now = .ok ()) :
    (∀ e, t.exp = some e → ((now : Int) + 1 - p.leeway.seconds) * e.scale ≤ e.mantissa) ∧
    (∀ b, t.nbf = some b → b.mantissa ≤ ((now : Int) + p.leeway.seconds) * b.scale) ∧
    (∀ i, t.iat = some i → i.mantissa ≤ ((now : Int) + p.leeway.seconds) * i.scale) := by
  obtain ⟨-, he, hb, hi⟩ := (check_ok_iff p now t).mp h
  refine ⟨fun e he' => ?_, fun b hb' => (NumericDate.ceil_le_iff b _).mp (hb b hb'),
    fun i hi' => (NumericDate.ceil_le_iff i _).mp (hi i hi')⟩
  apply (NumericDate.le_floor_iff e _).mp
  have := he e he'
  omega

/-- **A token without `exp` is accepted only under `ExpRule.optional`.** -/
theorem check_exp_absent {p : TimePolicy} {now : Nat} {t : TimeClaims}
    (h : t.check p now = .ok ()) (he : t.exp = none) : p.exp = .optional :=
  ((check_ok_iff p now t).mp h).1 he

/-- …and under `ExpRule.required` it is refused as `missingExpiry`, before
anything else is looked at. -/
theorem check_exp_required {p : TimePolicy} {now : Nat} {t : TimeClaims}
    (hp : p.exp = .required) (he : t.exp = none) : t.check p now = .error .missingExpiry := by
  simp [TimeClaims.check, checkExp, he, hp, bind, Except.bind]

/-- **Monotone in time.** A token valid at `now` is valid at every earlier
`now'` that is still at or after its not-befores — `nbf`, and `iat`, which
D-T5 makes a second not-before. Validity is the interval
`[max(nbf, iat) - leeway, exp + leeway)`, with no gaps: there is no instant
inside it at which the check can say otherwise. -/
theorem check_mono {p : TimePolicy} {now now' : Nat} {t : TimeClaims}
    (h : t.check p now = .ok ()) (hle : now' ≤ now)
    (hnbf : ∀ b, t.nbf = some b → b.ceil ≤ (now' : Int) + p.leeway.seconds)
    (hiat : ∀ i, t.iat = some i → i.ceil ≤ (now' : Int) + p.leeway.seconds) :
    t.check p now' = .ok () := by
  obtain ⟨hn, he, -, -⟩ := (check_ok_iff p now t).mp h
  refine (check_ok_iff p now' t).mpr ⟨hn, fun e he' => ?_, hnbf, hiat⟩
  have := he e he'
  omega

/-- **`TimeClaims.check` reads `exp` only as `⌊exp⌋` and `nbf`, `iat` only as
`⌈·⌉`** — verdicts and error values alike (the errors carry the rounded
instants). Two time-claim sets that round alike are decided alike. So a
validator that keeps `exp` as whole seconds (`⌊exp⌋`, a `Nat` claims field,
the instant a replay store keys on) decides exactly what `checkTime` decides
on the exact NumericDates — the OAuth layer's resource server and assertion
check rest on this (`Oauth.AccessToken.claimsOfJson_checkTime`,
`Oauth.ClientAssertion.claimsOfJson_checkTime`). Written in the OAuth layer
on 2026-11-10 (agent-oauth-time-claims) and moved here, where the decision
it is about lives, the same day (agent-time-policy-param). -/
theorem check_eq_of_rounded {p : TimePolicy} {now : Nat} {t t' : TimeClaims}
    (he : t.exp.map Jose.NumericDate.floor = t'.exp.map Jose.NumericDate.floor)
    (hn : t.nbf.map Jose.NumericDate.ceil = t'.nbf.map Jose.NumericDate.ceil)
    (hi : t.iat.map Jose.NumericDate.ceil = t'.iat.map Jose.NumericDate.ceil) :
    t.check p now = t'.check p now := by
  have hE : checkExp p now t.exp = checkExp p now t'.exp := by
    cases h1 : t.exp <;> cases h2 : t'.exp <;> simp_all [checkExp]
  have hB : ∀ (err : Int → TimeError) (o o' : Option Jose.NumericDate),
      o.map Jose.NumericDate.ceil = o'.map Jose.NumericDate.ceil →
      checkNotBefore p.leeway now err o = checkNotBefore p.leeway now err o' := by
    intro err o o' h
    cases o <;> cases o' <;> simp_all [checkNotBefore]
  simp only [TimeClaims.check, hE, hB _ _ _ hn, hB _ _ _ hi]

/-! ## The whole check: read, then decide -/

theorem checkTime_ok_iff (p : TimePolicy) (now : Nat) (c : JsonValue) (t : TimeClaims) :
    checkTime p now c = .ok t ↔ readTimeClaims c = .ok t ∧ t.check p now = .ok () := by
  unfold checkTime
  cases hr : readTimeClaims c with
  | error e => simp [bind, Except.bind]
  | ok t' =>
    cases hc : t'.check p now with
    | error e => simp [bind, Except.bind, hc]; intro h; subst h; simp [hc]
    | ok u =>
      cases u
      simp only [bind, Except.bind, hc, pure, Except.pure, Except.ok.injEq]
      exact ⟨fun h => h ▸ ⟨rfl, hc⟩, fun h => h.1⟩

/-- **RFC 7519 §4.1.4 / §4.1.5 at the claims set**: what `checkTime` accepted
is in its window, stated over the claims set's own `exp`, `nbf` and `iat`. -/
theorem checkTime_window {p : TimePolicy} {now : Nat} {c : JsonValue} {t : TimeClaims}
    (h : checkTime p now c = .ok t) :
    (∀ e, (c.lookup "exp" >>= JsonValue.asNumericDate?) = some e →
        (now : Int) < e.floor + p.leeway.seconds) ∧
    (∀ b, (c.lookup "nbf" >>= JsonValue.asNumericDate?) = some b →
        b.ceil - p.leeway.seconds ≤ (now : Int)) ∧
    (∀ i, (c.lookup "iat" >>= JsonValue.asNumericDate?) = some i →
        i.ceil - p.leeway.seconds ≤ (now : Int)) := by
  obtain ⟨hr, hc⟩ := (checkTime_ok_iff p now c t).mp h
  obtain ⟨he, hb, hi⟩ := readTimeClaims_ok hr
  rw [← he, ← hb, ← hi]
  exact check_window hc

/-- A claims set with no `exp` NumericDate is refused under `required` —
absent (`missingExpiry`) or malformed (`malformed`), never accepted. -/
theorem checkTime_exp_required {p : TimePolicy} {now : Nat} {c : JsonValue}
    (hp : p.exp = .required) (he : (c.lookup "exp" >>= JsonValue.asNumericDate?) = none) :
    ∀ t, checkTime p now c ≠ .ok t := by
  intro t h
  obtain ⟨hr, hc⟩ := (checkTime_ok_iff p now c t).mp h
  have hte : t.exp = none := (readTimeClaims_ok hr).1.trans he
  rw [check_exp_required hp hte] at hc
  cases hc

/-! ## Claims not understood are ignored (RFC 7519 §4)

"…all claims that are not understood by implementations MUST be ignored."
The time check understands three claims; two claims sets that agree on those
three get the same verdict, whatever else either of them carries — the
`readHeader_congr` shape (`Jose.Theory`), for the claims set. -/

theorem readTimeClaim_congr {v w : JsonValue} (k : TimeClaim)
    (h : ∀ n ∈ timeClaimNames, v.lookup n = w.lookup n) :
    readTimeClaim v k = readTimeClaim w k := by
  have hk : v.lookup k.name = w.lookup k.name := h _ (by cases k <;> simp [TimeClaim.name, timeClaimNames])
  simp only [readTimeClaim, hk]

theorem readTimeClaims_congr {v w : JsonValue}
    (h : ∀ n ∈ timeClaimNames, v.lookup n = w.lookup n) :
    readTimeClaims v = readTimeClaims w := by
  simp only [readTimeClaims, readTimeClaim_congr _ h]

/-- **RFC 7519 §4's "MUST be ignored", for the time window**: the verdict of
`checkTime` is a function of `exp`, `nbf` and `iat` alone. -/
theorem checkTime_congr {v w : JsonValue} (p : TimePolicy) (now : Nat)
    (h : ∀ n ∈ timeClaimNames, v.lookup n = w.lookup n) :
    checkTime p now v = checkTime p now w := by
  simp only [checkTime, readTimeClaims_congr h]

/-! ## The `Spec`s

Both over time checks — functions from a policy, an instant and the read time
claims to a verdict — with `TimeClaims.check` as `impl`. -/

/-- A time check, observed at its verdict. -/
abbrev TimeCheck := TimePolicy → Nat → TimeClaims → Except TimeError Unit

/-- **RFC 7519 §4.1.5**: no accepted token is before its `nbf` (less the
leeway). -/
@[expose] def HonoursNbf (chk : TimeCheck) : Prop :=
  ∀ p now t b, chk p now t = .ok () → t.nbf = some b → b.ceil ≤ (now : Int) + p.leeway.seconds

/-- **The classic omission, and this stack's own until 2026-11-10**: decide
`exp` and nothing else. Both validators did exactly this
(`Oidc.checkExpiry`, `Oauth.AccessToken.validate`; RFC7519-MATRIX F1). -/
def expOnlyCheck : TimeCheck := fun p now t => checkExp p now t.exp

/-- The witness: `nbf` at 50, checked at 0 with no leeway, `exp` at 100. -/
def earlyToken : TimeClaims := ⟨some (.ofNat 100), some (.ofNat 50), none⟩

theorem expOnlyCheck_accepts_early : expOnlyCheck ⟨.zero, .required⟩ 0 earlyToken = .ok () :=
  (rfl)

/-- **T5's first Spec.** `TimeClaims.check` honours `nbf`; the `exp`-only
check accepts `earlyToken` fifty seconds before it starts. -/
def nbfSpec : Formality.Spec TimeCheck where
  prop := HonoursNbf
  impl := TimeClaims.check
  satisfies := fun p now t b h hb => ((check_ok_iff p now t).mp h).2.2.1 b hb
  counter := expOnlyCheck
  rejects := by
    intro h
    have := h ⟨.zero, .required⟩ 0 earlyToken (.ofNat 50) expOnlyCheck_accepts_early rfl
    simp [Leeway.zero] at this

/-- **RFC 7519 §4.1.4, at the resolution of the clock**: every instant of
the accepted second `now` is before `exp` plus the leeway — exactly, in the
NumericDate's own decimal value. -/
@[expose] def NeverOutlivesExp (chk : TimeCheck) : Prop :=
  ∀ p now t e, chk p now t = .ok () → t.exp = some e →
    ((now : Int) + 1 - p.leeway.seconds) * e.scale ≤ e.mantissa

/-- **The plausible wrong rounding**: `exp` rounded *up* (a lenient
`ceil`, or "round to nearest" on a `.5`) — otherwise `TimeClaims.check`
verbatim. -/
def ceilExpCheck : TimeCheck := fun p now t => do
  match t.exp with
  | none =>
    match p.exp with
    | .required => .error .missingExpiry
    | .optional => .ok ()
  | some e =>
    if (now : Int) < e.ceil + p.leeway.seconds then .ok () else .error (.expired e.ceil now)
  checkNotBefore p.leeway now (.notYetValid · now) t.nbf
  checkNotBefore p.leeway now (.issuedInFuture · now) t.iat

/-- The witness: `exp` at 10.5 s (`105 × 10⁻¹`), checked at second 10 with no
leeway. Second 10 runs to 11; the token died half-way through it. -/
def halfSecondToken : TimeClaims := ⟨some ⟨105, 1⟩, none, none⟩

theorem ceilExpCheck_accepts_late : ceilExpCheck ⟨.zero, .required⟩ 10 halfSecondToken = .ok () :=
  (rfl)

/-- **T5's second Spec.** `TimeClaims.check` rounds `exp` down, so it never
accepts a second that runs past `exp`; rounding up accepts second 10 of a
token that expired at 10.5. -/
def expRoundingSpec : Formality.Spec TimeCheck where
  prop := NeverOutlivesExp
  impl := TimeClaims.check
  satisfies := fun _ _ _ e h he => (check_window_exact h).1 e he
  counter := ceilExpCheck
  rejects := by
    intro h
    have := h ⟨.zero, .required⟩ 10 halfSecondToken ⟨105, 1⟩ ceilExpCheck_accepts_late rfl
    simp [Leeway.zero, Jose.NumericDate.scale] at this

end Jose.Theory.Time
