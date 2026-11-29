-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Rfc.Rfc7519
public import Jose.Theory.Time

public section
@[expose] section

/-!
# `Oauth.JwtTime` — formality-oauth's JWT validators on formality-jose's time window

Two validators in this package decide a JWT's time claims: the resource
server's RFC 9068 access-token check (`Oauth.AccessToken.validate`) and the
authorization server's RFC 7523 client-assertion check
(`Oauth.ClientAssertion.validate`). Each could have a private copy
of the rule — `exp ≤ now` in the first, which never reads `nbf`; `exp ≤ now`
and `nbf.any (now < ·)` in the second — read with `JsonValue.asNat?`, which
refuses a legal fractional NumericDate.

Both read the time claims with `Jose.readTimeClaims` and decide them with
`Jose.TimeClaims.check` (formality-jose's time rule). This
module holds what the two share:

* **`check_ofWhole`** — rounding `exp` to whole seconds changes no verdict:
  formality-jose's `Jose.Theory.Time.check_eq_of_rounded` (the shared
  decision sees `exp` only rounded down and `nbf`/`iat` only rounded up),
  applied. Both modules' "the time verdict IS `Jose.checkTime`'s" theorems
  rest on it.
* **`wholeSeconds?`** — an instant as whole seconds since 1970, `none` before
  it: the one place a rounded NumericDate becomes a `Nat`.
* **`AgreeOn`** and **`firstDuplicate`** — the shape of RFC 7519 §4's
  "claims that are not understood … MUST be ignored" as a congruence over the
  names a validator declares (the `Jose.Theory.Time.checkTime_congr` and
  `Oidc.Theory.validateClaims_congr` shape).

`check_eq_of_rounded`, a fact about `Jose.TimeClaims.check`, was written
here and moved to `Jose.Theory.Time` on 2026-11-10 (agent-time-policy-param).
-/

namespace Oauth.JwtTime

open Jose

/-! ## Whole seconds -/

/-- **An instant as whole seconds since 1970**, or `none` before it. A
validator whose claims type holds a `Nat` reads `⌊exp⌋` (or `⌈iat⌉`) through
this; a negative instant is refused as malformed, exactly as `asNat?` refused
it before 2026-11-10. -/
def wholeSeconds? (i : Int) : Option Nat := i.toNat?

theorem wholeSeconds?_eq {i : Int} {n : Nat} (h : wholeSeconds? i = some n) : (n : Int) = i :=
  (Int.mem_toNat?.mp h).symm

@[simp] theorem wholeSeconds?_ofNat (n : Nat) : wholeSeconds? (n : Int) = some n := rfl

/-- The time claims of a validator whose `exp` is `⌊exp⌋` in whole seconds:
what `Jose.TimeClaims.check` is handed. -/
def ofWhole (exp : Nat) (nbf iat : Option NumericDate) : TimeClaims :=
  { exp := some (.ofNat exp), nbf, iat }

/-- **Rounding `exp` to whole seconds first changes no verdict.** If `exp`
was read as `⌊e⌋` (`wholeSeconds?`), the check of `ofWhole ⌊e⌋ nbf iat` is the
check of the claims as read, `e` exact. -/
theorem check_ofWhole {p : TimePolicy} {now : Nat} {t : TimeClaims} {e : NumericDate} {n : Nat}
    (he : t.exp = some e) (hn : wholeSeconds? e.floor = some n) :
    (ofWhole n t.nbf t.iat).check p now = t.check p now := by
  apply Jose.Theory.Time.check_eq_of_rounded
  · simp [ofWhole, he, wholeSeconds?_eq hn]
  · rfl
  · rfl

/-! ## Claims not understood are ignored (RFC 7519 §4) -/

/-- **Two claims sets agree on `names`**: each name has the same first value
and occurs the same number of times. A validator whose verdict is a function
of these alone ignores every other claim — RFC 7519 §4. -/
def AgreeOn (names : List String) (v w : JsonValue) : Prop :=
  ∀ n ∈ names, v.lookup n = w.lookup n ∧ v.countKey n = w.countKey n

theorem AgreeOn.lookup {names : List String} {v w : JsonValue} (h : AgreeOn names v w)
    {n : String} (hn : n ∈ names) : v.lookup n = w.lookup n :=
  (h n hn).1

/-- The first of `names` that occurs more than once in a claims set. -/
def firstDuplicate (names : List String) (c : JsonValue) : Option String :=
  names.find? (fun n => decide (c.countKey n > 1))

private theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (by simp), find?_congr (l := l) (fun b hb => h b (by simp [hb]))]

theorem firstDuplicate_congr {names : List String} {v w : JsonValue} (h : AgreeOn names v w) :
    firstDuplicate names v = firstDuplicate names w :=
  find?_congr fun n hn => by rw [(h n hn).2]

/-- No name of `names` is duplicated in `v`, then none of a sublist is. -/
theorem firstDuplicate_none_of_subset {names names' : List String} {c : JsonValue}
    (hsub : ∀ n ∈ names', n ∈ names) (h : firstDuplicate names c = none) :
    firstDuplicate names' c = none := by
  unfold firstDuplicate at h ⊢
  rw [List.find?_eq_none] at h ⊢
  exact fun n hn => h n (hsub n hn)

/-- `Jose.readTimeClaims` reads three names; a validator that declares them
passes its agreement on to it. -/
theorem readTimeClaims_congr {names : List String} {v w : JsonValue} (h : AgreeOn names v w)
    (hsub : ∀ n ∈ timeClaimNames, n ∈ names) : readTimeClaims v = readTimeClaims w :=
  Jose.Theory.Time.readTimeClaims_congr fun n hn => (h n (hsub n hn)).1

/-! ## `Except` plumbing -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {g : ε → ε'} {a : α}
    (h : x.mapError g = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

end Oauth.JwtTime
