-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc9110.Date
public import Ndugueo.WireFields
public import Ndugueo.RequestTime
import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Ndugueo.ResponseDate` — the `Date` a routed response is sent with

## The rows (RFC 9110 §6.6.1, §5.6.7; 2026-11-11)

* rfc9110-6.6.1-2: "An origin server with a clock … MUST generate a Date
  header field in all 2xx (Successful), 3xx (Redirection), and 4xx (Client
  Error) responses".
* rfc9110-5.6.7-2: "When a sender generates a field that contains one or more
  timestamps defined as HTTP-date, the sender MUST generate those timestamps
  in the IMF-fixdate format."

Until this module Ndugueo wrote no `Date`: `Std.Http`'s `prepareResponseHead`
inserted one if absent, from `toRFC822String`, which writes `+0000` where
IMF-fixdate requires `GMT` (fixed upstream by leanprover/lean4#15469,
v4.36.0-rc1). The rule (2026-11-11): **Ndugueo writes `Date` itself, from the
request's `RequestTime`.**

## What it is

`routedResponse t res` — what the dispatcher sends for a routed request — is
`envelopeResponse res` with one `Date` line in front: the IMF-fixdate
(`Rfc9110.HttpDate.toImfFixdate`, the stack's one HTTP-date printer) of
the instant `t.now`, the world's clock as the dispatcher read it once for the
request (`Ndugueo.RequestTime`). The same reading the guard judges a token's
`exp` by and the handler's context carries, so the `Date` a client sees is the
instant the server judged the request at.

`Std.Http` inserts its own `Date` only if absent, so a dated response carries
exactly one, and it is this one.

`Date` is reserved (`frameworkFieldNames`): a route cannot set one, so it
cannot backdate its response. Since this module it is the dispatcher's field,
not `Std.Http`'s (`dispatcherFieldNames`, beside `stdHttpFieldNames`).

## The clock reading as a date

`Rfc9110.HttpDate` is a date of years `0000`–`9999`; `RequestTime.now`
is Unix seconds. `httpDateOfUnix?` converts, and is

* **sound** (`unixSeconds_httpDateOfUnix`): the date it gives is the instant
  it was given — checked by construction (the result's day number is compared
  with the one asked for), so the theorem is about the function as it runs;
* **complete below year 10000** (`httpDateOfUnix_isSome`): every instant
  before `9999-12-31T23:59:59Z` has one.

At or after year 10000 there is no date to write, and RFC 9110 §6.6.1 says an
origin server "MUST NOT send a Date header field if it does not have a clock
capable of providing a reasonable approximation of the current instance": the
response goes undated by Ndugueo (and `Std.Http` writes its own — the residue,
eight thousand years out).

The conversion belongs in `Rfc9110.HttpDate` (formality-parse), beside
the printer; it is here because formality-parse was another agent's footprint
on 2026-11-11, and still was when every planned response was dated the same
day (five unmerged branches declared formality-parse). Moving it down is a
change still to make.

## Every response Ndugueo plans (2026-11-11)

Not only the routed ones. The responses the dispatcher plans without a route —
`404`, `405`, `501`, the `400` refusals, `/openapi.json`, `/docs`, static
files — and the canonical-origin gate's redirects and refusals are sent by
`sendDated` (`Ndugueo.Dispatch`): the request's one reading of the clocks,
taken at the send, and the response `datedAt` it. A stream refused for want
of a budget slot is sent `busyFor` the response it replaces: the `503` with
that response's `Date`. `PipelineTheory.answersDatedSpec` states it over the
dispatcher's output for every plan branch.

And `Std.Http` writes none (`serverConfig.generateDate = false`,
`NdugueoNative.Server`): every `Date` on Ndugueo's wire is this module's.

## What stays upstream

`Std.Http`'s own error responses — `400`, `408`, `413`, `414`, `417`, `431`,
`505` from `handleReaderFailed`, and `closeWithError`'s `408`/`500`/`503` —
are written by its `partial` HTTP/1.1 machine before (or instead of) a
handler, and carry no `Date` at all (rfc9110-6.6.1-2's residue;
`STDHTTP-UPSTREAM.md`).
-/

namespace Ndugueo

open Rfc9110

/-! ## Unix seconds and `HttpDate` -/

/-- `1970-01-01`, as a day number (`HttpDate.dayNumber`: days since
`0000-01-01`, proleptic Gregorian). -/
def unixEpochDay : Nat := 719528

/-- The epoch is the first day of 1970. -/
theorem unixEpochDay_eq : daysBeforeYear 1970 = unixEpochDay := by decide

/-- **The instant a date names, in Unix seconds** — for a date on or after
the epoch (an earlier one gives `0`'s day). -/
def unixSeconds (d : HttpDate) : Nat :=
  (d.dayNumber - unixEpochDay) * 86400 + d.hour * 3600 + d.minute * 60 + d.second

/-- One year further: 365 days, or 366 in a leap year. -/
theorem daysBeforeYear_succ (y : Nat) :
    daysBeforeYear (y + 1) = daysBeforeYear y + 365 + (if isLeapYear y then 1 else 0) := by
  have hleap : isLeapYear y = true ↔ (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := by
    simp [isLeapYear]
  unfold daysBeforeYear
  split
  · rename_i h
    obtain ⟨h4, h100 | h400⟩ := hleap.mp h
    · omega
    · omega
  · rename_i h
    by_cases h4 : y % 4 = 0
    · have h100 : y % 100 = 0 := Classical.byContradiction fun h' => h (hleap.mpr ⟨h4, .inl h'⟩)
      have h400 : y % 400 ≠ 0 := fun h' => h (hleap.mpr ⟨h4, .inr h'⟩)
      omega
    · omega

theorem daysBeforeYear_mono {a b : Nat} (h : a ≤ b) : daysBeforeYear a ≤ daysBeforeYear b := by
  induction b with
  | zero => simp at h; subst h; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); rw [daysBeforeYear_succ]; omega
    · subst h; exact Nat.le_refl _

theorem daysBeforeYear_le (y : Nat) : daysBeforeYear y ≤ 366 * y := by
  induction y with
  | zero => decide
  | succ y ih => rw [daysBeforeYear_succ]; split <;> omega

/-! ## The year of a day -/

/-- The first year from `y` on (at most `fuel` years on) that ends after day
`D`. -/
def yearFrom (D : Nat) : Nat → Nat → Nat
  | y, 0 => y
  | y, f + 1 => if D < daysBeforeYear (y + 1) then y else yearFrom D (y + 1) f

/-- **The year day `D` falls in**: searched from `D / 366`, which is never
after it, at most 64 years on — enough below year 10000
(`yearOfDay_bounds`). -/
def yearOfDay (D : Nat) : Nat := yearFrom D (D / 366) 64

theorem yearFrom_lower (D : Nat) : ∀ (f y : Nat), daysBeforeYear y ≤ D →
    daysBeforeYear (yearFrom D y f) ≤ D
  | 0, _, h => h
  | f + 1, y, h => by
    unfold yearFrom
    split
    · exact h
    · exact yearFrom_lower D f (y + 1) (by omega)

theorem yearFrom_upper (D : Nat) : ∀ (f y : Nat), D < daysBeforeYear (y + f) →
    D < daysBeforeYear (yearFrom D y f + 1)
  | 0, y, h => by
    have := daysBeforeYear_mono (show y ≤ y + 1 by omega)
    simp only [yearFrom, Nat.add_zero] at h ⊢
    omega
  | f + 1, y, h => by
    unfold yearFrom
    split
    · assumption
    · exact yearFrom_upper D f (y + 1) (by rw [show y + 1 + f = y + (f + 1) by omega]; exact h)

/-- The latest day an `HttpDate` names: `9999-12-31`. -/
def lastDay : Nat := daysBeforeYear 10000

theorem lastDay_eq : lastDay = 3652425 := by decide

/-- Below year 10000 the search reaches: `D / 366 + 64` is past `D`'s year. -/
theorem reach (D : Nat) (h : D < lastDay) : D < daysBeforeYear (D / 366 + 64) := by
  rw [lastDay_eq] at h
  unfold daysBeforeYear
  omega

/-- **The year's bounds**: day `D` is in year `yearOfDay D`, which is below
10000. -/
theorem yearOfDay_bounds (D : Nat) (h : D < lastDay) :
    daysBeforeYear (yearOfDay D) ≤ D ∧ D < daysBeforeYear (yearOfDay D + 1) ∧ yearOfDay D < 10000 := by
  unfold yearOfDay
  have hlo := yearFrom_lower D 64 (D / 366) (by
    have := daysBeforeYear_le (D / 366); omega)
  have hhi := yearFrom_upper D 64 (D / 366) (reach D h)
  refine ⟨hlo, hhi, ?_⟩
  apply Classical.byContradiction
  intro hy
  have := daysBeforeYear_mono (show 10000 ≤ yearFrom D (D / 366) 64 by omega)
  unfold lastDay at h
  omega

/-! ## The month of a day of the year -/

/-- The month the `r`-th day of a year (from `0`) falls in: the first whose
end is after it. -/
def monthOf (leap : Bool) (r : Nat) : Option Month :=
  Month.all.find? fun m => decide (r < m.daysBefore leap + m.length leap)

/-- Does `monthOf` place day `r` in a month that contains it? -/
def monthPlaces (leap : Bool) (r : Nat) : Bool :=
  match monthOf leap r with
  | some m => decide (m.daysBefore leap ≤ r) && decide (r < m.daysBefore leap + m.length leap)
  | none => false

/-- **Every day of a year is placed** — checked for each of the 731 days of
the two kinds of year. -/
theorem monthPlaces_all : ∀ (leap : Bool) (r : Nat), r < 365 + (if leap then 1 else 0) →
    monthPlaces leap r = true := by
  intro leap
  cases leap
  · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; kernel_decide
  · simp only [ite_true]; kernel_decide

/-! ## The conversion -/

/-- The year, month and day of day number `D`. -/
def civilOfDay (D : Nat) : Option (Nat × Month × Nat) :=
  let y := yearOfDay D
  let r := D - daysBeforeYear y
  (monthOf (isLeapYear y) r).map fun m => (y, m, r - m.daysBefore (isLeapYear y) + 1)

/-- **The `HttpDate` of an instant given in Unix seconds**, or `none` past
year 9999. The result is checked against the day asked for, so it is never a
different day (`unixSeconds_httpDateOfUnix`). -/
def httpDateOfUnix? (n : Nat) : Option HttpDate :=
  let D := unixEpochDay + n / 86400
  let s := n % 86400
  match civilOfDay D with
  | none => none
  | some (y, m, d) =>
    match HttpDate.mk? y m d (s / 3600) (s % 3600 / 60) (s % 60) with
    | none => none
    | some h => if h.dayNumber = D then some h else none

/-- **Sound: the date is the instant.** -/
theorem unixSeconds_httpDateOfUnix {n : Nat} {d : HttpDate} (h : httpDateOfUnix? n = some d) :
    unixSeconds d = n := by
  unfold httpDateOfUnix? at h
  dsimp only at h
  split at h
  · cases h
  · rename_i y m dd _
    split at h
    · cases h
    · rename_i hd hmk
      split at h
      · rename_i hday
        cases h
        obtain ⟨_, _, _, hh, hmi, hs⟩ := HttpDate.mk?_eq_some hmk
        unfold unixSeconds
        rw [hday, hh, hmi, hs]
        have := Nat.div_add_mod n 86400
        have := Nat.div_add_mod (n % 86400) 3600
        have := Nat.div_add_mod (n % 86400 % 3600) 60
        have : n % 86400 % 3600 % 60 = n % 86400 % 60 := by omega
        omega
      · cases h

/-- The last instant an `HttpDate` names, plus one: `10000-01-01T00:00:00Z`. -/
def unixLimit : Nat := (lastDay - unixEpochDay) * 86400

theorem mk?_some {y : Nat} {m : Month} {d h mi s : Nat} (h1 : y < 10000) (h2 : 0 < d)
    (h3 : d ≤ m.length (isLeapYear y)) (h4 : h < 24) (h5 : mi < 60) (h6 : s ≤ 60) :
    HttpDate.mk? y m d h mi s = some ⟨y, m, d, h, mi, s, h1, h2, h3, h4, h5, h6⟩ :=
  HttpDate.mk?_of_valid h1 h2 h3 h4 h5 h6

/-- **Complete below year 10000: every instant has its date.** -/
theorem httpDateOfUnix_isSome (n : Nat) (hn : n < unixLimit) : (httpDateOfUnix? n).isSome = true := by
  have hD : unixEpochDay + n / 86400 < lastDay := by
    unfold unixLimit at hn; rw [lastDay_eq] at hn ⊢; unfold unixEpochDay at hn ⊢; omega
  obtain ⟨hlo, hhi, hy⟩ := yearOfDay_bounds _ hD
  generalize hYD : yearOfDay (unixEpochDay + n / 86400) = y at hlo hhi hy
  have hlen := daysBeforeYear_succ y
  have hr : unixEpochDay + n / 86400 - daysBeforeYear y < 365 + (if isLeapYear y then 1 else 0) := by
    split <;> simp_all <;> omega
  have hp := monthPlaces_all (isLeapYear y) _ hr
  unfold monthPlaces at hp
  split at hp
  · rename_i m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hciv : civilOfDay (unixEpochDay + n / 86400)
        = some (y, m, unixEpochDay + n / 86400 - daysBeforeYear y - m.daysBefore (isLeapYear y) + 1) := by
      simp [civilOfDay, hYD, hm]
    have hmk := mk?_some (y := y) (m := m)
      (d := unixEpochDay + n / 86400 - daysBeforeYear y - m.daysBefore (isLeapYear y) + 1)
      (h := n % 86400 / 3600) (mi := n % 86400 % 3600 / 60) (s := n % 86400 % 60)
      hy (by omega) (by omega) (by omega) (by omega) (by omega)
    have hday : (⟨y, m, unixEpochDay + n / 86400 - daysBeforeYear y - m.daysBefore (isLeapYear y) + 1,
        n % 86400 / 3600, n % 86400 % 3600 / 60, n % 86400 % 60, hy, by omega, by omega, by omega,
        by omega, by omega⟩ : HttpDate).dayNumber = unixEpochDay + n / 86400 := by
      unfold HttpDate.dayNumber; dsimp only; omega
    unfold httpDateOfUnix?
    dsimp only
    rw [hciv]
    dsimp only
    rw [hmk]
    dsimp only
    split
    · rfl
    · contradiction
  · cases hp

/-! ## The field -/

/-- **The `Date` line for an instant**: its IMF-fixdate, or nothing past year
9999 (§6.6.1: no `Date` from a clock that cannot name the instant). -/
def dateLines (now : Nat) : List (String × String) :=
  match httpDateOfUnix? now with
  | some d => [(dateFieldName, d.toImfFixdate)]
  | none => []

/-- **Is this the `Date` line?** Case-insensitive. -/
def isDateLine (f : String × String) : Bool := f.1.toLower == dateFieldName

/-- A response, dated: the `Date` line first, then its own fields. -/
def WireResponse.datedAt (now : Nat) (w : WireResponse) : WireResponse :=
  { w with fields := dateLines now ++ w.fields }

/-- **What the dispatcher sends for a routed request**: the envelope's
response (`envelopeResponse`), dated at the request's reading of the world's
clock. -/
def routedResponse (t : RequestTime) (res : RouteResult) : WireResponse :=
  (envelopeResponse res).datedAt t.now

/-- **The refusal a stream over budget is sent in place of `w`**: the planned
`503` (`ResponseStream.busyResponse`), carrying `w`'s `Date`. The streamed
response was planned and dated before its budget was asked
(`ResponseStream.respond`); the refusal replaces it at that instant, so it
carries that `Date` — the same reading, not a second one. -/
def WireResponse.busyFor (w : WireResponse) (s : ResponseStream) : WireResponse :=
  { s.busyResponse with fields := w.fields.filter isDateLine ++ s.busyResponse.fields }

end Ndugueo
