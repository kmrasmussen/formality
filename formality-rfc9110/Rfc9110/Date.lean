-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec

public section

/-!
# RFC 9110 §5.6.7 — HTTP-date, as a typed value

```
HTTP-date    = IMF-fixdate / obs-date
IMF-fixdate  = day-name "," SP date1 SP time-of-day SP GMT
obs-date     = rfc850-date / asctime-date
rfc850-date  = day-name-l "," SP date2 SP time-of-day SP GMT
asctime-date = day-name SP date3 SP time-of-day SP year
```

The three rules RFC 9110 §5.6.7 binds, and where each is carried:

* **rfc9110-5.6.7-1**, "A recipient that parses a timestamp value in an HTTP
  field MUST accept all three HTTP-date formats": `HttpDate.parse` (and
  `parseUnrefined`) tries IMF-fixdate, rfc850-date and asctime-date; the RFC's
  own three spellings of one instant parse to one value
  (`rfc9110_examples_agree`).
* **rfc9110-5.6.7-2**, "the sender MUST generate those timestamps in the
  IMF-fixdate format": `HttpDate.toImfFixdate` is the only printer — there is
  no function that writes an obsolete form — and it inverts the IMF parser
  both ways (`parseImf_print`, `print_parseImf`: print∘parse = id on every
  IMF-fixdate the parser accepts).
* **rfc9110-5.6.7-4**, a two-digit rfc850 year that "appears to be more than
  50 years in the future" is "the most recent year in the past that had the
  same last two digits": `windowYear`, characterised by three theorems — it
  has the received last two digits (`windowYear_mod`), it is not more than 50
  years in the future (`windowYear_not_far`), and it is the *latest* such year
  (`windowYear_latest`). Where the rule fires, "the latest year with those
  digits that is not more than 50 years ahead" is exactly "the most recent
  year in the past with those digits"; where it does not fire the RFC leaves
  the century open, and the window chooses the nearest one.

## The value is an instant, not a string

`HttpDate` holds a calendar date and a time of day, each field bounded by its
own proof — a day the month has, an hour below 24, a second at most 60 (the
grammar's `second = 2DIGIT` admits the leap second). The day of the week is
**not stored**: it is a function of the date (`HttpDate.weekday`), so a value
whose weekday disagrees with its date has no inhabitant, and the printer
cannot write one.

## Two readings: the RFC's, and the consistent default

RFC 9110 §5.6.7 gives an HTTP-date a day-name and does not ask a recipient to
check it against the date. That exact reading is `HttpDate.Unrefined` (the
instant, **the day-name kept as data**) read by `HttpDate.parseUnrefined`: the
three formats, the 50-year rule for a two-digit year, nothing else.
`parseUnrefined_iff` says it is the RFC's relation (`ReadsAs`: the
IMF-fixdate, rfc850-date and asctime-date spellings of a value, the year as the
rule reads it).

**The idiomatic reading is the consistent one** (Kasper, 2026-11-19: "make
strictness the idiomatic way of using"): `HttpDate` stores no day-name — it
computes one — and `HttpDate.parse` (and `parseImf`) read a date only when the
day-name written is that computed weekday. The unrefined reading is the named,
explicit opt-out. `parse_iff` states the default as the RFC's relation narrowed
to the consistent spellings, `parse_refines` that it invents nothing (every date
`parse` reads, `parseUnrefined` reads as the same instant).

## Strict, and the places that is stricter than the grammar

Strict everywhere (decided 2026-11-09). Nothing here trims, folds case, or
recovers: `HTTP-date` is case-sensitive (§5.6.7), every SP is one SP, every
field has its exact width. Two refusals go beyond the ABNF, declared here as
declared strengthenings (stricter than the RFC, each stated with the reason
and the theorem that pins it):

1. **A date the calendar does not have is refused** (`31 Feb`, `00 Jan`,
   hour `24`) — in *both* readings, because `HttpDate` has no inhabitant for
   one. The grammar's `day = 2DIGIT` admits `99`; RFC 9110 defines HTTP-date as
   "an instance of Coordinated Universal Time", and `99 Jan` is not one. Two
   readers that normalise an impossible date differently (roll over to March,
   clamp to the 28th) read one field as two instants — the parser differential
   this strictness exists to deny.
2. **In the default reading, a day-name that is not the date's weekday is
   refused.** Not in `parseUnrefined`. The RFC permits such a date; refusing it
   costs a *conforming* peer, and that cost is visible: it is the difference
   between the two names, and a differential finding is the case that
   made it so (an rfc850-date whose day-name is right for another permitted
   century). What it buys: the day-name is redundant, so two readers that
   disagree on whether to check it read one field differently, and a day-name
   that contradicts the date is the signature of a mis-parsed or forged date.
   It is also what makes print∘parse the identity.

Every string either reading accepts is an HTTP-date of the grammar
(`parseUnrefined_iff`); the default only narrows it (`parse_refines`).
`parseImf_print` shows the accepted IMF strings are exactly the printer's
outputs. The only printer the stack *sends* is `toImfFixdate`
(rfc9110-5.6.7-2); `Unrefined.rfc850Chars`/`asctimeChars` state the grammar for
`ReadsAs` and are never sent.

## Totality

Every function here is structurally recursive or not recursive at all — no
`partial`, no fuel, no `panic!`, no array index without a proof — so the
parser returns `some` or `none` on every input by definition.
-/

namespace Rfc9110

/-- A day of the week, Monday first. -/
inductive Weekday where
  | mon | tue | wed | thu | fri | sat | sun
deriving @[expose] DecidableEq, Repr, Inhabited
-- `@[expose]` on the derived equality: a function of the type, so exposing
-- it hides nothing; clients decide equations of these values by evaluation.

/-- A month of the Gregorian calendar. -/
inductive Month where
  | jan | feb | mar | apr | may | jun | jul | aug | sep | oct | nov | dec
deriving @[expose] DecidableEq, Repr, Inhabited
-- `@[expose]` on the derived equality: a function of the type, so exposing
-- it hides nothing; clients decide equations of these values by evaluation.

namespace Weekday

/-- `@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant
and its laws are stated in; its body is its meaning. -/
@[expose] def all : List Weekday := [.mon, .tue, .wed, .thu, .fri, .sat, .sun]

/-- `day-name`: the three-letter, case-sensitive name.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def short : Weekday → List Char
  | .mon => ['M', 'o', 'n'] | .tue => ['T', 'u', 'e'] | .wed => ['W', 'e', 'd']
  | .thu => ['T', 'h', 'u'] | .fri => ['F', 'r', 'i'] | .sat => ['S', 'a', 't']
  | .sun => ['S', 'u', 'n']

/-- `day-name-l`: the full name, the rfc850-date form.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def long : Weekday → List Char
  | .mon => "Monday".toList | .tue => "Tuesday".toList
  | .wed => "Wednesday".toList | .thu => "Thursday".toList
  | .fri => "Friday".toList | .sat => "Saturday".toList
  | .sun => "Sunday".toList

/-- The weekday `n` days after a Monday.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def ofIndex (n : Nat) : Weekday :=
  match n % 7 with
  | 0 => .mon | 1 => .tue | 2 => .wed | 3 => .thu | 4 => .fri | 5 => .sat | _ => .sun

end Weekday

namespace Month

/-- `@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant
and its laws are stated in; its body is its meaning. -/
@[expose] def all : List Month := [.jan, .feb, .mar, .apr, .may, .jun, .jul, .aug, .sep, .oct, .nov, .dec]

/-- `month`: the three-letter, case-sensitive name.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def short : Month → List Char
  | .jan => ['J', 'a', 'n'] | .feb => ['F', 'e', 'b'] | .mar => ['M', 'a', 'r']
  | .apr => ['A', 'p', 'r'] | .may => ['M', 'a', 'y'] | .jun => ['J', 'u', 'n']
  | .jul => ['J', 'u', 'l'] | .aug => ['A', 'u', 'g'] | .sep => ['S', 'e', 'p']
  | .oct => ['O', 'c', 't'] | .nov => ['N', 'o', 'v'] | .dec => ['D', 'e', 'c']

/-- The month's number, 1 to 12.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def num : Month → Nat
  | .jan => 1 | .feb => 2 | .mar => 3 | .apr => 4 | .may => 5 | .jun => 6
  | .jul => 7 | .aug => 8 | .sep => 9 | .oct => 10 | .nov => 11 | .dec => 12

theorem num_le (m : Month) : m.num ≤ 12 := by cases m <;> decide

/-- Days in the month, in a leap year or not.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def length (leap : Bool) : Month → Nat
  | .jan => 31 | .feb => if leap then 29 else 28 | .mar => 31 | .apr => 30
  | .may => 31 | .jun => 30 | .jul => 31 | .aug => 31 | .sep => 30
  | .oct => 31 | .nov => 30 | .dec => 31

/-- Days of the year before the month begins.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def daysBefore (leap : Bool) : Month → Nat
  | .jan => 0 | .feb => 31
  | m => (if leap then 1 else 0) + match m with
    | .mar => 59 | .apr => 90 | .may => 120 | .jun => 151 | .jul => 181
    | .aug => 212 | .sep => 243 | .oct => 273 | .nov => 304 | _ => 334

theorem length_le (leap : Bool) (m : Month) : m.length leap ≤ 31 := by
  cases m <;> cases leap <;> decide

end Month

/-- The Gregorian leap-year rule (proleptic, so year `0000` is a leap year).
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def isLeapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days from `0000-01-01` to the first day of year `y`: the leap years among
`0 … y-1` are `⌈y/4⌉ - ⌈y/100⌉ + ⌈y/400⌉`.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def daysBeforeYear (y : Nat) : Nat := 365 * y + (y + 3) / 4 - (y + 99) / 100 + (y + 399) / 400

/-- **An HTTP-date**: an instant of UTC to the second, years `0000`–`9999`.
Each field carries its bound, so an impossible date has no inhabitant; the
weekday is computed (`weekday`), never stored. -/
structure HttpDate where
  year   : Nat
  month  : Month
  day    : Nat
  hour   : Nat
  minute : Nat
  second : Nat
  year_lt   : year < 10000
  day_pos   : 0 < day
  day_le    : day ≤ month.length (isLeapYear year)
  hour_lt   : hour < 24
  minute_lt : minute < 60
  second_le : second ≤ 60
deriving @[expose] DecidableEq
-- `@[expose]` on the derived equality: a function of the type, so exposing
-- it hides nothing; clients decide equations of these values by evaluation.

namespace HttpDate

/-- Validate six numbers into an `HttpDate`. -/
def mk? (y : Nat) (m : Month) (d h mi s : Nat) : Option HttpDate :=
  if h1 : y < 10000 then
    if h2 : 0 < d then
      if h3 : d ≤ m.length (isLeapYear y) then
        if h4 : h < 24 then
          if h5 : mi < 60 then
            if h6 : s ≤ 60 then some ⟨y, m, d, h, mi, s, h1, h2, h3, h4, h5, h6⟩
            else none
          else none
        else none
      else none
    else none
  else none

theorem mk?_self (d : HttpDate) : mk? d.year d.month d.day d.hour d.minute d.second = some d := by
  simp [mk?, d.year_lt, d.day_pos, d.day_le, d.hour_lt, d.minute_lt, d.second_le]

/-- **`mk?` admits every valid date**, as itself: the smart constructor refuses
only what the invariant refuses. -/
theorem mk?_of_valid {y : Nat} {m : Month} {d h mi s : Nat} (h1 : y < 10000) (h2 : 0 < d)
    (h3 : d ≤ m.length (isLeapYear y)) (h4 : h < 24) (h5 : mi < 60) (h6 : s ≤ 60) :
    mk? y m d h mi s = some ⟨y, m, d, h, mi, s, h1, h2, h3, h4, h5, h6⟩ := by
  simp [mk?, h1, h2, h3, h4, h5, h6]

theorem mk?_eq_some {y : Nat} {m : Month} {d h mi s : Nat} {r : HttpDate}
    (e : mk? y m d h mi s = some r) :
    r.year = y ∧ r.month = m ∧ r.day = d ∧ r.hour = h ∧ r.minute = mi ∧ r.second = s := by
  unfold mk? at e
  repeat' split at e
  all_goals first | (cases e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) | cases e

/-- Days since `0000-01-01`.
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def dayNumber (d : HttpDate) : Nat :=
  daysBeforeYear d.year + d.month.daysBefore (isLeapYear d.year) + (d.day - 1)

/-- The day of the week the date falls on (`0000-01-01` was a Saturday,
proleptic Gregorian; calibrated by the RFC's own example, `Sun, 06 Nov 1994`,
`weekday_rfc9110_example`).
`@[expose]`d: the Gregorian calendar's table, which `HttpDate`'s invariant and
its laws are stated in; its body is its meaning. -/
@[expose] def weekday (d : HttpDate) : Weekday := Weekday.ofIndex (d.dayNumber + 5)

end HttpDate

/-- Order on instants given as six numbers: lexicographic in year, month, day,
hour, minute, second (each field below its multiplier). -/
def instantKey (y m d h mi s : Nat) : Nat :=
  ((((y * 13 + m) * 32 + d) * 24 + h) * 60 + mi) * 61 + s

/-! ## Reading characters

The parsers read a `List Char` and return what remains, so each one's
round-trip lemma is a fact about a prefix, and the whole format's is their
concatenation. -/

namespace DateText

/-- Exactly the character `c`. -/
def lit (c : Char) : List Char → Option (List Char)
  | x :: r => if x = c then some r else none
  | [] => none

/-- Exactly the characters `cs`, in order. -/
def lits : List Char → List Char → Option (List Char)
  | [], l => some l
  | c :: cs, l => (lit c l).bind (lits cs)

/-- One `DIGIT`, as its value. -/
def digit : List Char → Option (Nat × List Char)
  | x :: r => if 48 ≤ x.toNat ∧ x.toNat ≤ 57 then some (x.toNat - 48, r) else none
  | [] => none

/-- The character of a digit value.
`@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def digitChar (n : Nat) : Char := Char.ofNat (48 + n)

/-- `2DIGIT`. -/
def two (l : List Char) : Option (Nat × List Char) :=
  (digit l).bind fun (a, r) => (digit r).bind fun (b, r') => some (10 * a + b, r')

/-- `4DIGIT`. -/
def four (l : List Char) : Option (Nat × List Char) :=
  (two l).bind fun (a, r) => (two r).bind fun (b, r') => some (100 * a + b, r')

/-- The first of `xs` whose `name` is a prefix of the input. -/
def pick {α : Type} (name : α → List Char) : List α → List Char → Option (α × List Char)
  | [], _ => none
  | x :: xs, l => match lits (name x) l with
    | some r => some (x, r)
    | none => pick name xs l

/-- `@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def render2 (n : Nat) : List Char := [digitChar (n / 10 % 10), digitChar (n % 10)]

/-- `@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def render4 (n : Nat) : List Char :=
  [digitChar (n / 1000 % 10), digitChar (n / 100 % 10), digitChar (n / 10 % 10), digitChar (n % 10)]

theorem lit_eq_some {c : Char} {l r : List Char} (h : lit c l = some r) : l = c :: r := by
  cases l with
  | nil => cases h
  | cons x t =>
    simp only [lit] at h
    split at h
    · next hx => cases h; rw [hx]
    · cases h

theorem lits_eq_some : ∀ {cs l r : List Char}, lits cs l = some r → l = cs ++ r
  | [], _, _, h => by simp only [lits, Option.some.injEq] at h; subst h; rfl
  | c :: cs, l, r, h => by
    simp only [lits, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, hr⟩ := h
    rw [lit_eq_some hm, lits_eq_some hr]; rfl

theorem lits_append (cs r : List Char) : lits cs (cs ++ r) = some r := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [lits, lit, ih]

theorem lit_cons (c : Char) (r : List Char) : lit c (c :: r) = some r := by simp [lit]

theorem lit_singleton_append (c : Char) (r : List Char) : lit c ([c] ++ r) = some r := lit_cons c r

theorem lits_self (cs : List Char) : lits cs cs = some [] := by
  simpa using lits_append cs []

theorem digit_eq_some {l r : List Char} {n : Nat} (h : digit l = some (n, r)) :
    n < 10 ∧ l = digitChar n :: r := by
  cases l with
  | nil => cases h
  | cons x t =>
    simp only [digit] at h
    split at h
    · next hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp only [digitChar, show 48 + (x.toNat - 48) = x.toNat by omega, Char.ofNat_toNat]
    · cases h

theorem digitChar_toNat : ∀ {n : Nat}, n < 10 → (digitChar n).toNat = 48 + n
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  | _ + 10, h => absurd h (by omega)

theorem digit_digitChar {n : Nat} (h : n < 10) (r : List Char) :
    digit (digitChar n :: r) = some (n, r) := by
  simp only [digit, digitChar_toNat h]
  rw [ite_eq_left (by omega)]
  simp

theorem two_eq_some {l r : List Char} {n : Nat} (h : two l = some (n, r)) :
    n < 100 ∧ l = render2 n ++ r := by
  simp only [two, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, r1⟩, h1, ⟨b, r2⟩, h2, h3⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨ha, rfl⟩ := digit_eq_some h1
  obtain ⟨hb, rfl⟩ := digit_eq_some h2
  refine ⟨by omega, ?_⟩
  simp only [render2, List.cons_append, List.nil_append]
  rw [show (10 * a + b) / 10 % 10 = a by omega, show (10 * a + b) % 10 = b by omega]

theorem two_render2 {n : Nat} (h : n < 100) (r : List Char) : two (render2 n ++ r) = some (n, r) := by
  simp only [two, render2, List.cons_append, List.nil_append,
    digit_digitChar (Nat.mod_lt _ (by decide) : n / 10 % 10 < 10),
    digit_digitChar (Nat.mod_lt _ (by decide) : n % 10 < 10), Option.bind_some]
  congr 2; omega

theorem four_eq_some {l r : List Char} {n : Nat} (h : four l = some (n, r)) :
    n < 10000 ∧ l = render4 n ++ r := by
  simp only [four, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, r1⟩, h1, ⟨b, r2⟩, h2, h3⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨ha, rfl⟩ := two_eq_some h1
  obtain ⟨hb, rfl⟩ := two_eq_some h2
  refine ⟨by omega, ?_⟩
  simp only [render2, render4, List.cons_append, List.nil_append]
  rw [show (100 * a + b) / 1000 % 10 = a / 10 % 10 by omega,
      show (100 * a + b) / 100 % 10 = a % 10 by omega,
      show (100 * a + b) / 10 % 10 = b / 10 % 10 by omega,
      show (100 * a + b) % 10 = b % 10 by omega]

theorem four_render4 {n : Nat} (h : n < 10000) (r : List Char) : four (render4 n ++ r) = some (n, r) := by
  have e : render4 n ++ r = render2 (n / 100) ++ (render2 (n % 100) ++ r) := by
    simp only [render2, render4, List.cons_append, List.nil_append]
    rw [show n / 100 / 10 % 10 = n / 1000 % 10 by omega, show n / 100 % 10 = n / 100 % 10 by rfl,
        show n % 100 / 10 % 10 = n / 10 % 10 by omega, show n % 100 % 10 = n % 10 by omega]
  rw [e]
  simp only [four, two_render2 (show n / 100 < 100 by omega), Option.bind_some,
    two_render2 (show n % 100 < 100 by omega)]
  congr 2; omega

theorem four_render4' {n : Nat} (h : n < 10000) : four (render4 n) = some (n, []) := by
  simpa using four_render4 h []

theorem pick_eq_some {α : Type} {name : α → List Char} :
    ∀ {xs : List α} {l r : List Char} {x : α}, pick name xs l = some (x, r) → l = name x ++ r
  | [], _, _, _, h => by cases h
  | y :: ys, l, r, x, h => by
    simp only [pick] at h
    split at h
    · next r' hr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact lits_eq_some hr
    · exact pick_eq_some h

end DateText

open DateText

namespace HttpDate

/-- `time-of-day = hour ":" minute ":" second`, each `2DIGIT`. -/
def timeOfDay (l : List Char) : Option ((Nat × Nat × Nat) × List Char) :=
  (two l).bind fun (h, l) => (lit ':' l).bind fun l =>
  (two l).bind fun (mi, l) => (lit ':' l).bind fun l =>
  (two l).bind fun (s, l) => some ((h, mi, s), l)

/-- `@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def renderTime (h mi s : Nat) : List Char :=
  render2 h ++ [':'] ++ render2 mi ++ [':'] ++ render2 s

theorem timeOfDay_eq_some {l r : List Char} {h mi s : Nat}
    (e : timeOfDay l = some ((h, mi, s), r)) :
    h < 100 ∧ mi < 100 ∧ s < 100 ∧ l = renderTime h mi s ++ r := by
  simp only [timeOfDay, Option.bind_eq_some_iff] at e
  obtain ⟨⟨h', l1⟩, e1, l2, e2, ⟨mi', l3⟩, e3, l4, e4, ⟨s', l5⟩, e5, e6⟩ := e
  dsimp only at e2 e4 e6
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e6
  obtain ⟨hh, rfl⟩ := two_eq_some e1
  obtain ⟨hm, rfl⟩ := two_eq_some e3
  obtain ⟨hs, rfl⟩ := two_eq_some e5
  rw [lit_eq_some e2, lit_eq_some e4]
  exact ⟨hh, hm, hs, by simp [renderTime]⟩

theorem timeOfDay_render {h mi s : Nat} (hh : h < 100) (hm : mi < 100) (hs : s < 100)
    (r : List Char) : timeOfDay (renderTime h mi s ++ r) = some ((h, mi, s), r) := by
  simp only [renderTime, List.append_assoc, timeOfDay, two_render2 hh, Option.bind_some,
    lit_singleton_append, two_render2 hm, two_render2 hs]

/-! ## IMF-fixdate: the one form we generate -/

/-- `IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT`, as characters.
The only printer: no function here writes an obsolete form (rfc9110-5.6.7-2).
`@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def imfChars (d : HttpDate) : List Char :=
  d.weekday.short ++ ([',', ' '] ++ (render2 d.day ++ ([' '] ++ (d.month.short ++ ([' '] ++
    (render4 d.year ++ ([' '] ++ (renderTime d.hour d.minute d.second ++ [' ', 'G', 'M', 'T']))))))))

/-- The IMF-fixdate of the instant, e.g. `Sun, 06 Nov 1994 08:49:37 GMT`.
`@[expose]`d: the IMF-fixdate spelling (RFC 9110 §5.6.7's `IMF-fixdate`
production): the bytes a date is sent as are the interface, and clients reason
about them (which characters a `Date` field carries). Reading one back is
`imf`, hidden, through `imf_imfChars`. -/
@[expose] def toImfFixdate (d : HttpDate) : String := String.ofList d.imfChars

instance : ToString HttpDate := ⟨toImfFixdate⟩

/-! ## Two readings of an HTTP-date

RFC 9110 §5.6.7 gives an HTTP-date a day-name and asks a recipient for nothing
about it: the day-name is redundant data, and the recipient is not told to
check it against the date. That reading is `Unrefined`: the instant **and the
day-name as data**. `HttpDate` — the idiomatic type, which stores no day-name
because it computes one — is the *consistent* reading: the dates whose
day-name is their weekday. `HttpDate.parse` (the obvious name) is the
consistent reader; `HttpDate.parseUnrefined` is the named, explicit opt-out.
`Unrefined.consistent?` is the one step between them. -/

/-- **An HTTP-date exactly as RFC 9110 §5.6.7 reads it**: an instant, and the
day-name the sender wrote, kept as data and not checked against the instant.
`dayName` need not be `date.weekday`; `HttpDate.parseUnrefined` returns what the
RFC's grammar and its 50-year rule say, nothing more. Use it only where a
recipient must accept what conforming-but-sloppy peers send; the default
(`HttpDate.parse`) refuses a date whose day-name disagrees. -/
structure Unrefined where
  date    : HttpDate
  dayName : Weekday
deriving @[expose] DecidableEq
-- `@[expose]` on the derived equality: a function of the type, so exposing
-- it hides nothing; clients decide equations of these values by evaluation.

/-- A consistent date, read as the RFC reads it: its own weekday as day-name. -/
def toUnrefined (d : HttpDate) : Unrefined := ⟨d, d.weekday⟩

namespace Unrefined

/-- **The strengthening, in one place**: keep the date when the day-name is its
weekday, refuse it otherwise. -/
def consistent? (u : Unrefined) : Option HttpDate :=
  if u.dayName = u.date.weekday then some u.date else none

theorem consistent?_toUnrefined (d : HttpDate) : consistent? d.toUnrefined = some d := by
  simp [consistent?, toUnrefined]

theorem consistent?_eq_some {u : Unrefined} {d : HttpDate} (h : consistent? u = some d) :
    u = d.toUnrefined := by
  obtain ⟨date, w⟩ := u
  simp only [consistent?] at h
  split at h
  · next hw => cases h; simp only [toUnrefined, hw]
  · cases h

end Unrefined

/-- Read an IMF-fixdate, RFC-wise: the whole input, one SP per SP, the day-name
read as data (`Unrefined`). -/
def imfUnrefined (l : List Char) : Option Unrefined :=
  (pick Weekday.short Weekday.all l).bind fun (w, l) =>
  (lits [',', ' '] l).bind fun l =>
  (two l).bind fun (day, l) =>
  (lit ' ' l).bind fun l =>
  (pick Month.short Month.all l).bind fun (mo, l) =>
  (lit ' ' l).bind fun l =>
  (four l).bind fun (y, l) =>
  (lit ' ' l).bind fun l =>
  (timeOfDay l).bind fun ((h, mi, s), l) =>
  (lits [' ', 'G', 'M', 'T'] l).bind fun l =>
  if l = [] then (mk? y mo day h mi s).map fun d => ⟨d, w⟩
  else none

/-- Read an IMF-fixdate, consistent: the day-name is the date's weekday. -/
def imf (l : List Char) : Option HttpDate := (imfUnrefined l).bind Unrefined.consistent?

/-- Read an IMF-fixdate from a field value (consistent). -/
def parseImf (s : String) : Option HttpDate := imf s.toList

/-- The IMF-fixdate characters of an `Unrefined`: `imfChars` with the day-name
the sender wrote rather than the computed weekday. -/
def Unrefined.imfChars (u : Unrefined) : List Char :=
  u.dayName.short ++ ([',', ' '] ++ (render2 u.date.day ++ ([' '] ++ (u.date.month.short ++ ([' '] ++
    (render4 u.date.year ++ ([' '] ++ (renderTime u.date.hour u.date.minute u.date.second ++
      [' ', 'G', 'M', 'T']))))))))

theorem imfChars_toUnrefined (d : HttpDate) : d.toUnrefined.imfChars = d.imfChars := by
  simp [Unrefined.imfChars, imfChars, toUnrefined]

theorem pick_short_weekday (w : Weekday) (r : List Char) :
    pick Weekday.short Weekday.all (w.short ++ r) = some (w, r) := by
  cases w <;> rfl

theorem pick_short_month (m : Month) (r : List Char) :
    pick Month.short Month.all (m.short ++ r) = some (m, r) := by
  cases m <;> rfl

/-- **print∘parse = id, unrefined**: every string the unrefined IMF reader
accepts is exactly the characters of the value it read. -/
theorem imfUnrefined_print {l : List Char} {u : Unrefined} (h : imfUnrefined l = some u) :
    u.imfChars = l := by
  simp only [imfUnrefined, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w, l1⟩, e1, l2, e2, ⟨day, l3⟩, e3, l4, e4, ⟨mo, l5⟩, e5, l6, e6, ⟨y, l7⟩, e7, l8, e8,
    ⟨⟨hh, mi, s⟩, l9⟩, e9, l10, e10, h⟩ := h
  dsimp only at e2 e4 e6 e8 e10
  split at h
  · next hnil =>
    subst hnil
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨d', hd', rfl⟩ := h
    obtain ⟨ry, rmo, rday, rh, rmi, rs⟩ := mk?_eq_some hd'
    rw [pick_eq_some e1, lits_eq_some e2, (two_eq_some e3).2, lit_eq_some e4, pick_eq_some e5,
      lit_eq_some e6, (four_eq_some e7).2, lit_eq_some e8, (timeOfDay_eq_some e9).2.2.2,
      lits_eq_some e10]
    simp only [Unrefined.imfChars, ry, rmo, rday, rh, rmi, rs, List.append_nil]
    simp
  · cases h

/-- **parse∘print = id, unrefined**: any date with any day-name, printed in
IMF-fixdate, reads back as itself. -/
theorem imfUnrefined_imfChars (u : Unrefined) : imfUnrefined u.imfChars = some u := by
  have hd : u.date.day < 100 := by
    have := u.date.day_le; have := Month.length_le (isLeapYear u.date.year) u.date.month; omega
  have hh : u.date.hour < 100 := by have := u.date.hour_lt; omega
  have hm : u.date.minute < 100 := by have := u.date.minute_lt; omega
  have hs : u.date.second < 100 := by have := u.date.second_le; omega
  obtain ⟨d, w⟩ := u
  simp only [imfUnrefined, Unrefined.imfChars, pick_short_weekday, Option.bind_some, lits_append,
    two_render2 hd, lit_singleton_append, pick_short_month, four_render4 d.year_lt,
    timeOfDay_render hh hm hs, lits_self, ↓reduceIte, mk?_self, Option.map_some]

/-- **print∘parse = id**: every string the IMF parser accepts is exactly the
printer's output for the value it read. So the accepted language is the
printer's image — no second spelling of an instant gets through. -/
theorem imf_print {l : List Char} {d : HttpDate} (h : imf l = some d) : d.imfChars = l := by
  simp only [imf, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hc⟩ := h
  rw [← imfUnrefined_print hu, Unrefined.consistent?_eq_some hc, imfChars_toUnrefined]

/-- print∘parse = id on strings. -/
theorem parseImf_print {s : String} {d : HttpDate} (h : parseImf s = some d) :
    d.toImfFixdate = s := by
  unfold toImfFixdate; rw [imf_print h]; exact String.ofList_toList

/-- **parse∘print = id**: every instant's IMF-fixdate reads back as it. -/
theorem imf_imfChars (d : HttpDate) : imf d.imfChars = some d := by
  rw [← imfChars_toUnrefined, imf, imfUnrefined_imfChars]
  exact Unrefined.consistent?_toUnrefined d

theorem print_parseImf (d : HttpDate) : parseImf d.toImfFixdate = some d := by
  simp only [parseImf, toImfFixdate, String.toList_ofList, imf_imfChars]


/-! ## The obsolete forms: accepted, never generated (rfc9110-5.6.7-1) -/

/-- **The two-digit year, rfc9110-5.6.7-4**: the latest year whose last two
digits are `yy` and whose instant (`month day h:mi:s` of it) is not more than
50 years after `now`. -/
def windowYear (now : HttpDate) (yy m d h mi s : Nat) : Nat :=
  let lim := instantKey (now.year + 50) now.month.num now.day now.hour now.minute now.second
  let c := now.year / 100 * 100 + yy
  if instantKey (c + 100) m d h mi s ≤ lim then c + 100
  else if instantKey c m d h mi s ≤ lim then c
  else c - 100

/-- The window year has the received last two digits. -/
theorem windowYear_mod (now : HttpDate) {yy : Nat} (hyy : yy < 100) (h100 : 100 ≤ now.year)
    (m d h mi s : Nat) : windowYear now yy m d h mi s % 100 = yy := by
  unfold windowYear; simp only
  split
  · omega
  · split <;> omega

/-- Bounds on the other fields, which `instantKey` needs to be lexicographic. -/
structure KeyBounded (m d h mi s : Nat) : Prop where
  m_lt : m < 13
  d_lt : d < 32
  h_lt : h < 24
  mi_lt : mi < 60
  s_lt : s < 61

theorem instantKey_lt_of_year_lt {y y' m d h mi s m' d' h' mi' s' : Nat}
    (hb : KeyBounded m d h mi s) (hy : y < y') :
    instantKey y m d h mi s < instantKey y' m' d' h' mi' s' := by
  have := hb.m_lt; have := hb.d_lt; have := hb.h_lt; have := hb.mi_lt; have := hb.s_lt
  unfold instantKey
  have : y * 13 + m < y' * 13 := by omega
  have : (y * 13 + m) * 32 + d < y' * 13 * 32 := by omega
  have : ((y * 13 + m) * 32 + d) * 24 + h < y' * 13 * 32 * 24 := by omega
  have : (((y * 13 + m) * 32 + d) * 24 + h) * 60 + mi < y' * 13 * 32 * 24 * 60 := by omega
  have : ((((y * 13 + m) * 32 + d) * 24 + h) * 60 + mi) * 61 + s < y' * 13 * 32 * 24 * 60 * 61 := by
    omega
  have : y' * 13 * 32 * 24 * 60 * 61 ≤ ((((y' * 13 + m') * 32 + d') * 24 + h') * 60 + mi') * 61 + s' := by
    have h1 : y' * 13 ≤ y' * 13 + m' := Nat.le_add_right _ _
    have h2 := Nat.mul_le_mul_right 32 h1
    have h3 := Nat.mul_le_mul_right 24 (Nat.le_trans h2 (Nat.le_add_right _ d'))
    have h4 := Nat.mul_le_mul_right 60 (Nat.le_trans h3 (Nat.le_add_right _ h'))
    have h5 := Nat.mul_le_mul_right 61 (Nat.le_trans h4 (Nat.le_add_right _ mi'))
    exact Nat.le_trans h5 (Nat.le_add_right _ s')
  omega

theorem instantKey_mono_year {y y' m d h mi s : Nat} (hb : KeyBounded m d h mi s) (hy : y ≤ y') :
    instantKey y m d h mi s ≤ instantKey y' m d h mi s := by
  rcases Nat.lt_or_eq_of_le hy with hlt | rfl
  · exact Nat.le_of_lt (instantKey_lt_of_year_lt hb hlt)
  · exact Nat.le_refl _

/-- **Not more than 50 years in the future**: the window year's instant is at
most `now` plus 50 years. -/
theorem windowYear_not_far (now : HttpDate) {yy m d h mi s : Nat} (hyy : yy < 100)
    (hb : KeyBounded m d h mi s) (h100 : 100 ≤ now.year) :
    instantKey (windowYear now yy m d h mi s) m d h mi s
      ≤ instantKey (now.year + 50) now.month.num now.day now.hour now.minute now.second := by
  unfold windowYear; simp only
  split
  · assumption
  · split
    · assumption
    · exact Nat.le_of_lt (instantKey_lt_of_year_lt hb (by omega))

/-- **The latest such year**: any later year with the same last two digits is
more than 50 years in the future. Together with `windowYear_mod` and
`windowYear_not_far` this is the whole rule: where the received year "appears
to be more than 50 years in the future", the result is "the most recent year
in the past that had the same last two digits". -/
theorem windowYear_latest (now : HttpDate) {yy m d h mi s : Nat} (hyy : yy < 100)
    (hb : KeyBounded m d h mi s) (h100 : 100 ≤ now.year) {y' : Nat} (hy' : y' % 100 = yy)
    (hlt : windowYear now yy m d h mi s < y') :
    instantKey (now.year + 50) now.month.num now.day now.hour now.minute now.second
      < instantKey y' m d h mi s := by
  have hnb : KeyBounded now.month.num now.day now.hour now.minute now.second :=
    ⟨by have := Month.num_le now.month; omega,
     by have := now.day_le; have := Month.length_le (isLeapYear now.year) now.month; omega,
     now.hour_lt, now.minute_lt, by have := now.second_le; omega⟩
  have hmod := windowYear_mod now hyy h100 m d h mi s
  revert hlt hmod
  unfold windowYear; simp only
  split
  · intro hlt _
    exact instantKey_lt_of_year_lt hnb (by omega)
  · next hfar =>
    split
    · intro hlt _
      have : now.year / 100 * 100 + yy + 100 ≤ y' := by omega
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hfar) (instantKey_mono_year hb this)
    · next hfar2 =>
      intro hlt _
      have : now.year / 100 * 100 + yy ≤ y' := by omega
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hfar2) (instantKey_mono_year hb this)

/-- `rfc850-date = day-name-l "," SP date2 SP time-of-day SP GMT`,
`date2 = day "-" month "-" 2DIGIT`. The year is resolved against `now`
(`windowYear`); `now` is a parameter, so the rule is a function of its input
and testable, not of a clock read inside. The day-name is read as data. -/
def rfc850Unrefined (now : HttpDate) (l : List Char) : Option Unrefined :=
  (pick Weekday.long Weekday.all l).bind fun (w, l) =>
  (lits [',', ' '] l).bind fun l =>
  (two l).bind fun (day, l) =>
  (lit '-' l).bind fun l =>
  (pick Month.short Month.all l).bind fun (mo, l) =>
  (lit '-' l).bind fun l =>
  (two l).bind fun (yy, l) =>
  (lit ' ' l).bind fun l =>
  (timeOfDay l).bind fun ((h, mi, s), l) =>
  (lits [' ', 'G', 'M', 'T'] l).bind fun l =>
  if l = [] then
    (mk? (windowYear now yy mo.num day h mi s) mo day h mi s).map fun d => ⟨d, w⟩
  else none

/-- `date3`'s day: `2DIGIT / ( SP DIGIT )`, with what remains. -/
def date3Day (l : List Char) : Option (Nat × List Char) :=
  match lit ' ' l with
  | some l' => digit l'
  | none => two l

/-- `asctime-date = day-name SP date3 SP time-of-day SP year`,
`date3 = month SP ( 2DIGIT / ( SP DIGIT ) )`. The day-name is read as data. -/
def asctimeUnrefined (l : List Char) : Option Unrefined :=
  (pick Weekday.short Weekday.all l).bind fun (w, l) =>
  (lit ' ' l).bind fun l =>
  (pick Month.short Month.all l).bind fun (mo, l) =>
  (lit ' ' l).bind fun l =>
  (date3Day l).bind fun (day, l) =>
  (lit ' ' l).bind fun l =>
  (timeOfDay l).bind fun ((h, mi, s), l) =>
  (lit ' ' l).bind fun l =>
  (four l).bind fun (y, l) =>
  if l = [] then (mk? y mo day h mi s).map fun d => ⟨d, w⟩
  else none

/-- **An HTTP-date in any of its three forms, as RFC 9110 §5.6.7 reads it**
(rfc9110-5.6.7-1): the day-name is data. `now` resolves an rfc850-date's
two-digit year (rfc9110-5.6.7-4) and is used for nothing else. This is the
**explicit opt-out** from the consistency default (`parse`): reach for it only
where a recipient must accept a conforming peer's date whose day-name is wrong
or whose century the day-name would have settled. -/
def parseUnrefined (now : HttpDate) (s : String) : Option Unrefined :=
  match imfUnrefined s.toList with
  | some u => some u
  | none => match rfc850Unrefined now s.toList with
    | some u => some u
    | none => asctimeUnrefined s.toList

/-- Read an rfc850-date, consistent. -/
def rfc850 (now : HttpDate) (l : List Char) : Option HttpDate :=
  (rfc850Unrefined now l).bind Unrefined.consistent?

/-- Read an asctime-date, consistent. -/
def asctime (l : List Char) : Option HttpDate := (asctimeUnrefined l).bind Unrefined.consistent?

/-- **An HTTP-date, in any of its three forms** (rfc9110-5.6.7-1) — **the
default, consistent reading**: what `parseUnrefined` reads, kept only when the
day-name is the date's weekday (`Unrefined.consistent?`). The idiomatic way to
read an HTTP-date; see "Strict, and the places that is stricter than the
grammar" in the module header for the declared strengthening. -/
def parse (now : HttpDate) (s : String) : Option HttpDate :=
  (parseUnrefined now s).bind Unrefined.consistent?

/-- An IMF-fixdate is read by `parse` as by `parseImf`, whatever `now` is. -/
theorem parse_imf (now : HttpDate) {s : String} {d : HttpDate} (h : parseImf s = some d) :
    parse now s = some d := by
  simp only [parseImf, imf, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hc⟩ := h
  simp only [parse, parseUnrefined, hu, Option.bind_some, hc]

/-! ## What the RFC permits, as a relation

The readers above are procedures. Here is the same reading as a **relation
between the characters and the value**, written from the grammar and the
50-year rule (not from the readers), and the theorem that the reader is that
relation. -/

/-- A day-name-l, the rfc850 spelling of the instant, as characters. Stated for
the grammar; **never sent** — `toImfFixdate` stays the only printer whose
output the stack writes (rfc9110-5.6.7-2). -/
def Unrefined.rfc850Chars (u : Unrefined) : List Char :=
  u.dayName.long ++ ([',', ' '] ++ (render2 u.date.day ++ (['-'] ++ (u.date.month.short ++
    (['-'] ++ (render2 (u.date.year % 100) ++ ([' '] ++ (renderTime u.date.hour u.date.minute
      u.date.second ++ [' ', 'G', 'M', 'T']))))))))

/-- `date3`'s day field `f` spells the day `n`: `2DIGIT / ( SP DIGIT )`. -/
def IsDate3Day (n : Nat) (f : List Char) : Prop :=
  f = render2 n ∨ (n < 10 ∧ f = [' ', digitChar n])

/-- An asctime-date with day field `f`, as characters. Grammar only, never sent. -/
def Unrefined.asctimeChars (u : Unrefined) (f : List Char) : List Char :=
  u.dayName.short ++ ([' '] ++ (u.date.month.short ++ ([' '] ++ (f ++ ([' '] ++
    (renderTime u.date.hour u.date.minute u.date.second ++ ([' '] ++ render4 u.date.year)))))))

/-- **The years RFC 9110 §5.6.7 permits for a two-digit year**: those with the
received last two digits that are not "more than 50 years in the future". -/
def RfcPermits (now : HttpDate) (yy m d h mi s y : Nat) : Prop :=
  y % 100 = yy ∧
  instantKey y m d h mi s
    ≤ instantKey (now.year + 50) now.month.num now.day now.hour now.minute now.second

/-- **The year this package reads**: the latest permitted one. Where the RFC's
rule fires ("more than 50 years in the future" ⇒ "the most recent year in the
past with the same last two digits") this is exactly that year; where it does
not, the RFC leaves the century open and this is the chosen one — a choice
*within* the RFC's permission, not a refusal of anything it permits. -/
def IsRfcYear (now : HttpDate) (yy m d h mi s y : Nat) : Prop :=
  RfcPermits now yy m d h mi s y ∧
  ∀ y', RfcPermits now yy m d h mi s y' → y' ≤ y

/-- **The relation**: `l` is an HTTP-date spelling of `u` — IMF-fixdate,
rfc850-date (year as the 50-year rule reads it) or asctime-date. -/
def ReadsAs (now : HttpDate) (l : List Char) (u : Unrefined) : Prop :=
  l = u.imfChars ∨
  (l = u.rfc850Chars ∧
    IsRfcYear now (u.date.year % 100) u.date.month.num u.date.day u.date.hour u.date.minute
      u.date.second u.date.year) ∨
  ∃ f, IsDate3Day u.date.day f ∧ l = u.asctimeChars f

theorem keyBounded_of_date (d : HttpDate) :
    KeyBounded d.month.num d.day d.hour d.minute d.second :=
  ⟨by have := Month.num_le d.month; omega,
   by have := d.day_le; have := Month.length_le (isLeapYear d.year) d.month; omega,
   d.hour_lt, d.minute_lt, by have := d.second_le; omega⟩

/-- `windowYear` is the permitted, latest year: `IsRfcYear`. -/
theorem windowYear_isRfcYear (now : HttpDate) {yy m d h mi s : Nat} (hyy : yy < 100)
    (hb : KeyBounded m d h mi s) (h100 : 100 ≤ now.year) :
    IsRfcYear now yy m d h mi s (windowYear now yy m d h mi s) := by
  refine ⟨⟨windowYear_mod now hyy h100 m d h mi s, windowYear_not_far now hyy hb h100⟩, ?_⟩
  intro y' hp
  obtain ⟨hmod, hfar⟩ := hp
  refine Nat.le_of_not_lt fun hlt => ?_
  have := windowYear_latest now hyy hb h100 (y' := y') (by omega) hlt
  omega

/-- The year is determined: any `IsRfcYear` year is `windowYear`. -/
theorem isRfcYear_eq_windowYear {now : HttpDate} {yy m d hr mi s y : Nat} (hyy : yy < 100)
    (hb : KeyBounded m d hr mi s) (h100 : 100 ≤ now.year)
    (hy : IsRfcYear now yy m d hr mi s y) : y = windowYear now yy m d hr mi s := by
  have hw := windowYear_isRfcYear now hyy hb h100
  have h1 := hy.2 _ hw.1
  have h2 := hw.2 _ hy.1
  omega

theorem pick_long_weekday (w : Weekday) (r : List Char) :
    pick Weekday.long Weekday.all (w.long ++ r) = some (w, r) := by
  cases w <;> simp [pick, Weekday.long, Weekday.all, lits, lit]

theorem digitChar_ne_space {n : Nat} (h : n < 10) {r : List Char} :
    lit ' ' (digitChar n :: r) = none := by
  have := digitChar_toNat h
  have hs : (' ' : Char).toNat = 32 := rfl
  simp only [lit]
  rw [ite_eq_right_iff]
  intro e
  rw [e] at this
  omega

theorem date3Day_of {n : Nat} {f r : List Char} (hf : IsDate3Day n f) (hn : n < 100) :
    date3Day (f ++ r) = some (n, r) := by
  rcases hf with rfl | ⟨hn10, rfl⟩
  · have h10 : n / 10 % 10 < 10 := Nat.mod_lt _ (by decide)
    have h1 : n % 10 < 10 := Nat.mod_lt _ (by decide)
    have := two_render2 hn r
    simp only [render2, List.cons_append, List.nil_append] at this ⊢
    simp only [date3Day, digitChar_ne_space h10]
    exact this
  · simp only [date3Day, List.cons_append, List.nil_append, lit_cons]
    exact digit_digitChar hn10 r

theorem date3Day_eq_some {l r : List Char} {n : Nat} (h : date3Day l = some (n, r)) :
    n < 100 ∧ ∃ f, IsDate3Day n f ∧ l = f ++ r := by
  simp only [date3Day] at h
  split at h
  · next l' hl =>
    obtain ⟨hn, rfl⟩ := digit_eq_some h
    refine ⟨by omega, [' ', digitChar n], Or.inr ⟨hn, rfl⟩, ?_⟩
    rw [lit_eq_some hl]; rfl
  · obtain ⟨hn, rfl⟩ := two_eq_some h
    exact ⟨hn, _, Or.inl rfl, rfl⟩

theorem rfc850Unrefined_sound {now : HttpDate} (h100 : 100 ≤ now.year) {l : List Char}
    {u : Unrefined} (h : rfc850Unrefined now l = some u) :
    l = u.rfc850Chars ∧
    IsRfcYear now (u.date.year % 100) u.date.month.num u.date.day u.date.hour u.date.minute
      u.date.second u.date.year := by
  simp only [rfc850Unrefined, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w, l1⟩, e1, l2, e2, ⟨day, l3⟩, e3, l4, e4, ⟨mo, l5⟩, e5, l6, e6, ⟨yy, l7⟩, e7, l8, e8,
    ⟨⟨hh, mi, s⟩, l9⟩, e9, l10, e10, h⟩ := h
  dsimp only at e2 e4 e6 e8 e10
  split at h
  · next hnil =>
    subst hnil
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨d', hd', rfl⟩ := h
    obtain ⟨ry, rmo, rday, rh, rmi, rs⟩ := mk?_eq_some hd'
    have hyy := (two_eq_some e7).1
    have hmod : d'.year % 100 = yy := by
      rw [ry]; exact windowYear_mod now hyy h100 _ _ _ _ _
    have hb := keyBounded_of_date d'
    rw [rmo, rday, rh, rmi, rs] at hb
    refine ⟨?_, ?_⟩
    · rw [pick_eq_some e1, lits_eq_some e2, (two_eq_some e3).2, lit_eq_some e4, pick_eq_some e5,
        lit_eq_some e6, (two_eq_some e7).2, lit_eq_some e8, (timeOfDay_eq_some e9).2.2.2,
        lits_eq_some e10]
      simp only [Unrefined.rfc850Chars, rmo, rday, rh, rmi, rs, hmod, List.append_nil]
      simp
    · dsimp only
      rw [hmod, rmo, rday, rh, rmi, rs, ry]
      exact windowYear_isRfcYear now hyy hb h100
  · cases h

theorem rfc850Unrefined_complete {now : HttpDate} (h100 : 100 ≤ now.year) {u : Unrefined}
    (hy : IsRfcYear now (u.date.year % 100) u.date.month.num u.date.day u.date.hour
      u.date.minute u.date.second u.date.year) :
    rfc850Unrefined now u.rfc850Chars = some u := by
  obtain ⟨d, w⟩ := u
  dsimp only at hy
  have hd : d.day < 100 := by
    have := d.day_le; have := Month.length_le (isLeapYear d.year) d.month; omega
  have hh : d.hour < 100 := by have := d.hour_lt; omega
  have hm : d.minute < 100 := by have := d.minute_lt; omega
  have hs : d.second < 100 := by have := d.second_le; omega
  have hy100 : d.year % 100 < 100 := Nat.mod_lt _ (by decide)
  have hyw := isRfcYear_eq_windowYear hy100 (keyBounded_of_date d) h100 hy
  simp only [rfc850Unrefined, Unrefined.rfc850Chars, pick_long_weekday, Option.bind_some,
    lits_append, two_render2 hd, lit_singleton_append, pick_short_month, two_render2 hy100,
    timeOfDay_render hh hm hs, lits_self, ↓reduceIte]
  rw [← hyw, mk?_self, Option.map_some]

theorem asctimeUnrefined_sound {l : List Char} {u : Unrefined} (h : asctimeUnrefined l = some u) :
    ∃ f, IsDate3Day u.date.day f ∧ l = u.asctimeChars f := by
  simp only [asctimeUnrefined, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w, l1⟩, e1, l2, e2, ⟨mo, l3⟩, e3, l4, e4, ⟨day, l5⟩, e5, l6, e6,
    ⟨⟨hh, mi, s⟩, l7⟩, e7, l8, e8, ⟨y, l9⟩, e9, h⟩ := h
  dsimp only at e2 e4 e6 e8
  split at h
  · next hnil =>
    subst hnil
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨d', hd', rfl⟩ := h
    obtain ⟨ry, rmo, rday, rh, rmi, rs⟩ := mk?_eq_some hd'
    obtain ⟨_, f, hf, hl⟩ := date3Day_eq_some e5
    refine ⟨f, by dsimp only; rw [rday]; exact hf, ?_⟩
    rw [pick_eq_some e1, lit_eq_some e2, pick_eq_some e3, lit_eq_some e4, hl, lit_eq_some e6,
      (timeOfDay_eq_some e7).2.2.2, lit_eq_some e8, (four_eq_some e9).2]
    simp only [Unrefined.asctimeChars, ry, rmo, rh, rmi, rs, List.append_nil]
    simp
  · cases h

theorem asctimeUnrefined_asctimeChars {u : Unrefined} {f : List Char}
    (hf : IsDate3Day u.date.day f) : asctimeUnrefined (u.asctimeChars f) = some u := by
  obtain ⟨d, w⟩ := u
  dsimp only at hf
  have hd : d.day < 100 := by
    have := d.day_le; have := Month.length_le (isLeapYear d.year) d.month; omega
  have hh : d.hour < 100 := by have := d.hour_lt; omega
  have hm : d.minute < 100 := by have := d.minute_lt; omega
  have hs : d.second < 100 := by have := d.second_le; omega
  simp only [asctimeUnrefined, Unrefined.asctimeChars, pick_short_weekday, Option.bind_some,
    lit_singleton_append, pick_short_month, date3Day_of hf hd, timeOfDay_render hh hm hs,
    four_render4' d.year_lt, ↓reduceIte, mk?_self, Option.map_some]

/-! The three forms are disjoint (a day-name is followed by `,` in an
IMF-fixdate, by `day,` or similar in an rfc850-date, by a space in an
asctime-date), so "try each form in turn" reads a string as the one form it is. -/

theorem imfUnrefined_rfc850Chars (u : Unrefined) : imfUnrefined u.rfc850Chars = none := by
  obtain ⟨d, w⟩ := u
  cases w <;> simp [imfUnrefined, Unrefined.rfc850Chars, Weekday.long, Weekday.short,
    Weekday.all, pick, lits, lit]

theorem imfUnrefined_asctimeChars (u : Unrefined) (f : List Char) :
    imfUnrefined (u.asctimeChars f) = none := by
  obtain ⟨d, w⟩ := u
  cases w <;> simp [imfUnrefined, Unrefined.asctimeChars, Weekday.short,
    Weekday.all, pick, lits, lit]

theorem rfc850Unrefined_asctimeChars (now : HttpDate) (u : Unrefined) (f : List Char) :
    rfc850Unrefined now (u.asctimeChars f) = none := by
  obtain ⟨d, w⟩ := u
  cases w <;> simp [rfc850Unrefined, Unrefined.asctimeChars, Weekday.short, Weekday.long,
    Weekday.all, pick, lits, lit]

/-- **The unrefined reader is the RFC's relation** (rfc9110-5.6.7-1 and -4):
`parseUnrefined` reads `s` as `u` exactly when `s` is an IMF-fixdate,
rfc850-date or asctime-date spelling of `u` — the day-name as the sender wrote
it, the two-digit year as the 50-year rule reads it. (`100 ≤ now.year`: the
window arithmetic is over naturals, so a `now` before the year 100 is outside
what the rule is stated for.) -/
theorem parseUnrefined_iff {now : HttpDate} (h100 : 100 ≤ now.year) {s : String} {u : Unrefined} :
    parseUnrefined now s = some u ↔ ReadsAs now s.toList u := by
  constructor
  · intro h
    simp only [parseUnrefined] at h
    split at h
    · next u' hu => cases h; exact Or.inl (imfUnrefined_print hu).symm
    · split at h
      · next u' hu => cases h; exact Or.inr (Or.inl (rfc850Unrefined_sound h100 hu))
      · exact Or.inr (Or.inr (asctimeUnrefined_sound h))
  · intro h
    rcases h with hl | ⟨hl, hy⟩ | ⟨f, hf, hl⟩
    · simp only [parseUnrefined, hl, imfUnrefined_imfChars]
    · simp only [parseUnrefined, hl, imfUnrefined_rfc850Chars, rfc850Unrefined_complete h100 hy]
    · simp only [parseUnrefined, hl, imfUnrefined_asctimeChars, rfc850Unrefined_asctimeChars,
        asctimeUnrefined_asctimeChars hf]

/-- **The default reading is the unrefined one, narrowed** (the declared
strengthening, as a theorem): `parse` reads a date exactly when the RFC's
reading is that date *with its own weekday as day-name*. -/
theorem parse_iff {now : HttpDate} (h100 : 100 ≤ now.year) {s : String} {d : HttpDate} :
    parse now s = some d ↔ ReadsAs now s.toList d.toUnrefined := by
  rw [← parseUnrefined_iff h100]
  constructor
  · intro h
    simp only [parse, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hc⟩ := h
    rw [Unrefined.consistent?_eq_some hc] at hu
    exact hu
  · intro h
    simp only [parse, h, Option.bind_some, Unrefined.consistent?_toUnrefined]

/-- **A strengthening only narrows**: every date the default reading accepts is
accepted by the unrefined (RFC) reading, as the same instant — the
consistent reading refuses some of the RFC's dates, and invents none. -/
theorem parse_refines {now : HttpDate} {s : String} {d : HttpDate} (h : parse now s = some d) :
    parseUnrefined now s = some d.toUnrefined := by
  simp only [parse, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, hc⟩ := h
  rw [← Unrefined.consistent?_eq_some hc]; exact hu

/-- **What the default refuses, exactly**: a date the RFC reads with a day-name
that is not its weekday. -/
theorem parse_eq_none_of_inconsistent {now : HttpDate} {s : String} {u : Unrefined}
    (h : parseUnrefined now s = some u) (hne : u.dayName ≠ u.date.weekday) :
    parse now s = none := by
  simp [parse, h, Unrefined.consistent?, hne]

/-- A string the default reading accepts, the unrefined reading accepts too,
and conversely when the day-name is the weekday. -/
theorem parse_of_consistent {now : HttpDate} {s : String} {u : Unrefined}
    (h : parseUnrefined now s = some u) (hc : u.dayName = u.date.weekday) :
    parse now s = some u.date := by
  simp [parse, h, Unrefined.consistent?, hc]


/-! ## The RFC's examples -/

/-- A fixed `now` for the examples: `2026-11-09 00:00:00`. -/
def example2026 : HttpDate := ⟨2026, .nov, 9, 0, 0, 0, by decide, by decide, by decide, by decide,
  by decide, by decide⟩

/-- `Sun, 06 Nov 1994 08:49:37 GMT` — the date RFC 9110 §5.6.7 writes in all
three forms. -/
def rfc9110Example : HttpDate := ⟨1994, .nov, 6, 8, 49, 37, by decide, by decide, by decide,
  by decide, by decide, by decide⟩

/-- The weekday calculation agrees with the RFC: 6 November 1994 was a Sunday. -/
theorem weekday_rfc9110_example : rfc9110Example.weekday = .sun := by decide

/-- **rfc9110-5.6.7-1: all three formats are accepted**, and RFC 9110's three
spellings of one instant read as that one instant. -/
theorem rfc9110_examples_agree :
    parse example2026 "Sun, 06 Nov 1994 08:49:37 GMT" = some rfc9110Example ∧
    parse example2026 "Sunday, 06-Nov-94 08:49:37 GMT" = some rfc9110Example ∧
    parse example2026 "Sun Nov  6 08:49:37 1994" = some rfc9110Example := by
  decide +kernel

/-- The printer writes the RFC's preferred form of it. -/
theorem rfc9110_example_printed :
    rfc9110Example.toImfFixdate = "Sun, 06 Nov 1994 08:49:37 GMT" := by decide +kernel

/-- Strict: lower-case `gmt`, a second SP, a wrong weekday (the default
reading; `parseUnrefined` keeps it as data), and a day the month does not have
are each refused. -/
theorem strict_refusals :
    parse example2026 "Sun, 06 Nov 1994 08:49:37 gmt" = none ∧
    parse example2026 "Sun,  06 Nov 1994 08:49:37 GMT" = none ∧
    parse example2026 "Mon, 06 Nov 1994 08:49:37 GMT" = none ∧
    parse example2026 "Thu, 31 Feb 1994 08:49:37 GMT" = none := by
  decide +kernel

/-- The two-digit year on either side of the window, from `2026-11-09`:
`76` is 2076 (not more than 50 years ahead), `80` is 1980 (2080 would be). -/
theorem rfc850_window_examples :
    (parse example2026 "Monday, 02-Nov-76 00:00:00 GMT").map (·.year) = some 2076 ∧
    (parse example2026 "Sunday, 02-Nov-80 00:00:00 GMT").map (·.year) = some 1980 := by
  decide +kernel

/-! ## The differential finding, and the two readings

The farm's `fields` harness found that a reader which checked the day-name
inside the RFC's own reading refused `Thursday, 01-Jan-70 00:00:00 GMT` — the
Unix epoch, 1970-01-01 being a Thursday. Under `now` = 2026-11-09 the RFC reads
`70` as 2070 (44 years ahead: not "more than 50", so the century is open and
the latest permitted is chosen), 2070-01-01 is a Wednesday, and the check
refused a date a conforming sender wrote. RFC 9110 does not ask a recipient to
check the day-name. Two readers now say what each is: `parseUnrefined` is the
RFC, and accepts it; `parse` is the consistent default, and refuses it,
declared. -/

/-- 2070-01-01 00:00:00, a Wednesday. -/
def date2070 : HttpDate := ⟨2070, .jan, 1, 0, 0, 0, by decide, by decide, by decide, by decide,
  by decide, by decide⟩

/-- **F1's exact case.** The epoch as an rfc850-date, from 2026-11-09: the RFC
reading accepts it (as 2070-01-01, day-name Thursday kept as data); the default
refuses it (that day is a Wednesday); the same date with the right day-name is
accepted by both. -/
theorem f1_epoch_vectors :
    parseUnrefined example2026 "Thursday, 01-Jan-70 00:00:00 GMT"
      = some ⟨date2070, .thu⟩ ∧
    parse example2026 "Thursday, 01-Jan-70 00:00:00 GMT" = none ∧
    parse example2026 "Wednesday, 01-Jan-70 00:00:00 GMT" = some date2070 ∧
    parseUnrefined example2026 "Wednesday, 01-Jan-70 00:00:00 GMT"
      = some ⟨date2070, .wed⟩ := by
  decide +kernel

/-- F1's other instance: `Saturday, 06-Nov-15` is right for 1915; the RFC reads
2015 (a Friday), keeps `Saturday` as data; the default refuses. -/
theorem f1_other_century_vectors :
    (parseUnrefined example2026 "Saturday, 06-Nov-15 00:00:00 GMT").map
      (fun u => (u.date.year, u.dayName)) = some (2015, .sat) ∧
    parse example2026 "Saturday, 06-Nov-15 00:00:00 GMT" = none := by
  decide +kernel

/-- The same refusals in the other two forms: a day-name that is not the
weekday is data to the RFC reading and an error to the default one. -/
theorem unrefined_keeps_day_name :
    (parseUnrefined example2026 "Mon, 06 Nov 1994 08:49:37 GMT")
      = some ⟨rfc9110Example, .mon⟩ ∧
    parse example2026 "Mon, 06 Nov 1994 08:49:37 GMT" = none ∧
    (parseUnrefined example2026 "Mon Nov  6 08:49:37 1994")
      = some ⟨rfc9110Example, .mon⟩ ∧
    parse example2026 "Mon Nov  6 08:49:37 1994" = none ∧
    parse example2026 "Sun Nov 06 08:49:37 1994" = some rfc9110Example := by
  decide +kernel

/-- **The pre-2026-11-19 behaviour, offered as a reading of the RFC**: parse
with the consistent reader and call the result what the RFC says. It is F1's
defect: it refuses a date the RFC accepts. -/
def weekdayCheckedAsRfc (now : HttpDate) (s : String) : Option Unrefined :=
  (parse now s).map toUnrefined

/-- The property `parseUnrefined` has and the weekday-checked reader lacks:
**every spelling the RFC's relation holds for is read, as that value**. -/
def ReadsEveryRfcSpelling (p : HttpDate → String → Option Unrefined) : Prop :=
  ∀ now s u, 100 ≤ now.year → ReadsAs now s.toList u → p now s = some u

/-- **F1's regression theorem.** `parseUnrefined` reads every spelling the RFC
permits; the counter — the weekday-checked reader presented as the RFC's —
provably does not (it refuses the epoch). A parser that quietly re-adds the
day-name check to the unrefined reading cannot satisfy this. -/
def unrefinedSpec : Formality.Spec (HttpDate → String → Option Unrefined) where
  prop := ReadsEveryRfcSpelling
  impl := parseUnrefined
  satisfies := fun _ _ _ h100 h => (parseUnrefined_iff h100).2 h
  counter := weekdayCheckedAsRfc
  rejects := fun h => by
    have hr := (parseUnrefined_iff (now := example2026) (by decide)).1
      (show parseUnrefined example2026 "Thursday, 01-Jan-70 00:00:00 GMT"
          = some ⟨date2070, .thu⟩ by decide +kernel)
    have := h example2026 "Thursday, 01-Jan-70 00:00:00 GMT" _ (by decide) hr
    revert this
    decide +kernel

/-- Refuses every RFC spelling whose day-name is not its date's weekday. -/
def RefusesInconsistent (p : HttpDate → String → Option HttpDate) : Prop :=
  ∀ now s u, 100 ≤ now.year → ReadsAs now s.toList u → u.dayName ≠ u.date.weekday →
    p now s = none

/-- The other mistake: ignore the day-name by default (what Go, Python and
browsers do), which makes the lenient reading the idiomatic one. -/
def ignoresDayName (now : HttpDate) (s : String) : Option HttpDate :=
  (parseUnrefined now s).map (·.date)

/-- **The default is consistent.** `parse` refuses every RFC spelling whose
day-name disagrees with its date; the counter — ignoring the day-name — reads
`Mon, 06 Nov 1994 …` as a Sunday's date. -/
def consistentDefaultSpec : Formality.Spec (HttpDate → String → Option HttpDate) where
  prop := RefusesInconsistent
  impl := parse
  satisfies := fun now s u h100 h hne =>
    parse_eq_none_of_inconsistent ((parseUnrefined_iff h100).2 h) hne
  counter := ignoresDayName
  rejects := fun h => by
    have hr := (parseUnrefined_iff (now := example2026) (by decide)).1
      (show parseUnrefined example2026 "Mon, 06 Nov 1994 08:49:37 GMT"
          = some ⟨rfc9110Example, .mon⟩ by decide +kernel)
    have := h example2026 "Mon, 06 Nov 1994 08:49:37 GMT" _ (by decide) hr (by decide)
    revert this
    decide +kernel

end HttpDate

end Rfc9110
