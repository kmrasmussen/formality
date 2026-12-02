-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module


public section
@[expose] section
/-
# `Html.Time` — rendering a unix timestamp, because every site needs it and
# Lean 4.33 makes it need `IO`

## WHY THIS IS HERE AND NOT IN THE SITE

Extracted from a site's own view module, where it was three private helpers
next to the page layouts. The boundary test for this package is
"would a second site want it?", and every site that displays anything with a
date wants exactly this: an ISO-8601 string for machines and a relative phrase
for humans.

It is in `formality-html` rather than a general utility package because what it
produces is *display text for a document* — it exists to be handed to `H.txt`
and `H.datetime`. A civil-calendar library for computation belongs elsewhere
and is a bigger project than this.

## THE FRAMEWORK GAP THIS DOCUMENTS

`Std.Time` exists in Lean 4.33, but turning a unix timestamp into a
`PlainDateTime` needs a `TimeZone`, and obtaining one requires reading the
host's zone database — an `IO` action. A pure view cannot do that, and
threading an `IO`-obtained zone through every view (or worse, `unsafeIO`) would
put an effect where there is no effect.

FRAMEWORK GAP: "format a UTC timestamp" should not require `IO`. Lean 4.33
makes it do so, which is why the proleptic-Gregorian walk below is hand-written
rather than delegated. Reported here rather than silently tolerated.

## TIME IS AN EFFECT, SO THE CALLER SUPPLIES `now`

`relativeTime` takes `now` as a parameter rather than reading a clock. This is
the same pattern `formality-crypto`'s `verifyTokenAt` uses and for the same
reason: **a function that reads the clock is not testable**, and a test that
pins `now` to a constant has stable expected strings.

## WHAT IS NOT CLAIMED

`civilFromDays` is UTC-only, proleptic Gregorian, no leap seconds, no locales.
It is correct for the range a web page displays and is directly tested; it is
not a calendar library and does not pretend to be. It is total: both walks
carry a stated termination measure, so nothing here is an `opaque` the kernel
must trust.
-/

namespace Html
namespace Time

/-- Days in each month of a non-leap year. -/
def monthLengths : Array Nat := #[31,28,31,30,31,30,31,31,30,31,30,31]

/-- Proleptic Gregorian leap-year rule. -/
def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Month and day-of-month from a day offset `d` into year `y`, starting the
walk at month index `m`. Terminates because `m` climbs toward 12. -/
def monthDay (y m d : Nat) : Nat × Nat :=
  if _h : m < 12 then
    let ml := monthLengths[m]! + (if m == 1 && isLeap y then 1 else 0)
    if d >= ml then monthDay y (m + 1) (d - ml) else (m + 1, d + 1)
  else (12, d + 1)
termination_by 12 - m

/-- A year is at least 365 days long, so the year walk below makes progress. -/
theorem yearLength_pos (y : Nat) : 0 < (if isLeap y then 366 else 365) := by
  split <;> decide

/-- Walk forward from year `y` with `d` days remaining. Terminates because `d`
strictly decreases: each step subtracts a year length, which is positive
(`yearLength_pos`). -/
def yearWalk (y d : Nat) : Nat × Nat × Nat :=
  let len := if isLeap y then 366 else 365
  if _h : d >= len then
    have : 0 < len := yearLength_pos y
    yearWalk (y + 1) (d - len)
  else
    let (mo, da) := monthDay y 0 d
    (y, mo, da)
termination_by d
decreasing_by omega

/-- Civil date `(year, month, day)` from days since the unix epoch. UTC.

Total, with both measures stated: the year walk on the remaining days, the
month walk on `12 - m`. It was `partial` until 2026-09-27, and a `partial def`
compiles to an `opaque` constant the kernel cannot unfold, which put two
entries in this package's trusted base (`civilFromDays.go` and `.goM`) and
tripped the trust ceiling of 0. -/
def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  yearWalk 1970 days

/-- Two digits, zero-padded. -/
def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- ISO-8601 UTC, for the `datetime` attribute machines read.

Takes the timestamp as a `Nat` of seconds since the epoch. Callers holding an
`Int64` convert at the boundary — this module deliberately does not depend on
any particular integer type a database happens to use. -/
def isoUtc (seconds : Nat) : String :=
  let (y, mo, d) := civilFromDays (seconds / 86400)
  let rem := seconds % 86400
  s!"{y}-{pad2 mo}-{pad2 d}T{pad2 (rem / 3600)}:{pad2 (rem % 3600 / 60)}:{pad2 (rem % 60)}Z"

/-- A human relative time ("3 hours ago"), computed against a caller-supplied
`now`. Pure, so it is testable; see the header.

Both arguments are `Int` so a timestamp in the future (clock skew, a row
written by a host running fast) is representable and lands in the "just now"
branch rather than underflowing. -/
def relativeTime (now t : Int) : String :=
  let d := now - t
  if d < 60 then "just now"
  else if d < 3600 then
    let m := d / 60
    if m == 1 then "1 minute ago" else s!"{m} minutes ago"
  else if d < 86400 then
    let h := d / 3600
    if h == 1 then "1 hour ago" else s!"{h} hours ago"
  else
    let dd := d / 86400
    if dd == 1 then "1 day ago" else s!"{dd} days ago"

end Time
end Html
