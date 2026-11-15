-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Sync.Barrier
-- Run-time Lean-free: pinned by `CoreAll`'s `#forbid_runtime_imports` walk
-- (FP-vqdaxvrk), not by `#lean_free_at_runtime` here. That guard's
-- `meta import LeanFree` would put `Lean` in the closure of every legacy
-- (non-`module`) importer, which holds its imports at every phase, so
-- that importer's initializer would call `lean_initialize()`
-- (formality-core/NOTES.md, "A legacy root is never slim").

/-!
# `Check.Race` — a race forced, not hoped for

## The defect this replaces

Four suites in this tree carry a **positive control** for a race: the naive
code (look up, then write, as two statements) is run by several threads at
once and asserted to break its invariant, so that the fixed code's passing
means something (CLAUDE.md: *a check you have never seen fail is not yet a
check*). Each of them widened the gap between lookup and write with a sleep
(`IO.sleep 60`, `IO.sleep 50`) and *hoped* the scheduler would put every
lookup inside every other thread's gap. Under load it does not: on 2026-11-11
formality-oauth-as's `asrace` issued five to eight tokens where it expected
"more than one", and one gate run saw a single token and failed
(run-1794401993-3244043). A sleep makes the losing schedule probable; it does
not make it the schedule.

## The contract

`forced n act` runs `n` copies of `act` on dedicated threads, released together
by a starting barrier (`concurrently`). Each copy is handed a **window**, an
`IO Unit` it runs at the point where the naive code is exposed — after its
lookup, before its write. The window is a `Rendezvous`: a thread that enters it
waits until all `n` have entered.

* **`together = true`** means every thread entered the window and every one of
  them saw all `n` arrive before leaving it: so *everything each thread did
  before its window happened before anything any thread did after its window*.
  That is the forced interleaving, and it is a fact of the run, not a
  likelihood. A control asserting an exact count on `together` asserts the
  count of that one schedule.
* **`together = false`** means **did not race** (`didNotRace`): some thread
  never reached the window, or reached it only after another thread's patience
  ran out. The commonest cause is the very defect a fix introduces — a lookup
  and write inside one transaction hold a lock across the window, so a second
  thread cannot get in. Such code must make the control FAIL, with that
  message, rather than hang the gate; so the rendezvous has a patience
  (default 10 s) and never waits forever.

A broken rendezvous stays broken (`threading.Barrier`'s broken state): once one
thread's patience runs out, every later arrival returns at once, so a
serializing implementation costs one patience, not one per thread.

The patience is no schedule assumption for an implementation that lets every
thread in: its threads need only be scheduled at all within it, and nothing
blocks them.

## How a control uses it

Three checks, never fewer:

1. **The positive control.** The naive code under `forced`: `together`, and the
   exact count that schedule produces (eight redemptions of one code issue
   eight tokens — not "more than one", which a half-raced run also satisfies).
2. **Its counter.** The same harness, the same schedule, the same lookup and
   window, with only the write fixed: `together`, and the single-success
   count. Without it the harness could be a machine that always reports a
   race.
3. **The real concurrency check**, uncontrolled: the shipped code under
   `concurrently` alone. It is a stress test, not a schedule; its invariant
   must hold under every schedule, so it must not be forced into one.

## Not provable

That a real scheduler, SQLite's locks and a connection mutex produce a given
interleaving is not a Lean statement; nor is the timing of the patience. What
this module gives is an observable witness (`together`) that the interleaving
the control claims is the one that ran, and a bounded failure when it did not.

Requires only `Std.Sync`, as everything in formality-core must (NOTES.md,
"The rule"). Not imported by `Check`: a suite with no race does not pay for it.
-/

public section

namespace Check.Race

/-- Run `n` copies of `act` on dedicated threads, released together: each waits
at a starting barrier, so none has finished before the last has begun. Nothing
runs before the barrier, so every thread reaches it; this is the starting gun,
not a schedule. The results are in index order; the first exception is
rethrown. -/
def concurrently {α : Type} (n : Nat) (act : Nat → IO α) : IO (Array α) := do
  let start ← Std.Barrier.new n
  let tasks ← (List.range n).mapM fun i =>
    IO.asTask (prio := .dedicated) do
      let _ ← start.wait
      act i
  tasks.toArray.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- A meeting point for `size` threads that gives up after `patienceMs`.

`Std.Barrier` would force the schedule too, but it waits forever, and the code
it guards may be code that cannot let every thread in. See the module
docstring for the contract. -/
structure Rendezvous where
  size : Nat
  patienceMs : Nat
  arrived : IO.Ref Nat
  broken : IO.Ref Bool

/-- The default patience: generous, because it is spent only by a run that
does not race, and a run that does pays nothing for it. -/
def defaultPatienceMs : Nat := 10000

def Rendezvous.new (size : Nat) (patienceMs : Nat := defaultPatienceMs) : IO Rendezvous :=
  return ⟨size, patienceMs, ← IO.mkRef 0, ← IO.mkRef false⟩

/-- Arrive, and wait until all `size` have (`true`) or the rendezvous breaks
(`false`). Broken is checked first: an arrival after the break returns `false`
even if it is the `size`-th, because the threads that gave up have already
left the window, and `true` must mean that none had. -/
def Rendezvous.arrive (r : Rendezvous) : IO Bool := do
  r.arrived.modify (· + 1)
  let deadline := (← IO.monoMsNow) + r.patienceMs
  repeat
    if ← r.broken.get then return false
    if (← r.arrived.get) ≥ r.size then return true
    if (← IO.monoMsNow) ≥ deadline then
      r.broken.set true
      return false
    IO.sleep 1
  return false

/-- What a forced race saw: each thread's result, in index order, and whether
every thread was in its window at once — the schedule the control claims. -/
structure Forced (α : Type) where
  results : Array α
  together : Bool

/-- How many results satisfy `p`. -/
def Forced.count {α : Type} (f : Forced α) (p : α → Bool) : Nat :=
  (f.results.filter p).size

/-- The words a failed rendezvous is reported with, in every suite: a control
that prints them did not test what it claims, whatever its count says. -/
def didNotRace : String := "did not race"

/-- A control's detail line: `outcome` (what the run produced), prefixed with
`didNotRace` and the reason when the schedule was not the forced one. -/
def Forced.detail {α : Type} (f : Forced α) (outcome : String) : String :=
  if f.together then outcome
  else s!"{didNotRace}: the {f.results.size} threads never all reached the window together ({outcome})"

/-- `n` copies of `act` under the forced schedule. Copy `i` is called as
`act i window`, and runs `window` once, between its lookup and its write.
Running it again is a no-op; never running it (an early return, an exception
before it) leaves the rendezvous short, and the run reports `together = false`
after one patience. -/
def forced {α : Type} (n : Nat) (act : Nat → IO Unit → IO α)
    (patienceMs : Nat := defaultPatienceMs) : IO (Forced α) := do
  let r ← Rendezvous.new n patienceMs
  let rs ← concurrently n fun i => do
    let entered ← IO.mkRef false
    let inside ← IO.mkRef false
    let window : IO Unit := do
      unless ← entered.get do
        entered.set true
        inside.set (← r.arrive)
    let a ← act i window
    return (a, ← inside.get)
  return ⟨rs.map (·.1), rs.all (·.2)⟩

end Check.Race
