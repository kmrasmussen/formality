-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check.Outcome
public import Check.Scratch
public import Check.Reads
-- Run-time Lean-free: pinned by `CoreAll`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()`: a legacy root is never slim.

/-!
# `Check` — the shared test harness

A test suite here is a `lake exe` that counts passes and failures — and the
checks it did not run, with their reasons — and exits non-zero on a failure.
Every package of the project once wrote its own; this is that thing, once. A
test harness is an ordinary Lean library used by ordinary test modules: a
package requires formality-core and imports `Check`.

The *gate* decides whether a run passed, from the counts alone (`Check.judge`:
exit 0, no failures, no skips, and a count at or above the suite's declared
floor — `Check.Outcome`). The harness's exit code is a courtesy to a person
running the suite by hand; it is not a second rule.

## What it is built from

Two of the harnesses it replaced were genuinely good and had different
strengths; this is the union, not a lowest common denominator.

* `selfCheck` — a negative control that runs deliberately-failing assertions
  and confirms the harness *noticed*.
* `checkRejectedAt`, which exists because of a real defect: a web framework's
  test asserted "CR/LF in a cookie is rejected" with an input that was
  actually rejected for containing a space. The test passed for the wrong
  reason and would have kept passing with the CRLF check deleted. Asserting
  *rejection* is not enough; assert **why**.
* The `quietRef` trick (the negative control's deliberate failures must not
  print, or the log teaches readers to ignore FAIL lines), and `checkBytes`
  with truncated hex diffing (a differing 4 MiB blob must not print 8 MiB of
  hex).

Failure messages are collected as strings rather than only counted, because a
count tells you a suite is broken and a message tells you where.

## What is deliberately NOT here

No test *discovery*, no `#[test]` attribute, no parallel runner. Every suite in
this tree is a hand-written `main` that calls suites in a chosen order, and
several depend on that order (fixtures built by an earlier suite). A framework
that reorders them would break them for no gain.
-/

public section

namespace Check

/-- Passes counted; failures kept with their messages. -/
structure State where
  passed : Nat := 0
  failed : Array String := #[]
  /-- Checks the suite did NOT run, and said so (`skip`). Kept as messages for
  the same reason failures are: the count says the suite is not a pass, the
  message says which check and why. -/
  skipped : Array String := #[]
deriving Inhabited

def State.add (a b : State) : State :=
  { passed := a.passed + b.passed, failed := a.failed ++ b.failed
    skipped := a.skipped ++ b.skipped }

abbrev CheckM := StateRefT State IO

/-- Set while the negative control runs, so its DELIBERATE failures do not
print and train the reader to ignore FAIL lines. -/
initialize quietRef : IO.Ref Bool ← IO.mkRef false

private def say (s : String) : IO Unit := do
  if !(← quietRef.get) then IO.println s

def pass (name : String) : CheckM Unit := do
  modify fun s => { s with passed := s.passed + 1 }
  say s!"  ok   {name}"

def failWith (name detail : String) : CheckM Unit := do
  modify fun s => { s with failed := s.failed.push (if detail.isEmpty then name else s!"{name}: {detail}") }
  say s!"  FAIL {name}"
  if !detail.isEmpty then say s!"       {detail}"

/-- Assert a boolean. -/
def check (name : String) (cond : Bool) (detail : String := "") : CheckM Unit :=
  if cond then pass name else failWith name detail

/-- Assert equality, reporting both sides — a bare `false` is not a bug report. -/
def checkEq {α} [BEq α] [ToString α] (name : String) (actual expected : α) : CheckM Unit :=
  if actual == expected then pass name
  else failWith name s!"expected {expected}, got {actual}"

/-- **A check this suite did NOT run**, with the reason. `why` is required:
"skipped" with no cause is the line the 2026-10-16 log carried and nobody could act
on. The reported count carries it, and the gate refuses a suite that skipped
anything (`Check.judge`, `.skippedChecks`): a suite that could not run a check
has not established what it claims, and a green run that hides that is the
defect the skip count exists to make unstateable.

A suite that skips a check on a machine that cannot run it does not have a
weaker version available to it — it has to build what the check needs, or be
red. That is deliberate, and it is why `skip` is not a quiet variant of
`check true`. -/
def skip (name why : String) : CheckM Unit := do
  modify fun s => { s with skipped := s.skipped.push (if why.isEmpty then name else s!"{name}: {why}") }
  say s!"  SKIP {name}"
  if !why.isEmpty then say s!"       {why}"

/-- Equality on a type with `Repr` but no `ToString`.

Most structured values in this tree derive `Repr` and not `ToString` — `Repr`
is what `deriving` gives you for free and what `#eval` prints. Without this,
asserting on one means either writing a `ToString` instance nobody else needs
or falling back to `check` with a bare `Bool`, which reports "FAIL" and no
values. A count tells you a suite is broken; a message tells you where. -/
def checkEqRepr {α} [BEq α] [Repr α] (name : String) (actual expected : α) : CheckM Unit :=
  if actual == expected then pass name
  else failWith name s!"expected {reprStr expected}, got {reprStr actual}"

/-- Byte-exact comparison, reported as hex, truncated so a large blob does not
flood the log. -/
def checkBytes (name : String) (actual expected : ByteArray) : CheckM Unit :=
  if actual == expected then pass name
  else
    let hex (b : ByteArray) : String :=
      String.join (b.toList.map fun x =>
        let s := String.ofList (Nat.toDigits 16 x.toNat)
        if s.length == 1 then "0" ++ s else s)
    let shorten (b : ByteArray) : String :=
      if b.size ≤ 64 then hex b else s!"{hex (b.extract 0 64)}... ({b.size} bytes)"
    failWith name s!"expected {shorten expected}, got {shorten actual}"

def checkAccepted {ε α} (name : String) (r : Except ε α) : CheckM Unit :=
  check s!"{name} (should be accepted)" (match r with | .ok _ => true | .error _ => false)

/-- Assert rejection. **Prefer `checkRejectedFor`.** Bare rejection is the
assertion most easily satisfied for the wrong reason; see the header. -/
def checkRejected {ε α} (name : String) (r : Except ε α) : CheckM Unit :=
  check s!"{name} (should be rejected)" (match r with | .error _ => true | .ok _ => false)

/-- Rejected, **and for the reason we meant**. `p` inspects the error value;
pass a predicate that distinguishes the intended cause from every other way the
input could be refused. -/
def checkRejectedFor {ε α} [ToString ε] (name : String) (r : Except ε α) (p : ε → Bool) : CheckM Unit :=
  match r with
  | .ok _ => failWith name "should have been rejected, was accepted"
  | .error e =>
    if p e then pass name
    else failWith name
      s!"rejected, but for the wrong reason ({e}) — this test may be passing vacuously"

/-- Rejected at the expected byte offset. The `WebTest.lean:97` antidote. -/
def checkRejectedAt {ε α} (name : String) (r : Except ε α) (posOf : ε → Nat) (expected : Nat) : CheckM Unit :=
  match r with
  | .ok _ => failWith name "should have been rejected, was accepted"
  | .error e =>
    let p := posOf e
    if p == expected then pass name
    else failWith name s!"rejected at byte {p}, expected rejection at byte {expected} — may be passing for the wrong reason"

/-! ## The negative control -/

/-- Run assertions that MUST fail and confirm the harness noticed. If this
fails, every other result in the run is void, so `run` treats it as fatal. -/
def selfCheck : IO (Except String Unit) := do
  quietRef.set true
  let (_, st) ← (do
    check "control" false
    checkEq "control" 1 2
    checkRejected "control" (Except.ok "x" : Except String String)
    checkAccepted "control" (Except.error "x" : Except String String)
    checkRejectedFor "control" (Except.error "a" : Except String String) (fun e => e == "b")
    checkRejectedAt "control" (Except.error 5 : Except Nat Unit) id 9
    checkBytes "control" (ByteArray.mk #[1]) (ByteArray.mk #[2])
    checkEqRepr "control" (some 1) (some 2)
    -- The skip channel, too: a `skip` that recorded nothing would let a suite
    -- report a green run over checks it did not make.
    skip "control" "the negative control"
    ).run {}
  quietRef.set false
  if st.failed.size == 8 && st.passed == 0 && st.skipped.size == 1 then
    return .ok ()
  else
    return .error s!"HARNESS BROKEN: 8 deliberately-failing assertions produced \
      {st.failed.size} failures and {st.passed} passes, and one deliberate skip produced \
      {st.skipped.size} recorded. Every result in this run is meaningless."

/-! ## Runners -/

/-- Run one suite, returning its state so a `main` can sum several. -/
def suite (name : String) (body : CheckM Unit) : IO State := do
  IO.println s!"-- {name}"
  let (_, st) ← body.run {}
  return st

/-! ## Reporting to the gate

The count is handed to the gate as a typed `Outcome` (see `Check.Outcome` for
why a file and not the log). It is written **once per process**: the file is
opened `writeNew`, so a second report — a `main` that reports twice, or a child
process that inherited `FL_SUITE_RESULT` and reported first — fails loudly
instead of one count silently replacing the other. Suites that have their own
assertion layer hand their counts to `reportCounts`, so that every suite in the
tree reaches the gate through this one function. -/

/-- Write `o` to `path`, which must not exist yet. `none` on success; `some why` when the gate asked and could not be
told — which the caller turns into a non-zero exit, because the gate will
refuse a silent suite anyway and the reason belongs in this log. -/
def tellGateAt (path : System.FilePath) (o : Outcome) : IO (Option String) := do
  try
    let h ← IO.FS.Handle.mk path .writeNew
    h.putStr o.print
    h.flush
    return none
  catch e =>
    return some s!"could not write the suite result to {path}: {e}. \
If the file already exists, this suite REPORTED TWICE (two `Check.report` calls, \
or a child process that inherited {Outcome.envVar}); one count would have \
replaced the other, so neither is believed."

/-- `tellGateAt` the path in `FL_SUITE_RESULT`, if the gate set it. -/
def tellGate (o : Outcome) : IO (Option String) := do
  match ← IO.getEnv Outcome.envVar with
  | none => return none
  | some "" => return none
  | some path => tellGateAt path o

/-- Report counts from a suite's own assertion layer, print the total in the
same format as `report`, and produce the exit code. `failures` are printed if
given; a harness that already printed each FAIL line passes none.

`skipped` is a **count of checks the suite did not run** (a suite with no
`Check.skip` notion may pass its own; `Check.Outcome.skipped` defaults to 0).
It does not change the exit code: a suite that skipped is a suite that did not
run everything it declares, and the *gate* refuses that (`Check.judge`),
exactly as it does a reported failure with exit 0. The count is what speaks;
the exit code is not a second rule. -/
def reportCounts (label : String) (passed failed : Nat) (failures : Array String := #[])
    (skipped : Nat := 0) : IO UInt32 := do
  let code : UInt32 ←
    if failed == 0 then
      if skipped == 0 then
        IO.println s!"\n{label}: {passed} passed, 0 failed"
        pure 0
      else
        IO.eprintln s!"\n{label}: {passed} passed, 0 failed, {skipped} SKIPPED — \
the gate REFUSES a suite that skips"
        pure 0
    else
      IO.eprintln s!"\n{label}: {passed} passed, {failed} FAILED"
      for f in failures do IO.eprintln s!"  FAIL: {f}"
      pure 1
  match ← tellGate { passed, failed, skipped } with
  | none => return code
  | some why =>
    IO.eprintln s!"{label}: {why}"
    return max code 3

/-- Report a total and produce the process exit code. -/
def report (label : String) (st : State) : IO UInt32 :=
  reportCounts label st.passed st.failed.size st.failed st.skipped.size

/-- The whole entry point: negative-control the harness, run the suites, exit
with the right code. This is what a package's `test/Test.lean` `main` becomes. -/
def main (label : String) (suites : List (String × CheckM Unit)) : IO UInt32 := do
  match ← selfCheck with
  | .error m => IO.eprintln m; return 2
  | .ok () => IO.println s!"harness negative control: ok"
  let mut total : State := {}
  for (n, body) in suites do
    total := total.add (← suite n body)
  report label total

end Check
