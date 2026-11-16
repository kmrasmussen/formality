-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
import Std.Data.String.ToNat
-- Run-time Lean-free: pinned by `CoreAll`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()`: a legacy root is never slim.

/-!
# `Check.Outcome` — what a suite tells the gate, as a value

"The gate" here is whatever runs a package's suites and decides whether
they passed: a CI job, or the workspace's own checker. It names the result
file; the suite writes it.

## The defect this replaces

Until 2026-10-11 the gate learned what a suite checked by **grepping its log**
for `N passed` or `passed: N`. The suites in this tree printed at least six
formats (`1132 checks passed, 0 failed`, `PASS  <site>: 1461 checks`,
`passed 12, failed 0`, `all checks passed`, `ok`, per-section counts with no
total), so fifteen suites reported `?` — "exited 0, count unknown". Worse, the
gate and its viewer then *passed* them: a suite that checked 1132 things and a
suite that checked nothing were drawn the same green. That is the log format
and its parser agreeing by convention: two facts that merely happen to match.

Now a suite **writes its result as a value**, once, from `Check.report`, and
the gate **reads the same value** with the same function. There is no text to
scrape and no second definition of the format.

## The channel: a file the gate names

The gate sets `FL_SUITE_RESULT` (`envVar`) to a fresh path before it runs each
suite; `Check.report` writes `Outcome.print` there; the gate reads it back with
`Reported.read`. Three reasons it is a per-suite file and not an event the
harness appends to an event stream (`$FL_EVENTS`):

1. **Identity.** The harness does not know which package or executable it is;
   the gate does. A file the gate named for one `(pkg, exe)` attaches the
   result to its suite by construction, rather than by adjacency in a stream.
2. **The gate needs the count without a watcher.** Whether a suite passed is
   the gate's verdict, not the viewer's, and it must not depend on `FL_EVENTS`
   being set.
3. **Size.** The event stream speaks JSON through `Lean.Data.Json`, which
   links libLean: its emitter executable is 119 MB. `Check` is linked into every suite in the
   tree. This module imports only `Std.Data.String.ToNat`, so it costs a suite
   nothing — and its format is small enough that the round trip is **proved**
   (`parse_print`), which the JSON route is not (`Json.compress` is `partial`).

## The rule: `judge`

A suite run is accepted only if it **exited 0 and reported at least one check
passed and none failed**. `judge_ok_iff` states that exactly, and `judgeSpec`
exhibits the rule the gate used before — "exit 0 is a pass" — and proves the
property rejects it. The gate and its viewer both call `judge`; neither has its own copy of the
rule to drift.
-/

public section

namespace Check

/-- What one suite run established, as the harness counted it. -/
structure Outcome where
  /-- Assertions that held. -/
  passed : Nat
  /-- Assertions that did not. -/
  failed : Nat
-- `@[expose]`: a module importer decides equalities of rows that carry an
-- `Outcome` by kernel reduction (a CI viewer's proofs, `by decide` over a
-- reduced event stream). The derived
-- body is a function of this declaration alone, so exposing it costs no cutoff.
deriving @[expose] DecidableEq, Repr, Inhabited

namespace Outcome

/-- The environment variable the gate uses to name the result file. Spelled
here once for Lean; a runner spells it once more in its own language. A disagreement
between the two is not silent: every suite would then report nothing, and
`judge` refuses every one of them. -/
def envVar : String := "FL_SUITE_RESULT"

/-- First line of every result file. The `/1` is a format version: a reader
that meets another version refuses it rather than guessing. -/
def magic : String := "formality-suite-outcome/1"

/-- The result file, as lines. -/
def fields (o : Outcome) : List String :=
  [magic, Nat.repr o.passed, Nat.repr o.failed]

/-- The one serialisation: `fields`, newline-separated, no trailing newline. -/
def print (o : Outcome) : String :=
  String.intercalate (String.singleton '\n') o.fields

/-- A decimal field, **canonical only**. `String.toNat?` also accepts `1_000`;
a result file is written by `print`, so anything `Nat.repr` would not produce
was not written by `print` and is refused. -/
def natField (s : String) : Option Nat :=
  match s.toNat? with
  | some n => if Nat.repr n == s then some n else none
  | none => none

/-- The inverse of `fields`. -/
def ofFields : List String → Option Outcome
  | [m, p, f] =>
    if m == magic then
      match natField p, natField f with
      | some p, some f => some { passed := p, failed := f }
      | _, _ => none
    else none
  | _ => none

/-- Read a result file's contents. Total: anything that is not exactly what
`print` writes is `none`. -/
def parse (s : String) : Option Outcome :=
  ofFields ((s.split '\n').toList.map (·.copy))

theorem natField_repr (n : Nat) : natField (Nat.repr n) = some n := by
  simp [natField]

theorem ofFields_fields (o : Outcome) : ofFields o.fields = some o := by
  cases o; simp [fields, ofFields, natField_repr]

/-- No field contains the separator: `magic` by computation, the numbers
because `Nat.repr` produces only digits. -/
theorem newline_not_in_fields (o : Outcome) : ∀ s ∈ o.fields, '\n' ∉ s.toList := by
  intro s hs
  simp only [fields, List.mem_cons, List.mem_nil_iff, or_false] at hs
  have digits : ∀ n : Nat, '\n' ∉ (Nat.repr n).toList := by
    intro n h
    rw [Nat.toList_repr] at h
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    revert this; decide
  rcases hs with rfl | rfl | rfl
  · decide
  · exact digits _
  · exact digits _

/-- **The round trip.** Whatever `Check.report` writes, the gate reads back as
the same value. Kernel-checked, over every `Outcome`. -/
theorem parse_print (o : Outcome) : parse (print o) = some o := by
  unfold parse print
  rw [String.toList_split_intercalate (newline_not_in_fields o),
    ite_eq_right (by simp [fields])]
  exact ofFields_fields o

end Outcome

/-- What the gate found when it went to read a suite's result. -/
inductive Reported where
  /-- The suite wrote an `Outcome`. -/
  | outcome (o : Outcome)
  /-- No result file: the suite exited without reporting through `Check`. -/
  | silent
  /-- A file was there and is not an `Outcome` — truncated, hand-written, or
  another format version. -/
  | unreadable
-- `@[expose]`: as for `Outcome` — the same `by decide`s carry a `Reported`.
deriving @[expose] DecidableEq, Repr, Inhabited

namespace Reported

/-- Classify a result file's contents (`none` = no file). -/
def ofContents : Option String → Reported
  | none => .silent
  | some s => match Outcome.parse s with
    | some o => .outcome o
    | none => .unreadable

/-- Read the result file the gate named. -/
def read (path : System.FilePath) : IO Reported := do
  if ← path.pathExists then
    try return ofContents (some (← IO.FS.readFile path))
    catch _ => return .unreadable
  else return .silent

end Reported

/-- The gate's verdict on one suite run. Only `passed` is a pass. -/
inductive Judgement where
  /-- Exited 0, reported `n ≥ 1` checks passed and none failed. -/
  | passed (n : Nat)
  /-- Exited non-zero. The exit code is the verdict, whatever was reported. -/
  | exited (exitCode : Nat)
  /-- Exited 0 but reported failures: the harness's count and its exit code
  disagree, and the count is believed. -/
  | reportedFailures (o : Outcome)
  /-- Exited 0 and reported zero checks. A suite that checked nothing is not a
  suite that passed; this is the vacuous gate. -/
  | empty
  /-- Exited 0 without reporting a count. -/
  | silent
  /-- Exited 0 and wrote something that is not an `Outcome`. -/
  | unreadable
deriving DecidableEq, Repr, Inhabited

/-- **The rule.**

`@[expose]`: this body IS the gate's rule, and downstream proofs compute with
it — a CI viewer's specs reject their counters by evaluating concrete
runs through `judge` (`by decide`, via `Row.isGreen`). An edit here is a change
of the rule, so every proof that relies on it is right to be re-checked. Proofs
that only need what the rule means use `judge_ok_iff`. -/
@[expose] def judge (exitCode : Nat) : Reported → Judgement
  | r =>
    if exitCode != 0 then .exited exitCode
    else match r with
      | .silent => .silent
      | .unreadable => .unreadable
      | .outcome o =>
        if o.failed != 0 then .reportedFailures o
        else if o.passed == 0 then .empty
        else .passed o.passed

namespace Judgement

/-- Is it a pass? `@[expose]` for the same `by decide`s as `judge`. -/
@[expose] def ok : Judgement → Bool
  | .passed _ => true
  | _ => false

/-- One line, for the gate's log and the viewer's detail pane. -/
def describe : Judgement → String
  | .passed n => s!"{n} checks"
  | .exited rc => s!"exit {rc}"
  | .reportedFailures o => s!"exit 0 but reported {o.failed} failed ({o.passed} passed)"
  | .empty => "exit 0 but ran ZERO checks"
  | .silent => "exit 0 but reported no count (not on the Check channel)"
  | .unreadable => "exit 0 but its result file is unreadable"

end Judgement

/-- `judge` accepts exactly a clean exit with a non-empty, failure-free count. -/
theorem judge_ok_iff (rc : Nat) (r : Reported) :
    (judge rc r).ok = true ↔ rc = 0 ∧ ∃ o, r = .outcome o ∧ o.failed = 0 ∧ 0 < o.passed := by
  unfold judge
  by_cases h : rc = 0
  · subst h
    cases r with
    | silent => simp [Judgement.ok]
    | unreadable => simp [Judgement.ok]
    | outcome o =>
      simp only [bne_iff_ne, ne_eq, beq_iff_eq]
      by_cases hf : o.failed = 0 <;> by_cases hp : o.passed = 0 <;>
        simp [hf, hp, Judgement.ok, Nat.pos_iff_ne_zero]
  · simp [h, Judgement.ok]

/-! ## The spec: an empty or silent suite is not a pass -/

/-- The property a suite judge must have: accepting a run means a count of at
least one check was reported, with no failures, by a process that exited 0. -/
def CountWitnessed (j : Nat → Reported → Judgement) : Prop :=
  ∀ rc r, (j rc r).ok = true → rc = 0 ∧ ∃ o, r = .outcome o ∧ o.failed = 0 ∧ 0 < o.passed

/-- **Counter:** the rule the gate actually used until 2026-10-11 — exit 0 is
a pass, and the count, if any, is decoration. -/
def judgeByExitCode (rc : Nat) (r : Reported) : Judgement :=
  if rc == 0 then .passed (match r with | .outcome o => o.passed | _ => 0) else .exited rc

def judgeSpec : Formality.Spec (Nat → Reported → Judgement) where
  prop := CountWitnessed
  impl := judge
  satisfies := fun rc r h => (judge_ok_iff rc r).1 h
  counter := judgeByExitCode
  rejects := by
    intro h
    -- A suite that exits 0 and never reports: green under the old rule.
    obtain ⟨_, o, ho, _⟩ := h 0 .silent (by decide)
    cases ho

end Check
