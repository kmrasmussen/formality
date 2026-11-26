-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Check
import Check.Race
import Check.Invocation
import BlockOn
import Std.Sync.Mutex
import Std.Async.Basic
/-!
# formality-core's own test suite

The harness is tested with the harness, which sounds circular and is not:
`Check.selfCheck` is the negative control, and this suite additionally
checks that the harness's *reporting* is right (a passing suite reports 0
failures, a failing one reports the right count and the right messages).

These suites moved here, unchanged, with `Check` from the workspace's CI
tooling. What stayed behind there is the CI's own: that the runner hands each
suite a fresh scratch directory is tested with the runner, because what it
pins is the runner's behaviour, not `Check.Scratch`'s.

`Spec`, `Mints`, `ImportGuard` and `ModuleView` have no runtime suite: their
checks are elaboration-time (`#guard_msgs` in `Mints.SelfTest`,
`ImportGuard.SelfTest`, `ModuleView.SelfTest`), so `lake build` of this package
is what runs them.
-/
open Check

def reportingSuite : CheckM Unit := do
  -- A sub-run whose failures we EXPECT, run quietly so the log stays honest.
  quietRef.set true
  let (_, st) ← (do
    check "a" true
    check "b" false "because"
    checkEq "c" 1 1
    checkEq "d" (1 : Nat) 2
    ).run {}
  quietRef.set false
  checkEq "counts passes" st.passed 2
  checkEq "counts failures" st.failed.size 2
  check "failure message carries the detail" (st.failed.any (fun m => (m.splitOn "because").length > 1))
  check "failure message carries expected/got" (st.failed.any (fun m => (m.splitOn "expected 2, got 1").length > 1))
  -- The skip channel: recorded with its reason, and not counted as a pass. A
  -- `skip` that recorded nothing would let a suite report a green run over
  -- checks it did not make, so this is the harness's own control.
  quietRef.set true
  let (_, sk) ← (skip "not run" "the fixture is absent").run {}
  quietRef.set false
  checkEq "a skip is recorded" sk.skipped.size 1
  check "…with its reason" (sk.skipped.any (fun m => (m.splitOn "the fixture is absent").length > 1))
  checkEq "…and is not a pass" sk.passed 0

def rejectionSuite : CheckM Unit := do
  quietRef.set true
  let (_, st) ← (do
    -- rejected, but for the WRONG reason: must be reported as a failure.
    checkRejectedFor "wrong reason" (Except.error "space" : Except String Unit) (· == "crlf")
    -- rejected for the right reason: must pass.
    checkRejectedFor "right reason" (Except.error "crlf" : Except String Unit) (· == "crlf")
    ).run {}
  quietRef.set false
  checkEq "checkRejectedFor discriminates" (st.passed, st.failed.size) (1, 1)
  check "and says so" (st.failed.any (fun m => (m.splitOn "wrong reason").length > 1))

def bytesSuite : CheckM Unit := do
  checkBytes "identical bytes" (ByteArray.mk #[1,2,3]) (ByteArray.mk #[1,2,3])
  quietRef.set true
  let (_, st) ← (checkBytes "differing" (ByteArray.mk #[1]) (ByteArray.mk #[2])).run {}
  quietRef.set false
  checkEq "differing bytes fail" st.failed.size 1
  check "hex is shown" (st.failed.any (fun m => (m.splitOn "expected 02, got 01").length > 1))

/-! ## The suite-result channel

`Check.Outcome.parse_print` proves the round trip; these pin the other
direction — what the reader REFUSES — and the write-once rule. A reader that
accepted a near-miss (a trailing newline, `1_000`, another format version)
would let something other than `Check.report` speak for a suite. -/
def outcomeSuite : CheckM Unit := do
  let o : Outcome := { passed := 1132, failed := 0 }
  checkEqRepr "print is the documented format" o.print "formality-suite-outcome/2\n1132\n0\n0"
  checkEqRepr "parse reads print" (Outcome.parse o.print) (some o)
  checkEqRepr "the skip count is on the wire" (Outcome.parse "formality-suite-outcome/2\n3\n0\n4")
    (some { passed := 3, failed := 0, skipped := 4 })
  checkEqRepr "a trailing newline is refused" (Outcome.parse (o.print ++ "\n")) none
  checkEqRepr "underscored digits are refused" (Outcome.parse "formality-suite-outcome/2\n1_132\n0\n0") none
  checkEqRepr "a leading zero is refused" (Outcome.parse "formality-suite-outcome/2\n0132\n0\n0") none
  checkEqRepr "another version is refused" (Outcome.parse "formality-suite-outcome/3\n1\n0\n0") none
  -- A `/1` file (no skip field) is refused, not read as "skipped none".
  checkEqRepr "the version without the skip count is refused"
    (Outcome.parse "formality-suite-outcome/1\n1132\n0") none
  checkEqRepr "a truncated file is refused" (Outcome.parse "formality-suite-outcome/2\n1\n0") none
  checkEqRepr "an empty file is refused" (Outcome.parse "") none
  checkEqRepr "the old log line is not an outcome" (Outcome.parse "some-package: 1132 checks passed, 0 failed") none
  -- The judge, on the cases the gate meets. The floor is the suite's declared
  -- one; 1 is the weakest there is.
  checkEqRepr "a clean count passes" (judge 1 0 (.outcome o)) (.passed 1132)
  checkEqRepr "exit code dominates" (judge 1 1 (.outcome o)) (.exited 1)
  checkEqRepr "silent is not a pass" (judge 1 0 .silent) .silent
  checkEqRepr "zero checks is not a pass" (judge 1 0 (.outcome { passed := 0, failed := 0 })) .empty
  checkEqRepr "reported failures with exit 0 are believed"
    (judge 1 0 (.outcome { passed := 3, failed := 1 })) (.reportedFailures { passed := 3, failed := 1 })
  -- The two refusals, each on the shape of the 2026-10-16 run.
  let skippedRun : Outcome := { passed := 3, failed := 0, skipped := 4 }
  checkEqRepr "a suite that skipped a check is not a pass"
    (judge 1 0 (.outcome skippedRun)) (.skippedChecks skippedRun)
  check "…and no floor makes it one" (!(judge 0 0 (.outcome skippedRun)).ok)
  checkEqRepr "a run below its declared floor is not a pass"
    (judge 100 0 (.outcome { passed := 99, failed := 0 })) (.belowFloor 100 { passed := 99, failed := 0 })
  check "a run at its declared floor is a pass" ((judge 99 0 (.outcome { passed := 99, failed := 0 })).ok)
  -- The counter the spec rejects is the rule that WOULD have called the
  -- witness green — "no failures is a pass". If `judge` ever did, this fails.
  check "the spec's counter calls the witness green (so the spec has teeth)"
    (judgeByNoFailures skippedWitnessFloor 0 (.outcome skippedWitness)).ok
  check "…and `judge` does not" (!(judge skippedWitnessFloor 0 (.outcome skippedWitness)).ok)
  check "raising the floor only refuses more (judge_ok_of_le)"
    ((judge 2 0 (.outcome { passed := 5, failed := 0 })).ok && (judge 9 0 (.outcome { passed := 5, failed := 0 })).ok = false)
  -- Write-once, on a scratch path (NOT `FL_SUITE_RESULT`: this suite is itself
  -- run by the gate, and writing there would be the double report it tests).
  let dir ← IO.FS.createTempDir
  let path := dir / "outcome"
  checkEqRepr "first write succeeds" (← tellGateAt path o) none
  checkEqRepr "the gate reads what was written" (← Reported.read path) (.outcome o)
  check "a second write is refused, not a silent replacement"
    (← tellGateAt path { passed := 1, failed := 0 }).isSome
  checkEqRepr "and the first count survives" (← Reported.read path) (.outcome o)
  -- The skip count reaches the gate the same way, through the same file.
  let spath := dir / "skipped"
  let so : Outcome := { passed := 3, failed := 0, skipped := 4 }
  checkEqRepr "a suite that skipped reports it through the channel" (← tellGateAt spath so) none
  checkEqRepr "…and the gate reads the skip count" (← Reported.read spath) (.outcome so)
  checkEqRepr "no file reads as silent" (← Reported.read (dir / "absent")) .silent
  IO.FS.writeFile (dir / "junk") "ok\n"
  checkEqRepr "junk reads as unreadable" (← Reported.read (dir / "junk")) .unreadable
  IO.FS.removeDirAll dir

/-! ## `Check.Race`: the forced schedule, and its failure

The rendezvous is a harness, so it gets the harness treatment: each verdict it
can give is produced once on purpose. A window every thread can enter reports
`together`; one that a lock serializes — the shape of a lookup and write in one
transaction — reports `didNotRace` and returns, in one patience rather than one
per thread (the bound below is half the per-thread cost, so a regression to
per-thread waiting fails it with room to spare under load); a thread that
never enters its window leaves the run short. -/
def raceSuite : CheckM Unit := do
  let f ← Race.forced 4 fun i window => do window; return i
  check "a window every thread enters: together" f.together
  checkEq "results come back in index order" f.results.toList [0, 1, 2, 3]
  let twice ← Race.forced 3 fun _ window => do window; window
  check "entering the window twice counts once" twice.together
  -- serialized: a lock held across the window, so the second thread cannot get in
  let lock ← Std.BaseMutex.new
  let patience := 400
  let n := 8
  let t0 ← IO.monoMsNow
  let s ← Race.forced n (patienceMs := patience) fun _ window => do
    lock.lock
    try window finally lock.unlock
  let elapsed := (← IO.monoMsNow) - t0
  check "a window a lock serializes: not together (did not race), and it returned" (!s.together)
  check "…in about one patience, not one per thread"
    (elapsed < n * patience / 2) s!"{elapsed} ms; patience {patience} ms, per-thread cost {n * patience} ms"
  check "…and its detail says so" ((s.detail "x").startsWith Race.didNotRace) (s.detail "x")
  let short ← Race.forced 3 (patienceMs := patience) fun i window => do
    if i == 0 then return () else window
  check "a thread that never enters its window: not together" (!short.together)

/-! ## `BlockOn`: a discarded wait still waits

Each of the four is called in the shape that made `Std.Async`'s `block` return
at once: result and error both discarded, the call inlined into a caller that
has nothing left to do with it. The computation waits on a promise that is
resolved only after the check, so a wait that the compiler deleted shows as a
task that has finished 200 ms later. Seen failing: `tool/mutations.sh` B1/B2
give `blockOnResult`/`blockOnTask` Std's `@[inline]` + `Task.get` wait, and the
first check of each fails. -/

open Std.Async in
/-- The caller shapes: each discards the result and the error. -/
def discardedResult (x : Async Unit) : IO Unit := discard <| Formality.blockOnResult x
open Std.Async in
def discardedBlockOn (x : Async Unit) : IO Unit := try Formality.blockOn x catch _ => pure ()
open Std.Async in
def discardedTask (t : ETask IO.Error Unit) : IO Unit := discard <| (Formality.blockOnTask t).toBaseIO
open Std.Async in
def discardedBase (x : BaseAsync (Option Unit)) : IO Unit := discard <| Formality.blockOnBase x

open Std.Async in
/-- Run `call` on a promise that is resolved only after we have looked. -/
def waitsFor (name : String) (call : IO.Promise (Except IO.Error Unit) → IO Unit) : CheckM Unit := do
  let p ← IO.Promise.new
  let t ← IO.asTask (prio := .dedicated) (call p)
  IO.sleep 200
  check s!"{name}: still waiting 200 ms later" (!(← IO.hasFinished t))
  p.resolve (.ok ())
  let r ← IO.wait t
  check s!"{name}: returns once the computation has finished" (r matches .ok _)

open Std.Async in
def blockOnSuite : CheckM Unit := do
  waitsFor "discard <| blockOnResult x" fun p => discardedResult (Async.ofPromise (pure p))
  waitsFor "try blockOn x catch _ => pure ()" fun p => discardedBlockOn (Async.ofPromise (pure p))
  waitsFor "discard <| (blockOnTask t).toBaseIO" fun p => discardedTask (ETask.ofPromise! p)
  waitsFor "discard <| blockOnBase x" fun p =>
    discardedBase (BaseAsync.await (p.result?.map (·.map fun _ => ())))
  -- the values come back
  let r ← Formality.blockOnResult (pure 7 : Async Nat)
  check "blockOnResult returns the value" (r matches .ok 7)
  let e ← Formality.blockOnResult (throw (IO.userError "no") : Async Nat)
  check "blockOnResult returns the error as a value" (e matches .error _)
  let v ← Formality.blockOn (pure 8 : Async Nat)
  checkEq "blockOn returns the value" v 8
  let thrown ← (Formality.blockOn (throw (IO.userError "no") : Async Nat)).toBaseIO
  check "blockOn rethrows the error" (thrown matches .error _)

/-! ## The mutation driver: what refused a mutant (2026-11-11)

Until 2026-11-11 `tool/mutation-driver.sh` counted any failed build as a kill:
a mutant naming an unknown identifier "broke" with no theorem involved (seen
in a downstream package's table), and a table could not say "the suite must
fail" at all, so an OLD test binary was once run by hand after the library
build had failed elsewhere, and its pass taken as evidence. The driver now sorts every error a
failed build prints (`tool/mutation-classify.py`, THE RULE) and has a suite
mode.

This is that check, seen to fail: a scratch Lake package with one mutant of
every verdict, run through THIS tree's driver for real (`lake`, with the
package's own toolchain). The old driver, on V1 and V2 below, printed
`ok … (breaks)` and exited 0. -/

/-- The scratch package: `M/Theory.lean` holds the theorems (so a kill lies in
ANOTHER module than the mutation), `MSuite` is a suite that reads `M`, `Other`
one that does not import it. -/
def mutPkgFiles : List (String × String) :=
  [ ("lakefile.toml", "name = \"m\"\ndefaultTargets = [\"M\"]\n\n[[lean_lib]]\nname = \"M\"\n\
globs = [\"M\", \"M.+\"]\n\n[[lean_exe]]\nname = \"msuite\"\nroot = \"MSuite\"\n\n\
[[lean_exe]]\nname = \"other\"\nroot = \"Other\"\n")
  , ("M.lean", "def double (n : Nat) : Nat := n + n\n\ndef triple (n : Nat) : Nat := n * 3\n\n\
def greet : String := \"hi\"\n\ndef unused : Nat := 1\n\n\
structure Pos where\n  val : Nat\n  pos : 0 < val\n\ndef one : Pos := ⟨1, by decide⟩\n\n\
structure Fact where\n  f : Nat → Nat\n  ok : f 0 = 0\n\ndef fact : Fact where\n  f := triple\n  ok := rfl\n")
  , ("M/Theory.lean", "import M\n\ntheorem double_eq (n : Nat) : double n = 2 * n := by \
unfold double; omega\n\ntheorem double_zero : double 0 = 0 := rfl\n\n\
theorem triple_eq : triple 2 = 6 := rfl\n")
  , ("MSuite.lean", "import M\ndef main : IO UInt32 := pure (if greet == \"hi\" then 0 else 1)\n")
  , ("Other.lean", "def main : IO UInt32 := pure 0\n") ]

/-- The table: label, the `mutate` arguments after NAME, and what the run must
print for it — the line's first word and a phrase in it. U1 and U2 are ONE
edit claimed two ways: the type refusing it at its own site is a kill only
for the entry that says `unrepresentable`. -/
def mutEntries : List (String × String × String × String) :=
  [ ("K1", "M.lean \"n + n\" \"n + n + 1\" breaks", "ok", "killed by double_eq")
  , ("K2", "M.lean \"n + n\" \"n * n\" breaks:double_eq", "ok", "killed by double_eq")
  -- A `Spec`-shaped edit: the pattern carries `ok := rfl` as context, the edit
  -- is the `f` line, and the proof below it — in the same declaration — is
  -- what refuses it. Named, it is a kill; the context line is not the site.
  , ("K3", "M.lean $'  f := triple\\n  ok := rfl' $'  f := fun n => n + 1\\n  ok := rfl' breaks:fact",
      "ok", "killed by fact")
  , ("E1", "M.lean \"n + n\" \"2 + n\" breaks:triple_eq", "ok", "KILLED ELSEWHERE")
  , ("V1", "M.lean \"n + n\" \"n + nn\" breaks", "VACUOUS", "a name error at the mutation itself")
  , ("V2", "M.lean \"n + n\" 'n + \"x\"' breaks", "VACUOUS", "an other error at the mutation itself")
  , ("S1", "M.lean \"n + n\" \"2 * n\" breaks", "FAIL", "SURVIVED")
  , ("O1", "M.lean \"⟨1, by decide⟩\" \"⟨0, by decide⟩\" breaks", "ok", "killed by one")
  , ("U1", "M.lean \"⟨1, by decide⟩\" \"{ val := 0 }\" unrepresentable", "ok", "killed by one")
  , ("U2", "M.lean \"⟨1, by decide⟩\" \"{ val := 0 }\" breaks", "VACUOUS",
      "an other error at the mutation itself")
  , ("T1", "M.lean '\"hi\"' '\"ho\"' suite:msuite", "ok", "killed by suite msuite")
  -- Either reason is right, and which one Lake produces depends on whether it
  -- relinks an unchanged executable (it did on an rsynced copy of the
  -- tree, 2026-11-14): "predates this build" or "byte-identical to the baseline's".
  , ("T2", "M.lean '\"hi\"' '\"hey\"' suite:other", "VACUOUS", "the mutation does not reach it")
  , ("T3", "M.lean \"def unused : Nat := 1\" \"def unused : Nat := 2\" suite:msuite", "FAIL", "it passed")
  , ("T4", "M.lean \"n * 3\" \"n * three\" suite:msuite", "VACUOUS", "before suite msuite could run")
  , ("B1", "M.lean \"def unused : Nat := 1\" \"def unused : Nat := 1 + 0\" builds", "ok",
      "builds, as declared") ]

def mutationDriverSuite : CheckM Unit := do
  let s ← Check.Scratch.dir
  let pkg ← Check.Invocation.packageDir
  let root := s / "mutvac"
  IO.FS.createDirAll (root / "formality-core" / "tool")
  for f in ["mutation-driver.sh", "mutation-classify.py"] do
    IO.FS.writeFile (root / "formality-core" / "tool" / f) (← IO.FS.readFile (pkg / "tool" / f))
  let m := root / "m"
  IO.FS.createDirAll (m / "M")
  IO.FS.createDirAll (m / "tool")
  -- Built by this package's own toolchain, never elan's default.
  Check.Invocation.pinFixtureToolchain m
  for (p, c) in mutPkgFiles do IO.FS.writeFile (m / p) c
  let tableFor (libs : String) (es : List String) : String :=
    s!"#!/usr/bin/env bash\nMUT_LIBS=({libs})\nmutations() \{\n" ++ String.join (es.map (· ++ "\n"))
      ++ "}\n. \"$(dirname \"$0\")/../../formality-core/tool/mutation-driver.sh\"\nmutation_main \"$@\"\n"
  let table := tableFor "M"
  let tbl := m / "tool" / "mutations.sh"
  let entry (l a : String) := s!"mutate \"{l} control\" {a}"
  let run (args : Array String) (env : Array (String × Option String) := #[]) :=
    IO.Process.output { cmd := "bash", args := #[tbl.toString] ++ args, env, cwd := some m }
  -- 1. Every verdict, in one run.
  IO.FS.writeFile tbl (table (mutEntries.map fun (l, a, _, _) => entry l a))
  let o ← run #[]
  let lines := o.stdout.splitOn "\n"
  checkEq "the run exits 1: S1 and T3 survive" o.exitCode 1
  check "U1/U2: one edit claimed `unrepresentable` and `breaks` is reported, not stale"
    (lines.any fun x => x.startsWith "SAME MUTATION" && (x.splitOn "'U2'").length > 1) o.stdout
  for (l, _, word, phrase) in mutEntries do
    let line := lines.find? fun x => (x.splitOn s!" {l} control @").length > 1
    check s!"{l}: {word} — {phrase}"
      (match line with
       | some x => x.startsWith (word ++ " ") && (x.splitOn phrase).length > 1
       | none => false)
      s!"{line.getD "(no line)"}\n{o.stdout}\n{o.stderr}"
  check "the summary counts five VACUOUS" ((o.stdout.splitOn "5 VACUOUS").length > 1) o.stdout
  -- 2. The gate's flag: report-only by default, a failure when asked.
  IO.FS.writeFile tbl (table [entry "V1" "M.lean \"n + n\" \"n + nn\" breaks"])
  let rep ← run #[]
  check "a vacuous entry alone: reported, exit 0 by default (MUT_VACUOUS=report)"
    (rep.exitCode == 0 && (rep.stdout.splitOn "1 VACUOUS entry reported").length > 1) rep.stdout
  let strict ← run #[] #[("MUT_VACUOUS", some "fail")]
  checkEq "…and exit 1 under MUT_VACUOUS=fail" strict.exitCode 1
  -- 3. The preflight refuses a killer or a suite that does not exist.
  IO.FS.writeFile tbl (table [entry "N1" "M.lean \"n + n\" \"n + n + 1\" breaks:no_such_theorem"])
  let nk ← run #["--check"]
  check "a named killer no file declares is STALE (exit 2)"
    (nk.exitCode == 2 && (nk.stdout.splitOn "its killer 'no_such_theorem'").length > 1) nk.stdout
  IO.FS.writeFile tbl (table [entry "N2" "M.lean '\"hi\"' '\"ho\"' suite:nosuite"])
  let ns ← run #["--check"]
  check "a suite the lakefile does not declare is STALE (exit 2)"
    (ns.exitCode == 2 && (ns.stdout.splitOn "suite 'nosuite' is not a lean_exe").length > 1) ns.stdout
  -- 3b. Labels are EXACT, and a duplicate label is refused (2026-11-21).
  -- ONLY=R1 used to select R1 and R10–R15 by prefix on the whole name; it now
  -- compares the first word, and ONLY='R1*' is the documented prefix form. A
  -- label that names two entries is a table defect (exit 3): with exact
  -- selection, otherwise `ONLY=R1` would build two different mutants.
  IO.FS.writeFile tbl (table [entry "R1" "M.lean \"n + n\" \"n + n + 1\" breaks",
    entry "R10" "M.lean \"n * 3\" \"n * 2\" breaks"])
  let r1 ← run #["--check"] #[("ONLY", some "R1")]
  check "ONLY=R1 selects exactly R1, not R10"
    (r1.exitCode == 0 && (r1.stdout.splitOn "preflight: 1 entry").length > 1) r1.stdout
  let r1all ← run #["--check"] #[("ONLY", some "R1*")]
  check "ONLY='R1*' selects R1 and R10 (the prefix form)"
    (r1all.exitCode == 0 && (r1all.stdout.splitOn "preflight: 2 entries").length > 1) r1all.stdout
  IO.FS.writeFile tbl (table [entry "D1" "M.lean \"n + n\" \"n + n + 1\" breaks",
    entry "D1" "M.lean \"n * 3\" \"n * 2\" breaks"])
  let d1 ← run #["--check"]
  check "a duplicate label is refused (exit 3), naming both entries"
    (d1.exitCode == 3 && (d1.stdout.splitOn "DUPLICATE LABEL D1").length > 1
      && (d1.stdout.splitOn "@").length > 2) d1.stdout
  -- 4. A mutation in a DEPENDENCY, built from the dependent (a downstream
  -- table that edits a file of a package it requires). Lake prints the error path
  -- relative to the module's own package (`M.lean`), not to the package being
  -- built; until the classifier looked in the manifest's packages, the path
  -- resolved to nothing and the error counted as a kill "elsewhere". The edit
  -- is K3's, unnamed: the error is in the edited declaration, so VACUOUS.
  -- TheoDD-comment-required: regression check added — this entry, which the
  -- classifier before the fix reported `ok … (killed by M.lean:21)`.
  let n := root / "n"
  IO.FS.createDirAll (n / "tool")
  Check.Invocation.pinFixtureToolchain n
  IO.FS.writeFile (n / "lakefile.toml")
    "name = \"n\"\ndefaultTargets = [\"N\"]\n\n[[require]]\nname = \"m\"\npath = \"../m\"\n\n\
[[lean_lib]]\nname = \"N\"\n"
  IO.FS.writeFile (n / "N.lean") "import M.Theory\n"
  let ntbl := n / "tool" / "mutations.sh"
  IO.FS.writeFile ntbl (tableFor "N" [entry "D1"
    "../m/M.lean $'  f := triple\\n  ok := rfl' $'  f := fun n => n + 1\\n  ok := rfl' breaks"])
  let dep ← IO.Process.output { cmd := "bash", args := #[ntbl.toString], cwd := some n }
  check "D1: an error in a dependency's file is located there — VACUOUS, in the mutated declaration fact"
    ((dep.stdout.splitOn "\n").any fun x => x.startsWith "VACUOUS D1 control" &&
      (x.splitOn "in the mutated declaration fact").length > 1)
    s!"{dep.stdout}\n{dep.stderr}"
  -- 5. The classifier alone, on logs written here (no build): a name error
  -- in a PROOF elsewhere is inert (a downstream mutant that deletes a field
  -- one theorem projects and seven others genuinely need), in a DEF it
  -- cascades and dominates.
  let classify (log : String) : IO String := do
    let script := (root / "formality-core" / "tool" / "mutation-classify.py").toString
    let args := #["-I", script, "classify", ".", "M.lean", "1", "1", "breaks"]
    let c ← IO.Process.spawn
      { cmd := "python3", args, cwd := some m, stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr log
    stdin.flush
    let out ← c.stdout.readToEnd
    discard <| c.wait
    return out
  let inertAndKill ← classify
    "error: M/Theory.lean:3:0: Unknown constant `x`\nerror: M/Theory.lean:5:0: unsolved goals\n"
  check "a name error in a theorem beside a real kill: KILLED, by the kill"
    (inertAndKill.startsWith "KILLED\tby double_zero") inertAndKill
  let inertOnly ← classify "error: M/Theory.lean:3:0: Unknown constant `x`\n"
  check "only a name error in a theorem: VACUOUS" (inertOnly.startsWith "VACUOUS") inertOnly
  -- authz M17's own shape: the projection fails, and the same proof then
  -- reports a type mismatch — that error's recovery, not a refusal.
  let sameProof ← classify
    "error: M/Theory.lean:3:0: Unknown constant `x`\nerror: M/Theory.lean:3:20: Type mismatch\n"
  check "a name error and its recovery in one theorem: VACUOUS, not killed by it"
    (sameProof.startsWith "VACUOUS") sameProof
  let inDef ← classify
    "error: M.lean:3:0: Unknown identifier `x`\nerror: M/Theory.lean:5:0: unsolved goals\n"
  check "a name error in a def elsewhere beside a kill: VACUOUS (its sorry cascades)"
    (inDef.startsWith "VACUOUS\ta name error in triple") inDef
  -- 5b. The same classifier on BAZEL's spelling of a refusal. A
  -- Bazel compile action leaves Lean's own line — `FILE:LINE:COL: error: …`,
  -- not Lake's `error: FILE:LINE:COL: …` — and its paths start at the TREE
  -- ROOT, not at the package. Read as nothing, every `--bazel` `breaks` comes
  -- back VACUOUS: the engine would say no property refused any mutant, for
  -- ever, and the report would be believed.
  let classifyIn (dir file log : String) : IO String := do
    let script := (root / "formality-core" / "tool" / "mutation-classify.py").toString
    let args := #["-I", script, "classify", dir, file, "1", "1", "breaks"]
    let c ← IO.Process.spawn
      { cmd := "python3", args, cwd := some m, stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr log
    stdin.flush
    let out ← c.stdout.readToEnd
    discard <| c.wait
    return out
  let bazelInTheorem ← classifyIn root.toString (root / "m" / "M.lean").toString
    "m/M/Theory.lean:5:0: error: unsolved goals\n"
  check "a Bazel log's `FILE:LINE:COL: error:` in a theorem: KILLED, by that theorem"
    (bazelInTheorem.startsWith "KILLED\tby double_zero") bazelInTheorem
  let bazelAtSite ← classifyIn root.toString (root / "m" / "M.lean").toString
    "m/M.lean:1:0: error: Unknown identifier `n + nn`\n"
  check "…and at the mutation itself: VACUOUS (a name error refuses nothing)"
    (bazelAtSite.startsWith "VACUOUS\ta name error at the mutation itself") bazelAtSite
  -- A build TOOL's label in front of a repeated diagnostic must not become part
  -- of the path. `fbz` prints `fbz: first error: <the first error, verbatim>` at
  -- the end of a failed build; `ERR_LEAN_RE`'s `.+?\.lean` read the label as the
  -- path, the path resolved to nothing, and the unresolved error's vacuity
  -- dominated the real kill — a killed mutant reported VACUOUS (seen 2026-11-23
  -- on formality-crypto's H2 through the build service, whose log carries both
  -- lines). The unprefixed line below is KILLED either way.
  let labelled ← classifyIn root.toString (root / "m" / "M.lean").toString
    "fbz: first error: m/M/Theory.lean:5:0: error: unsolved goals\n"
  check "an `fbz: first error:` label is not part of the path: KILLED, by the theorem"
    (labelled.startsWith "KILLED\tby double_zero") labelled
  -- 5c. The engine's reading of Bazel's own test summary (`_mut_bazel_verdict`,
  -- a pure function of the text). `(cached) PASSED` is the whole difference
  -- between "the mutant survived the suite" and "the mutation never reached
  -- it": Bazel caches a test by the content of its executable, so a cached
  -- pass is the baseline's pass, and reading it as a run would turn every
  -- unreached suite entry red — or, read the other way, a run as cached would
  -- hide a survivor.
  let bazelVerdict (out : String) : IO String := do
    let driver := (root / "formality-core" / "tool" / "mutation-driver.sh").toString
    let c ← IO.Process.spawn
      { cmd := "bash",
        args := #["-c", ". \"$1\"; _mut_bazel_verdict \"$2\"", "_", driver,
                  "//suites:m.msuite"],
        cwd := some m, stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr out
    stdin.flush
    let got ← c.stdout.readToEnd
    discard <| c.wait
    return got
  let cached ← bazelVerdict "//suites:m.msuite                            (cached) PASSED in 0.7s\n"
  check "(cached) PASSED is CACHED — byte-identical to the baseline, not a survivor"
    (cached.startsWith "CACHED\t") cached
  let bzRan ← bazelVerdict "//suites:m.msuite                            PASSED in 0.7s\n"
  check "a suite that RAN and passed is PASSED — a survivor" (bzRan.startsWith "PASSED\t") bzRan
  let bzFailed ← bazelVerdict
    "FAIL: //suites:m.msuite (Exit 1) (see x)\n//suites:m.msuite                            FAILED in 0.6s\n"
  check "a suite that failed is FAILED — a kill" (bzFailed.startsWith "FAILED\t") bzFailed
  -- 5d. `--bazel` is an ENGINE, not a second preflight: the same stale table
  -- is still exit 2 with nothing built, and a table that applies in a tree
  -- with no fbz refuses to be judged by name rather than judging nothing.
  IO.FS.writeFile tbl (table [entry "N3" "M.lean \"n + n + 1\" \"x\" breaks"])
  let bzStale ← run #["--bazel", "--check"]
  check "--bazel --check refuses a stale table (exit 2, nothing built)"
    (bzStale.exitCode == 2 && (bzStale.stdout.splitOn "pattern occurs 0 times").length > 1) bzStale.stdout
  IO.FS.writeFile tbl (table [entry "B1" "M.lean \"def unused : Nat := 1\" \"def unused : Nat := 1 + 0\" builds"])
  let bzNoFbz ← run #["--bazel"]
  check "--bazel without the tree's fbz refuses to judge, naming it (exit 2)"
    (bzNoFbz.exitCode == 2 && (bzNoFbz.stderr.splitOn "formality-bazel/bin/fbz").length > 1)
    bzNoFbz.stderr
  -- 6. The SERVICE engine (2026-11-23; a MUTATION request): the
  -- agent worktree's engine, since `lake build` and a local `fbz` are both
  -- refused there. The driver makes a PATCH from the entry and asks
  -- `fbz-service mutant`, whose exit is the request's contract (0 killed, 1
  -- survived, 2 REFUSED, 75 NOT JUDGED); a fake client pins it, and it is the
  -- only way to see the engine fail without a live service. What must never
  -- happen is a service that did not look at the tree being read as a kill, and
  -- what must hold is that the edit is in the REQUEST: the worktree is not
  -- written.
  let fake := root / "fake-service"
  IO.FS.writeFile fake <| String.intercalate "\n"
    [ "#!/usr/bin/env bash"
    , "# A fake `fbz-service`: its exit code and its streamed log are the contract."
    , "root=$(cd \"$(dirname \"$0\")\" && pwd -P)"
    , "printf '%s\\n' \"$*\" >> \"$root/fake-service.argv\""
    , "verb=${1:-}"
    , "if [ \"${FAKE_SERVICE:-mutant}\" = down ]; then"
    , "  echo \"fbz-service $verb: NOT JUDGED — no slot is serving\"; exit 75"
    , "fi"
    , "if [ \"$verb\" = build ]; then echo 'fbz-service build: GREEN'; exit 0; fi"
    , "if [ \"$verb\" = test ]; then"
    , "  if [ \"${FAKE_SERVICE:-mutant}\" = test-fail ]; then"
    , "    echo '//suites:m.msuite        FAILED in 0.1s'; echo 'fbz-service test: RED'; exit 1"
    , "  fi"
    , "  echo '//suites:m.msuite        PASSED in 0.1s'; echo 'fbz-service test: GREEN'; exit 0"
    , "fi"
    , "[ \"$verb\" = mutant ] || { echo \"fake-service: unknown verb $verb\"; exit 2; }"
    , "mut=''; prev=''; for a in \"$@\"; do [ \"$prev\" = --mutation ] && mut=$a; prev=$a; done"
    , "[ -n \"$mut\" ] && [ -f \"$mut\" ] && cp \"$mut\" \"$root/fake-service.patch.last\""
    , "case \"${FAKE_SERVICE:-mutant}\" in"
    , "  clean) echo 'fbz-service mutant: MUTANT SURVIVED'; exit 1;;"
    , "  notjudged) echo 'fbz-service mutant: NOT JUDGED — the service did not answer'; exit 75;;"
    , "  refused) echo 'fbz-service mutant: REFUSED — the request names no tree'; exit 2;;"
    , "  suite-kill) echo '//suites:m.msuite        FAILED in 0.1s'; echo 'fbz-service mutant: MUTANT KILLED'; exit 0;;"
    , "  cached) echo '//suites:m.msuite        (cached) PASSED in 0.0s'; echo 'fbz-service mutant: MUTANT SURVIVED'; exit 1;;"
    , "esac"
    , "echo 'm/M/Theory.lean:3:1: error: unsolved goals'"
    , "echo 'fbz-service mutant: MUTANT KILLED'; exit 0" ]
  IO.setAccessRights fake { user := { read := true, write := true, execution := true } }
  let svc (args : Array String) (mode : String) :=
    run (#["--service"] ++ args) <| #[("MUT_SERVICE_BIN", some fake.toString)] ++
      (if mode.isEmpty then #[] else #[("FAKE_SERVICE", some mode)])
  IO.FS.writeFile tbl (table [entry "K1" "M.lean \"n + n\" \"n + n + 1\" breaks"])
  let svcKill ← svc #[] ""
  check "the service engine: a killed answer with Lean's own error line is KILLED by the named theorem"
    (svcKill.exitCode == 0 && (svcKill.stdout.splitOn "killed by double_eq").length > 1)
    (svcKill.stdout ++ svcKill.stderr)
  let argv ← IO.FS.readFile (root / "fake-service.argv")
  check "…and it asked for a MUTATION of the PACKAGE's targets, on this worktree"
    ((argv.splitOn "mutant --mutation").length > 1 && (argv.splitOn "--targets //m/...").length > 1 &&
     (argv.splitOn root.toString).length > 1) argv
  let patch ← IO.FS.readFile (root / "fake-service.patch.last")
  check "…and the EDIT travelled in the request: the patch names it, at the tree root's path"
    ((patch.splitOn "n + n + 1").length > 1 && (patch.splitOn "a/m/M.lean").length > 1) patch
  let mUnchanged ← IO.FS.readFile (m / "M.lean")
  check "…and the worktree was not written by it"
    (mUnchanged == (mutPkgFiles.lookup "M.lean").getD "") mUnchanged
  IO.FS.writeFile tbl (table [entry "S1" "M.lean \"n + n\" \"2 * n\" breaks"])
  let svcSurv ← svc #[] "clean"
  check "a MUTANT SURVIVED answer is a SURVIVOR (not a kill, not vacuous)"
    (svcSurv.exitCode == 1 && (svcSurv.stdout.splitOn "SURVIVED").length > 1)
    (svcSurv.stdout ++ svcSurv.stderr)
  let svcNJ ← svc #[] "notjudged"
  check "a NOT JUDGED answer is VACUOUS and names the service — never a kill"
    (svcNJ.exitCode == 0 && (svcNJ.stdout.splitOn "VACUOUS S1").length > 1 &&
      (svcNJ.stdout.splitOn "NOT JUDGED — no slot").length > 1)
    (svcNJ.stdout ++ svcNJ.stderr)
  let svcRef ← svc #[] "refused"
  check "a REFUSED answer is VACUOUS too — never a kill"
    (svcRef.exitCode == 0 && (svcRef.stdout.splitOn "REFUSED — the request is wrong").length > 1)
    (svcRef.stdout ++ svcRef.stderr)
  let svcDown ← svc #[] "down"
  check "a service that judges nothing fails the BASELINE (exit 2), so no entry is judged at all"
    (svcDown.exitCode == 2 && (svcDown.stderr.splitOn "NOT JUDGED by the build service").length > 1)
    (svcDown.stdout ++ svcDown.stderr)
  -- A `suite:` entry is judged too (the request runs `fbz test`): killed by the
  -- suite, and a `(cached) PASSED` is the mutation not reaching it — VACUOUS,
  -- never a survivor. A suite that already FAILS unmutated stops the run.
  IO.FS.writeFile tbl (table [entry "T1" "M.lean '\"hi\"' '\"ho\"' suite:msuite"])
  let svcSuite ← svc #[] "suite-kill"
  check "a `suite:` entry under the service: killed by the suite (a mutation request runs the test)"
    (svcSuite.exitCode == 0 && (svcSuite.stdout.splitOn "killed by suite msuite").length > 1)
    (svcSuite.stdout ++ svcSuite.stderr)
  let svcCached ← svc #[] "cached"
  check "…and a `(cached) PASSED` suite is VACUOUS: the mutation did not reach its executable"
    (svcCached.exitCode == 0 && (svcCached.stdout.splitOn "VACUOUS T1").length > 1 &&
      (svcCached.stdout.splitOn "byte-identical").length > 1)
    (svcCached.stdout ++ svcCached.stderr)
  let svcBaseFail ← svc #[] "test-fail"
  check "a suite that FAILS on the UNMUTATED tree stops the run (exit 2): every kill would be vacuous"
    (svcBaseFail.exitCode == 2 && (svcBaseFail.stderr.splitOn "FAILS on the UNMUTATED tree").length > 1)
    (svcBaseFail.stdout ++ svcBaseFail.stderr)
  IO.FS.writeFile tbl
    (table [entry "B1" "M.lean \"def unused : Nat := 1\" \"def unused : Nat := 1 + 0\" builds"])
  let svcBuilds ← svc #[] "clean"
  check "a `builds` entry under the service: ok when the mutant survives (it compiles)"
    (svcBuilds.exitCode == 0 && (svcBuilds.stdout.splitOn "builds, as declared").length > 1)
    (svcBuilds.stdout ++ svcBuilds.stderr)
  -- 7. Nothing was left mutated.
  checkEq "the scratch package's M.lean is restored"
    (← IO.FS.readFile (m / "M.lean")) ((mutPkgFiles.lookup "M.lean").getD "")

/-! ## The mutation driver: probes and equivalents (2026-11-14)

A mutation discovery scan asks the driver, for each candidate survivor, what
notices it (`probe`, PROBE MODE in the driver), and skips the mutants a table
declares `equivalent`. This is each verdict seen,
on a scratch pair of module-system packages run through THIS tree's driver:
`p`, and `q`, which requires `p` and holds the only theorem about `limit`, so
the reverse-dependency build is what kills that mutant. `Stray.lean` is in no
library: a probe of it must not be called `survived` (its code never ran). -/

def probePkgFiles : List (String × String) :=
  [ ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"P\", \"psuite\"]\n\n[leanOptions]\n\
autoImplicit = false\n\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P\", \"P.+\"]\n\n\
[[lean_exe]]\nname = \"psuite\"\nroot = \"PSuite\"\n\n\
[[lean_exe]]\nname = \"pfail\"\nroot = \"PFail\"\n")
  , ("P.lean", "module\npublic section\n@[expose] def double (n : Nat) : Nat := n + n\n\
def greet : String := \"hi\"\n@[expose] def limit : Nat := 10\ndef unused : Nat := 1\n")
  , ("P/Theory.lean", "module\npublic import P\n\
theorem double_eq (n : Nat) : double n = 2 * n := by unfold double; omega\n")
  , ("PSuite.lean", "import P\ndef main : IO UInt32 := pure (if greet == \"hi\" then 0 else 1)\n")
  , ("PFail.lean", "def main : IO UInt32 := pure 1\n")
  , ("Stray.lean", "def stray : Nat := 1\n") ]

/-- Label, the `probe` arguments, and the verdict it must get. -/
def probeEntries : List (String × String × String) :=
  [ ("theorem", "P.lean 'n + n' 'n + n + 1'", "theorem")
  , ("test", "P.lean '\"hi\"' '\"ho\"'", "test")
  , ("dependent", "P.lean 'def limit : Nat := 10' 'def limit : Nat := 11'", "theorem")
  , ("survivor", "P.lean 'def unused : Nat := 1' 'def unused : Nat := 2'", "survived")
  , ("stillborn", "P.lean 'n + n' 'n + nn'", "stillborn")
  , ("stray", "Stray.lean 'def stray : Nat := 1' 'def stray : Nat := 2'", "unjudged") ]

def probeSuite : CheckM Unit := do
  let s ← Check.Scratch.dir
  let pkg ← Check.Invocation.packageDir
  let root := s / "mutprobe"
  IO.FS.createDirAll (root / "formality-core" / "tool")
  for f in ["mutation-driver.sh", "mutation-classify.py"] do
    IO.FS.writeFile (root / "formality-core" / "tool" / f) (← IO.FS.readFile (pkg / "tool" / f))
  let p := root / "p"
  let q := root / "q"
  IO.FS.createDirAll (p / "P")
  IO.FS.createDirAll (p / "tool")
  IO.FS.createDirAll q
  Check.Invocation.pinFixtureToolchain p
  Check.Invocation.pinFixtureToolchain q
  for (f, c) in probePkgFiles do IO.FS.writeFile (p / f) c
  IO.FS.writeFile (q / "lakefile.toml")
    "name = \"q\"\ndefaultTargets = [\"Q\"]\n\n[[require]]\nname = \"p\"\npath = \"../p\"\n\n\
[[lean_lib]]\nname = \"Q\"\n"
  IO.FS.writeFile (q / "Q.lean") "module\npublic import P.Theory\ntheorem limit_ten : limit = 10 := rfl\n"
  -- `r` is a dependent that does not build unmutated, and `pfail` a suite that
  -- fails unmutated: each is EXCLUDED (printed), and judges nothing.
  let r := root / "r"
  IO.FS.createDirAll r
  Check.Invocation.pinFixtureToolchain r
  IO.FS.writeFile (r / "lakefile.toml")
    "name = \"r\"\ndefaultTargets = [\"R\"]\n\n[[require]]\nname = \"p\"\npath = \"../p\"\n\n\
[[lean_lib]]\nname = \"R\"\n"
  IO.FS.writeFile (r / "R.lean") "import P\ntheorem broken : (1 : Nat) = 2 := rfl\n"
  let driver := (root / "formality-core" / "tool" / "mutation-driver.sh").toString
  let probeTable (entries : List String) : String :=
    s!"#!/usr/bin/env bash\nMUT_PACKAGE_DIR='{p}'\nMUT_PROBE_BUILDS=('{p}' '{r}' '{q}')\n\
MUT_PROBE_SUITES=('{p}:psuite' '{p}:pfail')\nprobes() \{\n" ++ String.join (entries.map (· ++ "\n"))
      ++ s!"}\n. '{driver}'\nprobe_main \"$@\"\n"
  let tbl := root / "probe.sh"
  let run (path : System.FilePath) (args : Array String := #[]) :=
    IO.Process.output { cmd := "bash", args := #[path.toString] ++ args, cwd := some p }
  -- 1. Every verdict, in one run; the probe table lives OUTSIDE the package.
  IO.FS.writeFile tbl (probeTable (probeEntries.map fun (_, a, _) => s!"probe {a}"))
  let o ← run tbl
  checkEq "a probe run exits 0 whatever the verdicts (it is never a gate)" o.exitCode 0
  let lines := (o.stdout.splitOn "\n").filter (·.startsWith "PROBE\t")
  checkEq "one PROBE line per probe" lines.length probeEntries.length
  let excluded := (o.stdout.splitOn "\n").filter (·.startsWith "EXCLUDED\t")
  check "the dependent that does not build, and the suite that fails, unmutated: EXCLUDED, printed"
    (excluded.length == 2 && excluded.any (fun l => (l.splitOn s!"build\t{r}").length > 1)
      && excluded.any (fun l => (l.splitOn "pfail").length > 1)) o.stdout
  for ((l, _, want), line) in probeEntries.zip lines do
    check s!"probe {l}: {want}" ((line.splitOn "\t")[2]? == some want) s!"{line}\n{o.stdout}\n{o.stderr}"
  checkEq "the scratch package's P.lean is restored"
    (← IO.FS.readFile (p / "P.lean")) ((probePkgFiles.lookup "P.lean").getD "")
  -- 2. A probe that does not apply: nothing is judged, exit 2.
  IO.FS.writeFile tbl (probeTable ["probe P.lean 'no such text' 'x'"])
  let st ← run tbl
  check "a probe whose pattern is absent: exit 2, nothing judged"
    (st.exitCode == 2 && !(st.stdout.splitOn "PROBE\t").length > 1) s!"{st.stdout}{st.stderr}"
  -- 3. Equivalents in a hand table: informational when stale, emitted for the
  -- scan with the content id a probe of the same edit has.
  let ptbl := p / "tool" / "mutations.sh"
  let table (es : List String) : String :=
    "#!/usr/bin/env bash\nMUT_LIBS=(P)\nmutations() {\n" ++ String.join (es.map (· ++ "\n"))
      ++ "}\n. \"$(dirname \"$0\")/../../formality-core/tool/mutation-driver.sh\"\nmutation_main \"$@\"\n"
  let eqLive := "equivalent P.lean 'def unused : Nat := 1' 'def unused : Nat := 2' \"control: nothing reads it\""
  let eqStale := "equivalent P.lean 'def gone : Nat := 1' 'def gone : Nat := 2' \"control: stale\""
  IO.FS.writeFile ptbl (table ["mutate \"K1 control\" P.lean 'n + n' 'n + n + 1' breaks", eqLive, eqStale])
  let chk ← run ptbl #["--check"]
  check "--check with a stale equivalent: exit 0, reported as informational"
    (chk.exitCode == 0 && (chk.stdout.splitOn "stale equivalent (informational)").length > 1
      && (chk.stdout.splitOn "2 equivalent(s), 1 stale (informational)").length > 1) s!"{chk.stdout}{chk.stderr}"
  let em ← run ptbl #["--equivalents"]
  let rows := (em.stdout.splitOn "\n").filter (·.startsWith "{")
  checkEq "--equivalents: one JSON line per equivalent, nothing else run" rows.length 2
  let has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let survCid := ((((lines[3]?.getD "").splitOn "\t")[1]?.getD "@").drop 1).toString
  check "an equivalent's content id is the probe's for the same edit (the scan's match key)"
    (has (rows.headD "") s!"\"cid\": \"{survCid}\"") s!"{rows}\n{survCid}"
  check "…and says whether it still applies"
    (has (rows.headD "") "\"applies\": true" && has (rows.getD 1 "") "\"applies\": false") s!"{rows}"
  -- A mutation claimed both ways — a property refuses it, none can — is STALE.
  IO.FS.writeFile ptbl (table ["mutate \"K1 control\" P.lean 'def unused : Nat := 1' 'def unused : Nat := 2' breaks", eqLive])
  let both ← run ptbl #["--check"]
  check "the same edit as `breaks` and `equivalent`: STALE (exit 2)"
    (both.exitCode == 2 && (both.stdout.splitOn "one of the two claims is false").length > 1) s!"{both.stdout}{both.stderr}"
  -- Only equivalents: --check passes, a full run builds nothing.
  IO.FS.writeFile ptbl (table [eqLive])
  let only ← run ptbl #["--check"]
  checkEq "a table of only equivalents passes --check" only.exitCode 0

public def main : IO UInt32 :=
  Check.main "formality-core"
    [ ("reporting", reportingSuite)
    , ("suite-result channel", outcomeSuite)
    , ("rejection discrimination", rejectionSuite)
    , ("byte comparison", bytesSuite)
    , ("forced race (Check.Race)", raceSuite)
    , ("blockOn waits (BlockOn)", blockOnSuite)
    , ("mutation driver: vacuity", mutationDriverSuite)
    , ("mutation driver: probes and equivalents", probeSuite) ]
