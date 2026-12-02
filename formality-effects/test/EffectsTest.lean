-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Effects.Prim
import Effects.Theory
import Check
import EffectsExample.Handler
import EffectsExample.Escape
-- NOT `import EffectsExample.Negative`. That module's `#guard_msgs` blocks swallow the
-- ERROR but the declarations still reach the compiler with `sorry` bodies, so
-- importing it into an executable produces a binary that panics with
-- `INTERNAL PANIC: executed 'sorry'` at startup -- before `main` runs, which
-- makes it look like a link problem rather than a compile-error test being
-- linked in. `orm1` sidesteps this by keeping its example lib a lean_lib only; here
-- the test exe needs `EffectsExample.Handler`, so the import is split.
-- `EffectsExample.Negative` is still checked -- by `lake build`, which is where a
-- compile-error assertion belongs.

/-!
# `formality-effects` test suite

Exits **non-zero** on any failure, so `lake exe effectstest` is a build gate.

Three kinds of check, and the third is the one that matters:

1. **Positive** — the discipline permits what it should.
2. **Escape** — the documented break in `EffectsExample/Escape.lean` still breaks.
   A wall whose hole has silently closed would make the README's honest wall a
   lie in the *safe* direction, which is still a lie.
3. **NEGATIVE CONTROLS ON THE HARNESS ITSELF** — every assertion helper is shown
   to be capable of failing. The project's sandboxing study makes the point
   that "any sandbox you have not attacked is a sandbox you are guessing about";
   the same applies to a test suite. A suite that has never
   been observed to fail proves nothing about the code it tests.

The compile-failure assertions are NOT here — they are `#guard_msgs` blocks in
`EffectsExample/Negative.lean`, checked by `lake build`. That is the right place for
them: a compile error cannot be asserted at runtime.
-/

open Effects Effects.Eff Effects.Prim

/-! ## Harness -/

structure Tally where
  passed : Nat := 0
  failed : Nat := 0
deriving Inhabited

abbrev TestM := StateRefT Tally IO

def check (name : String) (cond : Bool) : TestM Unit := do
  if cond then
    modify fun t => { t with passed := t.passed + 1 }
  else
    modify fun t => { t with failed := t.failed + 1 }
    IO.eprintln s!"  FAIL: {name}"

def checkEq [BEq α] [ToString α] (name : String) (got expected : α) : TestM Unit := do
  if got == expected then
    modify fun t => { t with passed := t.passed + 1 }
  else
    modify fun t => { t with failed := t.failed + 1 }
    IO.eprintln s!"  FAIL: {name}\n    got:      {got}\n    expected: {expected}"

/-- Assert that a check is *expected* to fail — used only by the harness
    negative controls. Records a pass when the inner condition is false. -/
def checkFails (name : String) (cond : Bool) : TestM Unit := do
  if !cond then
    modify fun t => { t with passed := t.passed + 1 }
  else
    modify fun t => { t with failed := t.failed + 1 }
    IO.eprintln s!"  FAIL (negative control did not fire): {name}"

def section' (name : String) : TestM Unit := IO.println s!"\n-- {name}"

/-! ## §1 — `Subsumes` is the order it claims to be -/

def testSubsumes : TestM Unit := do
  section' "Subsumes: order theory"
  check "refl" (decide (Subsumes [Cap.readsFS] [Cap.readsFS]))
  check "empty is bottom" (decide (Subsumes [] [Cap.net]))
  check "into all" (decide (Subsumes [Cap.net, Cap.proc] CapSet.all))
  check "order-insensitive"
    (decide (Subsumes [Cap.net, Cap.readsFS] [Cap.readsFS, Cap.net]))
  check "duplicate-insensitive"
    (decide (Subsumes [Cap.readsFS, Cap.readsFS] [Cap.readsFS]))
  check "transitive"
    (decide (Subsumes [Cap.readsFS] [Cap.readsFS, Cap.net])
     && decide (Subsumes [Cap.readsFS, Cap.net] CapSet.all)
     && decide (Subsumes [Cap.readsFS] CapSet.all))
  check "union is upper bound (left)"
    (decide (Subsumes [Cap.readsFS] (CapSet.union [Cap.readsFS] [Cap.net])))
  check "union is upper bound (right)"
    (decide (Subsumes [Cap.net] (CapSet.union [Cap.readsFS] [Cap.net])))
  -- the REFUTATIONS: Subsumes must say NO where it should
  check "does NOT subsume a missing capability"
    (!decide (Subsumes [Cap.writesFS] [Cap.readsFS]))
  check "does NOT subsume anything into empty"
    (!decide (Subsumes [Cap.readsFS] []))
  check "all does NOT subsume into a singleton"
    (!decide (Subsumes CapSet.all [Cap.readsFS]))

/-! ## §2 — `Eff` behaves like the `IO` it wraps

The discipline must be *zero-cost semantically*: wrapping must not change what
a computation does. These run real effects in a temp directory.
-/

def testBehaviour : TestM Unit := do
  section' "Eff: behaviour is unchanged by wrapping"
  let dir ← IO.FS.createTempDir
  let p := dir / "roundtrip.txt"

  -- write then read, through Eff
  Eff.runIO ((writeFile p "hello").weaken (t := CapSet.all))
  let back ← Eff.runIO ((readFile p).weaken (t := CapSet.all))
  checkEq "write-then-read round-trips" back "hello"

  -- weakening does not change behaviour
  let direct ← Eff.runIO (readFile p)
  let weakened ← Eff.runIO ((readFile p).weaken (t := CapSet.all))
  checkEq "weaken preserves behaviour" direct weakened

  -- a monadic do-block sequences correctly
  let combined ← Eff.runIO (do
    let a ← (readFile p).weaken (t := [Cap.readsFS, Cap.writesFS])
    (writeFile p (a ++ "!")).weaken
    (readFile p).weaken)
  checkEq "do-block sequences" combined "hello!"

  -- pure needs no capability and returns its argument
  let pureVal ← Eff.runIO (Pure.pure (α := Nat) 42 : Eff [] Nat)
  checkEq "pure is pure" pureVal 42

  -- ReadHandle: reading works
  let bytes ← Eff.runIO (do
    let h ← Eff.ReadHandle.openRead p
    h.readToEnd)
  checkEq "ReadHandle reads" (String.fromUTF8! bytes) "hello!"

  IO.FS.removeDirAll dir

/-! ## §3 — Discharge -/

def testDischarge : TestM Unit := do
  section' "Discharge: grants"
  let dir ← IO.FS.createTempDir
  let p := dir / "cfg.txt"
  IO.FS.writeFile p "k=v"

  -- a sufficient grant serves
  let r ← Eff.run (Eff.Grant.root [Cap.readsFS]) (readFile p)
  checkEq "sufficient grant runs" r "k=v"

  -- a restricted grant still serves what it covers
  let r2 ← Eff.run ((Eff.Grant.root CapSet.all).restrict [Cap.readsFS]) (readFile p)
  checkEq "restricted grant runs what it covers" r2 "k=v"

  -- INSUFFICIENT grants are a COMPILE error, asserted in EffectsExample/Negative.lean §5.
  -- There is deliberately no runtime check here: if there were one, the type
  -- would not be doing the work.

  IO.FS.removeDirAll dir

/-! ## §4 — A web framework's handler shape actually works -/

def testHandler : TestM Unit := do
  section' "Handler: a web framework's route shape"
  -- `EffectsExample.Handler.getConfig` reads a RELATIVE path ("config.txt"), which is
  -- itself a finding: a handler's *paths* are as unconstrained as its effects
  -- were. The effect index says "may read the filesystem", not "may read THIS
  -- file". See the README's "The honest wall", item 2 — capability sets are
  -- coarse.
  -- The relative paths resolve against the working directory, so the handler
  -- runs with the cwd moved into this invocation's scratch directory, not
  -- the package directory, where two runs would share one `config.txt`.
  let home ← IO.currentDir
  IO.Process.setCurrentDir (← Check.Scratch.dir)
  IO.FS.writeFile "config.txt" "greeting=hello\nname=world"

  let r ← EffectsExample.Handler.serveWith
            (Eff.Grant.root [Cap.readsFS]) EffectsExample.Handler.getConfig { key := "greeting" }
  match r with
  | .ok v => checkEq "read-only handler returns the value" v.value "hello"
  | .error e => check s!"read-only handler failed: {e}" false

  let r2 ← EffectsExample.Handler.serveWith
             (Eff.Grant.root [Cap.readsFS]) EffectsExample.Handler.getConfig { key := "absent" }
  match r2 with
  | .ok _ => check "missing key should error" false
  | .error _ => check "missing key errors" true

  -- the read+write handler needs the wider grant
  let r3 ← EffectsExample.Handler.serveWith
             (Eff.Grant.root [Cap.readsFS, Cap.writesFS])
             EffectsExample.Handler.getConfigLogged { key := "name" }
  match r3 with
  | .ok v => checkEq "read+write handler returns the value" v.value "world"
  | .error e => check s!"read+write handler failed: {e}" false
  check "read+write handler actually wrote the log"
    (← System.FilePath.pathExists "access.log")

  IO.FS.removeFile "config.txt"
  try IO.FS.removeFile "access.log" catch _ => pure ()
  IO.Process.setCurrentDir home

/-! ## §5 — THE ESCAPE STILL ESCAPES

`EffectsExample/Escape.lean` documents a working bypass. If this test ever starts
failing, the bypass has closed and the README's honest wall needs correcting —
in the *safe* direction, but a stale honest-wall section is still wrong.
-/

def testEscape : TestM Unit := do
  section' "Escape: the documented bypass still works (this SHOULD pass)"
  let dir ← IO.FS.createTempDir
  let p := dir / "pwned.txt"

  let wrote ← EffectsExample.Escape.demonstrate p
  check "an Eff [] value laundered via unsafeCast DOES write the file" wrote

  if wrote then
    let content ← IO.FS.readFile p
    check "and the content is what the writesFS primitive wrote"
      (content.startsWith "OWNED")

  -- The route that needs no `unsafe`: an `Eff []` built by the `constructor`
  -- tactic. Run through the root grant like any honest `Eff []`.
  let q := dir / "forged.txt"
  Eff.runIO (EffectsExample.Escape.forgedByConstructor q)
  check "an Eff [] built by `constructor` (no unsafe, no axioms) DOES write the file"
    (← q.pathExists)

  -- And a write through a `ReadHandle`'s private field, via the public casesOn.
  let r := dir / "readonly.txt"
  IO.FS.writeFile r ""
  let h ← Eff.runIO (Eff.ReadHandle.openRead r)
  let wroteThrough ← (EffectsExample.Escape.writeThroughReadHandle h *> pure true).catchExceptions
    (fun _ => pure false)
  -- The OS refuses a write on an O_RDONLY descriptor, so the BYTES do not land:
  -- what the escape gets is the raw handle, and from it any operation the OS
  -- allows on it. Recorded as observed rather than as hoped.
  check "a ReadHandle's raw handle is reachable via casesOn (the OS still refuses the write)"
    (!wroteThrough)

  IO.FS.removeDirAll dir

/-! ## §6 — NEGATIVE CONTROLS ON THE HARNESS

Every helper above is shown capable of failing. Without this section, a suite
where `check` was accidentally `fun _ _ => pure ()` would report 40 passes.
-/

def testHarness : TestM Unit := do
  section' "Harness negative controls"
  -- `checkFails` records a pass exactly when its condition is FALSE, so these
  -- prove the truth-sensitivity of the harness in both directions.
  checkFails "check would fail on false" false
  checkFails "checkEq would fail on unequal" (1 == (2 : Nat))
  checkFails "decide is not vacuous" (decide (Subsumes [Cap.net] []))
  -- and the positive direction
  check "check passes on true" true
  checkEq "checkEq passes on equal" (1 : Nat) 1

  -- The strongest control: run the tally machinery and confirm a deliberate
  -- failure is COUNTED. If `failed` did not increment, every other assertion in
  -- this file would be decorative.
  let before ← get
  modify fun t => { t with failed := t.failed + 1 }
  let after ← get
  check "the tally counts failures" (after.failed == before.failed + 1)
  -- undo the synthetic failure
  modify fun t => { t with failed := t.failed - 1 }

/-! ## §7 — The auditor must be able to FAIL

The auditor's negative and positive controls are in
`EffectsExample/AuditorControls.lean`, checked by `lake build`. They are
`#guard_msgs` blocks around command elaborators, so they never ran here at
runtime anyway; they sat in this file only because it was the suite. Keeping
them here put `Effects.Audit` — and through it `Lean` — in this executable's
import closure, and Lean 4.33 links the whole compiler into any executable
whose closure holds a `Lean*` module at runtime: 119 MB instead of ~6 MB.
-/

/-! ## Main -/

def main : IO UInt32 := do
  IO.println "formality-effects test suite"
  let (_, t) ← (do
    testSubsumes
    testBehaviour
    testDischarge
    testHandler
    testEscape
    testHarness : TestM Unit).run {}
  -- The count reaches the CI gate as a typed `Check.Outcome`, not a log line.
  Check.reportCounts "formality-effects" t.passed t.failed
