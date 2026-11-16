-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
-- Run-time Lean-free: pinned by `CoreAll`'s `#forbid_runtime_imports` walk,
-- not by `#lean_free_at_runtime` here. That guard's `meta import LeanFree`
-- would put `Lean` in the closure of every legacy (non-`module`) importer,
-- which holds its imports at every phase, so that importer's initializer
-- would call `lean_initialize()`: a legacy root is never slim.

/-!
# `Check.Scratch` — where a suite may write

## The defect this replaces

A database package's suite once failed with *"attempt to write a readonly
database"* and passed when re-run alone. Several checkouts' CI runs were
running at once, and suites in four packages opened SQLite files at fixed
names under `/tmp`, so one run's suite deleted or locked the file another
run's suite was writing. A fixed scratch path is two processes agreeing by
convention that they will never run at the same time; the CI
broke the convention the day it allowed concurrent runs. Under a CI run that
runs suites in parallel they would collide *within one run*.

## The rule

**A suite writes scratch files only under `Check.Scratch.dir`**, which is the
directory the suite's runner (the gate: a CI job, or a person with
`mktemp -d`) created for this one suite invocation and named in
`FL_SCRATCH` (`envVar`). The workspace's gate creates it fresh per `(package, executable)`
run, removes it when the suite passes and keeps it — printing its path — when
the suite fails. The gate also points `TMPDIR` at a sibling directory, so
`IO.FS.createTempDir`/`withTempDir` (which honour `TMPDIR`; measured on Lean
4.33) land inside the same per-invocation tree and are cleaned up with it.

## Why it refuses rather than falling back

`dir` **throws** when `FL_SCRATCH` is unset, empty, relative, or names a shared
temp root itself (`/tmp`, `/var/tmp`, `/dev/shm`, `/`). It never invents a
directory. Two alternatives were considered and rejected:

* **Fall back to `/tmp`.** Reintroduces the defect exactly: two runs without
  the variable share one directory again, silently.
* **Fall back to a fresh `createTempDir`.** Collision-free, but then a gate that
  stopped passing `FL_SCRATCH` (a refactor of the runner, or a new one) would
  go unnoticed: suites would scatter directories the gate neither
  cleans nor keeps, and the "kept on failure" directory would be empty exactly
  when someone opens it. Refusing makes every suite a check that the gate kept
  its half of the contract.

The cost is that a suite run by hand needs one variable:
`FL_SCRATCH=$(mktemp -d) lake exe <suite>`. The refusal says so.

## What is proved and what is not

`classify` is the decision, and it is pure. `classify_ok` proves it never
returns a directory it was not given (the property a fallback violates), and
`scratchSpec` exhibits the fallback-to-`/tmp` implementation and proves that
property rejects it.

Not provable: that two *processes* never share a path. That is a property of the
gate's environment and the filesystem, not of any Lean term. It is covered by
the gate creating one directory per invocation and, in the workspace, by a
static check that fails on any Lean source naming a literal `/tmp` path (the
`-- not-scratch:` comments below mark the deliberate ones).

The shared-root guard is lexical: a symlink to `/tmp` passes it. It is a guard
against a mistyped variable, not a security boundary.
-/

public section

namespace Check.Scratch

/-- The environment variable the gate uses to name the per-invocation scratch
directory. Spelled here once for Lean; a runner spells it once more in its own language. A
disagreement is not silent: every suite that writes scratch would refuse. -/
def envVar : String := "FL_SCRATCH"

/-- Why a scratch directory was refused. -/
inductive Refusal where
  /-- `FL_SCRATCH` is absent or empty: this process was not started by the
  gate, or the gate did not keep its half of the contract. -/
  | unset
  /-- Not an absolute path: it would resolve against whatever the suite's
  working directory happens to be. -/
  | relative (path : String)
  /-- It names a shared temp root itself, which every other run also sees. -/
  | sharedRoot (path : String)
  /-- It does not exist or is not a directory. -/
  | notADirectory (path : String)
deriving DecidableEq, Repr, Inhabited

/-- The directories a scratch directory must not BE: every process on the
machine sees them. A directory *under* one is fine — that is what the gate
creates. -/
def sharedRoots : List String := ["/", "/tmp", "/var/tmp", "/dev/shm"]  -- not-scratch: the roots this module REFUSES

/-- Lexical normal form of an absolute path, as components: empty and `.`
segments dropped, `..` pops. No filesystem access, so a symlink is not
resolved (see the module docstring). -/
def components (p : String) : List String :=
  ((p.splitOn "/").foldl step []).reverse
where
  step (acc : List String) (seg : String) : List String :=
    if seg == "" || seg == "." then acc
    else if seg == ".." then acc.drop 1
    else seg :: acc

/-- **The decision**, pure: the value of `FL_SCRATCH` to a directory or a
refusal. Never produces a path other than the one it was given. -/
def classify : Option String → Except Refusal System.FilePath
  | none => .error .unset
  | some v =>
    if v.isEmpty then .error .unset
    else if !v.startsWith "/" then .error (.relative v)
    else if sharedRoots.any (fun r => components r == components v) then .error (.sharedRoot v)
    else .ok ⟨v⟩

/-- An unset variable is refused, never defaulted.

`(rfl)`, not `rfl`: a theorem whose body is syntactically `rfl` is tagged
`@[defeq]` for `dsimp`, and in a module an exported `@[defeq]` theorem requires
every definition it unfolds to be exposed (`Lean/DefEqAttrib.lean`). Nothing
downstream computes with `classify`; importers reach the rule through this
theorem and `classify_ok`, so it stays unexposed and this is an ordinary
equation. -/
theorem classify_none : classify none = .error .unset := (rfl)

/-- **`classify` never invents a directory.** Whatever it accepts is exactly the
value the gate passed. This is the property a fallback (to `/tmp`, or to any
default) violates. -/
theorem classify_ok {v : Option String} {p : System.FilePath}
    (h : classify v = .ok p) : v = some p.toString := by
  cases v with
  | none => cases h
  | some s =>
    simp only [classify] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

/-- What a scratch-directory decision must satisfy: it accepts only the value it
was handed. -/
def NeverInvents (f : Option String → Except Refusal System.FilePath) : Prop :=
  ∀ v p, f v = .ok p → v = some p.toString

/-- The plausible wrong implementation: "if the gate did not say, use `/tmp`".
It is what every suite in this tree once did, and it is the shortcut a
person adds the first time a suite refuses to run by hand. -/
def fallbackToTmp (v : Option String) : Except Refusal System.FilePath :=
  .ok ⟨v.getD "/tmp"⟩  -- not-scratch: the wrong implementation, as data

/-- `classify` satisfies `NeverInvents`; `fallbackToTmp` provably does not. -/
def scratchSpec : Formality.Spec (Option String → Except Refusal System.FilePath) where
  prop := NeverInvents
  impl := classify
  satisfies := fun _ _ h => classify_ok h
  counter := fallbackToTmp
  rejects := by
    intro h
    -- No variable at all: the fallback answers `/tmp`, which nobody passed.
    have := h none ⟨"/tmp"⟩ rfl  -- not-scratch: the wrong implementation, as data
    cases this

/-- The refusal, if any — for the `#guard`s below (`Except` has no `BEq`). -/
def refusalOf : Except Refusal System.FilePath → Option Refusal
  | .error r => some r
  | .ok _ => none

-- The lexical guard, evaluated at build time (`String.splitOn` does not reduce
-- in the kernel, so these are `#guard`s rather than theorems).
#guard refusalOf (classify (some "/tmp")) == some (.sharedRoot "/tmp")  -- not-scratch: a refusal test
#guard refusalOf (classify (some "/tmp/")) == some (.sharedRoot "/tmp/")  -- not-scratch: a refusal test
#guard refusalOf (classify (some "//tmp/./")) == some (.sharedRoot "//tmp/./")
#guard refusalOf (classify (some "/tmp/x/..")) == some (.sharedRoot "/tmp/x/..")  -- not-scratch: a refusal test
#guard refusalOf (classify (some "/")) == some (.sharedRoot "/")
#guard refusalOf (classify (some "/dev/shm")) == some (.sharedRoot "/dev/shm")  -- not-scratch: a refusal test
#guard refusalOf (classify (some "")) == some .unset
#guard refusalOf (classify (some "tmp/x")) == some (.relative "tmp/x")
#guard ((classify (some "/tmp/fl-run.1/orm.txnrace/scratch")).toOption.map (·.toString))  -- not-scratch: an acceptance test (a dir UNDER /tmp is fine)
  == some "/tmp/fl-run.1/orm.txnrace/scratch"  -- not-scratch: an acceptance test (a dir UNDER /tmp is fine)

/-- How to say a refusal, including what to do about it. -/
def Refusal.explain : Refusal → String
  | .unset => s!"{envVar} is not set. A suite writes scratch files only under the \
per-invocation directory its runner creates and names in {envVar}; it does \
not fall back to /tmp, because a fixed shared path is how concurrent runs of \
the same suites collide. To run this suite by hand: \
{envVar}=$(mktemp -d) lake exe <suite>"
  | .relative p => s!"{envVar}={p} is not an absolute path; it would resolve \
against the suite's working directory."
  | .sharedRoot p => s!"{envVar}={p} names a shared temp root itself, which \
every concurrent run also sees. Point it at a fresh directory: \
{envVar}=$(mktemp -d)."
  | .notADirectory p => s!"{envVar}={p} does not exist or is not a directory. \
The gate creates it before starting the suite; by hand, use $(mktemp -d)."

/-- **This suite invocation's scratch directory**, from `FL_SCRATCH`. Throws
(never defaults) when the variable is missing or unusable; see the module
docstring for why. -/
def dir : IO System.FilePath := do
  match classify (← IO.getEnv envVar) with
  | .error r => throw (IO.userError r.explain)
  | .ok d =>
    unless ← d.isDir do throw (IO.userError (Refusal.notADirectory d.toString).explain)
    return d

/-- A named file or subdirectory inside `dir`. The name is relative to the
scratch directory; nothing else on the machine shares it. -/
def path (name : String) : IO System.FilePath :=
  return (← dir) / name

end Check.Scratch
