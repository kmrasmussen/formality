-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Check.Outcome
public import Check.Scratch
-- Run-time Lean-free, as `Check.Outcome` and `Check.Scratch` are: pinned by
-- `CoreAll`'s `#forbid_runtime_imports` walk.

/-!
# `Check.Invocation` — what a gate gives one suite invocation

A suite is run by a gate, and the two keep a contract: the gate names a result
file (`Check.Outcome.envVar`, read back by `Check.Reported.read`), a private,
empty scratch directory (`Check.Scratch.envVar`, which `Check.Scratch.dir`
refuses to run without), and points `TMPDIR` beside it, so scratch a tool
makes without naming `FL_SCRATCH` lands in the same kept-on-failure tree
(CI.md §13). And it runs the suite in its package directory (`packageDir`).

There are two gates: `fl-sched` (Lake) and the Bazel twin, whose test runs
`fl-suite run`. Each used to spell the variables itself; `env` is the one
spelling, so a third runner, or a renamed variable, cannot leave one gate
setting a name no suite reads — which would not be silent (every suite would
refuse or report nothing) but would be a red gate for a reason nobody wrote
down.

The directory layout is the gate's (`fl-sched`: `$LOGS/scratch/<pkg>.<exe>.XXXXXX`,
Bazel: the test's `$TEST_TMPDIR`); what lies inside one invocation's
directory is fixed here (`layout`).
-/

public section

namespace Check.Invocation

/-- The three paths of one invocation, inside the directory a gate made for
it: the scratch directory, the `TMPDIR`, and the result file. -/
structure Layout where
  scratch : System.FilePath
  tmp : System.FilePath
  result : System.FilePath
deriving Repr, Inhabited

/-- The layout inside an invocation directory `dir`: `dir/scratch`,
`dir/tmp`, `dir/outcome`. The result file is a sibling of the scratch
directory, never inside it: a suite that empties its scratch directory
cannot delete its own verdict. -/
def layout (dir : System.FilePath) : Layout :=
  { scratch := dir / "scratch", tmp := dir / "tmp", result := dir / "outcome" }

/-- The environment of one invocation: the variables a gate sets on top of
its own (`PATH` and the rest are the runner's business). -/
def env (l : Layout) : Array (String × Option String) :=
  #[(Outcome.envVar, some l.result.toString),
    (Scratch.envVar, some l.scratch.toString),
    ("TMPDIR", some l.tmp.toString)]

/-- **The suite's package directory: its working directory.** Every gate runs
a suite there (`fl-sched`: `<root>/<pkg>`; the Bazel twin: `<pkg>` in its
runfiles, holding the package's files at their tree paths), and a person runs
`lake exe <suite>` there. So a suite reads its own files — `tool/…`, vectors,
`lean-toolchain` — relative to this, never relative to its own executable:
`IO.appPath` climbed four levels assumes Lake's `<pkg>/.lake/build/bin/<exe>`
output layout, which is a fact about one build tool (under Bazel the binary is
in `bazel-out/`), and silently finds the wrong tree in any other.

Refuses, naming the directory, unless a lakefile is there: a suite started
from elsewhere fails before reading anything. -/
def packageDir : IO System.FilePath := do
  let d ← IO.currentDir
  if (← (d / "lakefile.lean").pathExists) || (← (d / "lakefile.toml").pathExists) then
    return d
  throw <| IO.userError s!"a suite runs in its package directory, and {d} holds no \
lakefile.lean or lakefile.toml — run it from its package (`cd <pkg> && lake exe <suite>`)"

/-- Make the layout's directories under `dir` (fresh: the caller made `dir`)
and remove any stale result: a result left from an earlier run would speak for
a suite this run never heard from. -/
def prepare (dir : System.FilePath) : IO Layout := do
  let l := layout dir
  IO.FS.createDirAll l.scratch
  IO.FS.createDirAll l.tmp
  try IO.FS.removeFile l.result catch _ => pure ()
  return l

end Check.Invocation
