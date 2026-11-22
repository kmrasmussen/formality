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

/-- **The package's Lean toolchain, as the tree states it**: its
`lean-toolchain`, trimmed. This is what elan resolved to build this suite (the
gate runs it in `packageDir`), so it is the one name that selects the Lean the
suite was compiled by — whether that is a release (`leanprover/lean4:v4.35.0`)
or a Lean built from source and linked into elan under a name of its own.

`Lean.toolchain` is NOT that name, and must not be written into a fixture: it
is assembled from the compiler's version fields, so a source-built Lean that
reports version 4.35.0 as a release says `leanprover/lean4:v4.35.0` too, and a
fixture pinned to it is built by the stock release while the suite reading it
was built by the other — `incompatible header` at best, the wrong compiler
tested at worst. (An elan name of the tree's own cannot be printed by
`Lean.toolchain`: a name with `:` is an elan remote channel.) -/
def toolchain : IO String := do
  let f := (← packageDir) / "lean-toolchain"
  let t ← try IO.FS.readFile f
    catch e => throw <| IO.userError s!"{f}: {e}; a suite's package states its Lean toolchain there"
  let t := t.trimAscii.toString
  if t.isEmpty then
    throw <| IO.userError s!"{f} is empty; a suite's package states its Lean toolchain there"
  return t

/-- **Pin a fixture package to the Lean that built this suite**, and check it.
Writes `dir/lean-toolchain` as the package's own (`toolchain`) — the fixture
is then built, through elan's `lake`, by whatever that name selects — and asks
elan in `dir` for `lean --githash`, refusing unless it is this executable's
own `Lean.githash`. The githash is the identity Lean itself checks in every
`.olean` header, so the comparison is the property the pin exists for: "the
fixture's compiler is the suite's". A suite that pinned a fixture any other
way (a literal, `Lean.toolchain`) would fail here by name instead of deep
inside a fixture build.

A fixture that must NOT be built by the suite's Lean (a test of another
toolchain) writes its own `lean-toolchain` and does not call this. -/
def pinFixtureToolchain (dir : System.FilePath) : IO Unit := do
  let tc ← toolchain
  IO.FS.writeFile (dir / "lean-toolchain") (tc ++ "\n")
  let o ← try IO.Process.output { cmd := "lean", args := #["--githash"], cwd := some dir }
    catch e => throw <| IO.userError s!"{dir}: could not run `lean --githash` ({e}); \
the fixture is built through elan, which must be on PATH"
  let got := o.stdout.trimAscii.toString
  if o.exitCode != 0 || got.isEmpty then
    throw <| IO.userError s!"{dir}: elan could not run the fixture's Lean `{tc}` \
(exit {o.exitCode}): {o.stderr.trimAscii}"
  if got != Lean.githash then
    throw <| IO.userError s!"{dir}: the fixture's Lean (`{tc}`, commit {got}) is not the Lean \
that built this suite (commit {Lean.githash}); its .olean files would not load here"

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
