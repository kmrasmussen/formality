-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- Run-time Lean-free, as `Check.Outcome` and `Check.Scratch` are: pinned by
-- `CoreAll`'s `#forbid_runtime_imports` walk.

/-!
# `Check.Reads` — the files a suite declares it reads outside its package

A suite reads its package's tree. A suite that also reads a file elsewhere — a
dependency's fixture, the checkout's `flake.nix`, a specification another
package vendors — declares it: a list file in its package, one tree-relative
path per line (`BuildGraph.SuiteReads`, the manifest's `Facts.reads`). Both
gates key the suite on the list's files: the Lake gate digests them into its
verdict key, and the Bazel twin gives the suite exactly its package and these
files, nothing of its dependencies' trees — so a read that is
not listed fails there by the missing file's name.

Neither gate can see what a process reads, so the list's honesty is the
suite's: before reading any listed file it calls `require` with the paths it
is about to read, and a list that says otherwise is refused, not run. A stale
list is a stale key; refusing it is the only place the drift can be caught.

`parseList` is the format's one reader, used by the gates
(`BuildGraph.SuiteReads.parseList`) and by every suite through `require`.
-/

public section

namespace Check.Reads

/-- The paths a reads list holds: one per line, surrounding whitespace
trimmed; blank lines and lines starting with `#` are not paths. -/
def parseList (text : String) : List String :=
  ((text.splitOn "\n").map (·.trimAscii.toString)).filter fun l => !l.isEmpty && !l.startsWith "#"

#guard parseList "# generated\n\na/B.lean\n  c/d.txt \n#x\n" == ["a/B.lean", "c/d.txt"]
#guard parseList "" == []

/-- **Refuse a list that is not what this suite reads.** `list` is the suite's
reads list (relative to its working directory, the package directory);
`reads` is exactly the tree-relative paths it is about to read, in the list's
order. `.error` names both, so the fix is visible in the message. -/
def require (list : System.FilePath) (reads : List String) : IO (Except String Unit) := do
  let text ← try IO.FS.readFile list catch e =>
    return .error s!"{list} is unreadable ({e}): its declared reads are unknown, so nothing is read"
  let listed := parseList text
  if listed == reads then return .ok ()
  return .error s!"{list} lists {listed}, but this suite reads exactly {reads}: \
the gates key the suite on the list, so it is refused rather than run"

end Check.Reads
