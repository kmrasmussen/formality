-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Core
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Core

public section

/-!
# `Effects.Prim` — THE CLASSIFICATION TABLE

**This file is the trust boundary. Everything else is bookkeeping over it.**

Every theorem in `Effects/Theory.lean` is of the form *"assuming each primitive
below is correctly classified, then ..."*. This file is what "correctly
classified" refers to, and it is deliberately:

* **small** — a few dozen entries, each one line of real content;
* **flat** — no derived helpers here; a helper that composes two primitives
  belongs in a downstream module where its capability set is *computed*, not
  asserted;
* **one of two places in the package that call `Eff.unsafeAssume`** — the
  other is `Effects.Registry`'s `Registration.eff`, whose index is the cap of a
  registered primitive's reviewed kind. A primitive another
  package needs is registered there, not added here; the registrations are
  enumerated by `#uses Effects.Registration.register`.

## How to review an entry

For each line, ask: *does the underlying `IO` action do anything not covered by
the declared `CapSet`?* The failure mode is not a mis-typed capability, it is a
**missing** one: `IO.FS.readFile` that also, say, updated an access time would
still be `readsFS`, but `IO.FS.realPath` resolving a symlink chain and thereby
leaking directory existence is *also* `readsFS` and that took a moment's thought.
The entries where the answer was not obvious carry a comment saying so.

## The entries that are deliberately conservative

* `withFile` takes an `IO.FS.Mode`, and the mode decides whether it writes. The
  mode is a *runtime value*, so the type cannot depend on it. Classified
  `[readsFS, writesFS]` — over-approximating — and a `withFileRead` is provided
  that fixes the mode to `.read` at the Lean level and is therefore honestly
  `[readsFS]`. **This is the general pattern**: when an `IO` primitive's effect
  depends on a runtime argument, either over-approximate or provide a
  specialised wrapper that makes the argument static.
* `IO.Process.run` is `[proc]` and nothing else, which *understates* it — see
  the warning on `Cap.proc`. The type system cannot express "and transitively
  everything the child can do."
-/

namespace Effects.Prim

open Effects Effects.Eff

/-! ## ReadsFS -/

/-- Read a whole file as text. -/
def readFile (p : System.FilePath) : Eff [.readsFS] String :=
  unsafeAssume _ (IO.FS.readFile p)

/-- Read a whole file as bytes. -/
def readBinFile (p : System.FilePath) : Eff [.readsFS] ByteArray :=
  unsafeAssume _ (IO.FS.readBinFile p)

/-- Read a file as a line array. -/
def lines (p : System.FilePath) : Eff [.readsFS] (Array String) :=
  unsafeAssume _ (IO.FS.lines p)

/-- Does this path exist? **`readsFS`, not "no effect"**: existence is
    information about the filesystem, and existence oracles are a real
    exfiltration channel (they are how `/proc` fingerprinting works). -/
def pathExists (p : System.FilePath) : Eff [.readsFS] Bool :=
  unsafeAssume _ (System.FilePath.pathExists p)

/-- File metadata: size, mtime, type. -/
def metadata (p : System.FilePath) : Eff [.readsFS] IO.FS.Metadata :=
  unsafeAssume _ (p.metadata)

/-- List a directory. -/
def readDir (p : System.FilePath) : Eff [.readsFS] (Array IO.FS.DirEntry) :=
  unsafeAssume _ (p.readDir)

/-- Resolve a path, following symlinks. `readsFS` because symlink resolution
    observes the existence and targets of every component. -/
def realPath (p : System.FilePath) : Eff [.readsFS] System.FilePath :=
  unsafeAssume _ (IO.FS.realPath p)

/-! ## WritesFS -/

/-- Write text, truncating. -/
def writeFile (p : System.FilePath) (s : String) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.FS.writeFile p s)

/-- Write bytes, truncating. -/
def writeBinFile (p : System.FilePath) (b : ByteArray) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.FS.writeBinFile p b)

/-- Create a directory and its parents. -/
def createDirAll (p : System.FilePath) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.FS.createDirAll p)

/-- Remove a file. -/
def removeFile (p : System.FilePath) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.FS.removeFile p)

/-- Remove a directory tree. -/
def removeDirAll (p : System.FilePath) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.FS.removeDirAll p)

/-- Rename. **Both** capabilities: `rename` observes whether the destination
    exists (that is how it can fail) as well as modifying two directories. -/
def rename (old new : System.FilePath) : Eff [.readsFS, .writesFS] Unit :=
  unsafeAssume _ (IO.FS.rename old new)

/-! ## Handles — where the classification gets interesting

`IO.FS.Handle.mk` takes a `Mode`, a **runtime value**, and the mode decides
whether the handle can write. A type cannot depend on a runtime value, so there
are two honest options and this file takes both:
-/

/-- Open a handle in a caller-chosen mode. Over-approximated to BOTH filesystem
    capabilities, because the mode is not known statically. Prefer
    `openRead` where you can. -/
def openHandle (p : System.FilePath) (m : IO.FS.Mode) :
    Eff [.readsFS, .writesFS] IO.FS.Handle :=
  unsafeAssume _ (IO.FS.Handle.mk p m)

/-- Open a read-only handle. **Defined in `Effects.Core`, not here**, because
    `ReadHandle`'s constructor is private to that module and privacy in Lean is
    per-module: a resource type and its constructors must share a file. Re-export
    only, so the classification table stays the single place to review. -/
abbrev openRead := Eff.ReadHandle.openRead

/-! ## Time -/

/-- The monotonic clock, in milliseconds. -/
def monoMsNow : Eff [.time] Nat :=
  unsafeAssume _ IO.monoMsNow

/-- The monotonic clock in nanoseconds. This is the reading that makes
    `formality-crypto`'s token expiry non-reproducible, and the reason its
    `verifyTokenAt` takes time as a *parameter* instead of reading it — that
    pattern is exactly "make the `time` capability someone else's problem", and
    it generalises: a function that takes its clock reading as an argument has
    `[]` where one that reads the clock has `[.time]`. -/
def monoNanosNow : Eff [.time] Nat :=
  unsafeAssume _ IO.monoNanosNow

/-! ## Random -/

/-- Bytes from the OS CSPRNG (libuv-backed under the runtime Lean ships). -/
def randomBytes (n : USize) : Eff [.random] ByteArray :=
  unsafeAssume _ (IO.getRandomBytes n)

/-! ## Env -/

/-- Read one environment variable. `env`, not `proc`: reading `$DATABASE_URL`
    is a secrets capability that does not need the power to fork. -/
def getEnv (k : String) : Eff [.env] (Option String) :=
  unsafeAssume _ (IO.getEnv k)

/-! ## Proc — the escalation capability

Anything here can start a program with every capability the OS grants the
process, so `proc` is not "one more capability" at the OS level even though the
type system treats it as one. Grant it deliberately.
-/

/-- Run a program to completion and capture its output. -/
def runProcess (a : IO.Process.SpawnArgs) : Eff [.proc] String :=
  unsafeAssume _ (IO.Process.run a)

/-! ## Console

`stdout`/`stderr` are file descriptors, so writing to them is `writesFS` under
the letter of the classification. They get their own line rather than being
silently folded in, because "this handler may print a log line" and "this
handler may overwrite files" are decisions a reviewer wants to make separately.
The choice made here is to classify console output as `writesFS` anyway,
because splitting it into a capability of its own made the guarantee weaker
rather than stronger: stdout is a file descriptor the process can be started
with pointing at any file, so "may print" granted separately from "may write
files" claims a separation the OS does not provide.
-/

/-- Print a line to stdout. -/
def println (s : String) : Eff [.writesFS] Unit :=
  unsafeAssume _ (IO.println s)

/-! ## Pure lifting

Not a primitive: `pure` already inhabits every `Eff ε α`. Named for readability
at call sites where the reader benefits from seeing that no capability is used.
-/

/-- A computation using no capabilities at all. -/
def noEffect (a : α) : Eff [] α := Pure.pure a

end Effects.Prim
