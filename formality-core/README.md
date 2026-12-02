# formality-core

The Formality Project's method as a library: the small vocabulary and the
build-time checks that every other package uses to state its guarantees and to
check that they mean something — `Formality.Spec`, the `Check` suite harness,
`#mints`, `#forbid_imports`, `ModuleView` and `#lean_free_at_runtime`. It
holds no domain types and requires nothing but Lean and `Std`, because every
runtime package in the tree depends on it.

## What it is

formality-core is the Formality Project's *method* rather than one of its
layers: the small vocabulary and the build-time checks that every other
Formality package uses to state its guarantees and to check that they mean
something. It holds no domain types. The test for anything added here is
whether a package proving facts about something unrelated (a haulage fleet, a
git object store) would use it to state or check those facts.

It requires no other package: Lean's core and `Std`, from the toolchain,
are everything it imports. Its run-time libraries (`Spec`, `Check`,
`Check.Race`, `BlockOn`) do not import `Lean` at all; the elaboration-time
commands import it at the `meta` phase only, so they add nothing to an
executable's run-time closure. That property is itself pinned (`CoreAll`,
below). The analysis modules behind the commands (`Mints.Analysis`,
`ImportGuard.Analysis`, `DiscardedWait.Analysis`, `DiscardedWait.Olean`,
`ModuleView`) are functions of Lean's own data and import `Lean` directly;
only a tool that runs them in an executable pays for that.

What it provides:

| Module | What it is |
|---|---|
| `Spec` | `Formality.Spec`: a property over implementations, bundled with the real implementation, a proof that it satisfies the property, a *plausible wrong* implementation, and a proof that the property rejects it. A theorem that has to show its teeth. |
| `Spec.Yields` | `Formality.Yields P act`: every success of an `IO` action satisfies `P`, stated by how the action is built (`ok`, `error`, `map`, `mapOk`, `bind`, `bindOk`), for actions that cannot be run inside a proof. |
| `Check` (+ `Check.Outcome`, `Check.Scratch`) | The test-suite harness: assertions that collect messages, a negative control (`selfCheck`) that confirms the harness notices failures, rejection checks that assert *why* an input was refused, and a suite result written as a typed value with a proved round trip. `Check.Scratch` is the per-run scratch directory a suite may write to. **Importing `Check` makes an executable a suite, and suites link Lean as the toolchain's shared library** (`suiteLink` in `lakefile.lean`; CI.md §21): the module `Check` is its own library for that reason, and the contract its runners read (`Check.Outcome`, `.Scratch`, `.Invocation`, `.Race`) is the library `CheckContract`, which links nothing extra. Production code must not import `Check`; the gate refuses a non-suite executable that needs `libleanshared`. |
| `Check.Race` | A race's positive control under a *forced* schedule: `forced n act` makes `n` threads meet at a rendezvous, so a test can assert the exact count of the losing interleaving instead of hoping a `sleep` produces it. |
| `Mints` | `#mints T`: every declaration in the environment whose kernel term applies `T`'s constructor; pinned under `#guard_msgs`, a type's set of constructors-of-values becomes a build fact. |
| `ImportGuard` | `#forbid_imports R`: a layering rule ("nothing under `R` is in this file's import closure") as a build fact. `#forbid_runtime_imports from M : R`: the same over `M`'s run-time import closure only. |
| `ModuleView` | Whether an environment sees every body and every import. The checks above refuse to answer from a partial view rather than reporting a pass. |
| `KernelDecide` | `kernel_decide`: `decide +kernel` without the elaborator-side failure diagnosis, which in Lean 4.35 is unbounded in memory. |
| `LeanFree` | `#lean_free_at_runtime`: fails if this module's emitted initializer would call `lean_initialize()` (and so link all of libLean into every executable that reaches it). It evaluates the compiler's own predicate. |
| `DiscardedWait` | `#forbid_discarded_waits` and its analysis: refuses a `Std.Async` wait (`block`, `wait`) whose result and error are both discarded, which the compiler deletes. |
| `BlockOn` | `Formality.blockOn` and siblings: wait for a `Std.Async` computation with `IO.wait`, an effect the compiler cannot delete. The remedy `DiscardedWait` names. |

The package also ships `tool/mutation-driver.sh` and
`tool/mutation-classify.py`, the driver the Formality packages use for their
hand-mutation tables: each entry is a plausible wrong edit to the source and
the build failure (or test failure) that must refuse it, and the classifier
decides whether a failed build was a genuine refusal or merely a name, parse
or type error at the edit itself. The driver needs a Linux userland: bash ≥ 4,
GNU coreutils (`timeout`, `sha256sum`), python3, and the tool of the engine it
runs on — `lake` on PATH, or (in an agent worktree, where `lake build` is
refused) the tree's `formality-bazel/bin/fbz` with `--bazel`. It checks for
them first and stops with exit 2 if one is missing (on macOS:
`brew install bash coreutils`, with coreutils' `gnubin` first on PATH).

The driver also has a PROBE MODE, for a mutation discovery scan: given a
candidate mutant that survived, it confirms it against the real `lake build`
and test executables of the package and of every package that requires it. A
table declares the mutants no property can refuse with
`equivalent FILE OLD NEW "reason"`.

## Guarantees

Most of this package is *checking machinery*: elaboration-time commands whose
correctness is a fact about environments, `.olean` files and generated C, not
about Lean terms (see "The honest wall"). The theorems it does carry are
these:

| Guarantee | Theorem / Spec | File |
|---|---|---|
| A `Spec`'s two witnesses are different implementations; `counter := impl` is impossible | `Formality.Spec.impl_ne_counter` | `Spec.lean` |
| A `Spec` gives the positive and the negative fact at any implementation equal to its witnesses | `Formality.Spec.holds_of_eq`, `Formality.Spec.fails_of_eq` | `Spec.lean` |
| What yields `P` yields anything `P` implies | `Formality.Yields.mono` | `Spec/Yields.lean` |
| A suite result survives its text encoding: `parse (print o) = some o` | `Check.Outcome.parse_print` | `Check/Outcome.lean` |
| A printed result field never contains a newline (the format is line-based) | `Check.Outcome.newline_not_in_fields` | `Check/Outcome.lean` |
| A suite run is accepted exactly when it exited 0 and reported at least one passed check and no failures | `Check.judge_ok_iff` | `Check/Outcome.lean` |
| ...and that property rejects the rule "exit 0 is a pass" (a suite that exits 0 and reports nothing) | `Check.judgeSpec` | `Check/Outcome.lean` |
| The scratch-directory decision never returns a directory it was not given | `Check.Scratch.classify_ok` | `Check/Scratch.lean` |
| An unset scratch variable is refused, never defaulted | `Check.Scratch.classify_none` | `Check/Scratch.lean` |
| ...and that property rejects "fall back to `/tmp`" | `Check.Scratch.scratchSpec` | `Check/Scratch.lean` |

The elaboration-time checks are pinned by self-tests that `lake build` runs
(they are default targets), each including a planted case that must fail:

| Check | Pinned by |
|---|---|
| `#mints` finds every constructor application, including a `by constructor` forgery and a `structure ... extends` bypass of `private mk ::` | `Mints/SelfTest.lean` (planted forgeries in `Mints/ControlForge.lean`) |
| `#forbid_imports` refuses a forbidden import anywhere in the closure; `#forbid_runtime_imports` refuses it also when reached only through a private import, accepts it behind a `meta` import (where `#forbid_imports` fails), and refuses a root that is not imported rather than reporting it clear | `ImportGuard/SelfTest.lean`, `ImportGuard/Fixture/` |
| The checks above refuse inside a `module`, where the environment lacks bodies and private imports | `ModuleView/SelfTest.lean`, `ModuleView/Fixture/` |
| `kernel_decide` proves what `decide +kernel` proves, and on a false proposition reports the kernel's error and stops | `KernelDecide/SelfTest.lean` |
| `#lean_free_at_runtime` fails on a private, a public and a transitive run-time `Lean` import, and passes a `meta` one; each verdict was compared with the C the compiler emitted for the fixture | `LeanFree/Fixture/` |
| `#forbid_discarded_waits` reports each discarded shape and none of the kept ones; each shape was compiled and its C read for the wait | `DiscardedWait/SelfTest.lean` |
| None of `Spec`, `Spec.Yields`, `Check`, `Check.Race`, `KernelDecide`, `LeanFree`, `Mints`, `ImportGuard`, `BlockOn`, `DiscardedWait` reaches `Lean` or `Lake` at run time | `CoreAll.lean` |

## Axioms

`#print axioms`, run on the exported tree of the first release (Lean v4.35.0) from a plain file importing Spec, Spec.Yields and Check:

```
'Formality.Spec.impl_ne_counter' does not depend on any axioms
'Formality.Yields.mono' does not depend on any axioms
'Check.Outcome.parse_print' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check.judge_ok_iff' depends on axioms: [propext, Quot.sound]
'Check.Scratch.classify_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; nothing here rests on `sorryAx`, on `Lean.ofReduceBool` (`native_decide`) or on an axiom of the package's own.

**Trust surface.** formality-core has not been audited as one scope by the
project's audit tool, and the project records that rather than a number. The
audit's scope
is one root module and one namespace prefix; these modules span the
`Formality.`, `Check.` and `ImportGuard.` namespaces, and the prefix that
covers most of them also admits the audit tool's own planted negative
controls (deliberate `sorry`s and forgeries, shipped here in
`Mints/Control.lean` and `Mints/ControlForge.lean`). So **no measured
declaration, theorem or trust count is published for this package.** By
inspection of the sources: it declares no `axiom` and no `@[extern]`, uses no
`native_decide` and no `sorry`; it has one `opaque` with `@[implemented_by]`
over an `unsafeCast` (`Formality.DiscardedWait.inlinedIn`, in
`DiscardedWait/Olean.lean`, which reads Lean's inline attributes out of a
module's data the way Lean's own importer does). The run-time code calls Lean
core's `IO.wait` (`BlockOn`) and `Std.Sync` primitives (`Check.Race`).

## The honest wall

* **The checks are not theorems.** "No declaration outside module M
  constructs a `T`", "this file's import closure contains nothing under `R`",
  "the compiler keeps this wait", "this module's initializer does not link
  libLean": each is a fact about an environment, about headers on disk or
  about generated C, and none is a statement inside Lean's logic. Each is
  covered instead by a self-test with a planted failing case, by hand
  mutations (`tool/mutations.sh`, 19 entries plus one per pinned run-time
  module), and, for `LeanFree` and `DiscardedWait`, by reading the C the
  compiler emitted for every fixture.
* **`Spec` does not check that a property is useful**, only that it separates
  the real implementation from the given counter-implementation. A trivial
  property with a wildly different counter satisfies the structure and means
  little. What it removes is the ability to forget to ask.
* **`Yields` is only as strong as its `P`.** It cannot see inside an action it
  is not told how was built (an FFI call, a `Task`, a loop's desugaring), and
  a `P` that ordinary reasoning can introduce (`fun _ => True`) makes it say
  nothing. It earns its keep when `P` can only be introduced by something
  that took evidence, typically an opaque predicate introduced by a stated
  axiom about an FFI call. It is an inductive rather than a statement about
  `IO`'s semantics because Lean 4.35 ships no `LawfulMonad` instance for the
  monad `IO` is built on.
* **`#mints` sees only what its file imports.** A forgery in a module nothing
  imports is not checked. It does not claim the `unsafe` + `implemented_by` +
  `unsafeCast` route, whose kernel term never mentions the constructor.
  `private mk ::` alone is *not* airtight across modules in Lean 4.35: a
  `by constructor` proof and a `structure ... extends` both build a value from
  another module, and a public `casesOn` reads a private field. `#mints`
  reports all of these; it does not prevent them.
* **`#forbid_imports` checks imports, not `require`s.** A lakefile may still
  require a forbidden package without importing it. `#forbid_runtime_imports`
  describes what a module's code needs at run time, not what Lake's link line
  names: Lake links `meta`-imported objects too and relies on
  `--gc-sections` to drop them.
* **`#lean_free_at_runtime` is about one module's initializer**, not an
  executable. An executable whose root is a non-`module` file holds every
  module of its closure at every phase and keeps libLean regardless. The
  check follows the compiler's rule only as far as Lean's `usesModuleFrom`
  does. Adding `meta import LeanFree` to a module whose closure is otherwise
  Lean-free is not free for a non-`module` importer: measured, it grew one
  test executable from 7.4 MB to 126 MB. So `Spec` and `Check` are pinned by
  `CoreAll`'s import walks instead.
* **`DiscardedWait` models known functions.** It reads the elaborated term
  before inlining and refuses what it cannot see through (an unmodelled
  function that receives a wait is refused, not trusted). What remains is
  where its *model* could be wrong: a user `MonadLift`/`Bind` instance that
  swallows errors, or a Lean release that changes which `Std.Async` waits are
  `@[inline]` waits on the pure `Task.get`. It over-reports three shapes on
  purpose (`EIO.catchExceptions`, `<|>`, and a hand-off to a function that is
  not inlined, which the walk cannot tell from one that is).
* **`kernel_decide` is a mitigation of an upstream Lean defect** (the lazy
  failure diagnosis of `decide +kernel` re-reduces the instance with `whnf`,
  measured passing 16 GB on an RFC 3986 parser over a 22-character literal).
  It should be deleted when Lean bounds that diagnosis. The upstream report
  has not yet been filed.
* **`Check.Race` cannot prove a schedule.** That a real scheduler, a database's
  locks and a mutex produce an interleaving is not a Lean statement. What it
  gives is an observable witness (`together`) that the forced interleaving is
  the one that ran, and a bounded failure (one patience, default 10 s) when
  it did not.
* **`Check.Scratch`'s shared-root guard is lexical.** A symlink to `/tmp`
  passes it. It guards against a mistyped variable, not an attacker. That two
  *processes* never share a scratch path is a property of the runner that sets
  the variable, not of any Lean term.
* **The mutation classifier reads Lean's log**, which no proposition here
  describes. It errs towards calling a mutant vacuous (a reviewer's extra
  look) rather than killed (an overstated guarantee). Declarations are found
  by a column-0 text scan, not by Lean.
* **The compiler is not the kernel.** As everywhere in Lean, the compiled code
  of `Check`, `Check.Outcome` and `Check.Scratch` is trusted to implement the
  definitions the theorems are about.

## Standards

formality-core implements no external standard. It is the project's own
method: the conventions the other packages' theorems, specs and suites are
written in.

## Building and testing

```
lake build
FL_SCRATCH=$(mktemp -d) lake exe coretest
```

`lake build` builds every library and runs the elaboration-time self-tests
listed above (they are default targets, so a broken check fails the build).

`coretest` runs the harness's own suites: reporting (a passing suite reports
no failures, a failing one the right count and messages), the suite-result
channel, rejection discrimination, byte comparison, the forced race
(`Check.Race`, including a serialized window that must report "did not race"
within about one patience), the `blockOn` waits (each called from a
discarding caller on a promise resolved only after 200 ms), and the mutation
driver. It starts with `Check.selfCheck`, the harness's negative control.

External needs of `coretest`:

* **`FL_SCRATCH`** must name an existing absolute directory that is not itself
  a shared temporary root (`/`, `/tmp`, `/var/tmp`, `/dev/shm`). The harness
  refuses rather than inventing one; `mktemp -d` is the intended way to run
  it by hand.
* **The mutation-driver suite** builds a scratch Lake package and runs the
  driver over it for real. It needs `bash`, `python3`, `lake` on `PATH` (the
  scratch package pins this package's `lean-toolchain`, so an elan-managed
  `lake` builds it with the same toolchain), and GNU coreutils (`stat -c`,
  `sha256sum`, `timeout`, `mktemp`). `git` is used only for best-effort
  provenance in the driver's output.

## Depending on it

`formality-core` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-core"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-core"
```

or in a `lakefile.lean`:

```lean
require «formality-core» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-core"
```

It requires nothing but Lean core. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
