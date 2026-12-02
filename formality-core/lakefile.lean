import Lake
open Lake DSL System

/-!
# formality-core — the Formality method

The vocabulary and checks every package uses to state and verify its
guarantees. `Formality.Spec` (a property with a counter-implementation it
provably rejects), `Check` (the suite harness and its typed outcome to the CI
runner), `#mints` (who can construct a type), `#forbid_imports` (a layering
rule as a build fact), `ModuleView` (whether an environment sees every body —
the rule the other three rest on) and `#lean_free_at_runtime` (a module's
initializer does not link libLean).

REQUIRES NOTHING: Lean and Std only. That is the package's whole point. Every
runtime package depends on it, so anything it requires is in every package's
dependency closure and every verdict-cache key. It was split out of the
workspace's CI tooling for exactly that reason: while it lived there, an edit
to the CI tooling re-keyed every cached verdict in the tree. So what may be
added here is only what every package needs to state and check guarantees.

Why a `lakefile.lean` and not the `lakefile.toml` it was until 2026-11-17: the
suite harness declares how its executables link (`suiteLink`, below), and a
target that computes its output — the toolchain's library directory — has no
TOML form. Nothing else changed in the conversion.
-/

/-! ## A warning is a build error

`warningAsError := true` for the whole package (the `leanOptions` below), so
every library and executable inherits it. A warning is a defect, and it also
leaks into the interface: Lean writes a linter message — its text and the
ABSOLUTE path of the source — into what it compiles (a plain file's `.olean`,
a `module`'s `.olean.server`), so the same source built in another directory
is different bytes. With this option a warning fails the build before any
interface is written.

A file that must compile a warning can turn it off for itself with a
`set_option warningAsError false` command at its top; a scoped
`set_option warningAsError false in` does not (the linter's message is logged
after the scope is restored — measured on 4.35.0). Nothing here needs either
today: the diagnostics this package's libraries do produce on purpose are
elaboration-time (`DiscardedWait.SelfTest` elaborates planted discards, logs
the findings and rolls the environment back), so none reaches an interface.
-/
package «formality-core» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "The Formality method: Spec, the Check suite harness, #mints, #forbid_imports and ModuleView; requires only Lean"
  leanOptions := #[⟨`warningAsError, true⟩]

/-! ## How a suite links

**An executable that imports the suite harness (`Check`) links Lean's runtime
as the toolchain's shared library; every other executable links it statically,
as Lake always does.** The harness is the one thing every suite imports (all
118 in the manifest, 2026-11-17) and that no shipped executable may import —
so the link mode is declared once, here, and follows from what an executable
IS rather than from a list kept beside it.

**Why.** Every executable Lake links statically carries libLean: ~130 MB for
any program that reaches a `Lean*` module, moved through the linker on every
relink, and a change low in the tree relinks every executable above it (114 on
one commit, `studies/incremental-checking` §4.3). Measured on the VPS (aarch64,
lld, one thread; `studies/suite-dynamic-link`): `rfc8259test` 1.86 CPU-s static,
0.22 against `libleanshared`, 0.42 with this target's arguments in front of
Lake's own (the static archives are still scanned, but nothing is pulled from
them). The suites are run by the gate and thrown away; the bytes we ship are
not suites, and stay static.

**How.** A library's `moreLinkObjs` reach every executable that imports one
of its modules (Lake, `recComputeModuleLinkInfo`), and they come BEFORE Lean's
own link flags. So a response file naming `libleanshared` (and `libLake_shared`,
for suites that import Lake), placed among the objects, resolves every Lean
symbol from the shared libraries before the linker reaches `libLean.a`, and
the archives contribute nothing. Lake itself has no Linux shared-Lean
executable mode: `LeanExe.sharedLean` is Windows-only, and its Linux shared
flags (`-lLake_shared` alone) do not link — measured.

**RUNPATH.** The toolchain's library directory, absolute, so a suite run by
hand (`.lake/build/bin/x`, not only `lake exe x`) finds its libraries — Lake
sets no RUNPATH for anything and relies on `lake env`. The directory is the
one Lake passes as `-L` on the same link line; it enters the executable's
trace through this file's contents (`addPureTrace`), so a suite linked
against one toolchain is never restored from the artifact cache for another.

**What it does not cover.** That the shared and static libLean behave the same
is an assumption about the toolchain (one build, one commit, both
artefacts); suites' counts were compared before and after this change instead.
The Bazel twin does not read this target: `fbgen` names
it and keeps Bazel's suites static.
-/

/-- The link arguments of every executable that imports the suite harness. -/
def suiteLinkArgs (leanLibDir : FilePath) : Array String := #[
  "-lleanshared",
  "-Wl,--push-state,--as-needed", "-lLake_shared", "-Wl,--pop-state",
  s!"-Wl,-rpath,{leanLibDir}"]

/-- `suiteLinkArgs` as a clang response file, returned as `@<path>`: Lake
passes it among the link objects of every executable that imports `Check`,
and clang expands it. Traced by its contents. -/
target suiteLink pkg : FilePath := Job.async do
  let args := suiteLinkArgs (← getLeanInstall).leanLibDir
  let rsp := pkg.buildDir / "link" / "suite.rsp"
  let text := String.join (args.toList.map fun a => s!"\"{a}\"\n")
  addPureTrace args "suiteLinkArgs"
  IO.FS.createDirAll (pkg.buildDir / "link")
  -- `pathExists` first: a failed read in `JobM` is logged as an error even
  -- when caught (a native-library package's `opensslLink`, the same shape).
  let current ← if ← rsp.pathExists then some <$> IO.FS.readFile rsp else pure none
  unless current == some text do IO.FS.writeFile rsp text
  return FilePath.mk s!"@{rsp}"

/-- The proof-side counterpart to Check: a property plus evidence it has teeth.
`Spec.Yields`: what an `IO` action's successes satisfy, by how it is built.
Globbed so this package's own build produces it, not only an importer's. -/
@[default_target]
lean_lib Spec where
  globs := #[.andSubmodules `Spec]

/-- `Formality.BoundedId tag`: a `Nat` below 2^53, the id type every layer
encodes exactly (SQLite INTEGER, I-JSON number, JavaScript Number); its three
boundary decoders refuse rather than wrap or clamp. `declare_id X` and `id% n`.
Globbed so the self-test, which pins the literal limit and the kinds not
unifying, is built. -/
@[default_target]
lean_lib BoundedId where
  globs := #[.andSubmodules `BoundedId]

/-- `kernel_decide`: `decide +kernel` without the elaborator-side failure
diagnosis, which is unbounded in memory (Lean 4.35). Used where a kernel
decision is meant to fail on some inputs (a checked literal). -/
@[default_target]
lean_lib KernelDecide where
  globs := #[.andSubmodules `KernelDecide]

/-- `#lean_free_at_runtime`: a module whose initializer must not call
`lean_initialize()` (which links all of libLean into every executable that
reaches it) says so, and the compiler's own rule is checked in it. Globbed so
the fixtures that pin it failing, passing and its per-module limit are built. -/
@[default_target]
lean_lib LeanFree where
  globs := #[.andSubmodules `LeanFree]

/-- `Formality.blockOn` and siblings: wait for a `Std.Async` computation with
`IO.wait`, an effect the compiler cannot delete. The remedy the check below
names, here because the check judges every package. -/
@[default_target]
lean_lib BlockOn

/-- `#forbid_discarded_waits` and its analysis: a `Std.Async` wait (`block`,
`wait`) whose result and error are both discarded loses its wait, since it
waits with the pure `Task.get`, which the compiler may delete. A tree-wide
audit can run the analysis over every module a build produced
(`DiscardedWait.Olean`). Globbed so the self-test, which pins it reporting,
not reporting and its stated gap, is built. -/
@[default_target]
lean_lib DiscardedWait where
  globs := #[.andSubmodules `DiscardedWait]

/-- The suite harness: the module every suite imports (`Check.report`,
`Check.reportCounts`, …), and nothing else. Its own library so that its
`moreLinkObjs` — the suite link mode — reach exactly the executables that
import the harness, and not the runners that only speak the contract below
(`fl-sched`, `fl-suite`). -/
@[default_target]
lean_lib Check where
  roots := #[`Check]
  moreLinkObjs := #[`@«formality-core»/suiteLink]

/-- The contract between a suite and its runner. `Check.Outcome`: the one
channel by which a suite speaks to the CI runner (FL_SUITE_RESULT).
`Check.Scratch`: the per-invocation scratch directory a suite writes to
(FL_SCRATCH), so that two concurrent runs of one suite never share a path.
`Check.Invocation`: how a runner lays both out. Runners import these and stay
statically linked. -/
@[default_target]
lean_lib CheckContract where
  globs := #[.submodules `Check]

/-- Does an environment see every body and every import?
`ModuleView.seesEverything` is the one reading of `header.isModule`: `#mints`,
`#uses` and `#forbid_imports` refuse inside a `module` (there they would see
only the exported level, and under-report), and `requireFullView` lets an
executable refuse an environment it built at the exported level. Globbed so the
`module` fixtures the negative controls run against, and the self-test, are
built. -/
@[default_target]
lean_lib ModuleView where
  globs := #[.andSubmodules `ModuleView]

/-- Who can construct a value of a type, read from the kernel's terms.
`#mints T` pins a type's mint set; `crossModule` is the tree-wide check, for an
audit executable, that no package applies another module's PRIVATE constructor
(a `constructor`-tactic or `extends` bypass of `private mk ::`). Globbed so the
planted control and its self-test are built, not merely importable.
`Mints.ControlForge` is ALSO such an audit's run-time negative control: it is
imported beside every package audited, and must be reported, so that an audit
that finds nothing is known to be able to find something. -/
@[default_target]
lean_lib Mints where
  globs := #[.andSubmodules `Mints]

/-- Where the compiled program is not the kernel's term: the `@[implemented_by]`
substitutions a set of modules declares, and which constants reach one
(transitively, outside the toolchain). The analysis an audit executable and
`#audit_no_laundering` share. Globbed so the planted control is BUILT:
`Substitutions.Control` is imported beside every package `fl-audit` judges and
must be found (finding B2 of the 2026-11-29 proof audit). -/
@[default_target]
lean_lib Substitutions where
  globs := #[.andSubmodules `Substitutions]

/-- A layering rule as a build-time fact: `#forbid_imports R` fails a module
whose import closure contains anything under root `R`. Package roots use it to
pin their place in the DAG. Globbed so the self-test, which pins it failing and
passing, is built. -/
@[default_target]
lean_lib ImportGuard where
  globs := #[.andSubmodules `ImportGuard]

/-- The package's run-time pin: `#forbid_runtime_imports … : Lean Lake` from
every module an executable reaches at run time. A plain file (the command
refuses inside a `module`) that nothing imports, so it is its own library and a
default target. -/
@[default_target]
lean_lib CoreAll

/-- The harness's own suites: reporting, rejection discrimination, byte
comparison, the suite-result channel. Root named `CoreTest`, not `Test`: on a
shared LEAN_PATH one package's `Test` shadows another's. -/
@[default_target]
lean_exe coretest where
  root := `CoreTest
  srcDir := "test"
