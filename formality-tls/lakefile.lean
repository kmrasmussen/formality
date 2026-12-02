import Lake
open Lake DSL System

-- Every target of this package is named here, and every module under `Tls/` is
-- the root of one: the library names and the module names are one list, so a
-- module with no target (or a target with no module) is a build error rather
-- than a file nothing builds.

/-! ## OpenSSL discovery

Four sources, tried in this order, the first that answers winning:

1. **`OPENSSL_DIR`** — a prefix with `include/` and `lib/` (or `lib64/`) under
   it: a self-built or unpacked OpenSSL, `/usr/local/ssl`, a store path.
2. **`FORMALITY_OPENSSL_DEV` / `FORMALITY_OPENSSL_OUT`** — the pair this tree's
   flake dev shell exports, pinned by `flake.lock`. It sits ABOVE pkg-config on
   purpose: inside the dev shell both answers are the same store path, but
   outside it a `PKG_CONFIG_PATH` entry must not quietly outrank the version
   this tree is tested against. (Until 2026-11-10 this lakefile asked
   `<nixpkgs>` only, so one executable could link two different OpenSSLs; on
   this machine they agreed by coincidence.)
3. **`pkg-config openssl`** — the distribution's development package
   (`libssl-dev`, `openssl-devel`, …), or whatever `PKG_CONFIG_PATH` names. A
   `.pc` that answers with directories which are not there falls through: a
   stale environment entry is a hint, not a request.
4. **`nix-build '<nixpkgs>' -A openssl.{dev,out}`** — this tree's own path,
   with an indirect GC root per store path under `.nix-gcroots/`, as since
   2026-09. No hardcoded `/nix/store/...` path, and with 1–3 answering, no
   nix-build at all: `-o` is what keeps `nix-collect-garbage` from deleting the
   headers/libs out from under a configured build tree.

`OPENSSL_DIR` set but unusable is an **error, not a fallback**: an explicit
request that is silently ignored is how a build links an OpenSSL its caller did
not ask for, and the caller is the only one who knows which one they meant. The
same holds for a half-set `FORMALITY_OPENSSL_DEV`/`_OUT` pair, which name one
discovery.

Whichever source wins is printed once, with the version its headers declare and
the directories it named. The floor is **OpenSSL 3.5 (LTS)**, enforced here by
name of the version found: the bindings need only the 3.0 provider API, so 3.5
is a declared restriction (Kasper 2026-11-22, the Wave 4b decision), not a
technical minimum — a host older than the one this tree states its facts over is
refused rather than built and believed.

**Discovery runs at the elaboration of this lakefile** (`run_io` is
`Lake.DSL.Meta.elabRunIO`: it evaluates the action and splices its value as a
term), which is why the order below matters — a command in any package that
requires this one pays the discovery too, so it must not reach for Nix when an
environment variable or pkg-config already answered.

`../formality-crypto-openssl/bin/discovery-selftest` runs all of it: it clears
Lake's cached elaboration of this file, sets the environment, and reads the
`info:` line this file prints (or the refusal it throws), without building
anything. The gate reaches the same code by the same route — the generator loads
every lakefile through Lake (`Lake.loadWorkspaceRoot`), so regenerating the
workspace elaborates this file — and what nothing runs before landing is the C
object and the link response file, because `lake build` is refused in an agent
worktree while `lake build --no-build` is not.
-/

/-- What discovery found: the directories to compile against and to link
against, the version the headers declare, which source answered, and whether
that source is Nix (the one case where the C compiler also needs Nix's glibc).

`run_io` splices the value it ran as a term (`Lake.DSL.Meta.elabRunIO`), so the
type must be reifiable. -/
structure OpenSsl where
  source : String
  includeDirs : Array String
  libDirs : Array String
  version : String := ""
  nix : Bool := false
deriving Lean.ToExpr, Repr

private def nixBuild (attr link : String) : IO FilePath := do
  let args := #["<nixpkgs>", "-A", attr, "-o", link]
  let out ← IO.Process.output { cmd := "nix-build", args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"nix-build -A {attr} failed (exit {out.exitCode}):\n{out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

/-- The `x.y.z` a version string spells, if it spells one. -/
private def versionOf (v : String) : Option (Nat × Nat × Nat) :=
  match v.trimAscii.toString.splitOn "." with
  | a :: b :: c :: _ =>
    match a.toNat?, b.toNat?, c.toNat? with
    | some x, some y, some z => some (x, y, z)
    | _, _, _ => none
  | _ => none

/-- The floor: OpenSSL 3.5.0, the LTS line. See the section docstring. -/
def opensslFloor : Nat × Nat × Nat := (3, 5, 0)

/-- `v` is at least `f`, component by component. -/
private def versionAtLeast (v f : Nat × Nat × Nat) : Bool :=
  v.1 > f.1 || (v.1 == f.1 && (v.2.1 > f.2.1 || (v.2.1 == f.2.1 && v.2.2 >= f.2.2)))

/-- `OPENSSL_VERSION_STR` as a header in `dir` declares it (`"3.6.2"`), if the
directory holds one. -/
private def headerVersion (dir : String) : IO (Option String) := do
  let h := FilePath.mk dir / "openssl" / "opensslv.h"
  unless (← h.pathExists) do return none
  for line in (← IO.FS.readFile h).splitOn "\n" do
    let t := line.trimAscii.toString
    if t.startsWith "# define OPENSSL_VERSION_STR"
        || t.startsWith "#define OPENSSL_VERSION_STR" then
      match t.splitOn "\"" with
      | _ :: v :: _ => return some v
      | _ => return none
  return none

/-- Attach the version the chosen headers declare, refusing a directory that
holds no OpenSSL header at all and a version below the floor. -/
private def withVersion (s : OpenSsl) : IO OpenSsl := do
  let mut found : Option String := none
  for d in s.includeDirs do
    unless found.isSome do found ← headerVersion d
  let some v := found
    | throw <| IO.userError s!"OpenSSL ({s.source}): none of {s.includeDirs} contains openssl/opensslv.h — that is a library directory, not a development prefix. Point OPENSSL_DIR at the prefix that has include/openssl/opensslv.h, or install the -dev/-devel package so pkg-config answers."
  let some ver := versionOf v
    | throw <| IO.userError s!"OpenSSL ({s.source}): cannot read a version from OPENSSL_VERSION_STR = \"{v}\" in {s.includeDirs}."
  unless versionAtLeast ver opensslFloor do
    throw <| IO.userError s!"OpenSSL {v} is below this project's floor of 3.5.0 (LTS): found via {s.source} in {s.includeDirs}. Install OpenSSL 3.5 or newer, or point OPENSSL_DIR at one."
  return { s with version := v }

/-- The `lib` or `lib64` directory under a prefix, if it has one. -/
private def libDirOf (dir : String) : IO (Option String) := do
  for d in ["lib", "lib64"] do
    if (← (FilePath.mk dir / d).isDir) then return some s!"{dir}/{d}"
  return none

/-- `OPENSSL_DIR`: an explicit prefix, honoured or refused — never silently
replaced by another source. -/
private def fromPrefix (dir : String) : IO OpenSsl := do
  let inc := s!"{dir}/include"
  unless (← (FilePath.mk inc).isDir) do
    throw <| IO.userError s!"OPENSSL_DIR = {dir} is set, but {inc} is not a directory: it must name a prefix with include/ and lib/ under it. Unset OPENSSL_DIR to let pkg-config or nix-build choose."
  let some lib ← libDirOf dir
    | throw <| IO.userError s!"OPENSSL_DIR = {dir} is set, but neither {dir}/lib nor {dir}/lib64 is a directory. Unset OPENSSL_DIR to let pkg-config or nix-build choose."
  return { source := "OPENSSL_DIR", includeDirs := #[inc], libDirs := #[lib] }

/-- `pkg-config --variable=<name> openssl`, or `none` when pkg-config is not
installed, does not know `openssl`, or answers with nothing. -/
private def pkgVar (name : String) : IO (Option String) :=
  try
    let out ← IO.Process.output { cmd := "pkg-config", args := #["--variable", name, "openssl"] }
    if out.exitCode != 0 then return none
    let v := out.stdout.trimAscii.toString
    return if v.isEmpty then none else some v
  catch _ => return none

private def fromPkgConfig : IO (Option OpenSsl) := do
  let some inc ← pkgVar "includedir" | return none
  let some lib ← pkgVar "libdir" | return none
  if (← (FilePath.mk inc).isDir) && (← (FilePath.mk lib).isDir) then
    return some { source := "pkg-config openssl", includeDirs := #[inc], libDirs := #[lib] }
  return none

/-- The last resort, unchanged: this tree's `nix-build`, with GC roots. -/
private def fromNix : IO OpenSsl :=
  try
    IO.FS.createDirAll ".nix-gcroots"
    let dev ← nixBuild "openssl.dev" ".nix-gcroots/openssl-dev"
    let out ← nixBuild "openssl.out" ".nix-gcroots/openssl-out"
    return { source := "nix-build '<nixpkgs>' -A openssl.{dev,out}",
             includeDirs := #[s!"{dev}/include"], libDirs := #[s!"{out}/lib"], nix := true }
  catch e =>
    throw <| IO.userError s!"no OpenSSL found. OPENSSL_DIR is unset, pkg-config did not answer for `openssl` (install libssl-dev / openssl-devel, or set PKG_CONFIG_PATH), and nix-build failed:\n{e}"

private def discover : IO OpenSsl := do
  match ← IO.getEnv "OPENSSL_DIR" with
  | some dir => fromPrefix dir
  | none =>
    match ← IO.getEnv "FORMALITY_OPENSSL_DEV", ← IO.getEnv "FORMALITY_OPENSSL_OUT" with
    | some dev, some out =>
      let inc := s!"{dev}/include"
      let lib := s!"{out}/lib"
      if !(← (FilePath.mk inc).isDir) || !(← (FilePath.mk lib).isDir) then
        throw <| IO.userError s!"FORMALITY_OPENSSL_DEV = {dev} and FORMALITY_OPENSSL_OUT = {out} are set, but {inc} or {lib} is not a directory: they are one discovery, so set both to real prefixes or neither."
      return { source := "FORMALITY_OPENSSL_DEV/OUT (the dev shell, pinned by flake.lock)",
               includeDirs := #[inc], libDirs := #[lib], nix := true }
    | some _, none =>
      throw <| IO.userError "FORMALITY_OPENSSL_DEV is set but FORMALITY_OPENSSL_OUT is not: they are one discovery (the flake exports both), so set both or neither."
    | none, some _ =>
      throw <| IO.userError "FORMALITY_OPENSSL_OUT is set but FORMALITY_OPENSSL_DEV is not: they are one discovery (the flake exports both), so set both or neither."
    | none, none =>
      match ← fromPkgConfig with
      | some s => return s
      | none => fromNix

/-- `lib<name>.so*` or `lib<name>.a` in `dir`. A prefix test, not the full
name: Nix keeps `libcrypto.so.3` in `out` and the unversioned `libcrypto.so`
symlink in `dev`, and either satisfies the linker. -/
private def hasLib (dir name : String) : IO Bool :=
  try
    let es ← (FilePath.mk dir).readDir
    return es.any fun e =>
      let n := e.fileName
      n == s!"lib{name}.a" || n.startsWith s!"lib{name}.so"
  catch _ => return false

/-- The libraries' directories, after checking that every library `native.toml`
names is in one: a prefix whose `lib/` holds no `libcrypto.so` is a
misconfiguration, and the linker's `cannot find -lcrypto` does not say which
discovery source named the directory. -/
private def checkedLibDirs (s : OpenSsl) (libs : Array String) : IO (Array String) := do
  for l in libs do
    let mut found := false
    for d in s.libDirs do
      unless found do found ← hasLib d l
    unless found do
      throw <| IO.userError s!"OpenSSL ({s.source}): none of {s.libDirs} holds lib{l}.so or lib{l}.a (headers in {s.includeDirs}). Check the prefix's lib directory, or leave OPENSSL_DIR unset so pkg-config can name a distribution's multiarch directory."
  return s.libDirs

/-- Resolved once, at this lakefile's elaboration. Prints the line that answers
"which OpenSSL is this binary built against". -/
def openssl : OpenSsl := run_io do
  let s ← withVersion (← discover)
  IO.println s!"formality-tls: OpenSSL {s.version} from {s.source}: include {String.intercalate " " s.includeDirs.toList}, lib {String.intercalate " " s.libDirs.toList}"
  return s

/-- The `-I` flags of the headers discovery found. -/
def opensslIncludeFlags : Array String := openssl.includeDirs.map fun d => "-I" ++ d

/-! ## The C, as data

`native.toml` holds this package's C: each source with its compile flags, and
the host libraries it uses. This lakefile compiles and links from it; a build
generated from the same file compiles the same sources with the same flags,
because there is one copy of the data. A lakefile cannot import shared code, so
this reader is repeated in each package that binds C, word for word; it is
strict: a key it does not know is an error, not a default. -/

/-- The `[[k]]` tables of `native.toml`, each as (`f₁`, `f₂`): a string and
an array of strings. -/
private def readNative (k f₁ f₂ : String) : IO (Array (String × Array String)) := do
  let file := __dir__ / "native.toml"
  let ictx := Lean.Parser.mkInputContext (← IO.FS.readFile file) file.toString
  let some t := (← (Lake.Toml.loadToml ictx).toBaseIO).toOption
    | throw <| IO.userError s!"{file}: not valid TOML"
  let bad := IO.userError s!"{file}: `[[{k}]]` must hold `{f₁}` (a string) and `{f₂}` (strings), nothing else"
  let some (.array _ vs) := t.find? (.mkSimple k) | return #[]
  vs.mapM fun
    | .table _ e => do
      unless e.keys.all ([Lean.Name.mkSimple f₁, .mkSimple f₂].contains ·) do throw bad
      let some (.string _ a) := e.find? (.mkSimple f₁) | throw bad
      let some (.array _ bs) := e.find? (.mkSimple f₂) | throw bad
      let bs ← bs.mapM fun | .string _ b => pure b | _ => throw bad
      return (a, bs)
    | _ => throw bad

/-- Each C source, relative to this directory, with its compile flags. -/
def nativeObjects : Array (String × Array String) := run_io readNative "object" "source" "flags"

/-- Each host library: its nixpkgs attribute, and the libraries to link. -/
def nativeLibraries : Array (String × Array String) := run_io readNative "library" "nix" "link"

/-- The headers each library is compiled against. This lakefile discovers
OpenSSL only; a library it cannot discover is an error, not a silent skip. -/
def nativeIncludes : Array String := run_io do
  for (nix, _) in nativeLibraries do
    unless nix == "openssl" do
      throw <| IO.userError s!"native.toml names the library {nix}, which this lakefile does not discover"
  return opensslIncludeFlags

/-- The link directories, checked: every library `native.toml` names must be in
one of them (see `checkedLibDirs`). -/
def opensslLibDirs : Array String :=
  run_io (checkedLibDirs openssl (nativeLibraries.flatMap (·.2)))

/-- The glibc headers `leanc`'s clang needs on NixOS, where it has no default
include path into the store: `glibc.dev` from this tree's `nix-build`, exactly as
before. `FORMALITY_GLIBC_DEV` overrides it — prefixes or include directories,
`:`-separated (nothing exports it; it exists for a host whose toolchain cannot
see the distribution's headers). A non-Nix discovery adds nothing and runs no
nix-build: a distribution's own headers are the compiler's default, which is
what lets the package build without Nix at all. -/
def glibcArgs : Array String := run_io do
  match ← IO.getEnv "FORMALITY_GLIBC_DEV" with
  | some ds => do
    let mut args : Array String := #[]
    for d in ds.splitOn ":" do
      if !d.isEmpty then
        let prefixed := s!"{d}/include"
        args := args ++ #["-isystem", if (← (FilePath.mk prefixed).isDir) then prefixed else d]
    IO.println s!"formality-tls: glibc headers from FORMALITY_GLIBC_DEV: {String.intercalate " " args.toList}"
    return args
  | none => do
    if openssl.nix then
      IO.FS.createDirAll ".nix-gcroots"
      let dev ← nixBuild "glibc.dev" ".nix-gcroots/glibc-dev"
      IO.println s!"formality-tls: glibc headers from nix-build glibc.dev ({dev})"
      return #["-isystem", s!"{dev}/include"]
    else
      IO.println "formality-tls: glibc headers from the compiler's own defaults"
      return #[]

/-! ## What this package requires: no HTTP

TLS is below HTTP. Until 2026-11-19 this package also held the HTTP/1.1
client — the request builder and response reader, RFC 6750 bearer requests, a
credential's transport, a configured peer's rules and fetching — and so
required formality-rfc9110, -rfc9112, -auth-headers, -url and -parse: the
layering was inverted, and a TLS user linked an HTTP stack. Those modules are
the HTTP client's now, above this package, and this package is a connection you
read and write plus the facts about it: which `Tls.Policy`, whether the peer
was verified for which name (`Tls.opensslVerifiesPeer`), how a read ended.

The guard is three-fold, each seen failing: the requires below; this package's
manifest row REFUSES the HTTP packages; `Tls.PolicyAudit` states
`#forbid_imports` of their module roots over the whole package.

`formality-core` for `Formality.Spec`, `Formality.Yields`, `KernelDecide` and
the audit commands; `formality-rfc3986` for the IP-literal grammar
`Tls.ServerIdentity` classifies a host by (SNI, RFC 6066 §3) — a URI grammar,
not HTTP. -/
require «formality-core» from ".." / "formality-core"
require «formality-rfc3986» from ".." / "formality-rfc3986"

/-! ## Which OpenSSL an executable links — every executable, not only ours (finding N6)

**The defect.** Until 2026-11-10 the arguments below were this package's
`moreLinkArgs`. Lake 4.35 applies a package's link ARGUMENTS to that package's
own executables only: `recComputeModuleLinkInfo` (`Lake/Build/Module.lean`)
takes `args` from the root module's library alone. What it does carry into
every dependent's executable is FILES: `moreLinkObjs`/`moreLinkLibs` of every
library an imported module belongs to, and the `extern_lib`s of every
transitive dependency. So `libtls.a` reached every executable of every
dependent package and its `-lssl -lcrypto` were then resolved by
the Lean toolchain's own link line (`leanc`: `-L<toolchain>/lib … -lssl
-lcrypto`) against the **static OpenSSL 3.6.0 bundled with Lean**. That copy's
`OPENSSLDIR` names a store path that exists on no machine of ours, so it has no
trust store: a deployed server failed a verifying GET of
`https://example.com` with "unable to get local issuer certificate". And the
stated assumption about OpenSSL (`Tls.opensslVerifiesPeer`) describes the
flake's 3.6.2: in those binaries it silently described a library that was not
the one running.

**The fix: the arguments travel as a file.** `opensslLink` writes them to a
clang response file and is this package's `moreLinkObjs`, so Lake hands every
executable that imports any module of this package the path `@…/openssl.rsp`
among its objects. Lake links through `leanc` (clang), whose driver expands a
`@file` argument wherever it stands — including inside the response file Lake
itself writes for the whole link line (`mkArgs`) — so the executable is linked
exactly as this package's own were: `-L<flake openssl>/lib -lssl -lcrypto`,
its `RUNPATH`, and `--allow-shlib-undefined` (the stub-libc reason above).
`-L` options apply to every `-l` on the line regardless of position, and ours
precede the toolchain's, so the toolchain's own `-lssl -lcrypto` now resolve to
the flake's shared libraries too and the bundled copy contributes nothing.
Dependents declare nothing; `lakefile.toml` packages, which cannot run nix
discovery at all, are covered the same way.

**Why not the alternatives.**
* `moreLinkLibs` (a `Dynlib`) propagates, but only as `-L<dir> -l<name>`: the
  link then fails (no `--allow-shlib-undefined`) and the binary would have no
  `RUNPATH`. Measured in this workspace on 2026-10-11.
* a shared library with an absolute SONAME: every dependent would load
  `formality-tls/.lake/build/lib/…` at run time, so a deployed binary would
  point into its build sandbox. This route keeps `tls.o` static in the
  executable and adds only `/nix/store` references, which a deployment closure
  carries.
* `moreLinkArgs` in every dependent: the status quo, which is how the bundled
  copy was reached — a per-app line nobody has to remember is the point.

**What is not covered.** A response file is a property of the clang driver
(and of GNU `ar`): building this package's `:static` facet would hand the
`@file` to `ar`, which would expand it into linker flags it rejects. Nothing in
the tree builds that facet. The workspace's gate checks the result: an
executable that carries OpenSSL must load the flake's, from its `RUNPATH`, and
define none of it itself. -/

/-- The link arguments of every executable that imports this package. `--as-needed`
(scoped by push/pop-state) so an executable that imports only a pure module
(`ReadModel`) records no `NEEDED libssl` it never calls. -/
def opensslLinkArgs : Array String :=
  opensslLibDirs.map (fun d => "-L" ++ d) ++ #[
    "-Wl,--push-state,--as-needed"] ++
  nativeLibraries.flatMap (·.2.map ("-l" ++ ·)) ++ #[
    "-Wl,--pop-state"] ++
  -- rpath: the binary finds libssl/libcrypto without LD_LIBRARY_PATH.
  opensslLibDirs.map (fun d => s!"-Wl,-rpath,{d}") ++ #[
    -- leanc links with --sysroot into the Lean toolchain and -L<toolchain>/lib/glibc,
    -- whose libc.so is a stub older than the system glibc-2.40 that OpenSSL was
    -- built against. lld then rejects libcrypto.so's references to
    -- dlopen@GLIBC_2.34, __isoc23_strtol@GLIBC_2.38, etc. under the default
    -- --no-allow-shlib-undefined. Those symbols DO exist in the system glibc that
    -- both `lean` itself and `curl` load at runtime, so the references are
    -- satisfiable; we only need the linker to stop second-guessing a shared lib's
    -- own transitive deps.
    "-Wl,--allow-shlib-undefined"]

package «formality-tls» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "TLS client over OpenSSL FFI: a connection you read and write, peer verification by default, the policy pure Lean"
  -- Warnings are errors (a released package; Release.Plan.warnsAsError).
  leanOptions := #[⟨`warningAsError, true⟩]
  moreLinkObjs := #[`@«formality-tls»/opensslLink]

/-- `opensslLinkArgs` as a clang response file, returned as `@<path>` so that
Lake passes it among an executable's link objects (see above). Traced by its
contents: a different OpenSSL is a different link. -/
target opensslLink pkg : FilePath := Job.async do
  let rsp := pkg.buildDir / "link" / "openssl.rsp"
  -- One quoted argument per line: the format Lake's own `mkArgs` writes.
  let text := String.join (opensslLinkArgs.toList.map fun a => s!"\"{a}\"\n")
  addPureTrace opensslLinkArgs "opensslLinkArgs"
  IO.FS.createDirAll (pkg.buildDir / "link")
  -- `pathExists` first, not `try … catch`: in `JobM` a failed `readFile` is
  -- LOGGED as an error before any `catch` sees it, and the job then counts as
  -- failed (measured: "no such file or directory" on a clean build). And not
  -- `(← exists) && (← read)`: `do` hoists both binds, so `&&` short-circuits
  -- nothing.
  let current ← if ← rsp.pathExists then some <$> IO.FS.readFile rsp else pure none
  unless current == some text do IO.FS.writeFile rsp text
  return FilePath.mk s!"@{rsp}"

extern_lib libtls pkg := do
  -- NixOS provides no `cc` (buildO's default), so use the Lean toolchain's
  -- own `leanc` (elan's runs the dev shell's gcc), without a shim on PATH.
  let leanc := (← getLeanInstall).leanc
  -- `traceArgs`, not `weakArgs`: the flags name the nix store paths of the
  -- headers this object is compiled against, and Lake's key for an object is
  -- only its source, the platform and its traceArgs. As weak args a new
  -- OpenSSL/glibc changed nothing in the key, so the old object stayed "up to
  -- date" here and would be served from the artifact cache to every other
  -- checkout. The compiler (leanc) is still not in the key; the gate's cache
  -- is per toolchain for that.
  let os ← nativeObjects.mapM fun (src, flags) => do
    -- `c/tls.c` → `<build>/c/tls.o`, the object's path before the data.
    let obj := pkg.buildDir / (FilePath.mk src).withExtension "o"
    let cFlags := flags ++ nativeIncludes ++ glibcArgs
    -- The version, not only the directories: a distribution's include path
    -- (`/usr/include`) does not change when OpenSSL is upgraded in place, so
    -- without this trace the object would stay "up to date" across a change of
    -- the OpenSSL its headers came from.
    buildO obj (← inputTextFile (pkg.dir / src)) (traceArgs := cFlags)
      (extraDepTrace := do
        addPureTrace openssl.version "openssl version"
        return BuildTrace.nil)
      (compiler := leanc)
  buildStaticLib (pkg.sharedLibDir / (nameToStaticLib "tls")) os

/-! ## The library: one target, the whole `Tls` tree

Lake's `isBuildableModule` gives a library with root `R` every module under `R`
whose root its globs match, so a `lean_lib Tls` (root `Tls`) *already* claims
every `Tls.*` module: a second library rooted at `Tls.Native` does not narrow
it, it makes the module belong to two targets and the generated build refuses
the duplicate. So the package has one library, `Tls`, over the whole tree —
root `Tls` and `globs := #[Glob.andSubmodules `Tls]`.

**The two offline suites live in `test/`, and their root is `TlsTest`.** A
check is not a library module: it has no caller and it is run. They are
`lean_exe`s rooted at `TlsTest.*` under `test/TlsTest/` (Lake's `srcDir`), one
namespace root so two packages can never collide on a test module's name — the
shape the HTTP client uses for its own suite.

**The network and fixture probes are not here any more** (Kasper 2026-11-22,
D7). `tlsdemo`, `insecurecheck`, `nocacheck`, `memcheck`,
`localcert`, `hangprobe`, `readprobe` and `plainstress` live in the `probes/`
package: they need real hosts, a local `openssl s_server` or a network, so a
library cannot run them and a release cannot ship them. Two things follow, and
both are the point: this package's only gate suites are ones a sandbox can run
(`hostcheck`, `plaincheck`, `policyaudit`), and the probes are still COMPILED —
`probes` builds each one as a default target — so moving them out did not let
one rot unbuilt. The library's module map is in the root module's docstring
(`Tls.lean`) and in the README. -/
@[default_target]
lean_lib Tls where
  roots := #[`Tls]
  globs := #[Glob.andSubmodules `Tls]

/-- `#mints Tls.Waiver`, pinned: the waiver has the one mint `Tls.Testing`
holds. Plain (not a `module`), because `#mints` refuses inside one;
a suite of the gate, so a new mint fails it.

It is an audit, not a probe, so it stays in the library tree: it must be built
wherever the library is, and it imports it. -/
@[default_target]
lean_exe policyaudit where
  root := `Tls.PolicyAudit

/-- The host-name check flags the handshake uses (RFC 9110 §4.3.4: never the
CN), against two fixed certificates. Offline: the one gate-safe TLS suite. -/
lean_exe hostcheck where
  root := `TlsTest.HostCheck
  srcDir := "test"

/-- `Tls.Plain.close` waits for its shutdown, and a program that returns from
`main` right after closing connections exits cleanly: a stuck
write that must hold `close` open, then an exit soak that runs this executable
as a child 40 times. Loopback only, about 12 s. -/
lean_exe plaincheck where
  root := `TlsTest.PlainCheck
  srcDir := "test"
