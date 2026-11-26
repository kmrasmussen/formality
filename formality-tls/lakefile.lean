import Lake
open Lake DSL System

-- Every target of this package is named here, and every module under `Tls/` is
-- the root of one: the library names and the module names are one list, so a
-- module with no target (or a target with no module) is a build error rather
-- than a file nothing builds.

/-! ## OpenSSL discovery

We do NOT hardcode a `/nix/store/...` path. At configure time we ask nix where
OpenSSL lives, via `nix-build '<nixpkgs>' -A openssl.{dev,out}`. The `-o` flag
also creates an indirect GC root under `.nix-gcroots/`, so a later
`nix-collect-garbage` cannot delete the headers/libs out from under a
configured build tree. -/

private def nixBuild (attr link : String) : IO FilePath := do
  let args := #["<nixpkgs>", "-A", attr, "-o", link]
  let out ← IO.Process.output { cmd := "nix-build", args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"nix-build -A {attr} failed (exit {out.exitCode}):\n{out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

private def discover : IO (FilePath × FilePath) := do
  -- Prefer what `nix develop` put in the environment. The flake pins nixpkgs by
  -- hash, so everyone in that shell links the same OpenSSL; `<nixpkgs>` below
  -- resolves to whatever channel the developer happens to have, which on this
  -- machine was a 25.11 PRE-RELEASE snapshot. Two people could link different
  -- OpenSSL versions and neither would notice until a symbol went missing.
  match ← IO.getEnv "FORMALITY_OPENSSL_DEV", ← IO.getEnv "FORMALITY_OPENSSL_OUT" with
  | some dev, some out => return (FilePath.mk dev, FilePath.mk out)
  | _, _ =>
    -- Fallback for a build outside the flake shell. Still works, still creates
    -- GC roots, just not pinned.
    IO.FS.createDirAll ".nix-gcroots"
    let dev ← nixBuild "openssl.dev" ".nix-gcroots/openssl-dev"
    let out ← nixBuild "openssl.out" ".nix-gcroots/openssl-out"
    return (dev, out)

/-- Resolved once, at lakefile elaboration time. -/
def opensslPaths : FilePath × FilePath := run_io discover

def opensslInclude : String := s!"-I{opensslPaths.1}/include"
def opensslLibDir  : String := s!"-L{opensslPaths.2}/lib"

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
  nativeLibraries.mapM fun (nix, _) => do
    unless nix == "openssl" do
      throw <| IO.userError s!"native.toml names the library {nix}, which this lakefile does not discover"
    return opensslInclude

/-! `leanc`'s bundled clang does not see NixOS glibc/clang headers by default,
    so we pass them explicitly -- discovered rather than hardcoded. -/
private def glibcDev : FilePath := run_io do
  let args := #["<nixpkgs>", "-A", "glibc.dev", "-o", ".nix-gcroots/glibc-dev"]
  let out ← IO.Process.output { cmd := "nix-build", args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"nix-build glibc.dev failed:\n{out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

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
def opensslLinkArgs : Array String := #[
  opensslLibDir,
  "-Wl,--push-state,--as-needed"] ++ nativeLibraries.flatMap (·.2.map ("-l" ++ ·)) ++ #["-Wl,--pop-state",
  -- rpath: the binary finds libssl/libcrypto without LD_LIBRARY_PATH.
  s!"-Wl,-rpath,{opensslPaths.2}/lib",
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
  version := v!"0.4.0"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "TLS client over OpenSSL FFI: a connection you read and write, peer verification by default, the policy pure Lean"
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
    let cFlags := flags ++ nativeIncludes ++ #["-isystem", s!"{glibcDev}/include"]
    buildO obj (← inputTextFile (pkg.dir / src)) (traceArgs := cFlags) (compiler := leanc)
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
