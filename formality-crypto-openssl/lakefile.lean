import Lake
open Lake DSL System

/-!
# formality-crypto-openssl — the OpenSSL host of formality-crypto's interface

Split from `formality-crypto` on 2026-11-18, because the release of the
interface must link no C: `formality-crypto` is now the pure interface and its
specifications (`Crypto.Prim.Core`, the key types, `Crypto.Aead.Core`, …) and
links no C; this package is the native host that answers that interface —
`c/crypto.c`, the `@[extern]` bindings, the named axioms relating them to the
specifications, and this lakefile's OpenSSL discovery. Module names did not
change: only which package a file is in.

HMAC-SHA256, base64url, constant-time compare and secure random, for a web
framework's cookie-backed sessions (no session table; the session IS the
signed cookie).

The OpenSSL discovery below is the one this project's C bindings share, stated
here in full so the lakefile needs no other document.
-/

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

`bin/discovery-selftest` runs all of it: it clears Lake's cached elaboration of
this file, sets the environment, and reads the `info:` line this file prints (or
the refusal it throws), without building anything. The gate reaches the same
code by the same route — the generator loads every lakefile through Lake
(`Lake.loadWorkspaceRoot`), so regenerating the workspace elaborates this file —
and what nothing runs before landing is the C object and the link response
file, because `lake build` is refused in an agent worktree while
`lake build --no-build` is not.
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
  IO.println s!"formality-crypto-openssl: OpenSSL {s.version} from {s.source}: include {String.intercalate " " s.includeDirs.toList}, lib {String.intercalate " " s.libDirs.toList}"
  return s

/-- The `-I` flags of the headers discovery found. -/
def opensslIncludeFlags : Array String := openssl.includeDirs.map fun d => "-I" ++ d

/-! ## The C, as data

`native.toml` holds this package's C: each source with its compile flags, and
the host libraries it uses. This lakefile compiles and links from it, and the
repository's Bazel build is generated from the same file, so the two builds
cannot disagree on a source or a flag. A lakefile cannot import shared code, so
this reader is repeated in each C-bearing package's lakefile, word for word; it
is strict, as the generator's reader is: a key it does not know is an error,
not a default. -/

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
    IO.println s!"formality-crypto-openssl: glibc headers from FORMALITY_GLIBC_DEV: {String.intercalate " " args.toList}"
    return args
  | none => do
    if openssl.nix then
      IO.FS.createDirAll ".nix-gcroots"
      let dev ← nixBuild "glibc.dev" ".nix-gcroots/glibc-dev"
      IO.println s!"formality-crypto-openssl: glibc headers from nix-build glibc.dev ({dev})"
      return #["-isystem", s!"{dev}/include"]
    else
      IO.println "formality-crypto-openssl: glibc headers from the compiler's own defaults"
      return #[]

package «formality-crypto-openssl» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "Cryptographic primitives over OpenSSL FFI: HMAC, SHA-256, HKDF, AEAD, RS256, ES256, MAC'd and sealed tokens"
  -- Warnings are errors (a released package; Release.Plan.warnsAsError).
  leanOptions := #[⟨`warningAsError, true⟩]
  -- NOT `moreLinkArgs`: Lake applies those to this package's own executables
  -- only, so every dependent that linked `crypto.c` resolved `-lcrypto` against
  -- the Lean toolchain's bundled static OpenSSL 3.6.0. The
  -- arguments travel as a response file instead, which Lake does propagate.
  moreLinkObjs := #[`@«formality-crypto-openssl»/opensslLink]

/-- The link arguments of every executable that imports this package: the
discovered `libcrypto`'s directory, its `RUNPATH`, and `--allow-shlib-undefined` (leanc links
with --sysroot into the Lean toolchain, whose libc.so stub is older than the
system glibc OpenSSL was built against; lld then rejects libcrypto.so's
references to dlopen@GLIBC_2.34 etc. Those symbols exist at runtime.) -/
def opensslLinkArgs : Array String :=
  opensslLibDirs.map (fun d => "-L" ++ d) ++ #[
    "-Wl,--push-state,--as-needed"] ++
  nativeLibraries.flatMap (·.2.map ("-l" ++ ·)) ++ #[
    "-Wl,--pop-state"] ++
  -- rpath: the binary finds libcrypto without LD_LIBRARY_PATH.
  opensslLibDirs.map (fun d => s!"-Wl,-rpath,{d}") ++ #[
    "-Wl,--allow-shlib-undefined"]

/-- `opensslLinkArgs` as a clang response file, returned as `@<path>`: Lake
passes it among the link objects of every executable that imports a module of
this package, and clang expands it. Traced by its contents. -/
target opensslLink pkg : FilePath := Job.async do
  let rsp := pkg.buildDir / "link" / "openssl.rsp"
  let text := String.join (opensslLinkArgs.toList.map fun a => s!"\"{a}\"\n")
  addPureTrace opensslLinkArgs "opensslLinkArgs"
  IO.FS.createDirAll (pkg.buildDir / "link")
  -- `pathExists` first: a failed read in `JobM` is logged as an error even
  -- when caught, and `(← a) && (← b)` would run both binds.
  let current ← if ← rsp.pathExists then some <$> IO.FS.readFile rsp else pure none
  unless current == some text do IO.FS.writeFile rsp text
  return FilePath.mk s!"@{rsp}"

extern_lib libndugueocrypto pkg := do
  -- NixOS provides no `cc` (buildO's default), so use the Lean toolchain's own
  -- `leanc` (elan's runs the dev shell's gcc).
  let leanc := (← getLeanInstall).leanc
  -- `traceArgs`, not `weakArgs`: the flags name the nix store paths of the
  -- headers this object is compiled against, and Lake's key for an object is
  -- only its source, the platform and its traceArgs. As weak args a new
  -- OpenSSL/glibc changed nothing in the key, so the old object stayed "up to
  -- date" here and would be served from the artifact cache to every other
  -- checkout. The compiler
  -- (leanc) is still not in the key; the cache is per toolchain for that.
  let os ← nativeObjects.mapM fun (src, flags) => do
    -- `c/crypto.c` → `<build>/c/crypto.o`, the object's path before the data.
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
  buildStaticLib (pkg.sharedLibDir / (nameToStaticLib "ndugueocrypto")) os


-- `Check`, the shared test harness: this package's suites report their counts
-- to the CI gate as a typed `Check.Outcome` (`Check.report`/`reportCounts`), not a log line.
-- And `Spec` (`Formality.Spec`), which the library itself uses since 2026-11-09:
-- `Crypto.Rs256.oddModulusSpec` states RFC 8017's odd modulus with its counter.
require «formality-core» from ".." / "formality-core"
-- The interface and the specifications this package implements natively. Its
-- modules are found through the workspace; this package's own modules share
-- the `Crypto.` prefix, so its library names them one by one (below).
require «formality-crypto» from ".." / "formality-crypto"
-- RFC 4648 (base64url for tokens and root keys, hex in the test vectors). Pure
-- Lean, no requires of its own beyond formality-core (for its test suite only).
-- Until 2026-10-23 this package held two of the tree's three base64 codecs.
require «formality-rfc4648» from ".." / "formality-rfc4648"

-- `CryptoAll` is a root so that `lake build` elaborates `Crypto.RsaSign`,
-- which `Crypto` deliberately does not import, and so the audit can be rooted
-- at a module that sees every binding. See `CryptoAll.lean`.
-- The host's modules are `CryptoOpenssl.*` (and the audit root `CryptoAll`), a
-- root of their own: two packages cannot share a module root, because Lean
-- resolves a module's root component to ONE `LEAN_PATH` entry (`findWithExt`),
-- so the second package's modules would be unreachable by every tool that
-- resolves by search path (`lake env lean`, a linter). The pure package keeps
-- `Crypto.*`. Namespaces did not change: `Crypto.rs256Verify` is still in
-- `namespace Crypto`, declared by module `CryptoOpenssl.Rsa`.
@[default_target]
lean_lib CryptoOpenssl where
  roots := #[`CryptoOpenssl, `CryptoAll]

/-- The test suite: RFC 4231 HMAC vectors, RFC 4648 base64url vectors,
    round-trips, decode-rejection and tamper tests. Exits non-zero on any
    failure. -/
@[default_target]
lean_exe cryptotest where
  root := `CryptoTest
  srcDir := "test"
