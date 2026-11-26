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

No hardcoded `/nix/store/...` path. At configure time we ask nix where OpenSSL
lives. The `-o` flag creates an indirect GC root under `.nix-gcroots/`, so a
later `nix-collect-garbage` cannot delete the headers/libs out from under a
configured build tree. -/

private def nixBuild (attr link : String) : IO FilePath := do
  let args := #["<nixpkgs>", "-A", attr, "-o", link]
  let out ← IO.Process.output { cmd := "nix-build", args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"nix-build -A {attr} failed (exit {out.exitCode}):\n{out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

private def discover : IO (FilePath × FilePath) := do
  -- The dev shell's OpenSSL first, so a build inside the dev shell and a build
  -- in a plain shell name the same libcrypto (`<nixpkgs>` is whatever channel
  -- the developer has). Until 2026-11-10 this lakefile asked `<nixpkgs>` only,
  -- so one executable could link two different OpenSSLs; on this machine they
  -- agreed by coincidence.
  match ← IO.getEnv "FORMALITY_OPENSSL_DEV", ← IO.getEnv "FORMALITY_OPENSSL_OUT" with
  | some dev, some out => return (FilePath.mk dev, FilePath.mk out)
  | _, _ =>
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
  nativeLibraries.mapM fun (nix, _) => do
    unless nix == "openssl" do
      throw <| IO.userError s!"native.toml names the library {nix}, which this lakefile does not discover"
    return opensslInclude

/-- `leanc`'s bundled clang does not see NixOS glibc headers by default, so we
    pass them explicitly — discovered, not hardcoded. A `cc` shim solves the
    same problem; passing `compiler := leanc` plus `-isystem` avoids needing
    the shim at all. -/
private def glibcDev : FilePath := run_io do
  let args := #["<nixpkgs>", "-A", "glibc.dev", "-o", ".nix-gcroots/glibc-dev"]
  let out ← IO.Process.output { cmd := "nix-build", args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"nix-build glibc.dev failed:\n{out.stderr}"
  return FilePath.mk out.stdout.trimAscii.toString

package «formality-crypto-openssl» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.4.0"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "Cryptographic primitives over OpenSSL FFI: HMAC, SHA-256, HKDF, AEAD, RS256, ES256, MAC'd and sealed tokens"
  -- NOT `moreLinkArgs`: Lake applies those to this package's own executables
  -- only, so every dependent that linked `crypto.c` resolved `-lcrypto` against
  -- the Lean toolchain's bundled static OpenSSL 3.6.0. The
  -- arguments travel as a response file instead, which Lake does propagate.
  moreLinkObjs := #[`@«formality-crypto-openssl»/opensslLink]

/-- The link arguments of every executable that imports this package: the
flake's `libcrypto`, its `RUNPATH`, and `--allow-shlib-undefined` (leanc links
with --sysroot into the Lean toolchain, whose libc.so stub is older than the
system glibc OpenSSL was built against; lld then rejects libcrypto.so's
references to dlopen@GLIBC_2.34 etc. Those symbols exist at runtime.) -/
def opensslLinkArgs : Array String := #[
  opensslLibDir,
  "-Wl,--push-state,--as-needed"] ++ nativeLibraries.flatMap (·.2.map ("-l" ++ ·)) ++ #["-Wl,--pop-state",
  s!"-Wl,-rpath,{opensslPaths.2}/lib",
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
    let cFlags := flags ++ nativeIncludes ++ #["-isystem", s!"{glibcDev}/include"]
    buildO obj (← inputTextFile (pkg.dir / src)) (traceArgs := cFlags) (compiler := leanc)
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
