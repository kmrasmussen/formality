# formality-tls

A TLS client for Lean 4: an OpenSSL binding through `@[extern]` FFI (`c/tls.c`) — a connection you read and write, and the facts about it: its `Tls.Policy`, whether its peer was verified and for which name, how a read ended.

Verification is the default and cannot be skipped without a test-only capability. What TLS decides is pure Lean, split from the code that dials: the policy and the read model are theorems that rest on no FFI, and the one stated assumption about OpenSSL (`Tls.opensslVerifiesPeer`) is named, stated over the handshake's own result type, and consumed by the theorems that depend on it.

## Status

Working. It is the transport an HTTP client above it sends requests over, and it knows nothing of HTTP: this package is a connection you read and write plus the facts about it. It requires only [formality-core](../formality-core) (for `Formality.Spec` and the audit commands) and [formality-rfc3986](../formality-rfc3986) (the IP-literal grammar the reference identity is classified by).

Every library module root is under `Tls`:

| module | what |
|---|---|
| `Tls` | the package's root: re-exports the binding and the pure vocabulary |
| `Tls.Native` | the binding: `TlsConn`, the `@[extern]`s of `c/tls.c`, `Connection` and its two mints |
| `Tls.Core` | the errors, the policy and its laws, the waiver, the reference identity (pure) |
| `Tls.ServerIdentity` | SNI and the reference identity, typed certificate failures (pure) |
| `Tls.ReadModel` | how a read ended, and its theorems (pure) |
| `Tls.Policy` | connecting under an explicit policy, the axiom `Tls.opensslVerifiesPeer` and its consumers |
| `Tls.TransportCore` / `Tls.Transport` | whether there is a handshake at all, and connecting over it |
| `Tls.Plain` | the plaintext transport: `Std.Async.TCP`, no FFI of its own |
| `Tls.Testing` | the one mint of `Tls.Waiver`, the capability to skip verification (test-only by type) |

The checks are not library modules: they are executables rooted at `TlsTest.*`
under `test/TlsTest/` (one root, so two packages never collide on a test
module's name), and a program that imports this library links none of them.
What lives here is what a sandbox can run — `hostcheck`, `plaincheck` and the
`policyaudit` audit. The network and fixture probes (the certificate matrix,
its insecure control, the no-CA check, the hang/read/local-certificate probes,
the memory check and the plaintext stress) are the `probes/` package's since
2026-11-22: they need hosts or a fixture no release ships.

**Proved, and where it stops.** The policy's laws are unconditional (`Tls.Policy.verifying_default`: a caller who does not ask for insecurity does not get it), as are the read model's (`Tls.read_timeout_is_error`: a receive timeout is an error, never a silently truncated body) and the host classification's. Every theorem about an actual handshake — `Tls.connect_authenticates` and its kin — rests on `Tls.opensslVerifiesPeer`, which states what OpenSSL's verification means: chain validation to a trusted anchor, the reference identity on the verify parameters, `SSL_VERIFY_PEER`, a TLS 1.2 floor, and a re-check of the result. `#print axioms` names it for exactly those results.

Not done: no bound on a call's total duration (timeouts are per operation), no ALPN, no client certificates, no revocation checking.

## Building and using

The lakefile discovers OpenSSL at elaboration, taking the first of these that
answers: `OPENSSL_DIR` (a prefix with `include/` and `lib/`), the dev shell's
`FORMALITY_OPENSSL_DEV`/`FORMALITY_OPENSSL_OUT` pair (pinned by `flake.lock`,
and ahead of pkg-config so a stray `PKG_CONFIG_PATH` cannot pick a different
OpenSSL), `pkg-config openssl`, and last `nix-build '<nixpkgs>' -A
openssl.{dev,out}`, which writes GC roots under `.nix-gcroots/`. Whichever
answers is printed once with the version its headers declare; **the floor is
OpenSSL 3.5 (LTS)** and an older one is refused by name of the version found.
The C is compiled with the Lean toolchain's own `leanc`, so no system `cc` is
needed.

**Building without Nix.** `pkg-config` plus the distribution's `libssl-dev` (or
`openssl-devel`) is enough — no `nix-build` runs and the compiler's own glibc
headers are used. Debian 12 and Ubuntu 24.04 ship OpenSSL 3.0.x, which is below
the floor: build 3.5 into a prefix and set `OPENSSL_DIR=/path/to/prefix`.
`formality-crypto-openssl/README.md` has the full recipe, and
`formality-crypto-openssl/bin/discovery-selftest` runs the discovery's seven
cases against both packages' lakefiles.

```
lake build                 # every library, and the policy audit
lake exe hostcheck         # offline: the host-name check flags, on fixed certificates
lake exe policyaudit       # offline: the mint and axiom pins, at build time
lake exe plaincheck        # loopback only
```

The other executables (`tlsdemo`, `insecurecheck`, `nocacheck`, `memcheck`,
`localcert`, `hangprobe`, `readprobe`, `plainstress`) need the network or a
local fixture, so none is a default target: `lake build` builds nothing that
would fail on a machine without one. Their docstrings in `lakefile.lean` say
which each needs.

An executable that imports this package links the OpenSSL it was built against: the package hands its link arguments, as a response file, to every executable that imports any of its modules, and names `-Wl,--as-needed` so a program that imports only a pure module records no `NEEDED libssl` it never calls.

## Depending on it

`formality-tls` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-tls"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-tls"
```

or in a `lakefile.lean`:

```lean
require «formality-tls» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-tls"
```

It requires `formality-core`, `formality-rfc3986`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
