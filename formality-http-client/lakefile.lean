import Lake
open Lake DSL System

/-! # formality-http-client — the one HTTP client policy layer

The layering, bottom up:

* `formality-url`, `formality-auth-headers`, `formality-rfc9110`,
  `formality-rfc9112` — `Url.LoopbackHost`, `AuthHeaders.Authorization`, the
  HTTP semantics and the HTTP/1.1 grammar;
* `formality-tls` — the transport, and nothing of HTTP: `Tls.Policy`,
  `Tls.Transport`, the handshake and its stated assumption
  (`Tls.opensslVerifiesPeer`), `Tls.Conn host`;
* `formality-effects` — `Effects.Program`: the exchange is a program over a
  connection signature, so "one write, read after it, close last" is a
  theorem about its trace;
* this package — the HTTP/1.1 framing and the one request builder, and on
  them `Endpoint` (provenance), `Credential` (audience), the request policy,
  the exchange and the `Transport` seam.

**Module roots.** Everything is under `HttpClient`, the root this package
owns, and the split is by name: a module under `HttpClient.Live` dials (it
reaches formality-tls's binding and a socket); no other module does, and
`HttpClient.Audit` pins that by the prefix. What moved, old name → new:

| pure (no socket) | native (dials) |
|---|---|
| `HttpCore` → `HttpClient.Http1` | `Http` → `HttpClient.Live.Http1` |
| `TlsKernelChecked` → `HttpClient.Http1.KernelChecked` | `Fetch` → `HttpClient.Live.Fetch` |
| `ConfidentialCore` → `HttpClient.Confidential` | `Confidential` → `HttpClient.Live.Confidential` |
| `BearerCore` → `HttpClient.Bearer` | `Bearer` → `HttpClient.Live.Bearer` |
| `PeerCore` → `HttpClient.Peer` | `Peer` → `HttpClient.Live.Peer` |
| `Fetch.SpecialUse` → `HttpClient.SpecialUse` | |

Declaration names did not change (`Http.Request`, `Tls.Peer`,
`Tls.Confidential`, `Fetch.vet`, …): only modules and the package moved.

## Which OpenSSL an executable links

Measured 2026-11-10: an executable of a package that requires formality-tls
WITHOUT link arguments of its own links `-lssl -lcrypto` from the Lean
toolchain's `lib/lean` — the **static OpenSSL 3.6.0 bundled with Lean** —
not the flake-pinned nixpkgs OpenSSL that `c/tls.c` was compiled against, and
that OpenSSL finds no trust store on this machine: a verifying GET of
`https://example.com/` failed with "unable to get local issuer certificate".
This lakefile therefore states no link arguments of its own: formality-tls and
formality-crypto pass them as response files that Lake propagates to every
importing executable, so the OpenSSL a binary loads is the one the tree was
built against. -/

require «formality-core» from ".." / "formality-core"
require «formality-rfc9110» from ".." / "formality-rfc9110"
require «formality-rfc9112» from ".." / "formality-rfc9112"
require «formality-rfc3986» from ".." / "formality-rfc3986"
require «formality-auth-headers» from ".." / "formality-auth-headers"
require «formality-url» from ".." / "formality-url"
require «formality-tls» from ".." / "formality-tls"
require «formality-effects» from ".." / "formality-effects"

package «formality-http-client» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "Outbound HTTP policy: endpoints by provenance, credentials by audience, a bounded exchange as a program"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]
  -- No `moreLinkArgs`: OpenSSL reaches every executable that
  -- imports formality-tls or formality-crypto through their response files
  -- (`moreLinkObjs`, which Lake propagates), from the flake's
  -- OpenSSL. A copy here added a second -L/RUNPATH from `<nixpkgs>`, which on a
  -- host whose channel differs from flake.lock is the N6 defect again.

/-- The pure layer: the HTTP/1.1 request builder and response reader
(`HttpClient.Http1`), a credential's transport and the bearer presentation
(`HttpClient.Confidential`, `.Bearer`, `.Peer`), the special-use address
registries (`HttpClient.SpecialUse`); endpoints, credentials, limits, the
exchange program, the Transport seam and its scripted and recording
instances. Links no OpenSSL and no socket. -/
@[default_target]
lean_lib HttpClient

/-- `HttpClient.Http1`'s closed kernel evaluation (`parseResponseBytes_obsFold`).
Plain, not a `module`: the kernel needs the parser combinator bodies of the
packages it imports, and a `module` sees only their exported summaries. Holds
what formality-tls's `TlsKernelChecked` held. -/
@[default_target]
lean_lib HttpClientKernelChecked where
  roots := #[`HttpClient.Http1.KernelChecked]

/-- The live connector over formality-tls: dial by plan, run the exchange
program at `IO` with a bounded, deadlined read; and the HTTP/1.1 client that
was formality-tls's (`HttpClient.Live.*`: the verbs over a `Tls.Transport`,
a credential's connectors, the bearer request, `Peer.get`, `Fetch.get`). -/
@[default_target]
lean_lib HttpClientLive where
  roots := #[`HttpClient.Live, `HttpClient.Registration, `HttpClient.Live.Http1,
    `HttpClient.Live.Confidential, `HttpClient.Live.Bearer, `HttpClient.Live.Peer,
    `HttpClient.Live.Fetch]

/-- The whole package as one import: `HttpClient` and the native modules under
`HttpClient.Live`, for a release's umbrella root (`Release.Umbrella` imports one
root per package). The audit root and the kernel run stay out of it. -/
@[default_target]
lean_lib HttpClientAll where
  roots := #[`HttpClientAll]

/-- The audit root: `#print axioms` pins on the headline results, which a
`module` would answer from its exported summary only. Plain. -/
@[default_target]
lean_lib HttpClientAudit where
  roots := #[`HttpClient.Audit]

/-- The suite: pure checks, the differential harness (scripted against live,
over plaintext loopback and over TLS with a test CA) and its negative
controls. Needs `FL_SCRATCH` and the `openssl` CLI (the dev shell's). -/
@[default_target]
lean_exe httpclienttest where
  root := `HttpClientTest
  srcDir := "test"

/-! ## The checks that came with the HTTP client

Held by formality-tls until the HTTP stack moved here; the roots are now
`HttpClientTest`'s (sources in `test/`), the executable names unchanged.

**Only gate suites are left.** The network and fixture probes that came with
them — `chunkedcheck`, `postcheck`, `googleprobe`, `transportcheck`,
`httpdemo` — live outside this package: a probe dials a host outside the machine or needs a server
nobody started, so a library must not carry one and a release must not ship
one. Each is a default target there, so the gate still compiles it. What stays
here is the pure suite (`httpclienttest`) and the offline framing check
(`clientcheck`) — both run in a sandbox, with no network. -/

/-- The client's response framing (1xx skipped, HEAD/204/304 bodiless,
truncation an error), on fixed byte strings. Offline: a gate suite. -/
lean_exe clientcheck where
  root := `HttpClientTest.ClientCheck
  srcDir := "test"

