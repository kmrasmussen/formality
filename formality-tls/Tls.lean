-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls.Core
public import Tls.Native
public import Tls.ReadModel

public section
@[expose] section

/-!
# `Tls` — the package's root module

Formality's TLS client. `import Tls` gives what it always gave: the binding
(`Tls.Native` — `TlsConn`, the `@[extern]`s of `c/tls.c`, `Connection` and its
two mints) and the pure vocabulary the binding is stated in (`Tls.Core`:
`TlsError`, `Tls.Policy` and its laws, `Tls.Waiver`, `ServerName`;
`Tls.ReadModel`: how a read ended). The other halves of the package are their
own modules, because a caller that does not dial should not link a socket or
OpenSSL:

| module | what |
|---|---|
| `Tls.Core` | the errors, the policy and its laws, the waiver, the reference identity (pure) |
| `Tls.ServerIdentity` | the SNI/reference-identity classification and the typed certificate failures (pure) |
| `Tls.ReadModel` | how a read ended, and its theorems (pure) |
| `Tls.Native` | the binding: the `@[extern]`s of `c/tls.c`, `TlsConn`, `Connection` and its mints |
| `Tls.Policy` | connecting under an explicit policy, the axiom `Tls.opensslVerifiesPeer` and its consumers |
| `Tls.TransportCore` / `Tls.Transport`, `Tls.Plain` | TLS or plaintext as a type; `Tls.Conn host`, `connectVia`; the plaintext socket |
| `Tls.Testing` | the one mint of `Tls.Waiver`, the capability to skip verification (test-only by type) |

**Every module root of the library is under `Tls`.** Lean resolves a module's
first name component to one search-path entry, so a top-level generic root
(`Policy`, `Plain`, `Transport`, `ReadModel`, `ServerIdentity`) is a name any
other package can collide with; the library's modules sit under the root it
owns. **The checks are not library modules**: they are `lean_exe`s rooted at
`TlsTest.*` under `test/`, because a check has no caller and is run — one root
of their own, so two packages never collide on a test module's name either.
What is here is what a sandbox can run (`hostcheck`, `plaincheck`, and
`policyaudit`'s build-time pin). The probes that need the network or a local
`openssl s_server` are the unreleased `probes` package's since 2026-11-23.

**The binding is `Tls.Native`, not this module**, so a layering pin can say
what it means: `#forbid_runtime_imports … : Tls.Native` — "reaches no
`@[extern]` of `c/tls.c`" — where forbidding the root `Tls` would forbid the
pure modules with it. `Tls.PolicyAudit` states the pins.

`import Tls` is the whole surface a connection needs; nothing here is
`@[extern]` itself.
-/
