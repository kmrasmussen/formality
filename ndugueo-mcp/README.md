# ndugueo-mcp

The Model Context Protocol, revision 2026-07-28, on the [Ndugueo](../ndugueo) web framework: the binding of [formality-mcp](../formality-mcp) — the protocol and its authorization core, which names no web framework — to Ndugueo's typed routes, its programs and its native host. Where the protocol package derives a tool's `inputSchema` and its argument decoder from one Lean type, this package turns the endpoint into a route the same types describe, and proves the route's own rules: the `Origin` screen, the bearer table, the introspection admission and the DPoP check.

## What is here

- **`McpNdugueo.Http*`** (namespace `McpHttp`) — the Streamable HTTP endpoint as
  one Ndugueo route: the guarded and protected routes, the `Origin` screen, the
  reply type, RFC 9728 metadata as a program route, introspection-era admission,
  server push.
- **`McpNdugueo.Program*`** (namespace `McpProgram`) — the endpoint as a Ndugueo
  program, which a host with no OpenSSL and no streaming (a Worker) serves; its
  guarded route and the Worker's two admissions (local verification, signed
  introspection).
- **`McpNdugueo.Authz*`** (namespace `McpAuthz`) — the protocol's policy
  enforcement point (`McpAuthz.Core`) as a Ndugueo program, the PEP for the
  admitted evidence the resource server mints (it lives here because the
  certificate's type is a route's), and the native host over SQLite.
- **`OauthRsNdugueo.*`** (namespace `Oauth.ResourceServer`) — the OAuth
  resource-server role's Ndugueo half, a module root of its own because none of
  it is MCP: the bearer guard at the request's time, the native token guard, the
  introspection admission as a route's guard, and the RFC 9449 §7 DPoP route. An
  app that accepts access tokens needs this and nothing of MCP.

The executables are the two suites (`mcpndugueotest`, `rstest`), the
program-route differential (`mcp-program-drive`), the introspection drive
(`mcp-introspect-drive`), and three demonstration servers (`mcp-demo` over
stdio, `mcp-http-demo` over Streamable HTTP, and `mcp-conformance-server`, a
fixture for the protocol's official conformance suite).

## What is proved

- A guarded MCP route answers a refused `Origin` with `403`, whatever the token:
  neither the required reads nor the guard is consulted and no handler runs
  (`guardedRoute_origin_refused`, `handWrittenRoute_origin_refused`).
- The screen refuses exactly the `Origin`s the policy refuses, read on the
  request's head — the same `Origin` the guard and the handler see
  (`originScreen_head`).
- Every refusal of the guard is a row of RFC 6750 §3.1's table, sent with that
  row's status and challenge, and never the row a tool owns (`admit_status`,
  `respond_refused_status`).
- What the token guard admits, it verified at the dispatcher's reading for that
  request — the reading the handler's context carries too (`verified_ok`).
- An admitted dual (bearer-or-DPoP) credential is either a `Bearer` token that
  verified under the authorization server's keys and is bound to nothing, or a
  `DPoP` credential the proof binds to the route's method and target; the log
  the verifier leaves behind is the proof's (`decideDual_ok`,
  `decideDual_bound_bearer`, `decideDual_missing_proof`).
- An admitted introspection certificate is one an introspection answer signed by
  the authorization server's keys establishes, and the native client's own check
  on that answer admits the same certificate (`introspectingAdmission_sound`,
  `introspectingAdmission_exact`, `introspectingAdmission_complete`).
- Every tool of the server a protected program endpoint hands any caller acts
  only through that caller's PEP program, and the server has no resource,
  prompt or completion handler (`protectedServer_tools`).
- A static metadata route serves the document exactly where the endpoint's
  challenge points, the root resource included (`metadataRouteAt_mounted`),
  and an app can prove its two routes distinct from the endpoint's path alone
  (`handWrittenRoutes_keys`).

Several of these are `Formality.Spec`s: the property, the real implementation,
and a plausible wrong one the property provably rejects — `originFirstSpec`
(counted by the same endpoint with no screen, so the guard runs before the
`Origin` is read), `bearerTableSpec` (counted by a guard that answers a malformed
header `401`, which sends a client into a re-authentication loop),
`unstampedSpec` (counted by the default-zero application clock, which admits a
token that expired in 1970), and `programOriginFirstSpec` for the program route. The
package's guard file pins that no module of the binding reaches a `Lean*` module
at run time, that
the resource-server role reaches no sign-in layer or OIDC implementation, that a
token guard does not elaborate with another authorization server's keys, and the
axiom footprint of the results above: nothing beyond `propext`,
`Classical.choice` and `Quot.sound`, except the corollaries that rest on the
named assumptions of the OpenSSL host — that its RSA and ECDSA verification meet
their standards, and that its equality is the constant-time one.

## The honest wall

- **Not expert-reviewed.** The authorization layers are security-relevant code
  checked by kernel-checked theorems, `Spec`s with counters, and mutations that
  must break the build — and no outside security review has read them.
- **The introspection statement excludes the transport.** Whatever bytes a
  host's fetch reported, only a body whose signature verified under the
  authorization server's keys admits a certificate; that the fetch reached the
  authorization server is not in the theorem.
- **The native PEP's store is an interface.** This package supplies the SQLite
  instance; the policy decision point itself, and what `serve` does to a
  protected server's store, are the protocol package's.
- **Live interop is checked, not proved.** The reference SDK, the official
  conformance suite and a running authorization server are exercised by an
  interop harness, which needs npm and the reference SDKs and is not part of
  this package; what ships is the offline suites.

## Building and using

```
lake build
```

builds the libraries from the package directory. The suites are offline; they
exit non-zero on a failure and on zero checks:

```
FL_SCRATCH=$(mktemp -d) lake exe mcpndugueotest
FL_SCRATCH=$(mktemp -d) lake exe rstest
```

`mcpndugueotest` runs the endpoint as a program, the guarded route's `Origin`
screen, cancellation in process and over a real socket, the program route
against the native route, the progress and logging checks, and the axiom audit;
`rstest` runs the resource-server role end to end on a plain route (no MCP) with
real RS256 tokens over loopback.

The package links OpenSSL through `formality-crypto-openssl` and `formality-tls`,
so a build needs that host's C toolchain.

The `tool/mutations-*.sh` tables are hand-mutation tables: each entry is a
plausible wrong implementation and the theorem that must refuse it, so a proof
that stops biting is a failed run.

## Depending on it

`ndugueo-mcp` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "ndugueo-mcp"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "ndugueo-mcp"
```

or in a `lakefile.lean`:

```lean
require «ndugueo-mcp» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "ndugueo-mcp"
```

It requires `formality-mcp`, `ndugueo`, `ndugueo-native`, `formality-oauth-rs`, `formality-oauth-rs-openssl`, `formality-oauth`, `formality-authz`, `formality-authz-sqlite`, `formality-jose`, `formality-jose-openssl`, `formality-crypto-openssl`, `formality-http-client`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
