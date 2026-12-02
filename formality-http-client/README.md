# formality-http-client

The HTTP client of the Formality stack: the HTTP/1.1 request builder and response reader over formality-tls's transport, and one policy layer on them. It states what an outbound request may be before a byte is sent: an `Endpoint` carries its provenance, a `Credential` the origins it may go to, a request its limits, and the exchange is an `Effects.Program` the theorems speak about — so SSRF, credential leaks and unbounded reads are refused by type in one place.

## Status

The policy layer and the client are built. Everything that dials is one library (`HttpClientLive`), and everything that decides is pure and links no OpenSSL.

- `HttpClient.Endpoint`, `HttpClient.Credential`, `HttpClient.Limits`, `HttpClient.Wire` — the request policy. An `Endpoint p` cannot be built without the `Provenance` it came from, and a `Credential` is spent only towards the origin its endpoint names (`forEndpoint_audience`).
- `HttpClient.Exchange`, `HttpClient.Transport` — the exchange program and the transport seam, with scripted and recording transports for tests. The exchange is a trace, so "one write, a read after it, close last" is a theorem about it.
- `HttpClient.Reach` — outbound HTTP as a registered effect primitive; a `Call .safe` cannot carry a state-changing method (`kind_safe`).
- `HttpClient.RoundTrip`, `HttpClient.Declared` — the round trip and the declared `fetch` (`prepare_parts`, `wireOf_parts`).
- `HttpClient.Http1`, `HttpClient.Confidential`, `HttpClient.Bearer`, `HttpClient.Peer`, `HttpClient.SpecialUse` — the HTTP/1.1 framing and the one request builder, a transport a credential may travel over (RFC 6750 §5.2, §5.3), the bearer presentation, a configured peer's URL rules and the special-use address registries of RFC 6890. The pure framing is agreed with the RFC 9112 reader, and a response is read from one byte string by one function.
- `HttpClient.Live` (library `HttpClientLive`) — the live dialer over formality-tls; every TLS dial verifies, and there is no policy argument to change that. Everything that dials is under `HttpClient.Live`: the verbs over a transport (`.Http1`), a credential's connectors (`.Confidential`), the bearer request (`.Bearer`), `Peer.get` (`.Peer`), and `Fetch.get` (`.Fetch`: a URL somebody else chose, vetted, no redirects, bounded).

What is proved is what this client decides: a host is a name TLS can verify (`host_ok`, `host_no_at`), an endpoint's URL is a valid RFC 3986 reference (`url_toList`), a credential reaches its own origin and no other (`forEndpoint_audience`, `forUpstream_audience`), a rendered request reads back (`prepare_parts`, `Method.parse?_render`), and a safe effect call is not a state-changing method (`kind_safe`).

The honest wall: everything about the network is an assumption (`Tls.opensslVerifiesPeer` names it), and the theorems are about what this client decides; a caller can still spell a secret into an arbitrary header; there is no connection reuse, streaming, IPv6 dialling or revocation checking.

## Building and using

From the package directory, inside the tree's dev shell (`nix develop` at the tree root), which supplies the pinned OpenSSL and the `openssl` command the suite uses:

```
lake build
FL_SCRATCH=<a scratch directory> lake exe httpclienttest
lake exe clientcheck       # offline: response framing on fixed byte strings
```

`chunkedcheck`, `postcheck`, `googleprobe`, `transportcheck` and `httpdemo` need the network or a local fixture (their docstrings in `lakefile.lean` say which). `tool/mutations.sh` holds the hand mutations.

`httpclienttest` runs the pure checks and a differential harness: the scripted transport against the live one, over plaintext loopback and over TLS with a test CA generated per run, with negative controls. `HttpClientAudit` holds the `#print axioms` pins.

## Depending on it

`formality-http-client` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-http-client"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-http-client"
```

or in a `lakefile.lean`:

```lean
require «formality-http-client» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-http-client"
```

It requires `formality-core`, `formality-rfc9110`, `formality-rfc9112`, `formality-rfc3986`, `formality-auth-headers`, `formality-url`, `formality-tls`, `formality-effects`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
