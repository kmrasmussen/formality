# The Formality Project — v0.6.1

Lean 4 libraries where the guarantees are theorems: total parsers, standards
implemented clause by clause with the clauses as kernel-checked statements,
and codecs whose laws are proved rather than tested. This repository is the
public mirror of the packages released so far; each directory is one Lake
package, and each package's README states its guarantees (with theorem names),
the axioms they rest on, and — as plainly — what is not proved.

| package | what it is | test suites |
|---|---|---|
| [`formality-core`](formality-core/README.md) | The method's vocabulary: `Formality.Spec` (a property with a counter-implementation it provably rejects), `Check` (the suite harness), `#mints`, `#forbid_imports`, `#lean_free_at_runtime`. | `coretest` |
| [`formality-rfc4648`](formality-rfc4648/README.md) | RFC 4648: base64, base64url, base32, base32hex, base16 — one implementation, strict and canonical decoding, proved. | `rfc4648test` |
| [`formality-rfc3986`](formality-rfc3986/README.md) | RFC 3986: URI generic syntax — Appendix A as data, typed URIs parsed once, percent-encoding, reference resolution and normalization, proved. | `rfc3986test` |
| [`formality-rfc8949`](formality-rfc8949/README.md) | RFC 8949 CBOR: a total decoder for exactly the well-formed encodings, its encoder, deterministic encoding decided and produced, CTAP2's profile. | `rfc8949test` |
| [`formality-cose`](formality-cose/README.md) | RFC 9052/9053 COSE keys on that CBOR: the COSE_Key, EC2 public keys on P-256 decoded by a decoder proved equal to its specification, ES256 admission. | `cosetest` |
| [`formality-parse`](formality-parse/README.md) | Total, proof-carrying parser combinators (no `partial def`): the parser type indexed by consumption, its theory, the round-trip vocabulary, and the byte and text layers the standards packages are built on. | `parsetest` |
| [`formality-rfc8259`](formality-rfc8259/README.md) | RFC 8259 JSON: a Lean-free value, a parser proved to accept exactly the grammar, compact and pretty printers whose output provably reads back, fast paths proved equal. | `rfc8259test`, `slimjson` |
| [`formality-rfc6901`](formality-rfc6901/README.md) | RFC 6901 JSON Pointer over that value: a reader proved to accept exactly the grammar, evaluation with every error a typed refusal, the URI fragment form, the RFC's tables by the kernel. |  |
| [`formality-json`](formality-json/README.md) | Typed JSON codecs over formality-rfc8259's value: `Encode`/`Decode`, their laws, a `deriving` handler; no `Lean*` module at run time. | `jsontest` |
| [`formality-json-schema`](formality-json-schema/README.md) | JSON Schema 2020-12 over the same value: a total validator proved sound and complete, and derived schemas every encoded value provably validates against. | `jsonschematest` |
| [`formality-url`](formality-url/README.md) | URL input a web server must not misread, on formality-rfc3986: a decode-once query codec, references that keep the base's origin as a browser resolves them, `LocalPath` (the open-redirect guard as a type), loopback hosts by value. | `urltest` |
| [`formality-rfc9110`](formality-rfc9110/README.md) | RFC 9110 HTTP semantics: tokens and field values, methods, status codes and the rule for unrecognised ones, `Range`/`Content-Range`, HTTP-date, media types — decided and proved. | `rfc9110test` |
| [`formality-rfc6265`](formality-rfc6265/README.md) | RFC 6265 cookies: the `Cookie` header parsed, `Set-Cookie` rendered only inside §4.1.1's grammar and free of CR, LF and NUL, the cookie token proved to be RFC 9110's `tchar`. | `rfc6265test` |
| [`formality-rfc9112`](formality-rfc9112/README.md) | RFC 9112 HTTP/1.1: request and response heads, message framing as one function that refuses every ambiguity (the request-smuggling class), chunked coding and trailers, obs-fold unfolding, a streaming feeder. | `rfc9112test` |
| [`formality-auth-headers`](formality-auth-headers/README.md) | HTTP authentication headers: `Authorization` credentials (Basic, Bearer, DPoP) and `WWW-Authenticate` challenges, each parsed and rendered with a round trip and a soundness theorem. |  |
| [`formality-event-stream`](formality-event-stream/README.md) | Server-Sent Events (WHATWG HTML §9.2): an encoder no payload can forge an event through, the decoder as the standard's algorithm, the injection theorem and the round trip. | `eventstreamtest` |
| [`formality-crypto`](formality-crypto/README.md) | The crypto interface and its specifications in pure Lean, linking no C: the operations a host answers, SHA-256 and HMAC as definitions, HKDF, purpose-bound keys, the formats of sealed tokens and AEAD, RSA and P-256 key types. | `cryptopuretest` |
| [`formality-jose`](formality-jose/README.md) | JWS, JWK Sets and JWTs (RFC 7515, 7517, 7518, 7519, 7638) in pure Lean: the algorithm comes from the key, never the token; a `VerifiedJwt` is minted only by the verifier, over a signature evaluator it is handed. |  |
| [`formality-crypto-openssl`](formality-crypto-openssl/README.md) | The OpenSSL host of the crypto interface: HMAC-SHA256, SHA-256, HKDF, constant-time comparison, AEAD, RS256 and ES256 over `@[extern]` bindings, each tied to its specification by a named axiom, with the published vectors that check the answers. | `cryptotest` |
| [`formality-jose-openssl`](formality-jose-openssl/README.md) | The OpenSSL host of JOSE: RS256 and ES256 signature checks answered by OpenSSL, the verification of a JWS under the key its own header carries, the native signer, and the published ES256 vectors run through the JWS path. | `josetest` |
| [`formality-tls`](formality-tls/README.md) | A TLS client over OpenSSL: a connection you read and write, peer verification by default and unskippable without a test-only capability, the policy and the read model as pure Lean with their theorems, and the one stated assumption about OpenSSL named for `#print axioms`. | `hostcheck`, `policyaudit`, `plaincheck` |
| [`formality-oauth`](formality-oauth/README.md) | OAuth 2.x, one module per RFC: the client's authorization-code flow (RFC 6749), PKCE (RFC 7636), authorization-server and protected-resource metadata (RFC 8414, RFC 9728), the iss parameter (RFC 9207), JWT access tokens (RFC 9068), introspection (RFC 7662), JWT client assertions (RFC 7523) and DPoP (RFC 9449), as pure functions over typed values. |  |
| [`formality-oauth-rs`](formality-oauth-rs/README.md) | The OAuth resource-server role, pure: the RFC 9728 document, the RFC 6750 bearer decision and its challenge, the RFC 9068 and RFC 7662 judges, and the certificate a request is admitted under. |  |
| [`formality-oauth-openssl`](formality-oauth-openssl/README.md) | The OpenSSL host of the OAuth 2.x layer: the native token checks and certificate mints (RFC 9068, 7662, 7523 and 9449), verification under the authorization server's published keys, and the suite that exercises them against real RS256, ES256 and HS256 material. | `authtest` |
| [`formality-api-compat`](formality-api-compat/README.md) | When an old peer of a JSON API still talks to a new one: the wire-shape model, a checker proved sound (an empty problem list means no old value is refused), adapters for a breaking edge with every loss stated, and the publication rule — requests as validated, responses open. |  |
| [`formality-effects`](formality-effects/README.md) | Typed effect disciplines: a capability-indexed wrapper over `IO` with confinement proved against a world model, and a program as data over a signature, with its interpreters, the CBOR wire across a host boundary, and a proof that every interleaving of one-store-operation requests is some sequential run. | `effectstest`, `steptest` |
| [`formality-effects-doc`](formality-effects-doc/README.md) | The effects document a listing publishes: what a handler or tool may do, as one `Effects.Doc` with one JSON projection, shared by HTTP and MCP descriptions. | `effectsdoctest` |
| [`formality-graph`](formality-graph/README.md) | Finite directed graphs, and DAGs whose acyclicity is a field: reachability, the edge decision with its rank certificate, bounded searches proved complete under the rank, and graphs queried one node at a time. | `graphtest` |
| [`formality-authz`](formality-authz/README.md) | The authorization model: rich authorization details as a grant, consent as typed clauses, a policy enforcement point whose writes run only under a verified access token, budgets in an append-only ledger, and delegation that only narrows. | `authztest` |
| [`formality-html`](formality-html/README.md) | The stack's HTML renderer: a document type whose text is escaped by construction, a URL type with no dangerous scheme, a DSL whose tag and attribute names the elaborator checks, and a typed form builder, with the guarantees stated as theorems. | `htmltest` |
| [`formality-http-client`](formality-http-client/README.md) | Outbound HTTP: endpoints by provenance, credentials bound to an audience, every request bounded in bytes and in time, the exchange as an effect program, and an HTTP/1.1 client over TLS that never dials without verifying. | `httpclienttest`, `clientcheck` |
| [`formality-oauth-rs-openssl`](formality-oauth-rs-openssl/README.md) | The OAuth resource server's native host: the OpenSSL bearer check proved to be the pure judge, the RFC 7662 introspection client, and the admission between local verification and introspection. |  |
| [`formality-orm`](formality-orm/README.md) | Compile-time-typed SQL, with no C: a table's column list as one Lean value from which the CREATE TABLE text, the SELECT text, the row's type and the row decoder's access pattern are all computed, with the decoder/projection agreement, the transaction semantics and the drift rules stated as theorems; backends are separate packages. |  |
| [`ndugueo`](ndugueo/README.md) | The web framework's app layer: typed routes whose JSON codecs, schema and OpenAPI entry come from one type, a dispatcher that is a value, declared header and cookie reads, configuration with no defaults, and the dispatcher's rules as theorems. | `apitest`, `stringly` |
| [`ndugueo-native`](ndugueo-native/README.md) | The native host of an Ndugueo app: the app served over Lean's own HTTP/1.1 server on libuv's TCP, the theorems about the handler's own output, wire suites that check the bytes on a real socket. | `methodtest`, `statustest`, `streamtest` |
| [`formality-orm-sqlite`](formality-orm-sqlite/README.md) | formality-orm on SQLite: the row decoder over a leansqlite statement, a locked connection with transactions, retry and metering, the async bridge, and the boot-time drift check against a real file. | `txnrace` |
| [`formality-authz-sqlite`](formality-authz-sqlite/README.md) | The authorization model on SQLite: the policy enforcement point bound to one transaction (grant row, ledger and decision together), family revocation, and a differential oracle that runs the model and the database on the same plans. | `authzsqlitetest`, `authzrace`, `authzdiff` |
| [`ndugueo-sqlite`](ndugueo-sqlite/README.md) | Ndugueo on SQLite: the database wrapper over leansqlite, an app's effect capabilities from formality-orm connections, the notes app's handlers and their test. | `dbtest` |
| [`formality-rfc9396`](formality-rfc9396/README.md) | RFC 9396 Rich Authorization Requests: authorization_details as typed values, a registry of types with dispatch by type, the attenuation preorder and the stored-decoding rule, proved. |  |
| [`formality-mcp`](formality-mcp/README.md) | The Model Context Protocol, revision 2026-07-28: the protocol core (messages, tools, dispatcher, streamable HTTP and stdio), its client, the delegated-write contract, the authorization core, the tool surface in the API-compatibility model, and an HTTP/TLS client. | `mcptest` |
| [`ndugueo-mcp`](ndugueo-mcp/README.md) | The Model Context Protocol on the web framework: the Streamable HTTP endpoint as a typed route, the endpoint as a program, the per-tool policy-enforcement point and its native host, the resource-server role's Ndugueo half, and the demo and conformance servers. | `mcpndugueotest`, `rstest` |

## Using a package

Require it with Lake's `git` source and the package's directory as `subDir`,
at the tag `v0.6.1`; each package's README has the exact lines. The packages
require one another by relative path inside this repository, so a tag pins
all of them together. Requiring several, give every `require` the same tag.

## The umbrella package

The repository's root is itself a Lake package, `formality`
(`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and
`Formality.lean` here, all generated). It requires every package
above by path and has one module, `Formality`, importing each
package's public roots, so `lake build` at the root builds the whole release
— that is what Lean's package index, Reservoir, builds and lists. To take
everything at once:

```toml
[[require]]
name = "formality"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
```

and `import Formality`. Requiring one package by `subDir` is the
narrower dependency, and the usual one: you build only what you import.

## Building and testing

With [elan](https://github.com/leanprover/elan) installed (the toolchain,
`leanprover/lean4:v4.35.0`, is pinned by each package's `lean-toolchain` and the
root's):

```sh
lake build                     # every package, through the umbrella
lake test                      # every package's build and test suites
cd formality-json
lake build
FL_SCRATCH=$(mktemp -d) lake exe jsontest
```

Every suite reads a fresh scratch directory from `FL_SCRATCH` and refuses to
run without one; `lake test` at the root makes one for each suite itself (the
umbrella's test driver, `Formality/TestDriver.lean`, generated from the same list
as the CI workflow). Building an executable needs a C toolchain (`cc`), as for
any Lean executable; `formality-core`'s `coretest` also runs `bash`,
`python3` and GNU `stat` (its mutation-driver suite), so it runs on Linux.

`.github/workflows/ci.yml` runs every package's build and suites, in
dependency order, on each push and pull request: the same checks the release
tool runs on a clean clone before a release, generated from the same list.

## Licence

Apache License 2.0 (`LICENSE`, `NOTICE`); every source file carries an SPDX
header, and `REUSE.toml` covers the files that cannot. `formality-json-schema`
contains portions ported from Predictable Machines' lean4-json-schema under
the MIT licence (`formality-json-schema/LICENSE-MIT`); those files are
`Apache-2.0 AND MIT`.

## Provenance

This tree is exported from the Formality Project's workspace (revision
`94edceaa89e296cf6b8e3f64345772950a9dbeb6`) by its release tool, which copies exactly the files an
explicit allow-list names, adds the licence material above, and refuses to
write the tree if a scan for secrets, host names, personal paths or addresses
finds anything. Contributions are welcome as issues and pull requests here;
they are applied in the workspace and appear in the next release.
