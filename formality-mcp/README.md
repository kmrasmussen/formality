# formality-mcp

The Model Context Protocol, revision 2026-07-28, in Lean 4: client and server
over stdio and Streamable HTTP, for the stateless revision (no `initialize`
handshake; server-to-client interaction only through Multi Round-Trip
Requests). Each pair MCP keeps as two facts — a tool's `inputSchema` and the
server's argument decoder, an elicitation's schema and its answer's decoder —
is derived here from one Lean type, and the dispatcher's rules are theorems
about its output.

## What it is

The package is the protocol and its authorization core, and names no web
framework: its types derive the stack's neutral codec and schema classes
(`Json.Encode`, `Json.Decode`, `Json.Schema.HasSchema`), its endpoint takes a
clock rather than reading one, and its tool schemas are published through the
API-compatibility model. Its manifest requires neither the web framework nor
the sign-in glue, so a server on another framework can require it; the binding
that turns the endpoint into a route, a program and a native host — the PEP's
native host, the demo and conformance servers, the interop scripts — is a
separate package, `ndugueo-mcp`.

The libraries:

- **`Mcp`** — the message types (`Mcp.Types`, `Mcp.JsonRpc`, `Mcp.Mrtr`), the
  dispatcher (`Mcp.Server`, `Mcp.Dispatch`), the stdio and buffered-HTTP
  transports (`Mcp.Stdio`, `Mcp.Http`), cancellation (`Mcp.Cancel`), the
  client (`Mcp.Client`, `Mcp.ClientSchema`, `Mcp.ClientListing`), sealed
  `requestState` (`Mcp.State`, `Mcp.Principal`, `Mcp.PrincipalAead`), logging
  (`Mcp.Log`), and the handshake-era front for older clients (`Mcp.Legacy`).
- **`McpAuthz`** — MCP tools whose effects run only through a policy decision
  point: the tools and their compilation against a PEP, the listing and its
  refusals, the PEP over the operations any host supplies (`McpAuthz.Core`), a
  server built only from authorized tools (`McpAuthz.Protected`), what
  `serve` does to a protected server's store (`McpAuthz.Served`), and the tool
  surface in the API model (`McpAuthz.Surface`).
- **`McpHttpClient`** — the client over Streamable HTTP, including the MCP
  authorization flow: discovery, the authorization-code flow with PKCE, the
  step-up machine on a `401`/`403`, refresh, and client-identity documents.
- **`McpToolSurface`** — an MCP server's tool surface as a thing two releases
  share: the compatibility relation, the two files (`mcp-tools.json`,
  `mcp-tools.released.json`), and the gate executable an application wires its
  tool list into.
- **`McpDelegation`** — what "an agent acts on the owner's behalf" must mean,
  stated as a contract and carried as a certificate. It imports only the
  method's vocabulary, so the statement exists before the grant types do.

## What is proved

The dispatcher's rules are theorems about `serve`'s own output, not about
helpers it may or may not call:

- a call to a tool the caller's grant does not cover is refused with
  `403 insufficient_scope`, and the refusal is answered rather than dropped
  (`serve_refused`);
- `params` naming a member twice, anywhere, is `-32602` before any handler runs
  (`serve_repeated_params`), and a repeated name in a message envelope is
  `-32600` (`decodeIncoming_repeated`);
- every message either party sends is framed by one printer, and what is framed
  reads back as exactly the value framed (`frame_parse`, `frame_eq_print`);
- a message the printer cannot frame is answered with the error carrying its
  id, on every delivery — the stream, the JSON body, and `stdio`
  (`frame_unframeable_isSome`, `renderSse_response_id`);
- an SSE event stream the server renders reads back as exactly its messages
  (`parseSse_renderSse`), so no message is lost or merged;
- a tool's `tools/list` entry publishes its arguments' schema as a request's
  and its result's as a response's, from the same document the validator reads
  (`descriptor_directions`, `decodeArgs_validated`);
- the client builds every message in one function and sends a `tools/call` only
  when the arguments validate against the schema it read at `tools/list`
  (`outgoing_toolsCall`, `sendsOnlyCheckedSpec`);
- every write of every compiled authorized tool is consented and within budget
  (`compile_sound`), a protected server is built only from authorized tools
  (`serve_protected_certified`), and the PEP's trace is its body's
  (`compile_trace`, `execLoaded_eq`);
- the client's authorization machine keeps the union of its previously
  requested scopes when it steps up (`onRefusal_keeps`, `keepsSpec`), and every
  `401`/`403` carrying a `Bearer` challenge is classified as that refusal
  (`refusalSpec`).

Several of these are `Formality.Spec`s: the property over implementations, the
real one, and a plausible wrong one that the property provably rejects. The
counterexample is the shape a person would actually write — the dispatcher that
lists every tool and forgets the refusal check, the `401` path that drops what
step-up added.

The package's guard file pins that its libraries' run-time import closure holds
no leaner `Lean*` module (`#lean_free_at_runtime` per module), that no root
reaches a web framework, and the axiom footprint of the results above: nothing
beyond `propext`, `Classical.choice` and `Quot.sound`, except the four
corollaries about the production AEAD seal, which rest on the named assumption
that the OpenSSL host's AEAD meets its two functional laws.

## The honest wall

- **"Every schema-valid value decodes" is not proved.** What is proved is the
  other direction: everything `decodeArgs` accepts has passed the schema. A
  published schema can therefore be weaker than its decoder — a client that
  validates against it accepts values the server refuses.
- **Single-use of a sealed `requestState` is not provided.** The seal binds the
  state to the request and expires it; the specification says a server needing
  single use must keep server-side state.
- **Not expert-reviewed.** The authorization layers are security-relevant code
  checked by the project's own discipline — kernel-checked theorems, `Spec`s
  with counters, attacks the removing mutation makes succeed — and no outside
  security review has read them.
- **The framework binding is not in this package.** What a Worker can link, what
  a native host must supply, and the SQL-backed policy decision point are the
  binding package's; this package's guards pin only that nothing here reaches
  them.

## Building and using

```
lake build
```

builds the libraries and the guard file from the package directory. Executables:
`mcp-conformance-client`, `mcp-interop-client`, `mcp-auth-drive-client`, and the
suite `mcptest`:

```
FL_SCRATCH=$(mktemp -d) lake exe mcptest
```

It runs the production AEAD seal, end-to-end Multi Round-Trip Requests through
the line handler, the wire rules, framing on hostile strings, both protocol eras
over Streamable HTTP, the tool surface, and the client's schema checks and
pagination; it exits non-zero on a failure and on zero checks. The package
links OpenSSL through `formality-crypto-openssl` (the production seal), so a
Lake build needs that host's C toolchain, and `formality-tls` for the HTTP
client. The three clients drive the reference SDK and a running authorization
server; the scripts that do so are `ndugueo-mcp`'s `interop/`, since the servers
they talk to are.

The `tool/mutations-*.sh` tables are hand-mutation tables: each entry is a
plausible wrong implementation and the theorem that must refuse it, so a proof
that stops biting is a failed run.

## Depending on it

`formality-mcp` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-mcp"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-mcp"
```

or in a `lakefile.lean`:

```lean
require «formality-mcp» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-mcp"
```

It requires `formality-parse`, `formality-url`, `formality-rfc8259`, `formality-rfc3986`, `formality-core`, `formality-json`, `formality-json-schema`, `formality-api-compat`, `formality-crypto-openssl`, `formality-oauth-openssl`, `formality-event-stream`, `formality-jose`, `formality-oauth`, `formality-authz`, `formality-rfc9396`, `formality-http-client`, `formality-effects`, `formality-effects-doc`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
