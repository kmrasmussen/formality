# formality-oauth

The OAuth 2.x protocol layer in Lean 4, one module per document: RFC 6749's
authorization-code flow and token request, PKCE (RFC 7636), authorization-server
and protected-resource metadata (RFC 8414, 9728), JWT access tokens (RFC 9068),
introspection (RFC 7662), DPoP (RFC 9449) behind a generic sender-constraint
interface, token exchange, resource indicators, client registration and more
(`Oauth/Rfc/`).

Client authentication by JWT (RFC 7523), Client ID Metadata Documents and
step-up authentication (RFC 9470) are modules too. It is a library of pure
functions over typed values, with the clock injected rather than read. It has no HTTP client, no routes and no cookie handling: a web
framework, a relying party's sign-in code or an authorization server attaches to
it, and none of them is a dependency of it. It does not implement OpenID
Connect; an OpenID Connect layer builds on this one.

## What the types promise

An access token arrives as attacker-controlled bytes. Between those bytes and
"this request is authorized" sit a signature check, a key lookup and a checklist
of claim validations, any one of which a caller can forget. The usual library
shape makes forgetting easy: `decode(token)` returns a claims object, and
whether the signature was checked is a matter of which function was called.

Here the resource server's pipeline is a chain of types:

```
Jose.UnverifiedJwt  ──Jose.verifyBy──▶  Jose.VerifiedJwt  ──accessOf──▶  VerifiedAccess
```

`Jose.UnverifiedJwt` (from `formality-jose`) has no claims accessor, so "read
the subject without checking the signature" is not an expressible mistake.
`Jose.VerifiedJwt` means the signature checked out against a key from the
configured key set. `Oauth.VerifiedAccess` means the resource server's checklist
also passed — issuer, audience, expiry, `nbf`, `typ` — and its `certified`
field is a proof that some `VerifiedJwt` passes `accessOf`, so every theorem
about a `VerifiedAccess` holds of every value of the type, however it was built.
The same shape is used for introspection answers (`IntrospectedAccess`), client
assertions (`VerifiedAssertion`), DPoP proofs (`VerifiedDPoP`) and sender-constrained
tokens (`ConstrainedAccess`).

Other values are types for the same reason: a redirect URI is an
`Oauth.RedirectUri` (an `https` URI or a loopback `http` one, no fragment), an
issuer is an `Oauth.Issuer`, an endpoint an `Oauth.HttpsIdentifier`, an
audience an `Oauth.Audience`, a refresh token an opaque `ClientRefreshToken`.
A string that is none of these has no inhabitant of the type.

## Properties that are theorems

The properties are stated and proved in Lean, and the kernel checks them. The
few proofs that rely on the compiler (`native_decide`, in `Oauth.Endpoints`)
say so where they are made. Examples:

- PKCE verification is exactly challenge equality, and S256 is RFC 7636 §4.2's
  formula (`challengeOf_s256`).
- A `state` is single-use, and what an in-memory store costs across a restart is
  itself a theorem (`Oauth.Restart`).
- The access-token check refuses what RFC 9068 §4 says to refuse, and the
  time window is the one decision `formality-jose` takes for every JWT.
- A bound token never passes a path that runs no sender-constraint check.
- Metadata readers ignore members they do not understand and refuse a document
  that names a member twice; the published documents omit a member with no
  elements (`Oauth.Metadata.Faithful`).
- Parsing and rendering round-trip (`BearerChallenge`,
  the token-surface files).

Properties about behaviour that has a wrong version are stated as a
`Formality.Spec`, which carries a plausible wrong implementation that the
property provably rejects, so a theorem cannot be true merely because it says
nothing. `tool/mutations.sh` applies hand-written wrong implementations to the
sources and checks that each one stops the build.

Where a guarantee stops, the sources say so: that the key set was fetched from
the right host, that OpenSSL's RSA is correct and that a TLS certificate was
verified are assumptions, not theorems.

## Module layout

```
Oauth/
  Rfc/               one module per document (RFC 6749, 6750, 7523, 7591, 7636,
                     7662, 7800, 8414, 8693, 8707, 9068, 9207, 9449, 9470, 9728,
                     Client ID Metadata Documents)
  RedirectUri.lean, Identifier.lean, ClientId.lean, Audience.lean, Scope.lean
                     the values above, as types
  State.lean         single-use CSRF `state` (RFC 6749 §10.12)
  SenderConstraint   what every sender-constrained token rests on
  MetadataMembers / MetadataReader
                     one statement of "an empty member is omitted" and of
                     "an unknown member is ignored"
  TokenFormats / TokenSurface
                     the token formats this package mints and reads, recorded
                     per release
  Config.lean        client id and secret from the environment, without leaking them
  Theory.lean        the PKCE, state and percent-encoding theorems
```

`Oauth.lean` has the full table: each module, the document and section it
implements, and what it states.

## Dependencies

`formality-core` (`Formality.Spec`), `formality-crypto` (the interface:
base64url, SHA-256, constant-time comparison, secure random — implemented by a
host, never here), `formality-jose` (JWS verification and the
duplicate-preserving JSON value), `formality-rfc8259`, `formality-json`,
`formality-url` and `formality-auth-headers`. All are required by path. This
package requires no C host: its certificates are stated over `Jose.VerifiedJwt`,
which `Jose.verifyBy` mints over any crypto host, and `Oauth.All`'s
`#forbid_imports` makes an OpenSSL import a build error. The native signature
checks, and the test suite that runs them against real RS256, ES256 and HS256
key material, live in a separate host package.

**JSON keeps duplicate members observable.** Lean's `Lean.Json` collapses a
repeated name *last-wins* before any consumer sees it. This package reads JSON
as an association list so that `{"exp":1,"exp":9999999999}` is a token with two
`exp` claims — which the access-token reader refuses — rather than one with a
far-future expiry.

## Limitations

- **No HTTP client, no routes, no cookies.** The token-endpoint exchange, the
  key-set fetch and the redirect are the caller's.
- **The native checks are not here.** A deployment links a crypto host and
  mints `VerifiedAccess` through it; a Worker uses `Jose.verifyByPrim` and
  `formality-crypto`'s own backends.
- **No parity testing against an established implementation.** Natural targets
  are [RFC 7520](https://www.rfc-editor.org/rfc/rfc7520) (the JOSE Cookbook: worked
  examples with fixed keys and expected outputs) and the
  [OpenID Foundation conformance suite](https://openid.net/certification/).
  Neither is wired up.
- **Not expert-reviewed.**

Pre-1.0. Lean toolchain `v4.35.0`. Licensed under Apache-2.0 (see `LICENSE`).

## Depending on it

`formality-oauth` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-oauth"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-oauth"
```

or in a `lakefile.lean`:

```lean
require «formality-oauth» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-oauth"
```

It requires `formality-core`, `formality-crypto`, `formality-jose`, `formality-auth-headers`, `formality-url`, `formality-rfc8259`, `formality-json`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
