# formality-oauth-openssl

The OpenSSL host of [`formality-oauth`](../formality-oauth): the OAuth 2.x
checks that evaluate a signature primitive **in process**, and the suite that
exercises them against real RS256, ES256 and HS256 material.

`formality-oauth` is C-free. Its certificates are stated over
`Jose.VerifiedJwt` — which only `Jose.verifyBy` mints, over whatever crypto host
the caller supplies — and its hashes and comparisons take
[`formality-crypto`](../formality-crypto)'s backends (`Crypto.Sha256.Backend`,
`Crypto.TimingSafeEq`). What is left that needs a native signature answer is
exactly one step, `Jose.verify` (`verifyBy` with `opensslCheck`, from
[`formality-jose-openssl`](../formality-jose-openssl)), and the functions that
call it:

| module | what |
|---|---|
| `OauthOpenssl.Rfc.Rfc9068` | the resource server's access-token string check and `VerifiedAccess.verify` |
| `OauthOpenssl.Rfc.Rfc7662` | the introspection answer's string check and `IntrospectedAccess.ofResponse` |
| `OauthOpenssl.Rfc.Rfc7523` | the client assertion's string check and `VerifiedAssertion.verify` |
| `OauthOpenssl.Rfc.Rfc9449` | the DPoP proof check (`Oauth.DPoP.verify`) with the header's `jwk` verified by OpenSSL |
| `OauthOpenssl.Rfc.Rfc9449.Resource` | the resource server's DPoP admission (`DPoPAccess.verify`, `ConstrainedAccess`'s native mint) and the bearer guards |
| `OauthOpenssl.AsKeys` | verifying under the authorization server's published keys |

Every function keeps the name it had in `formality-oauth`, and every
certificate is that package's mint: `Oauth.AccessToken.VerifiedAccess.ofJwt`,
`Oauth.Introspection.IntrospectedAccess.ofJwtResult`,
`Oauth.ClientAssertion.VerifiedAssertion.ofVerified`, `Oauth.DPoP.verifyBy`,
`Oauth.DPoP.DPoPAccess.ofVerified`. The host adds `Jose.verify` and
`Crypto.TimingSafeEq.openssl`, and no other signature step.

## What is proved, and what is assumed

Each native check is proved to be the specification's, so a caller never has to
trust the C for a *decision* — only for the primitive:

- `Oauth.AccessToken.verifyAccessToken_eq_accessOf` — the token-string check is
  `Jose.verify` followed by the C-free `accessOf`; `certified_iff` — the
  certificate over a `VerifiedJwt` says exactly what the check says.
- `Oauth.AccessToken.verify_claims` and `verify_ok` — the native mint agrees
  with the string check on every input, about the token it was asked about.
- `Oauth.Introspection.ofResponse_eq_ofJwtResult` — the native introspection
  mint is the shared one, applied to `Jose.verify`'s answer.
- `Oauth.ClientAssertion.verifyAssertion_eq_checkVerified` — the assertion
  check is the native signature step, then the host-independent policy.
- `Oauth.DPoP.verifyProof_eq` — the DPoP proof check decides exactly
  `verifyProofSpec`; `verify_eq` says the certificate agrees with it.
- `Oauth.DPoP.DPoPAccess.verify_eq` — the resource server's admission decides
  exactly `boundWith` over the real checks; `constrainedVerify_eq` and
  `constrainedVerify_eq_dpopAccess` tie the two certificates' native mints
  together.
- `Oauth.AccessToken.verifyBearer_eq` and `verifyBearer_unbound` — the bearer
  guard is `bearerWith` over the real token check, and it admits no bound token.

**The wall.** Nothing here says OpenSSL is correct: the host's answers are
assumed to meet the specifications, and that assumption has exactly three names
— `Crypto.Prim.Openssl.rs256Verify_standard`,
`Crypto.Prim.Openssl.es256Verify_standard` and
`Crypto.Prim.Openssl.constantTimeEq_standard` (each: this operation's answer is
the specification's) — which appear in `#print axioms` of every theorem about a
native answer and are printed by `OauthOpenssl.All`. The theorems about
`Jose.verifyBy` and `Oauth.DPoP.verifyBy` assume nothing of any host. OpenSSL's
*constant-time* behaviour is not statable and is not claimed: the equality's
answer is proved, its timing is prose. The vectors that stand behind the axioms
are the host suites' (`cryptotest` in formality-crypto-openssl's package, and
`authtest` here), not this package's theorems.

## Module roots

The modules' root is `OauthOpenssl.*` and the namespaces are unchanged
(`Oauth.*`): Lean resolves a module's root component to one `LEAN_PATH` entry,
so two packages cannot share a root.

## Building and using

```
lake build
lake exe authtest
```

`lake build` builds the library and the suite. The library includes
`OauthOpenssl.All`, the audit root: it prints the three axioms above, so a
regression that makes a native theorem rest on something else fails there
rather than at a release, and it pins the `DPoPAccess` forgery that §7.1's
proofs refuse. `authtest` is the suite: it mints and checks real RS256, ES256
and HS256 material through these functions, and most of it is negative cases —
a token whose signature was tampered with, a proof replayed, a token bound to
another key. Linking it needs OpenSSL 3.x, discovered by the lakefile of the
host packages it requires.

## Depending on it

`formality-oauth-openssl` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-oauth-openssl"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-oauth-openssl"
```

or in a `lakefile.lean`:

```lean
require «formality-oauth-openssl» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-oauth-openssl"
```

It requires `formality-core`, `formality-oauth`, `formality-jose-openssl`, `formality-crypto-openssl`, `formality-rfc4648`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
