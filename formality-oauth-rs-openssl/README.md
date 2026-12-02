# formality-oauth-rs-openssl

The native host of the OAuth resource-server role
([`formality-oauth-rs`](../formality-oauth-rs)):

* the bearer check under OpenSSL, `VerifiedAccess.verifyPublishedBearer`,
  proved to be the pure judge over `Jose.verify`
  (`Oauth.ResourceServer.verifyPublishedBearer_judge`);
* the RFC 7662 introspection client, signed per RFC 9701, that dials the
  authorization server over `HttpClient.Live` (`IntrospectionClient.ask`);
* the admission between local verification and introspection (`Admission`,
  its pure stage `guard`, its effectful stage `Pending.establish`).

No web framework (`#forbid_imports Ndugueo` in `OauthRsOpenssl.All`); the
guard as an Ndugueo route is ndugueo-mcp's `OauthRsNdugueo`, whose `rstest`
drives this package end to end. Split out of formality-oauth-rs on
2026-11-22: the modules moved whole, and every statement is unchanged.

## Depending on it

`formality-oauth-rs-openssl` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-oauth-rs-openssl"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-oauth-rs-openssl"
```

or in a `lakefile.lean`:

```lean
require «formality-oauth-rs-openssl» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-oauth-rs-openssl"
```

It requires `formality-core`, `formality-oauth-rs`, `formality-oauth`, `formality-oauth-openssl`, `formality-crypto-openssl`, `formality-tls`, `formality-http-client`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
