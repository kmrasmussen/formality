# formality-oauth-rs

The OAuth **resource-server** role's rules, pure: the side of OAuth that
*accepts* an access token, with no host and no web framework.

* an endpoint's identity — the RFC 8707 resource identifier, its mount path,
  its RFC 9728 protected-resource-metadata document (`Oauth.ResourceServer.Endpoint`);
* RFC 6750's bearer decision over a classified `Authorization` field
  (`admit`, `presented`, `Endpoint.unstamped`), with its §3.1 rules as theorems
  and `Formality.Spec`s;
* RFC 9068's judge over a signature check's result (`judgeBearer`) and RFC
  7662's over an introspection answer (`judgeIntrospected`);
* the certificate a caller is admitted under (`Trust`, `Certified`), minted only
  from a `VerifiedAccess` or an `IntrospectedAccess`.

Requires `formality-oauth` and `formality-core`, nothing else. A native host
(the OpenSSL signature check, the introspection client, the admission between
them) and a web framework's guard, DPoP route and drive test are separate
packages layered above this one.

## Evidence

Compile-time: the theorems, and `OauthRs.All`'s pins — `#forbid_imports` of
the web framework, every OpenSSL host, the HTTP client, the sign-in glue, OIDC
and MCP (with a control that the command can refuse), the per-module run-time
pins and `#mints`. `tool/mutations.sh`: seven hand mutations, each killed by
the theorem or pin it breaks.

## Depending on it

`formality-oauth-rs` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-oauth-rs"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-oauth-rs"
```

or in a `lakefile.lean`:

```lean
require «formality-oauth-rs» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-oauth-rs"
```

It requires `formality-core`, `formality-oauth`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
