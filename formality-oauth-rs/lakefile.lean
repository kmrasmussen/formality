import Lake
open Lake DSL System

/-!
# formality-oauth-rs — the OAuth resource-server role, pure

An **OAuth resource server** accepts an access token: it names the resource it
is (RFC 8707, RFC 9728), judges the token or an introspection answer about it
(RFC 9068, RFC 7662, RFC 6750), and refuses with the challenge §3.1
prescribes. This package is the role's RULES — the endpoint and its RFC 9728
document, the bearer decision over a classified `Authorization` field, the
judges over a signature check's or an introspection answer's result, and the
certificate a caller is admitted under (`Trust`, `Certified`) — with no host
and no framework. Namespace `Oauth.ResourceServer`, module root `OauthRs`.

## What it requires, and what it deliberately does not

`formality-oauth` (the protocol decisions it composes) and `formality-core`
(`Formality.Spec`, the closure pins). Nothing else: not a web framework — the
guard as a route belongs to a layer above — not OpenSSL or an HTTP client — a
native signature check and an introspection client belong to a host package
above — and not a sign-in flow, OIDC or MCP. The missing `require` is the
strong fact; `OauthRs.All`'s `#forbid_imports` is the loud second belt.
-/

require «formality-core» from ".." / "formality-core"
-- The protocol decisions this package composes: RFC 6750's challenge, RFC
-- 9068's `VerifiedAccess`, RFC 7662's `IntrospectedAccess`, RFC 9728's
-- document.
require «formality-oauth» from ".." / "formality-oauth"

package «formality-oauth-rs» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.6.1"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "The OAuth resource-server role, pure: RFC 9728 metadata, RFC 6750 bearer rules, RFC 9068/7662 judges"
  keywords := #["oauth", "resource-server", "bearer", "rfc6750", "rfc9068", "rfc9728"]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

/-- The role's rules, one library. `OauthRs` imports every module;
`OauthRs.All` is the gate's census root and the home of the closure pins,
which refuse inside a `module`. -/
@[default_target]
lean_lib OauthRs where
  roots := #[`OauthRs, `OauthRs.All]
