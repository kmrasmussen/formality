import Lake
open Lake DSL System

/-!
# formality-oauth — OAuth 2.x for the Formality stack

The framework-independent core: PKCE, state, authorization-URL construction,
callback parsing, the token request, AS / protected-resource metadata and the
resource server's JWT access-token check — all as pure functions over typed
values, with the clock injected rather than read.

JOSE is `formality-jose`, beneath this package; OpenID Connect, which builds
on this package, is a separate package.

**No HTTP, no routes, no cookie serialization.** A web framework attaches to
this package; none is a dependency of it.

## Dependencies

`formality-jose` (JWS verification, the JSON value) and `formality-crypto` by
path — the latter provides base64url, SHA-256, constant-time compare and
secure random. Nothing cryptographic is implemented here.
-/

-- Path requires: every dependency is built from the same tree as this
-- package, so there is one source for each and no pinned copy that can drift
-- from it.
-- The shared proof-side harness: `Formality.Spec`, a property plus evidence
-- that it excludes the wrong implementations.
require «formality-core» from ".." / "formality-core"

-- The interface and the specifications: SHA-256, HMAC and the timing-safe
-- comparison are backends a host chooses, not OpenSSL imports. This package
-- requires no C host at all.
require «formality-crypto» from ".." / "formality-crypto"
-- JOSE's decisions and its certificate (`Jose.VerifiedJwt`), which only
-- `Jose.verifyBy` mints — over a crypto host the caller supplies. The native
-- evaluator is formality-jose-openssl's, and the native checks of this
-- package's certificates are in an OpenSSL host package beside it.
require «formality-jose» from ".." / "formality-jose"
require «formality-auth-headers» from ".." / "formality-auth-headers"
require «formality-url» from ".." / "formality-url"
require «formality-rfc8259» from ".." / "formality-rfc8259"
-- formality-json: the token surface's files are its codecs.
require «formality-json» from ".." / "formality-json"

package «formality-oauth» where
  -- SPDX-FileCopyrightText: 2026 The Formality Project authors
  -- SPDX-License-Identifier: Apache-2.0
  version := v!"0.5.0"
  license := "Apache-2.0"
  licenseFiles := #["LICENSE", "NOTICE"]
  description := "OAuth 2.x in Lean 4, one module per RFC: 6749, PKCE, metadata, JWT access tokens, introspection, DPoP"
  keywords := #["oauth", "pkce", "verification", "rfc"]
  -- No `moreLinkArgs` here: the OpenSSL discovery, the rpath and the
  -- `--allow-shlib-undefined` workaround all live in formality-crypto's
  -- lakefile and are inherited through the dependency. This package adds no
  -- C of its own -- deliberately, since the one piece of C it would need
  -- (RS256) belongs with the other primitives.
  -- A warning is a build error: Lean persists linter messages, with
  -- the absolute source path, into the .olean, so one warning makes the
  -- interface a function of the directory it was built in (v0.5.0 oauth).
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

@[default_target]
lean_lib Oauth where
  roots := #[`Oauth, `Oauth.LeanJsonBytes, `Oauth.All]

-- The suite (`authtest`) is the OpenSSL host package's: it exercises the
-- native checks against real RS256/ES256/HS256 material, so it lives with the
-- host. This package's evidence is the theorems the build elaborates and
-- `tool/mutations.sh`.

/-- The token formats this package mints and reads, recorded per release
(`Oauth.TokenSurface`): `token-surface.json` generated and
refused stale, every reader declaration checked against its reader, the
ledger `token-surface.released.json`. The deploy permit's `tokens` channel. -/
@[default_target]
lean_exe «oauth-token-surface» where
  root := `OauthTokenSurface
  srcDir := "tool"

/-! ## No audit in `lake build`

The `sorry`/`native_decide` audit, the census floor, the `native_decide`
ceiling, the kernel's three axioms only, and a module floor on `Oauth.Theory`
(it must stay in the audited import graph) are enforced by the workspace's
gate, not by a target of this lakefile.
-/
