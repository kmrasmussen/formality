-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7636
public import Oauth.State
public import Oauth.Rfc.Rfc6749
public import Oauth.Theory
public import Oauth.Endpoints
public import Oauth.Restart
public import Oauth.Providers
public import Oauth.Config
public import Oauth.SelfIdentifier
public import Oauth.MetadataMembers
public import Oauth.MetadataReader
public import Oauth.GrantType
public import Oauth.Extension
public import Oauth.Rfc.Rfc8414
public import Oauth.Rfc.Rfc9728
public import Oauth.Rfc.Rfc9207
public import Oauth.JwtTime
public import Oauth.TypHeader
public import Oauth.Rfc.Rfc9068
public import Oauth.Rfc.Rfc8693
public import Oauth.SenderConstraint
public import Oauth.Rfc.Rfc9449
public import Oauth.Rfc.Rfc9449.Theory
public import Oauth.Rfc.Rfc9449.Specs
public import Oauth.Rfc.Rfc9449.Resource
public import Oauth.Rfc.Rfc9449.ResourceSpecs
public import Oauth.Rfc.Rfc9449.Legacy
public import Oauth.Rfc.Rfc9449.Proof
public import Oauth.Rfc.Rfc9449.ProofTheory
public import Oauth.SenderConstraint.Specs
public import Oauth.Rfc.Rfc7800
public import Oauth.Rfc.Rfc9470
public import Oauth.Rfc.Rfc7523
public import Oauth.Rfc.Rfc7662
public import Oauth.Rfc.Rfc6750
public import Oauth.Scope
public import Oauth.Rfc.Rfc8707
public import Oauth.Rfc.Rfc7591
public import Oauth.Rfc.Cimd
public import Oauth.ClientId
public import Oauth.RedirectUri
public import Oauth.Identifier
public import Oauth.Principal
public import Oauth.Audience
public import Oauth.TokenSurface
public import Oauth.TokenFormats
public import Oauth.TokenEndpoint
public import Oauth.ClientAccessToken
public import Oauth.ClientRefreshToken
public import Oauth.AsKeys

public section
@[expose] section

-- `Oauth.Theory` — the PKCE, state and percent-encoding theorems. It was once
-- excluded here with a comment claiming it referenced definitions that "no
-- longer exist"; that was wrong, and being unimported it was outside the axiom
-- audit. Importing it from the root is what keeps it audited.

/-!
# formality-oauth — OAuth 2.x

Framework-independent: no HTTP client, no routes, no cookie serialization.

**This package is OAuth only.** JWS/JWK/JWT are `formality-jose` (namespace
`Jose`); ID-token validation and discovery are OpenID Connect's, in a package
above this one; the session cookie, pending-login cookie and `Principal` belong
to the sign-in layer above that. The one place OIDC still shows is named in `Oauth.Rfc6749`'s header: the relying
party's login flow carries OIDC's `nonce` in OAuth's request type.

**Implementation modules are named for the document they implement**, the same
convention `formality-parse` uses. A protocol implementation is correct or
incorrect only relative to a specific text, so the module says which one without
anyone reading it, and a revision becomes a new module beside the old rather
than a silent change of meaning inside it.

| module | document | what it does |
|---|---|---|
| `Oauth.Rfc6749` | [RFC 6749](https://www.rfc-editor.org/rfc/rfc6749) | OAuth 2.0: authorization-URL construction (its redirect URI an `Oauth.RedirectUri`, checked before a login starts), callback parsing, the token request, and **the** token-response reader both clients use — §7.1's token type (`tokenTypeSpec`) and §5.1's unknown members ignored (`TokenResponse.ofLookup_readsOnly`). Pure. |
| `Oauth.Rfc7636` | [RFC 7636](https://www.rfc-editor.org/rfc/rfc7636) | PKCE: verifier generation, S256 challenge derivation. |
| `Oauth.State` | RFC 6749 §10.12, RFC 6819 | Single-use CSRF `state` store binding state + nonce + PKCE verifier together. |
| `Oauth.Restart` | — | What an in-memory store costs across a restart, as a theorem. |
| `Oauth.Config` | — | Reading client id/secret from the environment without leaking them. |
| `Oauth.Providers` | — | A request selects a configured provider; it never supplies one. |
| `Oauth.SelfIdentifier` | OIDC Discovery §4.3, RFC 8414 §3.3, RFC 9728 §3.3, RFC 9207 §2.4 | **One** statement of "a self-declared identifier must equal the one it was fetched under", with `bindingSpec` (the wrong *argument*: comparing the document with itself) and, named beside it, the wrong *comparison* — `normalising`, refuted where the rule is applied to a document (`Oauth.Cimd.clientIdExactSpec`). Every metadata reader goes through it — `Oidc.Spec.Discovery1` included. |
| `Oauth.Rfc7523` | [RFC 7523](https://www.rfc-editor.org/rfc/rfc7523) as updated by [RFC 10070](https://www.rfc-editor.org/rfc/rfc10070); OIDC Core §9 | JWT client authentication (`private_key_jwt`): the AS's check of a client assertion — `iss`=`sub`=client, `aud` the issuer as its SOLE value (audience injection, `audienceSpec`), bounded `exp`, `jti` required. Certificate `VerifiedAssertion`. |
| `Oauth.Identifier` | RFC 8414 §2, §3.1; RFC 9728 §1.2, §3.1; RFC 8707 §2; MCP "Canonical Server URI" | The issuer and resource identifier as values: `HttpsIdentifier` (an RFC 3986 `AbsoluteUri`, `https` or loopback `http`), `Issuer` (no query), the one well-known construction (`wellKnownUrl_insert`), and the resource comparison with scheme and host case-folded (`resourceMatchSpec`, `resourcePathExactSpec`). |
| `Oauth.MetadataMembers` | RFC 8414 §3.2, RFC 9728 §3.2, OIDC Discovery §4.2 | **One** statement of "a member with zero elements is omitted": a published document is the table of its members (`Metadata.Member`), and `Metadata.Faithful` says what a reader of the served object finds. Both renderers below are built on it. |
| `Oauth.MetadataReader` | RFC 8414 §2, §2.1, §3.2; RFC 9728 §2.2, §3.2 | **One** statement of "a member not understood is ignored": a reader sees a document through `Metadata.Lookup`, and `Metadata.ReadsOnly names` says it depends on those members and nothing else (`ReadsOnly.ignores`). Both readers below read exactly the names their renderer writes; the counter is the strict reader (`refusesUnknown`). |
| `Oauth.Extension` | RFC 6749 §8 | **The slots an extension sits on**: `ParamName` (an owned name, unreserved by type), `Ext base` (the parameters one extension adds to one message — `fresh` makes a base-name shadow unrepresentable, `render` is the only encoder), and `read_once` (a repeated own parameter refused, not resolved — `readOnceSpec`, counter `lookupParam`'s first-wins lookup). The base owns the encoding and the name hygiene, never the names: RFC 9396 is a package on top. |
| `Oauth.GrantType` | RFC 6749 §1.3, §6; RFC 9700 §2.1.2 | The grant type values as values (`GrantType`, a bijection with the wire spelling — `wire_ofWire`, `ofWire?_some`) and **the grants this client uses** (`clientGrantTypes`): the authorization code grant (its PKCE verifier required by the reader) and the refresh token. `implicit` is absent by RFC 9700 §2.1.2's decision, and `implicit_notSupported` is the regression theorem; `client_credentials` is absent because it is **not supported yet**, not because it is forbidden — supporting a grant is adding a member. |
| `Oauth.Rfc8414` | [RFC 8414](https://www.rfc-editor.org/rfc/rfc8414) | AS metadata: the reader (issuer bound, S256 required, a grant this client uses offered — `parseAsMetadata_supportedGrant`, `grantOfferSpec`; unknown members ignored — `asReaderToleranceSpec`) and the published document, stated by `asMetadataSpec`. |
| `Oauth.Rfc9728` | [RFC 9728](https://www.rfc-editor.org/rfc/rfc9728) | Protected-resource metadata: reader (resource bound, an authorization server required, unknown parameters ignored — `resourceReaderToleranceSpec`) and published document (with `resource_name`), stated by `resourceMetadataSpec`. `resource` is a `ResourceIndicator`, and `authorization_servers` an `AuthorizationServers` — one or more `Issuer`s, the empty list having no inhabitant (`identifiersSpec`, `authorizationServersSpec`), a member refused as `notIdentifier` otherwise. |
| `Oauth.Rfc9068` | [RFC 9068](https://www.rfc-editor.org/rfc/rfc9068) | JWT access tokens: claims, the resource server's check, and `VerifiedAccess`, the certificate `Authz.run` takes. Uses `Jose.verify`. |
| `Oauth.Rfc9207` | [RFC 9207](https://www.rfc-editor.org/rfc/rfc9207) | The `iss` authorization-response check (mix-up defence). |
| `Oauth.Rfc6750` | [RFC 6750](https://www.rfc-editor.org/rfc/rfc6750) §3 | The `Bearer` challenge, rendered by a resource server and read by a client (`read_render`). |
| `Oauth.Rfc8693` | [RFC 8693](https://www.rfc-editor.org/rfc/rfc8693) | Token exchange's wire vocabulary: the grant type, §3's token type identifiers (`TokenType`, a bijection with its URIs), and the `act` claim (§4.1) as nested objects with its reader and round trip (`readActors_actClaim`). |
| `Oauth.Rfc9449` | [RFC 9449](https://www.rfc-editor.org/rfc/rfc9449) §4.3 | DPoP: the check of one proof, pure — `typ`, an allowed asymmetric `alg` under the header's public `jwk` (`Jose.verifyWithHeaderJwk`), `htm`, `htu` normalised (RFC 3986 §6.2.2–§6.2.3) and query-free, `iat` in a window bounded by type, `ath`, the nonce rule, and a pure replay log. `VerifiedDPoP p r`, the certificate, carries the key's RFC 7638 thumbprint (`jkt`). `Rfc9449.Theory`: acceptance is exactly every check (`verifyProof_ok_iff`), a proof is accepted once (`VerifiedDPoP.replay`); `Rfc9449.Specs`: one `Formality.Spec` per slip. `Rfc9449.Resource`: the resource server's half — a bound token refused as `Bearer` (§7.2, `bearerWith`), and `DPoPAccess`, the certificate pairing `VerifiedAccess` and `VerifiedDPoP` with `cnf.jkt` = the proof key's thumbprint and `ath` the presented token's hash; `Rfc9449.ResourceSpecs`: the three slips (`downgradeSpec`, `keyBindingSpec`, `athBindingSpec`). Wired by formality-oauth-rs's `Oauth.ResourceServer.DPoP`; the authorization server binds nothing yet (W1). |
| `Oauth.Rfc7800` | [RFC 7800](https://www.rfc-editor.org/rfc/rfc7800) §3.1, RFC 9449 §6 | The `cnf` claim, generic in the confirmation method (`Cnf.Method B`: the registered member name and a value codec carrying its two laws) with `jkt` its first instance, one reader and writer for the access token and the introspection answer: exactly `{"<method>": …}`, any other member refused; `read_write` (round trip), `write_read` (strictness), for every method. |
| `Oauth.SenderConstraint` | OAuth 2.1 §1.4.3, RFC 9700 §2.2.1; RFC 9449 §7, RFC 8705 §3 | **What every sender-constrained token rests on**: `SenderConstraint` (binding and `cnf` method, view, state, evidence, error, scheme, `token_type`), SC-1 (a bound token never passes a path that runs no constraint's check: `refuseBound`, `unconstrained`), SC-2/SC-3 (bound, and to the evidence's binding: `matchBinding`, `constrained`), both over verdicts (the hosts' mints run them over certificates) and over checks. `SenderConstraint.Specs`: SC-1 and SC-3 refuted slips for every constraint. DPoP is the first instance (`Oauth.DPoP.senderConstraint`); `Rfc9449.Legacy` proves the refactored DPoP equal, for every input, to the code before. |
| `Oauth.Rfc8707` | [RFC 8707](https://www.rfc-editor.org/rfc/rfc8707) (+ 6749 §4.1, 7636, 9207, 9396) | The resource client's code flow: one pending record, its URL, the response reader (iss before error; unrecognized parameters ignored, `ignoreUnknownSpec`), the token request. |
| `Oauth.TokenEndpoint` | RFC 6749 §2.3.1, §3.2 | The token request with where it goes: `TokenHttpRequest`, whose URI is the registered endpoint (`uri_registered`, query included — `queryRetainedSpec`) and whose request line is its own path and query (`target_registered`, the empty query included — `targetSpec`), and which nothing in the request can reach (`uri_request_independent`, `target_request_independent` — `credentialsNotInUriSpec`). Both clients send it: the relying party since 2026-11-11 (`Auth.tokenPost`), the resource client since 2026-11-11 (`McpHttpClient.Auth.postToken`). |
| `Oauth.Rfc7591` | [RFC 7591](https://www.rfc-editor.org/rfc/rfc7591) | Dynamic client registration, client side; credentials keyed by issuer. |
| `Oauth.Cimd` | [draft-ietf-oauth-client-id-metadata-document-02](https://datatracker.ietf.org/doc/draft-ietf-oauth-client-id-metadata-document/) | Client ID Metadata Documents: the `https` client identifier (`ClientIdUrl`, §3 as a proof field), the document's reader (`validate`, bound by `bindToExpected`; §4.1 secrets refused) into the `ValidatedDocument` certificate, and the publisher. |
| `Oauth.ClientId` | RFC 6749 §2.2, CIMD §3 | The client identifier as one type (`url` / `opaque`), a bijection with its wire string (`ofWire_wire`, `wire_ofWire`) — what a grant and a token both carry and compare. |

Parsing is delegated: JSON through `Jose.Json` (duplicate-preserving) and
`Rfc8259`, percent-encoding through `Url`.
-/
