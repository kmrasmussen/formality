-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
public import Jose.Emit
public import Jose.Rfc.Rfc7519
public import Jose.Rfc.Rfc7518
public import Jose.Rfc.Rfc7517
public import JoseOpenssl.Rfc.Rfc7515
public import JoseOpenssl.Rfc.Rfc7515.HeaderJwk
public import Jose.Rfc.Rfc7638
public import Jose.Theory
public import Jose.Theory.Time
public import JoseOpenssl.Theory.HeaderJwk
public import Jose.Theory.Thumbprint
-- No `Lean*` module at run time: a relying party that imports `Jose` links no
-- libLean. This root does not re-export `Mints` or `ImportGuard`: both import
-- `Lean` at run time, so an audit file imports them itself.
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section
@[expose] section

/-!
# formality-jose-openssl — `import Jose`, answered by OpenSSL

The umbrella module: it imports the pure package's readers and theory and this
package's native halves, so `import Jose` gives a relying party every JOSE
decision, the certificate `VerifiedJwt`, and the one native mint
(`Jose.verify`). The modules below are the map.

| module | document | what it does |
|---|---|---|
| `Jose.Json` | RFC 8259 | The JSON value JOSE reads and writes: formality-rfc8259's `JsonValue` (one value for the stack), its proved parser, duplicate names kept observable; JOSE's readers (`lookup`, `asAudience?`, …). |
| `Jose.Emit` | — | What an emitter needs: the integer read-back, `lookup` over appended members. Printing is formality-rfc8259's `JsonValue.print`. |
| `Jose.Rfc7519` | [RFC 7519](https://www.rfc-editor.org/rfc/rfc7519) | JWT Compact Serialization. Parsing yields `UnverifiedJwt`, which has no claims accessor; a header or claims set naming a member twice, or a header carrying `crit`, is refused (RFC 7515 §4, §4.1.11; RFC 7519 §4). `checkTime`: `exp`/`nbf`/`iat` against a `now` the caller passes, under a `Leeway` of at most 60 s by type; NumericDates held exactly. |
| `Jose.Rfc7518` | [RFC 7518](https://www.rfc-editor.org/rfc/rfc7518) | The algorithms (`Alg`: RS256, ES256 — no `none`, no HMAC) and `VerificationKey`, key material bound to its one algorithm by constructor (RFC 8725 §3.1); ES256's `R ‖ S` signature through formality-crypto's exact reader. |
| `Jose.Rfc7517` | [RFC 7517](https://www.rfc-editor.org/rfc/rfc7517) | JWK Set parsing (a set carrying private key material is refused; an RSA key under 2048 bits or with a forbidden exponent, or a P-256 key off the curve or with a wrong-sized coordinate, is dropped and reported — `Jwk` cannot hold one) and key selection by `kid`; `PublishedJwks`, the only JWK Set it serializes, cannot hold a private member. |
| `Jose.Rfc7515` | [RFC 7515](https://www.rfc-editor.org/rfc/rfc7515) | JWS verification, RS256 and ES256, under the algorithm of the key — the header must name it, never choose it; refuses `alg: none` and algorithm confusion structurally. `VerifiedJwt jwks`, the certificate. |
| `Jose.Rfc.Rfc7515.HeaderJwk` | [RFC 7515 §4.1.3](https://www.rfc-editor.org/rfc/rfc7515#section-4.1.3) | A JWS verified under the key its own header carries (`jwk`), for proof of possession (RFC 9449's DPoP proof): an allowed asymmetric algorithm only, a public key only (a private or symmetric member refuses it), the key bound to the header's algorithm. Never a way to authenticate a party. |
| `Jose.Rfc7638` | [RFC 7638](https://www.rfc-editor.org/rfc/rfc7638) | The JWK SHA-256 Thumbprint of a key (RFC 9449's `jkt`): the canonical JSON of the key's required members — a total function of member lists that refuses a repeated, extra or missing member and any character JSON escapes — hashed by formality-crypto's SHA-256. Of a *key*, never of a received document, so a thumbprint identifies the key and not its spelling (§7). |
| `Jose.Rfc.Rfc7515.SignLeanJson` | — | **Not imported here, nor by any run-time module.** The header as a `Lean.Json` emitter built it, and `JwsHeader.text_eq_printD`: the tokens' bytes did not change. The package's one module that names `Lean.Json`. |
| `Jose.Rfc.Rfc7515.Sign` | [RFC 7515 §5.1, §7.1](https://www.rfc-editor.org/rfc/rfc7515) | **Not imported here**, so a relying party has no signer in scope. The producer's half: `SigningKey a`, indexed by the algorithm it signs with; `signCompact`, the one builder, whose header's `alg` is the key's index and whose signature carries its verification (`Jws.verifies`). |
| `Jose.Theory` | — | What is proved. |
| `Jose.Theory.Time` | RFC 7519 §2, §4.1.4–§4.1.6 | What is proved of `Jose.checkTime`, the one time-window check: acceptance means `nbf - leeway ≤ now < exp + leeway` (`exp` rounded down, `nbf`/`iat` up), `exp` optional only by policy, monotone in time, blind to every other claim; `Formality.Spec`s against the `exp`-only check and against `exp` rounded up. |
| `Jose.Theory.HeaderJwk` | RFC 7515 §4.1.3, RFC 9449 §4.2 | Acceptance under the header's key, exactly; `symmetricAlgSpec` against the verifier that MACs with the `jwk`'s `k`. |
| `Jose.Theory.Thumbprint` | RFC 7638 §3 | The canonical form is order-independent and refuses repeated, extra and missing members; a key's hash input is that form of its own members; an RSA key's thumbprint is a function of its values; `canonicalSpec` against printing in received order. |
| `Jose.All` | — | The audits (`#forbid_imports`, `#mints`, the refused forgery); plain, because those commands refuse inside a `module`. |

The type discipline: **`UnverifiedJwt` → `VerifiedJwt jwks`**, where the
arrow is `Jose.verify` and the certificate carries the proof that it ran.
-/
