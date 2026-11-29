-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public section
@[expose] section

/-!
# `Oauth.GrantType` — the grant type values, and the ones this client uses

RFC 6749 §1.3 and §6 name the grant type values a server lists in
`grant_types_supported` (RFC 8414 §2), and an extension grant type (§4.5) is an
absolute URI:

| value | the grant |
|---|---|
| `authorization_code` | RFC 6749 §4.1 — where a browser flow starts |
| `implicit` | RFC 6749 §4.2 |
| `password` | RFC 6749 §4.3 |
| `client_credentials` | RFC 6749 §4.4 |
| `refresh_token` | RFC 6749 §6 |

`ofWire?` reads the five; a URI is `none`, because a grant this layer cannot
name is one it cannot use — dropping it from a document's offered set can only
make the reader refuse more, never accept more.

## The client's set is a set, not a list of prohibitions

`clientGrantTypes` is **what this relying party uses**, and RFC 8414 §2's
`grant_types_supported` is **what a server offers**; the reader
(`Oauth.parseAsMetadata`) accepts a document that offers at least one of the
former. Today it is the authorization code grant — whose PKCE verifier the
reader requires (`Oauth.parseAsMetadata_s256`, RFC 7636 §6.2) — and the refresh
token (§6). The decision:

* **`implicit` is not in the set**, as RFC 9700 §2.1.2 and OAuth 2.1 say a
  client should not use it. A server offering *only* the implicit grant is
  therefore refused — the direction the security guidance asks for, and the one
  the framework gives without every site remembering it (`implicit_notSupported`
  is the regression theorem: putting the grant back in the set fails the build).
* **`client_credentials` is not in the set because it is not supported yet**,
  not because anything forbids it: it "will be supported later", and the refusal is framed as "no grant this client supports",
  never as an insecure or forbidden grant. Supporting it is adding a member to
  `clientGrantTypes`; nothing here is a prohibition to remove, and no type,
  theorem name or message says the grant is wrong.

A refusal is therefore the same sentence for every unsupported-only server
(`Oauth.MetadataError.noSupportedGrant`), and it names both sides: the grants
the server offered and the grants this client uses.

RFC 8414 permits a server to offer only `implicit` or only
`client_credentials`, so refusing it is a **declared strengthening** — strict in what we
refuse, and narrow: what `parseAsMetadata` accepts is a subset of what the
document allows, never something the standard forbids.
-/

namespace Oauth

/-- **A grant type value** (RFC 6749 §1.3, §6). -/
inductive GrantType where
  /-- RFC 6749 §4.1, authorization code. -/
  | authorizationCode
  /-- RFC 6749 §4.2, implicit. -/
  | implicit
  /-- RFC 6749 §4.3, resource owner password credentials. -/
  | password
  /-- RFC 6749 §4.4, client credentials. -/
  | clientCredentials
  /-- RFC 6749 §6, refresh token. -/
  | refreshToken
  deriving Repr, DecidableEq

/-- The value as `grant_types_supported` spells it. -/
def GrantType.wire : GrantType → String
  | .authorizationCode => "authorization_code"
  | .implicit => "implicit"
  | .password => "password"
  | .clientCredentials => "client_credentials"
  | .refreshToken => "refresh_token"

/-- **Read a grant type value.** The five RFC 6749 §1.3/§6 values; an extension
grant type (§4.5, an absolute URI) is `none`, as is anything else. -/
def GrantType.ofWire? : String → Option GrantType
  | "authorization_code" => some .authorizationCode
  | "implicit" => some .implicit
  | "password" => some .password
  | "client_credentials" => some .clientCredentials
  | "refresh_token" => some .refreshToken
  | _ => none

/-- Reading a grant type's own spelling gives the grant type back. -/
theorem GrantType.wire_ofWire (g : GrantType) : ofWire? g.wire = some g := by
  cases g <;> rfl

/-- What `ofWire?` read is the value's own spelling — it never answers with a
grant type for another string. -/
theorem GrantType.ofWire?_some {s : String} {g : GrantType} (h : ofWire? s = some g) :
    s = g.wire := by
  cases g <;> simp only [GrantType.ofWire?] at h <;> split at h <;> simp_all [GrantType.wire]

/-- A grant type is its value: no two are spelled alike. -/
theorem GrantType.wire_injective : Function.Injective GrantType.wire := by
  intro a b h
  cases a <;> cases b <;> simp_all [GrantType.wire]

/-- **The grants this relying party uses** — see the module docstring for what
is in it and what is deliberately not, and why. -/
def clientGrantTypes : List GrantType := [.authorizationCode, .refreshToken]

/-- No grant is listed twice: the set is a set. -/
theorem clientGrantTypes_nodup : clientGrantTypes.Nodup := by decide

/-- **The implicit grant is not one this client uses** — RFC 9700 §2.1.2 and
OAuth 2.1 say a client should not use it, and this client does not. The
regression theorem for that decision: adding the grant to `clientGrantTypes`
fails the build (`tool/mutations.sh`, O62). -/
theorem implicit_notSupported : GrantType.implicit ∉ clientGrantTypes := by decide

/-- The client's grants as the wire names a refusal prints. -/
def clientGrantTypeNames : List String := clientGrantTypes.map GrantType.wire

/-- **The supported list a refusal names**, in order — the text the
refusal's reason carries. -/
theorem clientGrantTypeNames_eq :
    clientGrantTypeNames = ["authorization_code", "refresh_token"] := rfl

end Oauth
