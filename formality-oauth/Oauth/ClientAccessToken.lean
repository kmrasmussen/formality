-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthHeaders.Authorization

public section

/-!
# `Oauth.ClientAccessToken` — an access token as a client holds it: opaque (RFC 9068 §6)

RFC 9068 §6: "The client MUST NOT inspect the content of the access token:
the authorization server and the resource server might decide to change the
token format at any time (for example, by switching from this profile to
opaque tokens); hence, any logic in the client relying on the ability to read
the access token content would break without recourse."

Until 2026-11-11 a client held its token as a `AuthHeaders.Authorization.BearerToken`
— a `token68` with a public `value : String` — so "no client decodes it" was
true by reading every client, and any line could hand `value` to
`Jose.parseJwt`. This type is the token a **client** holds:

* **its representation is private** — the constructor and the one field are
  `private` to this module, so outside it there is no projection to the
  string and no pattern to match it with;
* **it has exactly one eliminator, `credential`**: the `BearerToken` a
  presenter (`Http.Bearer.send`) writes into `Authorization`. There is no
  claims accessor, no JWT accessor, no `Repr`, no `ToString`;
* the place a client opens it is therefore a name, and the names are pinned:
  `#uses Oauth.ClientAccessToken.credential` (in an MCP client's guard tests) lists every declaration in both clients
  that applies it, so a new reader — a refresh decision on the token's `exp`, a scope
  read from its payload — changes a `#guard_msgs` block and stops the build.

That is the same standard as formality-jose's `UnverifiedJwt` ("there is
deliberately no accessor returning claims") made one step stronger: the
accessor that *does* exist is the presentation, and its callers are a
build-checked list.

## What this does not stop

A caller holding the credential holds a `BearerToken`, whose `value` is a
`String`: the presentation must produce bytes, and bytes can be decoded. So
the guarantee is "a client inspects its token only where `#uses` says it
opens it, and each of those is reviewed", not "no client can". Two further
bypasses exist and are named rather than hidden (the table in
the sign-in layer's `Principal` docstring): `ClientAccessToken.rec` is
public, as every recursor is; and a client that reads the token response's
raw JSON `access_token` member itself never sees this type. The second is
the relying party's `at_hash` check (OIDC Core §3.1.3.8), which hashes the
token's bytes — required by OIDC, and not an inspection of its *content*.
-/

namespace Oauth

open AuthHeaders.Authorization (BearerToken)

/-- **An access token, as a client holds it**: opaque. Its one eliminator is
`credential`, the value a presenter writes into `Authorization: Bearer`
(RFC 6750 §2.1); there is no claims accessor (RFC 9068 §6). -/
structure ClientAccessToken where
  private ofBearer' ::
  private bearer : BearerToken

namespace ClientAccessToken

/-- Hold a token a token response issued (the token-response reader's
constructor). Wrapping reveals nothing, so this is public; *opening* is
`credential`. -/
def ofBearer (b : BearerToken) : ClientAccessToken := ⟨b⟩

/-- **The one eliminator: the credential to present.** Every declaration that
applies it is pinned by `#uses` (module docstring). -/
def credential (t : ClientAccessToken) : BearerToken := t.bearer

/-- Presenting a held token presents the token that was issued. -/
theorem credential_ofBearer (b : BearerToken) : (ofBearer b).credential = b := by
  simp only [credential, ofBearer]

/-- Two held tokens are the same exactly when their credentials are. -/
theorem ext_iff {t u : ClientAccessToken} : t = u ↔ t.credential = u.credential := by
  obtain ⟨b⟩ := t; obtain ⟨c⟩ := u
  exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- Every held token is the wrapping of its credential. -/
theorem ofBearer_credential (t : ClientAccessToken) : ofBearer t.credential = t := by
  obtain ⟨b⟩ := t; simp only [credential, ofBearer]

end ClientAccessToken

end Oauth
