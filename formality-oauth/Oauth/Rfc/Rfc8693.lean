-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Jose.Json
public import Oauth.ClientId
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- A resource server that verifies access tokens imports `Oauth.Rfc9068`,
-- which imports this module: no libLean at run time.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Oauth.Rfc8693` — OAuth 2.0 Token Exchange: the wire vocabulary and the `act` claim

The protocol-layer half of RFC 8693 : what a token-exchange request and response SAY, as types,
for every party — the authorization server that serves the grant
and any client that would send one. The policy (what an
exchange may mint) is an authorization layer's; the endpoint is an
authorization server's.

* **The grant type** (§2.1, §5.1): `grantType`, the one literal.
* **Token type identifiers** (§3): `TokenType`, a closed sum with its URIs,
  and `TokenType.ofUri?` its exact inverse (`ofUri?_uri`, `uri_injective`).
  An identifier outside §3 reads as `none`: §3's "other URIs MAY be used" is
  an option this stack declines (each party here mints and reads RFC 9068
  access tokens only).
* **The `act` claim** (§4.1): `actClaim` renders an actor chain, current
  actor first, as the nested objects §4.1 prescribes — "the outermost `act`
  claim represents the current actor while nested `act` claims represent
  prior actors. The least recent actor is the most deeply nested." Each
  actor is identified by its `client_id` (§4.3: the client identifier of
  the OAuth client), the identity this stack names actors by (an exchange's
  actor is the authenticated client, `Authz.ExchangeRequest.actor`).
  `readActors` is its reader and `readActors_actClaim` the round trip, so
  "the chain the AS meant is the chain a reader finds" is a theorem, not an
  agreement between two encoders.

What is NOT here: a request type with §2.1's "`actor_token_type` REQUIRED
when `actor_token` is present, MUST NOT otherwise" as a type — the AS this
stack ships declines `actor_token` altogether (`OauthAs.Exchange`), so the
shape that would carry it has no user yet.
-/

namespace Oauth.Rfc8693

open Jose (JsonValue)

/-- **RFC 8693 §2.1's `grant_type`** — the one place the URN is spelled. -/
def grantType : String := "urn:ietf:params:oauth:grant-type:token-exchange"

/-- **The token type identifiers of RFC 8693 §3.** -/
inductive TokenType where
  /-- An OAuth 2.0 access token. -/
  | accessToken
  /-- An OAuth 2.0 refresh token. -/
  | refreshToken
  /-- An ID Token (OIDC Core). -/
  | idToken
  /-- A base64url-encoded SAML 1.1 assertion. -/
  | saml1
  /-- A base64url-encoded SAML 2.0 assertion. -/
  | saml2
  /-- A JWT (RFC 7519). -/
  | jwt
  deriving DecidableEq, Repr

/-- The URI of each identifier (§3). -/
def TokenType.uri : TokenType → String
  | .accessToken => "urn:ietf:params:oauth:token-type:access_token"
  | .refreshToken => "urn:ietf:params:oauth:token-type:refresh_token"
  | .idToken => "urn:ietf:params:oauth:token-type:id_token"
  | .saml1 => "urn:ietf:params:oauth:token-type:saml1"
  | .saml2 => "urn:ietf:params:oauth:token-type:saml2"
  | .jwt => "urn:ietf:params:oauth:token-type:jwt"

def TokenType.all : List TokenType := [.accessToken, .refreshToken, .idToken, .saml1, .saml2, .jwt]

/-- Read an identifier: exactly §3's URIs, compared as strings. -/
def TokenType.ofUri? (s : String) : Option TokenType := TokenType.all.find? (·.uri == s)

/-- **The reader inverts the printer.** -/
theorem TokenType.ofUri?_uri (t : TokenType) : TokenType.ofUri? t.uri = some t := by
  cases t <;> decide

/-- **No two identifiers share a URI.** -/
theorem TokenType.uri_injective : Function.Injective TokenType.uri := by
  intro a b h
  have := congrArg TokenType.ofUri? h
  rwa [TokenType.ofUri?_uri, TokenType.ofUri?_uri, Option.some.injEq] at this

/-- **A read identifier is the one written**: whatever string reads as `t`
is `t`'s URI. -/
theorem TokenType.ofUri?_some {s : String} {t : TokenType} (h : TokenType.ofUri? s = some t) : t.uri = s := by
  have := List.find?_some h
  simpa using this

/-! ## The `act` claim (§4.1) -/

/-- One actor and the prior actors below it, as §4.1 nests them: members in
name order (`act` before `client_id`), as every claims set this stack mints
is written. -/
def actObject : ClientId → List ClientId → JsonValue
  | c, [] => .obj [("client_id", .str c.wire)]
  | c, p :: ps => .obj [("act", actObject p ps), ("client_id", .str c.wire)]

/-- **The `act` claim of an actor chain**, current actor first: absent for
an empty chain (a token no exchange produced carries none). -/
def actClaim : List ClientId → Option JsonValue
  | [] => none
  | c :: cs => some (actObject c cs)

/-- **The current actor** of an `act` claim: the outermost object's
`client_id` — the one party §4.1 lets a consumer consider ("MUST only
consider the token's top-level claims and the party identified as the
current actor"). -/
def currentActor? (act : JsonValue) : Option ClientId :=
  ((Jose.JsonValue.lookup act "client_id").bind Jose.JsonValue.asString?).map ClientId.ofWire

/-- **Read an actor chain**, outermost first, at most `fuel` actors deep.
`none` for a member that is not an actor object. -/
def readActors : Nat → JsonValue → Option (List ClientId)
  | 0, _ => none
  | n + 1, act => do
    let c ← currentActor? act
    match Jose.JsonValue.lookup act "act" with
    | none => pure [c]
    | some prior => (c :: ·) <$> readActors n prior

/-- **The outermost actor is the chain's head**: what a consumer may
consider is exactly the current actor the AS wrote. -/
theorem currentActor?_actObject (c : ClientId) (cs : List ClientId) :
    currentActor? (actObject c cs) = some c := by
  cases cs <;>
    simp [actObject, currentActor?,
      ClientId.ofWire_wire]

/-- **The round trip**: the chain read back from `actClaim` is the chain
written — at any fuel that covers it. -/
theorem readActors_actObject : ∀ (c : ClientId) (cs : List ClientId) (n : Nat), cs.length < n →
    readActors n (actObject c cs) = some (c :: cs)
  | c, [], n + 1, _ => by
    have hc := currentActor?_actObject c []
    simp only [actObject] at hc
    simp [readActors, actObject, hc]
  | c, p :: ps, n + 1, h => by
    have ih := readActors_actObject p ps n (by simp at h; omega)
    have hc := currentActor?_actObject c (p :: ps)
    simp only [actObject] at hc ih
    simp [readActors, actObject, hc, ih]

theorem readActors_actClaim {cs : List ClientId} {j : JsonValue} (h : actClaim cs = some j) :
    readActors cs.length j = some cs := by
  cases cs with
  | nil => cases h
  | cons c cs =>
    simp only [actClaim, Option.some.injEq] at h
    subst h
    exact readActors_actObject c cs _ (by simp)

end Oauth.Rfc8693
