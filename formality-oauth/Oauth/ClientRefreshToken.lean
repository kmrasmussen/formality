-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc6749Abnf

public section

/-!
# `Oauth.ClientRefreshToken` — a refresh token as a client holds it: a secret, presented once

RFC 6749 §1.5: refresh tokens are "credentials used to obtain access tokens",
"intended for use only with authorization servers and are never sent to
resource servers". OAuth 2.1 §4.3 and MCP ("MUST keep refresh tokens
confidential in transit and storage") make it a secret the client holds for
longer than any access token. RFC 6749 §A.17: `refresh-token = 1*VSCHAR`.

The same discipline as `Oauth.ClientAccessToken`, for the same reason — "no
client leaks or inspects it" should be a list the build checks, not a
reading of every client:

* **its representation is private** — no projection to the string, no
  pattern to match it with;
* **it has exactly one eliminator, `presented`**: the value a refresh
  request's `refresh_token` parameter carries
  (`Oauth.ClientAuth.refreshRequest`). Every declaration that applies it is
  pinned by `#uses` in an MCP client's guard tests;
* **no `Repr`, no `ToString`, no `DecidableEq`**: a state holding one cannot
  be printed with it, and comparing two is not a client's business (the
  theorems compare them propositionally, which reveals nothing at run time).

## Held only as §A.17 allows

`ofWire?` holds a value of `1*VSCHAR` and nothing else. The token-response
reader (`Oauth.TokenResponse.ofLookup`) holds a `refresh_token` member through
it, so a member outside the grammar — empty, or with a control character — is
**not held**: the response's access token is still used, and the client has
no refresh token, which costs a later re-authorization and never a malformed
request. That is careful in what we refuse (the access token is fine) and
does not assume a refresh token was issued (MCP: "MUST NOT assume refresh
tokens will be issued").

## What this does not stop

`presented` returns a `String`, which a caller can log. The guarantee is "a
client opens its refresh token only where `#uses` says it does, and each of
those is reviewed", as for the access token. `ClientRefreshToken.rec` is
public, as every recursor is.
-/

namespace Oauth

/-- **A refresh token, as a client holds it**: opaque. Its one eliminator is
`presented`, the value sent as a refresh request's `refresh_token`. -/
structure ClientRefreshToken where
  private mk' ::
  private wire : String

namespace ClientRefreshToken

/-- `1*VSCHAR` (RFC 6749 §A.17). -/
@[expose] def Valid (s : String) : Prop := s ≠ "" ∧ s.toList.all vsChar = true

instance (s : String) : Decidable (Valid s) := by unfold Valid; infer_instance

/-- Hold a value already known to be `1*VSCHAR`. Wrapping reveals nothing, so
this is public; *opening* is `presented`. -/
def ofValid (s : String) (_ : Valid s) : ClientRefreshToken := ⟨s⟩

/-- **Hold a `refresh_token` member** as §A.17 permits it: `none` for the empty
string or any character outside `VSCHAR`. -/
def ofWire? (s : String) : Option ClientRefreshToken :=
  if h : Valid s then some (ofValid s h) else none

/-- **The one eliminator**: the value a refresh request presents. Every
declaration that applies it is pinned by `#uses` (module docstring). -/
def presented (t : ClientRefreshToken) : String := t.wire

theorem presented_ofValid (s : String) (h : Valid s) : (ofValid s h).presented = s := by
  simp only [presented, ofValid]

/-- **What `ofWire?` holds, exactly**: a `1*VSCHAR` value, as itself. -/
theorem ofWire?_eq_some {s : String} {t : ClientRefreshToken} :
    ofWire? s = some t ↔ Valid s ∧ t.presented = s := by
  unfold ofWire?
  constructor
  · intro h
    split at h
    · rename_i hv; cases h; exact ⟨hv, presented_ofValid s hv⟩
    · cases h
  · rintro ⟨hv, hp⟩
    obtain ⟨w⟩ := t
    simp only [presented] at hp
    subst hp
    simp [hv, ofValid]

/-- The empty value is not a refresh token (`1*VSCHAR`). -/
theorem ofWire?_empty : ofWire? "" = none := by
  unfold ofWire?; simp [Valid]

/-- A value with a line feed is not one either. -/
theorem ofWire?_newline : ofWire? "a\nb" = none := by
  unfold ofWire?
  have : ¬ Valid "a\nb" := by decide
  simp [this]

/-- Two held tokens are the same exactly when they present the same value. -/
theorem ext_iff {t u : ClientRefreshToken} : t = u ↔ t.presented = u.presented := by
  obtain ⟨a⟩ := t; obtain ⟨b⟩ := u
  exact ⟨fun h => by cases h; rfl, fun h => by simp only [presented] at h; cases h; rfl⟩

/-- Tokens built from different values are different. -/
theorem ofValid_ne {s s' : String} {h : Valid s} {h' : Valid s'} (hne : s ≠ s') :
    ofValid s h ≠ ofValid s' h' := fun e => hne (by
  have := congrArg presented e
  rwa [presented_ofValid, presented_ofValid] at this)

end ClientRefreshToken

end Oauth
