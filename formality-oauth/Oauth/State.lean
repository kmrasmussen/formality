-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc7636
public import Url.LocalPath
public import Oauth.RedirectUri
public import Oauth.Identifier

public section
@[expose] section

/-!
# The `state` parameter — CSRF defence with single-use semantics

RFC 6749 §10.12: "The client MUST implement CSRF protection for its redirection
URI. This is typically accomplished by requiring any request sent to the
redirection URI endpoint to include a value that binds the request to the
user-agent's authenticated state ... The client MUST keep the CSRF token and
verify it when the authorization response is received."

RFC 6749 §4.1.2: the authorization server "MUST" return the `state` it was given.

## Why this is a *store* and not a comparison

A `state` check written as `if received == stored` satisfies the letter of the
RFC and still admits a replay: the same callback URL, submitted twice, passes
twice. The second submission is an attacker replaying a captured redirect.

So state here is **single-use**: `consume` both checks and removes. There is no
API that checks without removing — `PendingLogin` cannot be looked up
non-destructively, because a peek-then-use pattern is where the race lives.

`Theory.lean` proves this as `state_single_use`: consuming the same state twice
fails the second time, for every store and every state.

## What a `PendingLogin` binds together

One entry ties the CSRF token to *everything else about this login attempt*:
the PKCE verifier, the nonce we will require in the ID token, the redirect URI,
and an expiry. That co-location is the point — it makes it impossible to
validate an ID token against a nonce from a *different* login attempt, which is
a real attack when nonce and state are stored separately.

## Storage, and the honest limit

This is an in-memory `List`, and it is the right shape for a single-process
server. It does **not** survive a restart (users mid-login get an error and
retry — acceptable) and it is **not** shared between processes, so a multi-
instance deployment behind a load balancer needs a shared store. The API is
written so that swapping in Redis or a database table is a change of
`StateStore`'s implementation, not of its callers. 
-/

namespace Oauth

/-- A CSRF `state` token: high-entropy, opaque, single-use.

    Like `CodeVerifier` this derives no `Repr`/`ToString`. A state token is not
    quite a secret — it travels in a URL — but it is a capability to complete
    one login, and treating it as printable invites it into logs where a
    referer-header leak already put it once too often. -/
structure StateToken where
  value : String
  deriving DecidableEq

/-- **The OpenID Connect `nonce` this relying party sent** (OIDC Core 1.0
    §3.1.2.1), the value the resulting ID token MUST echo (§3.1.3.7 clause 11).

    The one OIDC value in this OAuth package, because
    the RP's authorization request carries it. It is a login secret on a par
    with `StateToken` and `CodeVerifier` — §15.5.2: "The nonce parameter value
    needs to include per-session state and be unguessable to attackers" — and
    as a bare `String` (`PendingLogin.nonce`, `AuthorizationRequest.nonce`)
    it would be the only one of the three that was untyped, beside an ID-token
    policy's `expectedNonce : Option String`, whose `none` switches the check
    off.

    `generateNonce` is the mint: 32 CSPRNG bytes, base64url. The constructor is
    public, as `StateToken`'s is, because the relying party's own MAC-protected
    pending cookie (the sign-in layer's) carries the value between `/login` and
    `/callback` and must rebuild it; what the type buys is that a nonce cannot
    be confused with any other string the flow handles, and that a validation
    policy can only *require* one (`Oidc.NonceCheck`).

    Like `StateToken` and `CodeVerifier`, no `Repr`/`ToString`: a logged nonce
    is a replayable binding to one login. -/
structure OidcNonce where
  value : String
  deriving DecidableEq

/-- Everything remembered about one in-flight login attempt.

    Bound together deliberately: see the module header. -/
structure PendingLogin where
  /-- The CSRF token that will come back in the callback. -/
  state : StateToken
  /-- The PKCE verifier to present when redeeming the code. -/
  verifier : CodeVerifier
  /-- The nonce the resulting ID token MUST carry (OIDC §3.1.3.7 clause 11).
      Not optional: every login this relying party starts sends one, and the
      validation policy built from this record (`Oidc.IdTokenPolicy.forLogin`)
      requires it. -/
  nonce : OidcNonce
  /-- The exact `redirect_uri` sent in the authorization request. Kept so the
      token request can repeat it byte-for-byte: RFC 6749 §4.1.3 requires the
      redirect_uri in the token request to be identical to the one in the
      authorization request.

      An `Oauth.RedirectUri` (absolute, no fragment, `https` or loopback
      `http`) since 2026-11-10: it is copied from `OAuthConfig.redirectUri`,
      which has the same type, so no login can record a redirect URI a request
      may not carry. A `String` before, re-checked by `OAuthConfig.startable`. -/
  redirectUri : RedirectUri
  /-- **The issuer identifier of the authorization server this request was sent
      to** (RFC 8414 §2) — the one thing a callback must know to defend against
      mix-up.

      RFC 9700 §4.4.2: "clients MUST store, for each authorization request, the
      issuer they sent the authorization request to and bind this information to
      the user agent." Stored HERE, beside the state token, because this record
      is already the per-request, browser-bound one: whatever carries it (the
      signed pending cookie in the sign-in layer, or `StateStore`) binds the
      issuer under the same protection as the state.

      Until 2026-10-16 this field did not exist, and the callback completed
      against "the provider in force" — one process-wide cell written by the
      most recent `/login` of ANY user. With two providers configured, user A's
      code was exchanged at whichever provider user B had chosen last (RFC 9700
      §4.4.1's mix-up, without even needing an attacker to choose).
      TheoDD-comment-required: made unrepresentable — the callback's provider is
      the sign-in layer's callback plan, whose `bound` field proves its issuer is
      this one, and no code path reads a provider from anywhere else;
      the sign-in layer's regression theorem and its mix-up `Spec` (whose
      counter is the global-cell planner failing on two providers) pin it.

      No default: an empty issuer would be a login bound to no server, which is
      the defect with a different spelling.

      An `Oauth.Issuer` since 2026-11-22: it is copied from
      `OAuthConfig.issuer`, which has that type, so a login can record no
      string that is not an issuer identifier — and every comparison the
      callback makes (`Auth.checkIssParam`, `Auth.providerByIssuer`,
      `Oidc.parseDiscovery`) is a comparison of issuers rather than of
      arbitrary text. A `String` before, and a callback that recorded one could
      hold `https://as.example/` (or `as.example`) — an expectation no
      conforming `iss` matches, so every login refused at the callback
      (`Oauth.OAuthConfig.issuer` carries the verdict for the whole chain). -/
  issuer : Issuer
  /-- Whether the authorization response to this request MUST carry `iss`:
      the AS advertised `authorization_response_iss_parameter_supported`
      (RFC 9207 §3), or the deployment configured that it does.

      Recorded with the request rather than looked up at the callback, because
      RFC 9207 §2.4 makes it a property of the server *the request was sent to*
      as the client knew it then: "clients MUST retain state about whether each
      authorization server supports the iss parameter. Clients MUST reject
      authorization responses without the iss parameter from authorization
      servers that do support the parameter according to the client's
      configuration." See `Oauth.attributeResponse`, whose
      `Oauth.RetainsRequest` instance reads this field. -/
  issParameterRequired : Bool
  /-- Unix seconds after which this attempt is dead. A login that has been
      pending for an hour is not a login, it is a stale tab or a captured URL. -/
  expiresAt : Nat
  /-- Where to send the user after a successful login. Application data, carried
      here so it need not ride in the state token itself.

      **A `LocalPath`, not a `String`** (since 2026-10-14). It is
      attacker-influenced whenever it comes from a query parameter, and an open
      redirect is the classic defect (RFC 9700 §2.1 / §4.11: a client "MUST NOT
      expose" one). Until then this field was `Option String` and its docstring
      said "the type cannot enforce that" — so `//evil.com` was a value it could
      hold, and the only defence was every caller remembering a check whose
      usual spelling (`startsWith "/"`) admits `//evil.com`.

      TheoDD-comment-required: made unrepresentable — `Option LocalPath`, so a
      return target that leaves the site has no inhabitant.
      `Url.isLocalPath_keepsOrigin` is the theorem it rests on and
      `Url.localPathSpec` exhibits the `startsWith "/"` check it
      replaces failing on `//evil.com`. -/
  returnTo : Option Url.LocalPath

/-- The set of in-flight logins. -/
structure StateStore where
  pending : List PendingLogin

/-- An empty store. -/
def StateStore.empty : StateStore := { pending := [] }

/-- Why a callback's state was rejected. Carries no state value: these are
    logged, and a logged state token is a replayable capability. -/
inductive StateError where
  /-- No pending login has this state. Either forged, already used, or the
      server restarted. **These are deliberately not distinguished** — telling a
      caller "that state was already used" confirms it was once valid, which is
      information an attacker probing captured URLs would like. -/
  | unknownState
  /-- The state matched a pending login that has expired. -/
  | expired
  deriving Repr, DecidableEq, Inhabited

def StateError.toString : StateError → String
  | .unknownState => "unrecognised state parameter"
  | .expired => "login attempt expired"

instance : ToString StateError := ⟨StateError.toString⟩

/-- Record a pending login. -/
def StateStore.insert (s : StateStore) (p : PendingLogin) : StateStore :=
  { pending := p :: s.pending }

/-- Drop every entry that expired at or before `now`. Housekeeping — an
    unbounded store is a memory-exhaustion target, since anyone who can hit the
    login route can add an entry. Call it on each login start. -/
def StateStore.prune (s : StateStore) (now : Nat) : StateStore :=
  { pending := s.pending.filter (fun p => now < p.expiresAt) }

/--
Look up `state` and **remove it**, returning the pending login.

This is the only lookup. There is deliberately no non-destructive variant: a
`peek` followed by a later `remove` is a time-of-check/time-of-use window in
which the same state can be consumed twice.

Removal happens **whether or not the entry had expired**, which is why the
expired entry is removed before the `expired` error is returned: a state token
gets exactly one chance regardless of the outcome.

The comparison is constant-time, matching the `Crypto.TimingSafeEq` discipline
used for the nonce and the MAC tag.

Returns the updated store alongside the result, so a caller cannot forget to
write back the consumption — the pruned store is not optional.
-/
def StateStore.consume [Crypto.TimingSafeEq] (s : StateStore) (state : StateToken) (now : Nat)
    : StateStore × Except StateError PendingLogin :=
  match s.pending.find? (fun p => Crypto.TimingSafeEq.eq p.state.value.toUTF8 state.value.toUTF8) with
  | none => (s, .error .unknownState)
  | some p =>
    -- Remove FIRST, unconditionally. Single-use is not conditional on validity.
    let s' := { pending := s.pending.filter (fun q =>
      !Crypto.TimingSafeEq.eq q.state.value.toUTF8 state.value.toUTF8) }
    if now < p.expiresAt then (s', .ok p) else (s', .error .expired)

/-- Generate a `state` token: 32 CSPRNG bytes, base64url — 256 bits.

    RFC 6749 §10.12 requires it be non-guessable; RFC 6819 §5.1.5.3 recommends
    at least 128 bits. 256 costs nothing extra. -/
def generateState : IO StateToken := do
  let bytes ← Crypto.randomBytes 32
  return { value := Rfc4648.encodeString .base64urlUnpadded bytes }

/-- Generate a nonce: 32 CSPRNG bytes, base64url.

    OIDC §15.5.2: "The nonce parameter value needs to include per-session state
    and be unguessable to attackers." -/
def generateNonce : IO OidcNonce := do
  let bytes ← Crypto.randomBytes 32
  return { value := Rfc4648.encodeString .base64urlUnpadded bytes }

end Oauth
