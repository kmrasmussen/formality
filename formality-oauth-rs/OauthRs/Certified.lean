-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Oauth.Rfc.Rfc9068.Core
public import Oauth.Rfc.Rfc7662.Core

public section
@[expose] section

/-!
# `OauthRs.Certified` — what may admit a caller: a minted certificate, under a trust

A guarded route builds what it serves **from the caller's evidence**, so the
type of that evidence is the route's whole authorization claim. This module
states it over the FFI-free certificate modules:

* **`Trust`** — what a deployment trusts: the key set it verifies access
  tokens with, for the resource it is (`verifying`), or the authorization
  server it asks, as which client, with which answer-signing keys and how long
  an answer may be acted on (`introspecting`). Configuration: data.
* **`Certified t`** — a caller admitted under `t`, and **only** a minted
  certificate of that trust's kind: a `VerifiedAccess` under its keys and
  resource, or an `IntrospectedAccess` under its keys and identity. Both
  certificates' only witness is `Jose.VerifiedJwt`, whose constructor is
  private and whose one mint is `Jose.verifyBy` (`#mints`-pinned in
  formality-jose): there is no `Certified t` a program can build from bytes.

A native deployment's evidence **is** `Certified adm.trust`: one type, so a
native route and a Worker's route admit the same evidence and every theorem
about one is about the other. (A separate inductive beside the introspection
client, which links TLS, would force a Worker to restate it.)

Links no OpenSSL, no TLS, no relying-party flow (pinned in `OauthRs.All`).
-/

open Oauth Oauth.AccessToken Oauth.Introspection

namespace Oauth.ResourceServer

/-- **What a deployment trusts to admit callers.** -/
inductive Trust {D : Type} (dec : DetailsDecoder D) where
  /-- Verify the access token here (RFC 9068), with the authorization server's
  published keys, for the resource `x` names. -/
  | verifying (x : Expected) (keys : Jose.JwkSet)
  /-- Ask the authorization server (RFC 7662, signed per RFC 9701): the
  resource's identity there, the keys its answers are signed with, and how
  long an answer may be acted on. -/
  | introspecting (identity : RsIdentity) (keys : Jose.JwkSet) (window : AnswerWindow)
  /-- **Trust nobody**: admit no token at all — the trust of an endpoint that
  refuses every request in its pure stage. It names no issuer and no
  resource, because it admits nothing for any: writing
  `.verifying (.ofRemote "" "") default` instead would let `""` stand in for
  an identifier as a magic value. No `Certified` has this index (`Certified.not_refusing`). -/
  | refusing

/-- The resource a trust admits callers to, and the issuer it trusts — none
for `refusing`, which admits callers to nothing. -/
def Trust.expected {D : Type} {dec : DetailsDecoder D} : Trust dec → Option Expected
  | .verifying x _ => some x
  | .introspecting r _ _ => some r.expected
  | .refusing => none

/-- **A caller admitted under `t`** — a minted certificate of `t`'s kind, and
nothing else. -/
inductive Certified {D : Type} {dec : DetailsDecoder D} : Trust dec → Type where
  | verified {x : Expected} {keys : Jose.JwkSet} (v : VerifiedAccess keys x) :
      Certified (.verifying x keys)
  | introspected {identity : RsIdentity} {keys : Jose.JwkSet} {window : AnswerWindow}
      (i : IntrospectedAccess keys identity dec) : Certified (.introspecting identity keys window)

namespace Certified

variable {D : Type} {dec : DetailsDecoder D} {t : Trust dec}

/-- **`refusing` admits no token**: there is no certificate of that trust, so
nothing downstream of an admission under it can run ("refuse all" is a typed
variant with a theorem, never `""` as an identifier). -/
theorem not_refusing (c : Certified (dec := dec) .refusing) : False := nomatch c

/-- The facts that identify a token caller — the principal (issuer and
subject, ONE value: `Oauth.Principal`), the client, the grant — whichever
way it was admitted. -/
def identity : Certified t → Oauth.Principal × ClientId × Nat
  | .verified v => (⟨v.claims.iss, v.claims.sub⟩, v.claims.clientId, v.claims.grantId)
  | .introspected i => (⟨i.claims.iss, i.claims.sub⟩, i.claims.clientId, i.claims.grantId)

/-- **Who the caller's token is about** — the account key, `(iss, sub)` as one
value. Named accessors, so a consumer never indexes `identity` by position:
a positional read (`.2.2.2`) broke three applications when the tuple changed
shape. -/
def principal (c : Certified t) : Oauth.Principal := c.identity.1

/-- The client presenting the token (`client_id`). -/
def clientId (c : Certified t) : ClientId := c.identity.2.1

/-- The grant the token exercises (`grant_id`). -/
def grantId (c : Certified t) : Nat := c.identity.2.2

theorem identity_eq (c : Certified t) : c.identity = (c.principal, c.clientId, c.grantId) := rfl

/-- **The scopes the caller holds**: the token's `scope` claim under local
verification, the grant's scopes as the authorization server holds them now
under introspection. -/
def scope : Certified t → ScopeSet
  | .verified v => v.claims.scope
  | .introspected i => i.claims.scope

/-- **How the caller's resource owner authenticated** (RFC 9470 `acr`,
`auth_time`), whichever way it was admitted. -/
def authn : Certified t → Option Rfc9470.Acr × Option Nat
  | .verified v => (v.claims.acr, v.claims.authTime)
  | .introspected i => (i.claims.acr, i.claims.authTime)

/-- **When the caller's token stops working** (Unix seconds). -/
def expiresAt : Certified t → Nat
  | .verified v => v.claims.exp
  | .introspected i => i.claims.exp

/-- **The instant the token was judged at** (Unix seconds): the instant a
local verification read (`verifiedAt`, the request's time when the route's
guard minted it), or the instant the resource server asked the authorization
server (`askedAt`). Every certificate records it, so a consumer can ask WHEN
the caller was admitted, not only who. -/
def checkedAt : Certified t → Nat
  | .verified v => v.verifiedAt
  | .introspected i => i.askedAt

/-- **What was left of the token when it was judged** (seconds): `exp` minus
the instant of the check. What a consumer that holds the caller's authority
for a while — a stream — may hold it for, and no longer. Zero for a locally
verified token admitted inside the verifier's leeway past `exp`. -/
def remaining (c : Certified t) : Nat := c.expiresAt - c.checkedAt

/-- **The certificate was checked for a request at `now`, not before it**:
its check happened at or after the request's instant. A locally verified
token is checked AT the request's instant (the guard reads the dispatcher's
one reading); an introspection answer is asked for after the request arrived,
so its `askedAt` is that instant or later. A certificate checked for an
EARLIER request — cached, kept in an environment, carried over to the next
call — has `checkedAt < now` and fails it.

Why `≤` and not `=`: an introspection round trip takes time, and its
`askedAt` is the resource server's own reading when it asked; demanding
equality with the request's instant would refuse a correct admission whenever
the round trip crossed a second boundary. How long an answer may be acted on
after it was asked is a separate rule, the deployment's `AnswerWindow`
(`Oauth.Introspection.Fresh`), checked by the PEP at the instant it acts. -/
def CheckedSince (c : Certified t) (now : Nat) : Prop := now ≤ c.checkedAt

instance (c : Certified t) (now : Nat) : Decidable (c.CheckedSince now) :=
  inferInstanceAs (Decidable (now ≤ c.checkedAt))

/-- **An introspected token had time left when the resource server asked**:
the answer is refused at or after `exp` (`IntrospectedAccess.fresh`), so its
`remaining` is positive. A locally verified one may have none (its check
admits a leeway past `exp`, `VerifiedAccess.fresh`). -/
theorem remaining_pos_introspected {identity : RsIdentity} {keys : Jose.JwkSet} {window : AnswerWindow}
    (i : IntrospectedAccess keys identity dec) :
    0 < (Certified.introspected (window := window) i).remaining := by
  have := i.fresh
  simp only [remaining, expiresAt, checkedAt]
  omega

end Certified

end Oauth.ResourceServer
