-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs.Bearer
public import OauthRs.Certified

public section
@[expose] section

/-!
# `OauthRs.Introspected` — the resource server's verdict on an introspection answer, any host

A resource server that asks its authorization server (RFC 7662, signed per
RFC 9701) turns the answer into a caller in two steps: the answer's check
(formality-oauth's `IntrospectedAccess`: signature, envelope, `active`,
audience, issuer, expiry — minted only by `IntrospectedAccess.ofJwtResult`)
and this module's **judge**: a refused answer is `401 invalid_token`
pointing at the metadata, a token bound to a key presented as `Bearer` is
refused (RFC 9449 §7.2, §6.2), and anything else is the certificate
`Certified.introspected`.

**One judge for every host.** A native client (over TLS) and the program a
Cloudflare Worker runs (over a declared `http.fetch` and a crypto effect) both
apply `judgeIntrospected` to an `IntrospectedAccess` result. Were the judge
inline in the native client, in a module that links TLS, a Worker could only
restate it — `judgeBearer` is the same move for local verification.

Worker-linkable: no TLS, no OpenSSL, no relying-party flow (pinned in
`OauthRs.All`).
-/

open Oauth Oauth.AccessToken Oauth.Introspection

namespace Oauth.ResourceServer

/-- **The challenge for an answer the RS will not act on**: `401
invalid_token`, pointing at the metadata (as `admit`'s refusals do), the
reason in `error_description`. -/
def introspectionChallenge (e : Endpoint) (err : IntrospectionError) : BearerChallenge :=
  e.challenge (some .invalidToken) (some err.describe)

theorem introspectionChallenge_points (e : Endpoint) (err : IntrospectionError) :
    (introspectionChallenge e err).resourceMetadata = some e.metadataUrl ∧
      (introspectionChallenge e err).status = 401 := ⟨rfl, rfl⟩

/-- **The judge**: an introspection result as the caller it admits under
`.introspecting identity keys window`, or the challenge that refuses it. An
answer that does not admit — inactive, another audience, unsigned, stale,
expired, unreachable — is `introspectionChallenge`; an answer naming the
token's binding (`cnf`) is refused as the local guard refuses a bound bearer
token (`AccessTokenError.boundToKey`'s words). -/
def judgeIntrospected {D : Type} {dec : DetailsDecoder D} {identity : RsIdentity} {keys : Jose.JwkSet}
    {window : AnswerWindow} (e : Endpoint) (r : Except IntrospectionError (IntrospectedAccess keys identity dec)) :
    Except BearerChallenge (Certified (dec := dec) (.introspecting identity keys window)) :=
  match r with
  | .error err => .error (introspectionChallenge e err)
  | .ok i =>
    -- RFC 9449 §7.2 and §6.2: the answer names the token's binding; a
    -- bound token presented as `Bearer` is refused, as the local guard
    -- refuses it (`VerifiedAccess.verifyPublishedBearer`).
    match i.claims.cnf with
    | some _ => .error (e.challenge (some .invalidToken) (some AccessTokenError.boundToKey.describe))
    | none => .ok (.introspected i)

section
variable {D : Type} {dec : DetailsDecoder D} {identity : RsIdentity} {keys : Jose.JwkSet}
  {window : AnswerWindow} {e : Endpoint}

/-- **What the judge admits is the answer's certificate, unbound.** -/
theorem judgeIntrospected_ok {r : Except IntrospectionError (IntrospectedAccess keys identity dec)}
    {c : Certified (dec := dec) (.introspecting identity keys window)}
    (h : judgeIntrospected e r = .ok c) :
    ∃ i, r = .ok i ∧ i.claims.cnf = none ∧ c = .introspected i := by
  unfold judgeIntrospected at h
  split at h
  · cases h
  · rename_i i
    split at h
    · cases h
    · rename_i hn; cases h; exact ⟨i, rfl, hn, rfl⟩

/-- **Every refusal of the judge is `401` and points at the metadata.** -/
theorem judgeIntrospected_refusal {r : Except IntrospectionError (IntrospectedAccess keys identity dec)}
    {ch : BearerChallenge} (h : judgeIntrospected (window := window) e r = .error ch) :
    ch.status = 401 ∧ ch.resourceMetadata = some e.metadataUrl := by
  unfold judgeIntrospected at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- **The inactive answer is `401 invalid_token`, "token is not active"**
(RFC 7662 §2.2: `{"active": false}` and nothing else, so the RS cannot say
why). -/
theorem judgeIntrospected_inactive :
    judgeIntrospected (dec := dec) (identity := identity) (keys := keys) (window := window) e (.error .inactive)
      = .error (e.challenge (some .invalidToken) (some "token is not active")) := rfl

end

end Oauth.ResourceServer
