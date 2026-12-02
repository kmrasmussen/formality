-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Endpoint
public import HttpClient.Bearer
public import Spec

public section
@[expose] section

/-!
# `HttpClient.Credential` — a secret, and the origins it may be sent to

Before this package, a credential in this tree was a header value a caller put
on whichever request it was making — three clients in this workspace each
spelled one, in three different spellings. None of them knew **where** it may
go, so "a
credential goes only to the endpoint it was configured for" — RFC 9110 §11.5
declined (never preemptive), RFC 8707's audience, RFC 9700 §2.3 — was not
statable: there was no value it would be a property of.

A `Credential` is that value: the **material** and an **audience**, a
non-empty list of origins (scheme, host value, port). `HttpClient.Wire`
attaches it only to a request whose endpoint's origin is in the audience
(`HttpClient.audienceSpec`), and a follow-up to a redirect re-derives it from
the audience rather than copying it (`HttpClient.redirectSpec`).

## The material in step 0: the `Authorization` placements

`Material` is a `AuthHeaders.Authorization.Credentials` — `Bearer` (RFC 6750 §2.1)
or `Basic` (RFC 7617; the client-secret placement of RFC 6749 §2.3.1) — with
the one `Authorization` field it renders to, proved to be
`AuthHeaders.Authorization.render` of it, so a strict server reads back exactly
this credential (`AuthHeaders.Authorization.parse_render`).

* `Material.bearer` is total: `Http.authorizationField`'s validity proof
  (`Http.bearer_render_valid`).
* `Material.basic?` is an `Option`: that a `Basic` value is a valid field value
  is true (its token68 is base64), but the lemma that says so is **private**
  in formality-parse (`AuthHeaders.Authorization.shape_token68`), so this module
  checks it with `Field.value?` at construction — at configuration time, not
  per request. The lemma is private in the package that owns it; a public one
  would make `basic?` total, and is the natural place to close this.

Not built, and why: body placements (`client_secret_post`,
`private_key_jwt`) need a typed form body; SigV4 is a function of the
request; DPoP is per-request material; mTLS is a handshake, not a header.
Each is an extension of `Material`, and none widens an audience.

## What the secret types do not have

`BearerToken` and `BasicCredentials` derive no `Repr` and no `ToString`;
neither do `Material` and `Credential`. A credential reaches bytes through
`HttpClient.Draft.toHttp` and nowhere else in this package.

## Which direction a bearer token belongs to (MCP authorization, "MUST NOT pass
through")

The MCP authorization chapter, §access-token-privilege-restriction: **"The MCP
server MUST NOT pass through the token it received from the MCP client."**

The defect this closes is one type serving two directions.
`AuthHeaders.Authorization.BearerToken` is what `AuthHeaders.Authorization.parse`
makes of an inbound `Authorization` field — the token a server **received** —
and it was also what `Material.bearer` took to build the field of a request this
client **sends**. So presenting the caller's token to an upstream was
`Material.bearer inboundToken`: not one wrong step, but a missing distinction.
Nothing in the type said the two tokens are different things.

`Upstream` is that distinction as a type: a token and the origin it was minted
for, and **not** the type a request is read into. Its one constructor is named
(`Upstream.minted`), and the value a request is read into — a bare
`BearerToken` — is not one:

* `Upstream.minted` — this party's own credential for one origin: the operator's
  secret as configuration supplies it, or a token an authorization server minted
  for that upstream (an RFC 8693 exchange, §2.2.1 — the specification's
  alternative to forwarding). Both reach it as a `BearerToken` the caller holds
  *as its own*, and where that value came from is the caller's statement.

A bearer token becomes a `Material` only through `Credential.forUpstream`, which
additionally requires the token's origin to be the endpoint's — so a token
minted for one origin has no credential for another (the proof argument is the
audience check; `Credential.forUpstream_audience` is what the credential says).
A `BearerToken` itself has no way into a `Material` — the one exception is
`Material.ofAuthorizationValue`, the declared `http.fetch` codec's decoder,
which takes a string: a codec has to rebuild the field it wrote.

**The honest wall, stated rather than hidden.** Lean has no information-flow
typing: a `String` from configuration and a `String` from a request are the same
type, so an app that writes `Upstream.minted e.origin inboundToken` has written
the violation. What the type removes is the *accident* — the one expression the
code was — and what remains is one named construction, `Upstream.minted`, and
the `Spec` below that rejects the policy. `Upstream` is a *nominal* type: its
constructor is public, so a caller that writes `Upstream.minted e.origin
inboundToken` has stated what it means, and no elaboration can tell that
`inboundToken` was not the caller's own. Ruling *that* out needs a secrecy or
capability type, which this stack does not have yet — not a newtype. What is
removed here is the *accident*, and that is what the one line of code was.
-/

namespace HttpClient

open AuthHeaders.Authorization (BearerToken BasicCredentials Credentials)

/-- `Field.value?` keeps the string it validated. -/
theorem field_value?_value {s : String} {v : Std.Http.Header.Value}
    (h : Rfc9112.Field.value? s = some v) : v.value = s :=
  Rfc9112.Field.value?_value h

/-- **A bearer token this party may present outbound**: one it holds as its
own, and the origin it was minted for.

Not `AuthHeaders.Authorization.BearerToken` — the type `AuthHeaders.Authorization.parse`
produces from a request this server received — so the token a caller presented
has no inhabitant of this type: it is not a `BearerToken`, and no function here
turns one into it. The module docstring says what that does and does not buy. -/
structure Upstream where
  /-- The token, as it goes on the wire. -/
  token : BearerToken
  /-- **The origin it was minted for** — the RFC 8707 `resource` of the token
  request that obtained it. -/
  origin : Origin

/-- **The one mint of `Upstream`**: a bearer token this party holds as its own,
for one origin — an operator's configured secret, or a token an authorization
server minted for that upstream (RFC 8693 §2.2.1).

It takes the token by value because that is what both sources hand over; that
a `BearerToken` in hand is the caller's own, and not one it was just handed, is
the caller's claim, and the only claim of the kind this type asks for. -/
def Upstream.minted (origin : Origin) (token : BearerToken) : Upstream := ⟨token, origin⟩

@[simp] theorem Upstream.minted_token (origin : Origin) (token : BearerToken) :
    (Upstream.minted origin token).token = token := rfl

@[simp] theorem Upstream.minted_origin (origin : Origin) (token : BearerToken) :
    (Upstream.minted origin token).origin = origin := rfl

/-- **Credential material**: what is presented, and the one `Authorization`
field it is presented as. -/
structure Material where
  /-- The credential, as the server's parser will read it. -/
  credentials : Credentials
  /-- The field on the wire. -/
  field : Http.Header
  /-- It is the `Authorization` field. -/
  named : field.name.value = "authorization"
  /-- Its value is the credential's rendering. -/
  renders : field.value.value = AuthHeaders.Authorization.render credentials

/-- A bearer token (RFC 6750 §2.1): an `Upstream`, so the token a request was
read into cannot be presented. Reached from a caller through
`Credential.forUpstream`, which binds it to one origin. -/
def Material.bearer (u : Upstream) : Material :=
  ⟨.bearer u.token, Http.authorizationField u.token, rfl, rfl⟩

/-- `Basic` credentials (RFC 7617), e.g. an OAuth client's id and secret,
form-encoded per RFC 6749 §2.3.1 by the caller. `none` only if the rendering
is not a valid field value, which does not happen: the shape is checked where
the value is built. -/
def Material.basic? (c : BasicCredentials) : Option Material :=
  match h : Rfc9112.Field.value? (AuthHeaders.Authorization.render (.basic c)) with
  | some v => some ⟨.basic c, { name := .mk "authorization", value := v, notReserved := by decide },
      rfl, field_value?_value h⟩
  | none => none

/-- **The server reads back this credential**, for every material. -/
theorem Material.field_parses (m : Material) :
    AuthHeaders.Authorization.parse m.field.value.value = .ok m.credentials := by
  rw [m.renders]; exact AuthHeaders.Authorization.parse_render m.credentials

/-- **A material from an `Authorization` value**: parsed by
`AuthHeaders.Authorization.parse`, and only its canonical rendering.

This is the second string-taking mint — the declared `http.fetch` decoder reads
back the field this client wrote (`HttpClient.Declared.materialCodec`), and a
codec must rebuild its own encodings. Nothing else in the tree calls it
(`#uses` in `test/HttpClientTest.lean`). -/
def Material.ofAuthorizationValue (s : String) : Option Material :=
  match AuthHeaders.Authorization.parse s with
  | .error _ => none
  | .ok c =>
    if hr : AuthHeaders.Authorization.render c = s then
      if hv : Std.Http.Header.IsValidHeaderValue s then
        some ⟨c, ⟨⟨"authorization", by decide, by decide⟩, ⟨s, hv⟩, by decide⟩, rfl, hr.symm⟩
      else none
    else none

/-- **Every material is what `ofAuthorizationValue` reads from its own
field** — the round trip the declared fetch's codec rests on. -/
theorem Material.ofAuthorizationValue_field (m : Material) :
    Material.ofAuthorizationValue m.field.value.value = some m := by
  obtain ⟨c, ⟨⟨n, hn, hl⟩, ⟨v, hv⟩, hr⟩, hnamed, hrenders⟩ := m
  simp only at hnamed hrenders
  subst hnamed hrenders
  have hp : AuthHeaders.Authorization.parse (AuthHeaders.Authorization.render c) = .ok c := AuthHeaders.Authorization.parse_render c
  simp only [Material.ofAuthorizationValue, hp, dite_true]
  rw [dite_eq_left hv]

theorem Material.ofAuthorizationValue_value {s : String} {m : Material}
    (h : Material.ofAuthorizationValue s = some m) : m.field.value.value = s := by
  unfold Material.ofAuthorizationValue at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

/-- **A credential and where it may go.** The audience is declared — by
configuration, or by an RFC 8707 token request's `resource` — and never
inferred from a challenge (RFC 9110 §11.5's protection-space reuse is
declined). Nothing in this package widens one. -/
structure Credential where
  audience : List Origin
  nonempty : audience ≠ []
  material : Material

namespace Credential

/-- A credential for exactly one endpoint's origin — the client secret for a
token endpoint, the introspection secret for the introspection endpoint. -/
def forEndpoint {p : Provenance} (e : Endpoint p) (m : Material) : Credential :=
  ⟨[e.origin], by simp, m⟩

theorem forEndpoint_audience {p : Provenance} (e : Endpoint p) (m : Material) :
    (forEndpoint e m).audience = [e.origin] := rfl

/-- **The bearer credential for calling one upstream**: a token minted for that
endpoint's origin (RFC 8707: a token is for the resource it was requested for).

The proof argument is the audience check, at the type: a token minted for
another origin cannot be turned into a credential for this one, because
`u.origin = e.origin` has no proof — where a wrong attach used to be a
`Refusal` at send time (`Wire.attach`, `audienceSpec`), for a bearer this is now
a missing proof. -/
def forUpstream {p : Provenance} (e : Endpoint p) (u : Upstream)
    (_h : u.origin = e.origin) : Credential :=
  forEndpoint e (.bearer u)

theorem forUpstream_audience {p : Provenance} (e : Endpoint p) (u : Upstream)
    (h : u.origin = e.origin) : (forUpstream e u h).audience = [e.origin] := rfl

/-- **The credential presents exactly the minted token** — not a token the
caller supplied: the field's value is `render (.bearer u.token)`. -/
theorem forUpstream_renders {p : Provenance} (e : Endpoint p) (u : Upstream)
    (h : u.origin = e.origin) :
    (forUpstream e u h).material.field.value.value
      = AuthHeaders.Authorization.render (.bearer u.token) :=
  (forUpstream e u h).material.renders

end Credential

/-! ## The MCP rule as a policy: never spend the token you were handed

`Authorization: Bearer` reaches a server twice over: as a token **it was
handed** (the inbound field) and as a token **it holds** (its own, for an
upstream). The MCP authorization chapter forbids the one becoming the other:
"The MCP server MUST NOT pass through the token it received from the MCP
client."

`Upstream` makes the *expression* of that impossible — `Material.bearer` takes
an `Upstream`, and a `BearerToken` is not one. The `Spec` below states the
policy one step down, where the mistake is still representable, in the shape
this package's other specs use for a rule whose counter has no inhabitant at
the type: the choice of *which held token* one outbound call spends. -/

/-- **What a party holds when it makes an outbound call**: a token it may spend
— its own, minted for the upstream — and the token a caller just handed it. -/
inductive Held where
  /-- Its own: configuration, or a token minted for the upstream. -/
  | minted (u : Upstream)
  /-- The `Authorization: Bearer` field of the request it is serving. -/
  | received (t : AuthHeaders.Authorization.BearerToken)

/-- **The token (if any) to spend**: only a minted one. -/
def Held.upstream? : Held → Option Upstream
  | .minted u => some u
  | .received _ => none

/-- **The property**: whichever token one outbound call spends, it was one this
party minted. -/
def SpendsMinted (choose : Held → Option Held) : Prop :=
  ∀ h h', choose h = some h' → ∃ u, h' = .minted u

/-- **The reference chooser**: the minted token, and nothing for a received
one — `Held.upstream?` as a choice of `Held` (which is what a presenter of an
`Upstream` selects; there is no other chooser in this package). -/
def spendMinted (h : Held) : Option Held := (h.upstream?).map Held.minted

theorem spendMinted_minted : SpendsMinted spendMinted := by
  intro h h' hh
  cases h with
  | minted u =>
    have hm : Held.minted u = h' := by simpa [spendMinted, Held.upstream?] using hh
    exact ⟨u, hm.symm⟩
  | received t => exact absurd hh (by simp [spendMinted, Held.upstream?])

/-- **The plausible wrong chooser, and the code the tree wrote before `Upstream`
existed**: present whatever token is in hand, the caller's included. It is the
identity, and the one thing it gets wrong is the only thing the rule is about. -/
def forwardInbound (h : Held) : Option Held := some h

/-- A token for the counterexample: a literal, and nothing secret. -/
private def sampleToken : AuthHeaders.Authorization.BearerToken := ⟨"abcDEF_123-", by decide⟩

/-- **`Formality.Spec`: the bearer an outbound call spends is one this party
minted.** Impl `spendMinted`, i.e. `Held.upstream?`: the selection any code
presenting an `Upstream` makes, there being no other chooser in this package.
Counter `forwardInbound` — "forward the inbound bearer" —
refuted in the kernel, because a received token is not a minted one.

At the credential the counter has no inhabitant at all (`Material.bearer` takes
an `Upstream`), which is why the Spec is stated at the choice. -/
def noPassthroughSpec : Formality.Spec (Held → Option Held) where
  prop := SpendsMinted
  impl := spendMinted
  satisfies := spendMinted_minted
  counter := forwardInbound
  rejects := by
    intro hspec
    obtain ⟨u, hu⟩ := hspec (.received sampleToken) (.received sampleToken) rfl
    cases hu

