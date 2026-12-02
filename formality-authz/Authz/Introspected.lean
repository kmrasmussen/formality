-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Prog
public import Oauth.Rfc.Rfc7662.Core
import Std.Data.String.ToNat

public section
@[expose] section

/-!
# `Authz.Introspected` — the PEP when the grant row lives at the authorization server

`Authz.run` reads the grant row a verified token names in the SAME transaction
as the ledger (F6(b)). That needs the resource server to share the AS's
database. When it does not, the RS asks the AS (RFC 7662 introspection, signed
per RFC 9701: `Oauth.Introspection`), and the AS answers from its grant table.
This module is the RS side: the grant an answer describes, the runner over it,
the stated assumption about the AS, and the revocation bound that replaces
"revocation is seen by the next transaction".

## Two producers, one shape

| | local (`Loaded`) | introspection (this module) |
|---|---|---|
| evidence | `VerifiedAccess` + the row, in the PEP's transaction | `IntrospectedAccess` (an answer the AS signed for THIS RS) |
| the grant | `loadGrant s x v.claims` | `grantOf i.claims` |
| scopes | the row's (`Loaded.scopes_row`) | the ANSWER's (`grantOf_scopes`) — never the token's (`scopeSourceSpec`) |
| revocation | seen by the next transaction (`run_revoked`) | seen within the window `w` (`revocation_delay_lt_window`) |
| the assumption | `Faithful` (SQLite answers like the model) | `AsTruthful` (the AS answered from its table) + `FaithfulFor` for the RS's own ledger |
| the runner | `run v s` | `runIntrospected w i now hf d` |

`Granted x` is the shape downstream code reads: the grant, who it is about,
which client presents it, and a `source` proof that it came from one of the two
producers. It is what an MCP server's delegated-authority certificate is minted
from (`Authority.mint?`); neither producer can be bypassed, because `Granted.Source`
has only the two constructors and each demands its certificate.

Both runners are `runUnder g ctx d (body g)` once the grant is known
(`run_loaded`, `runIntrospected_eq`), so K1's per-app theorems hold for both
with the same proofs: `runIntrospected_trace` and `runIntrospected_admitted` for
EVERY application (as `run_trace`, `run_admitted`), and for the first
application `runIntrospected_sound` (as `run_sound`, via `runUnder_sound`; in
`Authz.Pep.Introspected`, with that application's other theorems).

Generic over the application (K1, `Authz.App`): the answer's details decode
through the app's own `DetailsDecoder` — its registry's
`Rar.Registry.introspectionDecoder`; the first application's is
`Authz.detailsDecoder`. Nothing in this module knows an application
(`Authz.Core`'s `#forbid_imports`).

## The stated assumption

`AsTruthful hist i`: at some instant no earlier than `i.askedAt`, the AS's
grant table held an ACTIVE row for this resource agreeing with the answer on
every field. This is the "AS answered truthfully about its own grant table"
assumption, and it is not an `axiom`: a Lean axiom would have to assert it of
every answer unconditionally, which is false of a compromised key and
unfalsifiable otherwise. It is a named hypothesis, like `Faithful`, so every
theorem resting on it says so in its statement. Its two halves:

* **proved** on the AS side: `OauthAs.introspect_truthful` — whenever the AS's
  decision answers active, `Truthful` holds of the table it read;
* **assumed**: that the signed body the RS verified is that decision's output —
  the AS key signs only `introspect`'s answers (as `VerifiedAccess` assumes it
  signs only minted tokens), and the answer was computed after the request was
  sent (causality).

## The window

A revocation the AS commits after it answered is invisible to the RS until it
asks again. `Fresh w i now` bounds how long an answer may be acted on; the
runner REQUIRES its proof, so no caller — and no future cache — can act on an
answer older than `w`. `revocation_delay_lt_window`: under `AsTruthful`, the RS
acts on a grant less than `w` seconds after its revocation. `AnswerWindow` caps `w`
at 60 s by a proof field; there is no default.
-/

namespace Authz

open Oauth.AccessToken Oauth.Introspection Effects

/-! ## The grant an answer describes -/

section
variable {D : Type}

/-- **The grant an answer describes.** Every field is the answer's — in
particular the scopes and details are the AS's row as it answered, never the
token's claims. `sub` must be a canonical decimal account id (`"01"` is
refused, so two spellings cannot name one tenant), and `grant_id` a
`GrantId` (below `2^53`): a larger one is refused, never reduced
(`grantOf_refuses_large_grant`). -/
def grantOf (c : ActiveClaims (List D)) : Except GrantRefusal (Grant D) :=
  match c.sub.wire.toNat? with
  | some t =>
    if hb : t < tenantBound then
      if tenantSubject t = c.sub then
        if hg : c.grantId < Formality.idBound then
          .ok { id := ⟨c.grantId, hg⟩, tenant := t, tenant_lt := hb, grantor := ⟨c.grantor.1, c.grantor.2⟩,
                client := c.clientId, details := c.authorizationDetails, scopes := c.scope }
        else .error .mismatch
      else .error .mismatch
    else .error .mismatch
  | none => .error .mismatch

/-- **Regression theorem.** An answer yields a grant only for an
account number below `2^63`: `sub = 2^64+5` used to yield tenant `2^64+5`, which
the SQLite binding's `Int64.ofNat` read as tenant 5. (It is also `g.tenant_lt`;
stated here so the guarantee is named where `grantOf` is.) -/
theorem grantOf_ok_tenant_lt {c : ActiveClaims (List D)} {g : Grant D} (_ : grantOf c = .ok g) :
    g.tenant < 2 ^ 63 := g.tenant_lt

theorem grantOf_ok {c : ActiveClaims (List D)} {g : Grant D} (h : grantOf c = .ok g) :
    g.id.val = c.grantId ∧ tenantSubject g.tenant = c.sub ∧ g.client = c.clientId ∧
      g.details = c.authorizationDetails ∧ g.scopes = c.scope ∧
      g.grantor = ⟨c.grantor.1, c.grantor.2⟩ := by
  unfold grantOf at h
  split at h
  · rename_i t _
    split at h
    · split at h
      · rename_i hs
        split at h
        · cases h; exact ⟨rfl, hs, rfl, rfl, rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Regression theorem** (v0.6.3): an answer whose `grant_id` is at or above
`2^53` yields no grant. Before, `grantOf` took it as an unbounded `Nat`, which
the SQLite ledger SELECT bound through `Int64.ofNat` — `2^64 + 1` read grant
`1`'s ledger. -/
theorem grantOf_refuses_large_grant {c : ActiveClaims (List D)} (hn : Formality.idBound ≤ c.grantId) :
    ∀ g, grantOf c ≠ .ok g := by
  intro g h
  have := (grantOf_ok h).1 ▸ g.id.isLt
  omega

/-- **The refusal**: a canonical account id at or above `2^63` is refused, not
truncated. -/
theorem grantOf_refuses_large (c : ActiveClaims (List D)) (n : Nat) (h : c.sub = tenantSubject n)
    (hn : tenantBound ≤ n) : grantOf c = .error .mismatch := by
  simp [grantOf, h, tenantSubject, Oauth.Subject.wire_ofNoColon, Nat.toNat?_repr, Nat.not_lt.mpr hn]

/-- The scopes the PEP decides on are the answer's. -/
theorem grantOf_scopes {c : ActiveClaims (List D)} {g : Grant D} (h : grantOf c = .ok g) :
    g.scopes = c.scope :=
  (grantOf_ok h).2.2.2.2.1

/-- An answer whose `sub` is a tenant's canonical id describes that tenant. -/
theorem grantOf_of_tenant (c : ActiveClaims (List D)) (t : Nat) (hb : t < tenantBound) (h : c.sub = tenantSubject t)
    (hg : c.grantId < Formality.idBound) :
    grantOf c = .ok { id := ⟨c.grantId, hg⟩, tenant := t, tenant_lt := hb, grantor := ⟨c.grantor.1, c.grantor.2⟩,
                      client := c.clientId, details := c.authorizationDetails, scopes := c.scope } := by
  -- `Nat.toNat?_repr`: the canonical spelling parses back (simp lemma).
  simp [grantOf, h, tenantSubject, Oauth.Subject.wire_ofNoColon, Nat.toNat?_repr, hb, hg]

/-! ## The stated assumption -/

/-- **What a truthful answer means**: the AS's grant table holds an ACTIVE row
for resource `x.resource` that agrees with the answer on grant id, tenant,
client, details and scopes. `OauthAs.introspect_truthful` proves the AS's
decision establishes exactly this of the table it read.

The answer's `grant_id` is the GRANT's id (the ledger key, stable across
re-consent, D3), not the row's: the row is the one the token names, which the
answer does not repeat. So the row is "some row of the table", not a lookup by
the answer's id. -/
def Truthful (t : GrantTable D) (x : Expected) (c : ActiveClaims (List D)) : Prop :=
  ∃ row ∈ t, row.status = .active ∧ row.resource = x.resource.toString ∧
    row.grant.id.val = c.grantId ∧ tenantSubject row.grant.tenant = c.sub ∧
    row.grant.client = c.clientId ∧ row.grant.details = c.authorizationDetails ∧
    row.grant.scopes = c.scope ∧ row.grant.grantor = ⟨c.grantor.1, c.grantor.2⟩

/-- A truthful answer's grant IS the AS's row. -/
theorem truthful_grantOf {t : GrantTable D} {x : Expected} {c : ActiveClaims (List D)}
    (h : Truthful t x c) :
    ∃ row ∈ t, row.status = .active ∧ row.resource = x.resource.toString ∧
      grantOf c = .ok row.grant := by
  obtain ⟨row, hrow, hact, hres, hid, hten, hcl, hdet, hsc, hgr⟩ := h
  refine ⟨row, hrow, hact, hres, ?_⟩
  have hg : c.grantId < Formality.idBound := hid ▸ row.grant.id.isLt
  rw [grantOf_of_tenant c row.grant.tenant row.grant.tenant_lt hten.symm hg]
  have hid' : (⟨c.grantId, hg⟩ : GrantId) = row.grant.id := Formality.BoundedId.ext hid.symm
  rw [hid', ← hcl, ← hdet, ← hsc, ← hgr]

/-- The AS's grant table over time (the RS's clock; `ClockMonotone`). -/
abbrev AsHistory (D : Type) := Nat → GrantTable D

variable {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List D)}

/-- **The stated assumption: the AS answered truthfully about its own grant
table**, at an instant no earlier than when the RS asked. Not provable here:
it is about another process, a signing key and the network. -/
def AsTruthful (hist : AsHistory D) (i : IntrospectedAccess jwks r dec) : Prop :=
  ∃ t, i.askedAt ≤ t ∧ Truthful (hist t) r.expected i.claims

/-- Revocation is a status change that is never undone (F12): from `tr` on,
every row of grant `gid` is revoked. -/
def RevokedFrom (hist : AsHistory D) (gid tr : Nat) : Prop :=
  ∀ t, tr ≤ t → ∀ row ∈ hist t, row.grant.id.val = gid → row.status = .revoked

/-! ## The window (`Oauth.Introspection.AnswerWindow`, `Fresh`) -/

/-- **Revocation is seen within the window.** If the AS answered truthfully
and the grant was revoked at `tr`, then any instant at which the RS may act on
the answer is less than `w` seconds after `tr`. -/
theorem revocation_delay_lt_window (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hf : Fresh w i now) (hist : AsHistory D) (hT : AsTruthful hist i)
    (tr : Nat) (hr : RevokedFrom hist i.claims.grantId tr) : now < tr + w.seconds := by
  obtain ⟨t, hle, row, hrow, hact, _, hid, _⟩ := hT
  have htr : t < tr := by
    apply Nat.lt_of_not_le
    intro h
    have := hr t h row hrow hid
    rw [hact] at this; cases this
  have := hf.within.1
  omega

end

/-! ### Scopes come from the answer, with teeth -/

/-- A grant builder, as an implementation: the token's own `scope` claim (if
the RS decoded the JWT) and the AS's answer, to a grant. -/
abbrev Builder := Oauth.ScopeSet → ActiveClaims (List Unit) → Except GrantRefusal (Grant Unit)

/-- **The property**: the grant's scopes are the answer's, whatever the token
claims. -/
def ScopesFromAnswer (b : Builder) : Prop :=
  ∀ tokenScope c g, b tokenScope c = .ok g → g.scopes = c.scope

theorem grantOf_scopesFromAnswer : ScopesFromAnswer (fun _ c => grantOf c) :=
  fun _ _ _ h => grantOf_scopes h

/-- The builder that asks the AS whether the token is active and then reads
the scopes off the token — the self-contained-JWT habit, half kept. A token
minted with a scope its grant has since lost would keep it until `exp`. -/
def scopesFromToken : Builder := fun ts c => (grantOf c).map fun g => { g with scopes := ts }

private def adminOnly : Oauth.ScopeSet := ⟨[⟨"admin", by decide⟩], by decide⟩

private def scopelessAnswer : ActiveClaims (List Unit) :=
  ⟨Oauth.AccessToken.sampleIssuer, tenantSubject 1, [.ofWire "https://rs.example/mcp"], Oauth.ClientId.ofWire "c",
   0, 1000, ∅, 7, [], ("https://op.example", "alice"), none, none, none⟩

/-- **Taking the scopes from the token, with teeth.** -/
def scopeSourceSpec : Formality.Spec Builder where
  prop := ScopesFromAnswer
  impl := fun _ c => grantOf c
  satisfies := grantOf_scopesFromAnswer
  counter := scopesFromToken
  rejects := by
    intro h
    have hg := grantOf_of_tenant scopelessAnswer 1 (by decide) rfl (by decide)
    have := h adminOnly scopelessAnswer _ (by simp only [scopesFromToken, hg]; rfl)
    exact absurd (congrArg (fun s : Oauth.ScopeSet => s.toList.length) this) (by decide)

/-! ### The tenant is bounded, with teeth -/

/-- What a builder reads as the tenant of an answer. -/
abbrev TenantReader := ActiveClaims (List Unit) → Except GrantRefusal Nat

/-- **The property**: an answer whose `sub` is the canonical id of an account
number `≥ 2^63` is refused, not read. -/
def RefusesLargeTenant (b : TenantReader) : Prop :=
  ∀ c n, c.sub = tenantSubject n → tenantBound ≤ n → ∃ e, b c = .error e

/-- The reader before the fix: any canonical decimal numeral, however large. -/
def unboundedTenant : TenantReader := fun c =>
  match c.sub.wire.toNat? with
  | some t => if tenantSubject t = c.sub then .ok t else .error .mismatch
  | none => .error .mismatch

/-- An answer whose `sub` is `2^64 + 5`: `Int64.ofNat` reads it as tenant 5. -/
private def wrappingAnswer : ActiveClaims (List Unit) :=
  ⟨Oauth.AccessToken.sampleIssuer, tenantSubject (2 ^ 64 + 5), [.ofWire "https://rs.example/mcp"],
   Oauth.ClientId.ofWire "c", 0, 1000, ∅, 7, [], ("https://op.example", "alice"), none, none, none⟩

/-- **A tenant that fits 63 bits, with teeth.** The counter is today's
unbounded `grantOf`. -/
def tenantBoundSpec : Formality.Spec TenantReader where
  prop := RefusesLargeTenant
  impl := fun c => (grantOf c).map (·.tenant)
  satisfies := fun c n h hn => ⟨.mismatch, by show Except.map _ (grantOf c) = _; rw [grantOf_refuses_large c n h hn]; rfl⟩
  counter := unboundedTenant
  rejects := by
    intro h
    obtain ⟨e, he⟩ := h wrappingAnswer (2 ^ 64 + 5) rfl (by decide)
    have : unboundedTenant wrappingAnswer = .ok (2 ^ 64 + 5) := by
      simp [unboundedTenant, wrappingAnswer, tenantSubject, Oauth.Subject.wire_ofNoColon, Nat.toNat?_repr]
    rw [this] at he; cases he

/-! ## The runner — for every application -/

section Run
variable {A : App} {ε : Footprint A.Kind} {α : Type} {jwks : Jose.JwkSet} {r : RsIdentity}
  {dec : DetailsDecoder (List A.Detail)}

/-- **The PEP under an introspected grant.** Takes the certificate, the
window, the decision instant and the PROOF that the answer is fresh at that
instant — there is no way to call it with a stale answer. The grant is
`grantOf i.claims`; the tables are the RS's own, and the context's resource
server is the one the answer was checked for. Then K1's `runUnder`: the
footprint pre-check and the PEP, exactly as `run`. -/
def runIntrospected (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (_hf : Fresh w i now) (d : A.Data) (body : Body A ε α) : Outcome A α :=
  match grantOf i.claims with
  | .error e => ⟨.error (.grant e), []⟩
  | .ok g => runUnder g (ctxOf r.expected now) d (body g)

theorem runIntrospected_eq (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hf : Fresh w i now) (d : A.Data) (body : Body A ε α) {g : Grant A.Detail}
    (hg : grantOf i.claims = .ok g) :
    runIntrospected w i now hf d body = runUnder g (ctxOf r.expected now) d (body g) := by
  simp [runIntrospected, hg]

/-- **All or nothing**: a refused run writes nothing. -/
theorem runIntrospected_error_written (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hf : Fresh w i now) (d : A.Data) (body : Body A ε α) {e : Refusal A.Req}
    (h : (runIntrospected w i now hf d body).result = .error e) :
    (runIntrospected w i now hf d body).written = [] := by
  revert h
  unfold runIntrospected
  split
  · intro _; rfl
  · unfold runUnder
    split
    · unfold outcomeOf
      split
      · intro h; cases h
      · intro _; rfl
    · intro _; rfl

/-- **The end-to-end statement under introspection, for every application**
(as `run_trace`): nothing is written, or the ANSWER's grant held the
operation's whole footprint and the writes are a trace of permitted calls. -/
theorem runIntrospected_trace (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hf : Fresh w i now) (d : A.Data) (body : Body A ε α) :
    (runIntrospected w i now hf d body).written = [] ∨
      ∃ g, grantOf i.claims = .ok g ∧ (missing g ε).toList = [] ∧
        Trace g (ctxOf r.expected now) ε d (runIntrospected w i now hf d body).written := by
  unfold runIntrospected
  split
  · exact .inl rfl
  · rename_i g hg
    unfold runUnder
    split
    · rename_i hm
      unfold outcomeOf
      split
      · rename_i a ws h
        exact .inr ⟨g, hg, hm, interp_trace g _ (body g) d a ws h⟩
      · exact .inl rfl
    · exact .inl rfl

/-- **Every write is something the answer's grantor may do** — the identity
the AS's row records as having consented — for every application, whatever
policy it chose (as `run_admitted`). -/
theorem runIntrospected_admitted (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hf : Fresh w i now) (d : A.Data) (body : Body A ε α) :
    ∀ wr ∈ (runIntrospected w i now hf d body).written, ∃ g, grantOf i.claims = .ok g ∧
      ∀ res ∈ A.policy.touches wr, ∃ pre ws₁, wr ∈ ws₁ ∧
        A.policy.May g.grantor res.1 res.2 (A.applyAll d pre) (A.applyAll (A.applyAll d pre) ws₁) := by
  intro wr hw
  rcases runIntrospected_trace w i now hf d body with h | ⟨g, hg, _, t⟩
  · rw [h] at hw; cases hw
  · refine ⟨g, hg, fun res hr => ?_⟩
    obtain ⟨pre, ws₁, _, _, _, ⟨_, _, ho⟩, hw₁⟩ := t.mem wr hw
    exact ⟨pre, ws₁, hw₁, ho wr hw₁ res hr⟩

/-- An answer for another resource is never acted on: every certificate names
this resource (`IntrospectedAccess.audience`), and the runner's context is
this resource. -/
theorem runIntrospected_audience (i : IntrospectedAccess jwks r dec) :
    Oauth.Audience.ofResource r.expected.resource ∈ i.claims.aud := i.audience

end Run


/-! ## One shape for both producers -/

/-- How a `Granted` was established. Two constructors, each demanding its
certificate: there is no third way in. -/
inductive Granted.Source {D : Type} (dec : DetailsDecoder (List D)) (x : Expected) :
    Grant D → Oauth.Subject → Oauth.ClientId → Prop where
  /-- The row, read from the table the PEP's transaction sees (K1's `Loaded`). -/
  | loaded {jwks : Jose.JwkSet} (v : VerifiedAccess jwks x) (t : GrantTable D) (l : Loaded v t) :
      Granted.Source dec x l.grant v.claims.sub v.claims.clientId
  /-- The AS's signed answer, checked for THIS resource. -/
  | introspected {jwks : Jose.JwkSet} {r : RsIdentity} (i : IntrospectedAccess jwks r dec)
      (hx : r.expected = x) (g : Grant D) (hg : grantOf i.claims = .ok g) :
      Granted.Source dec x g i.claims.sub i.claims.clientId

/-- **The authority a request acts under, whichever way it was established.**
The shape `McpDelegation.Authority` is minted from (`Authority.mint?`). -/
structure Granted {D : Type} (dec : DetailsDecoder (List D)) (x : Expected) where
  grant : Grant D
  /-- Who the token is about. -/
  sub : Oauth.Subject
  /-- The client presenting the token. -/
  tokenClient : Oauth.ClientId
  source : Granted.Source dec x grant sub tokenClient

namespace Granted

variable {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}

def ofLoaded {jwks : Jose.JwkSet} {v : VerifiedAccess jwks x} {t : GrantTable D} (l : Loaded v t) :
    Granted dec x :=
  ⟨l.grant, v.claims.sub, v.claims.clientId, .loaded v t l⟩

def ofIntrospected? {jwks : Jose.JwkSet} {r : RsIdentity} (i : IntrospectedAccess jwks r dec)
    (hx : r.expected = x) : Except GrantRefusal (Granted dec x) :=
  match h : grantOf i.claims with
  | .ok g => .ok ⟨g, i.claims.sub, i.claims.clientId, .introspected i hx g h⟩
  | .error e => .error e

/-- The account the grant was issued on is the one the token is about — for
both producers. -/
theorem tenant (a : Granted dec x) : tenantSubject a.grant.tenant = a.sub := by
  obtain ⟨g, sub, tc, src⟩ := a
  cases src with
  | loaded v t l => exact l.tenant
  | introspected i hx g hg => exact (grantOf_ok hg).2.1

/-- **Who consented is what the AS recorded** — for both producers: the
active row's `grantor` (local), or the signed answer's `grantor_iss` /
`grantor_sub` (introspection), which `AsTruthful` says is the row's. Never
anything the access token itself says. -/
theorem grantor_recorded (a : Granted dec x) :
    (∃ (jwks : Jose.JwkSet) (v : VerifiedAccess jwks x) (t : GrantTable D) (row : GrantRow D),
        t.grant? v.claims.grantId = some row ∧ row.status = .active ∧ a.grant.grantor = row.grant.grantor) ∨
    (∃ (jwks : Jose.JwkSet) (r : RsIdentity) (i : IntrospectedAccess jwks r dec),
        a.grant.grantor = ⟨i.claims.grantor.1, i.claims.grantor.2⟩) := by
  obtain ⟨g, sub, tc, src⟩ := a
  cases src with
  | loaded v t l =>
    obtain ⟨row, hrow, hact, hg⟩ := l.grantor_row
    exact .inl ⟨_, v, t, row, hrow, hact, hg⟩
  | introspected i hx g hg => exact .inr ⟨_, _, i, (grantOf_ok hg).2.2.2.2.2⟩

/-- The grant was issued to the client presenting the token — for both. -/
theorem client (a : Granted dec x) : a.grant.client = a.tokenClient := by
  obtain ⟨g, sub, tc, src⟩ := a
  cases src with
  | loaded v t l => exact l.client
  | introspected i hx g hg => exact (grantOf_ok hg).2.2.1

end Granted

end Authz
