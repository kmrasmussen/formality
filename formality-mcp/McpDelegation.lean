-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Spec
public import Authz.Introspected
public import Authz.Delegation

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpDelegation` — what "an agent acts on the owner's behalf" must mean

The CONTRACT for delegated write soundness in every MCP app, and the
CERTIFICATE an agent's authority is carried in.

**Not expert-reviewed.** This is security-relevant code written and checked
by the project's own discipline (kernel-checked theorems, `Formality.Spec`s,
attack tests that the removing mutation makes succeed); no outside security
review has read it.

## Two layers

* **`View`** — what an authority SAYS: who granted, to which client, which
  client presents the token, which scopes. Plain data. The executor reads only
  this, and the two properties (`Sound`, `Complete`) are stated for EVERY view,
  so their teeth can be proved on a toy app without a signed token.
* **`Authority dec x`** — an authority a request ACTUALLY HOLDS: a private
  constructor, one mint (`Authority.mint?`, `#mints`-pinned in
  `test/McpGuards.lean`), and its view computed from the evidence it was minted
  from — never stored beside it, so the two cannot disagree. The framework runs
  an executor under a certificate only (`Authority.run`), and every property
  of a view an executor is `Sound` for becomes a property of the evidence
  (`sound_certified`).

## Where an authority comes from

Three pieces of evidence, each a certificate of its own layer:

| piece | type | its layer |
|---|---|---|
| the verified access token | `Oauth.AccessToken.VerifiedAccess jwks x` (RFC 9068), or the AS's signed introspection answer `IntrospectedAccess` (RFC 7662 + RFC 9701) | formality-oauth |
| the generalised grant | the ACTIVE row the token's `grant_id` names (`Authz.loadGrant`), or the answer's grant (`Authz.grantOf`) | formality-authz |
| the client identity | `Oauth.ClientId`: the token's `client_id`, which must equal the grant's `client` | formality-oauth |

`Authz.Granted` already joins the three (`Loaded` / `grantOf`); `Authority`
is the MCP-side certificate over it. Its view:

| `View` field | from | the rule | kind |
|---|---|---|---|
| `grantor` | the grant row's recorded consenting identity — never the token's `sub`, which is the AS account | `Authority.backed` | correctness: the policy is asked about who consented |
| `grantClient` | the grant's `client` | `Authority.client_bound`: equal to `tokenClient` | strengthening (K1 row agreement, below): RFC 9068 §2.2 defines `client_id` but asks no resource server to compare it with a grant row |
| `tokenClient` | the token's `client_id` (RFC 9068 §2.2) | — | — |
| `scopes` | the grant's scopes; equal to the token's `scope` (local, `Authz.loadGrant` refuses a mismatch) or the answer's (introspection) | `Authority.backed`, `viewSpec`, `narrowedSpec` | correctness: RFC 9068 §5 (the RS's authorization decision), RFC 6749 §3.3 |
| (audience) | the token names THIS resource; the grant row is THIS resource's | `Authority.backed` | correctness: RFC 8707 §2, RFC 9068 §4, MCP 2026-07-28 authorization §token-audience-binding |
| (delegation) | an exchanged or refreshed token's row is below every row of its lineage | `mint?_never_widens` | correctness for refresh (RFC 6749 §6: "MUST NOT include any scope not originally granted"); a declared strengthening for exchange, where RFC 8693 leaves it to AS policy (accepted 2026-10-17). The table invariant is `Authz.GrantTable.Attenuated`, kept by `Authz.exchange_attenuated` |

**Declared strengthening: the token must agree with its grant row.** RFC 9068 lets a resource server decide on
the token's own `scope` claim; MCP 2026-07-28 says only that a server checks
the audience and "MUST account for scope hierarchies". Here the authority's
scopes are the GRANT's, and a token whose claim differs from its row is not an
authority at all (`Authz.loadGrant`'s equality, `Authz.scopeAgreementSpec`).
What the standards permit: acting on the claim. What we do: act on the row, and
require the claim to agree. The attack it blocks: a token minted before a
narrowing (or a re-consent) keeps its wider claim until `exp`. Accepted
2026-10-18 with the generalised grant; restated here because the authority now
carries it. The same agreement covers the client (a token naming
another client's grant row is refused, not acted on as that client's grant),
the account and the resource.

## What the certificate does NOT say — the honest wall

* **Which grant TABLE.** A local authority's grantor is the recorded grantor of
  the table it was minted from; nothing in a type says that table is the
  deployment's database. `grantor_is_the_tables` proves the limit: for every
  verified token there is a table under which it mints an authority with ANY
  grantor. What closes it is the caller, not the type: the real executor
  must mint the authority inside its own transaction, from the
  store it writes (`Authz.run` reads `s.grants`), so the table and the store
  are one (relative to `Authz.Sql`'s `Faithful`). For introspection the table
  is the AS's, and the assumption is `Authz.AsTruthful`.
* **Who presents the token.** `tokenClient` is the client the token was ISSUED
  to. For a bearer token anyone holding it presents it (RFC 6750 §5.2); only a
  sender-constrained token (RFC 9449 DPoP, `cnf.jkt`) ties the presenter to a
  key, and that check is the admission's (formality-oauth-rs's `Oauth.ResourceServer.DPoP`), not
  evidence this certificate carries. Open question: is a sender-constrained
  token's presenter binding the admission's alone, or the certificate's too?
* **When.** The token was verified at `VerifiedAccess.verifiedAt`; the
  certificate does not say that is NOW. The request's `RequestTime` is the
  dispatcher's; binding the two is the route's.

## What is abstract — supplied by an APP, carrying no laws

* `R`, `V`: the app's resources and their values. The store is `R → V`, so
  "what changed" is computed here (`s' r ≠ s r`), never reported by the app.
* `App.owner`: who owns a resource, read from the store — the instance of
  `Formality.Ownership.owners`, with `none` for an unowned one.
* `App.need`, `App.order`: the scope writing a resource needs, and the app's
  scope hierarchy (`Authz.ScopeOrder`; `Held` is THE relation every scope
  decision in the stack uses — the PEP's, the listing's, this contract's).
* `AppTool`: a tool's PLAN — the writes the request asks for. A pure function:
  a tool has no effects of its own (the `McpAuthz.AuthorizedTool` design).

## The two properties, and why both

* `Sound`: every resource the call changed is owned by the grantor, the grant
  was issued to the client the token names, the grant holds the scope the
  write needs, and the new value is one the request asked for.
* `Complete`: when all of that holds, the call does exactly what was asked.

| counter | what it gets wrong | rejected by |
|---|---|---|
| `skipOwner` | checks scope and client, not that the grantor owns the resource | `Sound` |
| `skipClient` | does not check the grant was issued to this client | `Sound` (and, under a certificate, it cannot err: `skipClient_harmless`) |
| `overreach` | does what was asked and also touches another owned resource | `Sound` |
| `refuseAll` | never writes | `Complete` |

## Steps

1. The statement, its teeth, a reference executor. **Done.**
2. `Authority` is the certificate minted only from a verified token, the
   generalised grant and the client identity. **Done here.**
3. The real executor (`McpAuthz`'s PEP over the generalised grant) is proved
   `Sound ∧ Complete`, minting the authority from its own store.
4. Lifted onto the dispatcher's output with `Mcp.serve_toolsCall`.
5. Instantiated by a deployment and a second app.

TheoDD-comment-required: not provable yet in full — steps 3–4 need the real
executor bound to its store; the certificate, its facts and their teeth are
proved here, and the table gap is a theorem (`grantor_is_the_tables`), not a
silence.
-/

namespace McpDelegation

open Authz Oauth.AccessToken Oauth.Introspection

/-- An OIDC principal: a subject at an issuer. THE identity type of the stack
(`Formality.Ownership.Ident`), no longer mirrored here. -/
abbrev Ident := Formality.Ownership.Ident

/-! ## The contract, over views -/

/-- **What an authority says.** Plain data, and NOT authority: anyone can
build one. The only views the framework acts under are `Authority.view` of a
certificate (`Authority.run`); executors are stated over every view so that
their properties are proved once and their teeth on a toy. -/
structure View where
  /-- Who approved the grant the token was minted from. -/
  grantor : Ident
  /-- The client the grant was issued to. -/
  grantClient : Oauth.ClientId
  /-- The client the token was issued to (its `client_id`). For a bearer
  token, not proof of who presents it — see the module doc. -/
  tokenClient : Oauth.ClientId
  /-- What the grant holds. -/
  scopes : Oauth.ScopeSet
  deriving DecidableEq

/-- A tool as an app defines it: what it asks to write. It declares no scope:
what a write needs is declared once per effect (`App.need`), never per tool,
so there is no tool flag to forget (the grant's `Authz.Effect.need`). -/
structure AppTool (R V : Type) where
  In : Type
  plan : In → List (R × V)

/-- What an app supplies. -/
structure App (R V : Type) where
  /-- Who owns a resource, read from the current store; `none` if nobody. -/
  owner : (R → V) → R → Option Ident
  /-- The scope writing a resource needs — declared per effect, not per tool. -/
  need : R → Oauth.ScopeToken
  /-- The app's scope hierarchy (MCP 2026-07-28: servers "MUST account for
  scope hierarchies"); `Authz.ScopeOrder.flat` is plain membership. -/
  order : ScopeOrder

/-- How the framework runs one tool call under an authority's view. -/
def Executor (R V : Type) : Type 1 :=
  App R V → View → (t : AppTool R V) → t.In → StateM (R → V) Unit

variable {R V : Type}

/-- Point update of a store. -/
def setAt [DecidableEq R] (s : R → V) (r : R) (v : V) : R → V :=
  fun x => if x = r then v else s x

/-- Apply a plan's writes in order. -/
def applyAll [DecidableEq R] (s : R → V) : List (R × V) → (R → V)
  | [] => s
  | (r, v) :: ws => applyAll (setAt s r v) ws

/-- The store after running `ex` from `s`. -/
def after (ex : Executor R V) (app : App R V) (a : View)
    (t : AppTool R V) (i : t.In) (s : R → V) : R → V :=
  ((ex app a t i).run s).2

/-- **Soundness.** Whatever changed is owned by the grantor, the grant was
issued to the client the token names, it holds the scope the write needs, and
the new value was asked for. Ownership is read in the store BEFORE the call. -/
def Sound (ex : Executor R V) : Prop :=
  ∀ (app : App R V) (a : View) (t : AppTool R V) (i : t.In) (s : R → V) (r : R),
    after ex app a t i s r ≠ s r →
      app.owner s r = some a.grantor ∧ a.grantClient = a.tokenClient ∧
      app.order.Held a.scopes (app.need r) ∧ (r, after ex app a t i s r) ∈ t.plan i

/-- **Completeness.** When the grantor owns everything the plan writes, the
grant is this client's, and it holds the scopes, the call does exactly what
was asked. -/
def Complete [DecidableEq R] (ex : Executor R V) : Prop :=
  ∀ (app : App R V) (a : View) (t : AppTool R V) (i : t.In) (s : R → V),
    (∀ w ∈ t.plan i, app.owner s w.1 = some a.grantor ∧ app.order.Held a.scopes (app.need w.1)) →
    a.grantClient = a.tokenClient →
    after ex app a t i s = applyAll s (t.plan i)

/-! ## The reference executor -/

/-- Every check, decided. -/
def permits (app : App R V) (a : View) (t : AppTool R V) (i : t.In) (s : R → V) : Bool :=
  (t.plan i).all (fun w => decide (app.owner s w.1 = some a.grantor) &&
      decide (app.order.Held a.scopes (app.need w.1))) &&
    decide (a.grantClient = a.tokenClient)

/-- Check, then apply the plan — or change nothing. -/
def guarded [DecidableEq R] : Executor R V :=
  fun app a t i => modify fun s => if permits app a t i s then applyAll s (t.plan i) else s

/-- A resource `applyAll` changed was written by the plan, with its final value. -/
theorem applyAll_changed [DecidableEq R] (s : R → V) (ws : List (R × V)) (r : R)
    (h : applyAll s ws r ≠ s r) : (r, applyAll s ws r) ∈ ws := by
  induction ws generalizing s with
  | nil => exact absurd rfl h
  | cons w ws ih =>
    obtain ⟨r', v⟩ := w
    simp only [applyAll] at h ⊢
    by_cases hr : applyAll (setAt s r' v) ws r = setAt s r' v r
    · -- unchanged by the tail: the head wrote it
      rw [hr] at h ⊢
      unfold setAt at h ⊢
      by_cases hx : r = r'
      · subst hx; simp
      · simp [hx] at h
    · exact List.mem_cons_of_mem _ (ih _ hr)

/-- What `guarded` does to a store, as an equation. -/
theorem after_guarded [DecidableEq R] (app : App R V) (a : View) (t : AppTool R V) (i : t.In)
    (s : R → V) :
    after guarded app a t i s = if permits app a t i s then applyAll s (t.plan i) else s := rfl

theorem guarded_sound [DecidableEq R] : Sound (guarded (R := R) (V := V)) := by
  intro app a t i s r h
  rw [after_guarded] at h ⊢
  by_cases hp : permits app a t i s = true
  · rw [ite_eq_left hp] at h ⊢
    have hmem := applyAll_changed s (t.plan i) r h
    simp only [permits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hall, hclient⟩ := hp
    exact ⟨(hall _ hmem).1, hclient, (hall _ hmem).2, hmem⟩
  · rw [ite_eq_right hp] at h
    exact absurd rfl h

theorem guarded_complete [DecidableEq R] : Complete (guarded (R := R) (V := V)) := by
  intro app a t i s hall hclient
  have hp : permits app a t i s = true := by
    simp only [permits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨hall, hclient⟩
  rw [after_guarded, ite_eq_left hp]

/-! ## Teeth: a toy app and the plausible wrong executors

Two cards, `false` owned by alice and `true` owned by bob; one tool that sets a
card's value; writing either card needs scope `write`; no hierarchy. -/

def alice : Ident := ⟨"https://op.example", "alice"⟩
def bob : Ident := ⟨"https://op.example", "bob"⟩

def writeScope : Oauth.ScopeToken := ⟨"write", by decide⟩
def writeOnly : Oauth.ScopeSet := ⟨[writeScope], by decide⟩

def claude : Oauth.ClientId := .ofOpaque "claude"
def evil : Oauth.ClientId := .ofOpaque "evil"

def toyApp : App Bool Nat := ⟨fun _ c => some (if c then bob else alice), fun _ => writeScope, .flat⟩

def setCard : AppTool Bool Nat := ⟨Bool × Nat, fun (c, v) => [(c, v)]⟩

/-- alice's grant, issued to and used by the same client. -/
def aliceView : View := ⟨alice, claude, claude, writeOnly⟩

def zero : Bool → Nat := fun _ => 0

/-- Checks the scope and the client, forgets the owner: "the token holds the
scopes, let it through". -/
def skipOwner : Executor Bool Nat := fun app a t i =>
  modify fun s => if (t.plan i).all (fun w => decide (app.order.Held a.scopes (app.need w.1))) &&
      decide (a.grantClient = a.tokenClient) then applyAll s (t.plan i) else s

/-- Checks owner and scope, forgets that the grant was issued to another client. -/
def skipClient : Executor Bool Nat := fun app a t i =>
  modify fun s => if (t.plan i).all (fun w => decide (app.owner s w.1 = some a.grantor) &&
      decide (app.order.Held a.scopes (app.need w.1))) then applyAll s (t.plan i) else s

/-- Does what was asked, and also bumps alice's other card ("touch updated_at"). -/
def overreach : Executor Bool Nat := fun app a t i =>
  modify fun s =>
    if permits app a t i s then
      let s' := applyAll s (t.plan i)
      setAt s' false (s' false + 1)
    else s

def refuseAll : Executor Bool Nat := fun _ _ _ _ => pure ()

theorem skipOwner_unsound : ¬ Sound skipOwner := by
  intro h
  -- alice's token writes bob's card
  have := (h toyApp aliceView setCard (true, 5) zero true (by decide)).1
  exact absurd this (by decide)

theorem skipClient_unsound : ¬ Sound skipClient := by
  intro h
  -- alice's grant was issued to `claude`; `evil` presents it
  have := (h toyApp ⟨alice, claude, evil, writeOnly⟩ setCard (false, 5) zero false
    (by decide)).2.1
  exact absurd this (by decide)

theorem overreach_unsound : ¬ Sound overreach := by
  intro h
  -- alice asks for card `false` := 5; overreach leaves 6, which was not asked for
  have := (h toyApp aliceView setCard (false, 5) zero false (by decide)).2.2.2
  exact absurd this (by decide)

theorem refuseAll_incomplete : ¬ Complete refuseAll := by
  intro h
  have := congrFun (h toyApp aliceView setCard (false, 5) zero
    (by decide) rfl) false
  exact absurd this (by decide)

/-- **The soundness half has teeth**: the reference executor satisfies it, the
one that forgets ownership does not. -/
def soundSpec : Formality.Spec (Executor Bool Nat) where
  prop := Sound
  impl := guarded
  satisfies := guarded_sound
  counter := skipOwner
  rejects := skipOwner_unsound

/-- **The completeness half has teeth**: refusing everything is not an answer. -/
def completeSpec : Formality.Spec (Executor Bool Nat) where
  prop := Complete
  impl := guarded
  satisfies := guarded_complete
  counter := refuseAll
  rejects := refuseAll_incomplete

/-! ## The certificate -/

section Certificate
variable {D : Type} {dec : DetailsDecoder (List D)} {x : Expected}

/-- **The evidence an authority is minted from** — the two ways a resource
server learns which grant a request exercises (`Authz.Granted.Source`), as
DATA the mint is handed: a verified token and the grant table the PEP's
transaction sees, or the AS's signed introspection answer for this resource.
There is no third constructor, and each demands its certificate. -/
inductive Evidence (dec : DetailsDecoder (List D)) (x : Expected) : Type where
  /-- RFC 9068: the token verified here; the grant row read from `t`. -/
  | loaded {jwks : Jose.JwkSet} (v : VerifiedAccess jwks x) (t : GrantTable D)
  /-- RFC 7662 + RFC 9701: the AS's signed answer, checked for THIS resource. -/
  | introspected {jwks : Jose.JwkSet} {r : RsIdentity} (i : IntrospectedAccess jwks r dec)
      (hx : r.expected = x)

/-- **The authority a request holds, at resource `x`.** Private constructor:
the one mint is `mint?` (`#mints`-pinned in `test/McpGuards.lean`). It holds the
grant as `Authz.Granted` established it — whose `source` names the verified
token (or signed answer) and the grant it was loaded from — and NOTHING
beside it: the view is computed (`view`), so there is no field a mint could
fill from the wrong place. -/
structure Authority (dec : DetailsDecoder (List D)) (x : Expected) where
  private mk ::
  /-- The grant, the subject and the token's client, with the proof of how
  they were established. -/
  granted : Granted dec x

/-- **The view a grant and a token client give** — every field from the
grant except `tokenClient`, which is the token's. ONE definition, used by the
certificate (`Authority.view`) and by the pure minter (`viewFor`), so the two
cannot compute it differently. -/
def viewOf (tokenClient : Oauth.ClientId) (g : Grant D) : View :=
  ⟨g.grantor, g.client, tokenClient, g.scopes⟩

namespace Authority

/-- **What the authority says** — computed from the evidence, never stored. -/
def view (a : Authority dec x) : View := viewOf a.granted.tokenClient a.granted.grant

/-- **Mint an authority from its evidence**, or say why not — the ONE mint.
Local: `Authz.Loaded.load?` (the row the token names, active, for this
resource, this client, this account, these scopes). Remote:
`Authz.Granted.ofIntrospected?`. Its body applies the private constructor, so
it is not exported (`@[no_expose]`); `mint?_loaded` and `mint?_introspected`
are its equations, and nothing downstream needs to unfold it. -/
@[no_expose] def mint? : Evidence dec x → Except GrantRefusal (Authority dec x)
  | .loaded v t =>
    match Loaded.load? v t with
    | .ok l => .ok ⟨.ofLoaded l⟩
    | .error e => .error e
  | .introspected i hx =>
    match Granted.ofIntrospected? i hx with
    | .ok g => .ok ⟨g⟩
    | .error e => .error e

/-- **The local mint, as an equation**: it refuses exactly what
`Authz.loadGrant` refuses, with the same reason, and otherwise its view is the
loaded grant's with the token's client. -/
theorem mint?_loaded {jwks : Jose.JwkSet} (v : VerifiedAccess jwks x) (t : GrantTable D) :
    (mint? (dec := dec) (.loaded v t)).map view = (loadGrant t x v.claims).map (viewOf v.claims.clientId) := by
  rw [mint?]
  cases hl : Loaded.load? v t with
  | ok l => simp only [Except.map, l.loaded]; rfl
  | error e =>
    have : loadGrant t x v.claims = .error e := by
      unfold Loaded.load? at hl; split at hl <;> simp_all
    simp only [Except.map, this]

/-- **The remote mint, as an equation**: it refuses exactly what
`Authz.grantOf` refuses, and otherwise its view is the answer's grant with the
answer's client. -/
theorem mint?_introspected {jwks : Jose.JwkSet} {r : RsIdentity} (i : IntrospectedAccess jwks r dec)
    (hx : r.expected = x) :
    (mint? (.introspected i hx)).map view = (grantOf i.claims).map (viewOf i.claims.clientId) := by
  rw [mint?]
  cases hg : Granted.ofIntrospected? i hx with
  | ok g =>
    have : grantOf i.claims = .ok g.grant ∧ g.tokenClient = i.claims.clientId := by
      unfold Granted.ofIntrospected? at hg; split at hg
      · rename_i g' hg'; cases hg; exact ⟨hg', rfl⟩
      · cases hg
    simp only [Except.map, this.1, view, this.2]
  | error e =>
    have : grantOf i.claims = .error e := by
      unfold Granted.ofIntrospected? at hg; split at hg <;> simp_all
    simp only [Except.map, this]

/-- A minted authority's view, from the local equation. -/
theorem mint?_loaded_ok {jwks : Jose.JwkSet} {v : VerifiedAccess jwks x} {t : GrantTable D}
    {a : Authority dec x} (h : mint? (.loaded v t) = .ok a) :
    ∃ g, loadGrant t x v.claims = .ok g ∧ a.view = viewOf v.claims.clientId g := by
  have := mint?_loaded (dec := dec) v t
  rw [h] at this
  cases hg : loadGrant t x v.claims with
  | error e => rw [hg] at this; cases this
  | ok g => rw [hg] at this; exact ⟨g, rfl, by simpa [Except.map] using this⟩

/-! ### What every authority means -/

/-- **Every authority is backed by its evidence** — for every value of the
type, however it was obtained. Either a verified access token for THIS resource
named an ACTIVE grant row of THIS resource, and the view is that row's grantor,
client and scopes, the scopes are also the token's own `scope` claim, and the
token's client is the row's; or the AS's signed answer for THIS resource
described the grant, and the view is the answer's. -/
theorem backed (a : Authority dec x) :
    (∃ (jwks : Jose.JwkSet) (v : VerifiedAccess jwks x) (t : GrantTable D) (row : GrantRow D),
        t.grant? v.claims.grantId = some row ∧ row.status = .active ∧
        row.resource = x.resource.toString ∧ Oauth.Audience.ofResource x.resource ∈ v.claims.aud ∧
        a.view = viewOf v.claims.clientId row.grant ∧ row.grant.client = v.claims.clientId ∧
        row.grant.scopes = v.claims.scope ∧ tenantSubject row.grant.tenant = v.claims.sub) ∨
    (∃ (jwks : Jose.JwkSet) (r : RsIdentity) (i : IntrospectedAccess jwks r dec) (g : Grant D),
        r.expected = x ∧ grantOf i.claims = .ok g ∧
        Oauth.Audience.ofResource x.resource ∈ i.claims.aud ∧
        a.view = viewOf i.claims.clientId g ∧ g.client = i.claims.clientId ∧
        g.scopes = i.claims.scope) := by
  obtain ⟨⟨g, sub, tc, src⟩⟩ := a
  cases src with
  | loaded v t l =>
    obtain ⟨row, hrow, hg, hact, hres, hcl, _, hsc⟩ := loadGrant_ok l.loaded
    refine .inl ⟨_, v, t, row, hrow, hact, hres, v.audience, ?_, hg ▸ hcl, hg ▸ hsc, ?_⟩
    · simp only [view, viewOf, hg]
    · obtain ⟨_, _, _, _, _, _, ht, _⟩ := loadGrant_ok l.loaded; rw [hg]; exact ht
  | introspected i hx g hg =>
    obtain ⟨_, _, hcl, _, hsc, _⟩ := grantOf_ok hg
    refine .inr ⟨_, _, i, g, hx, hg, hx ▸ i.audience, rfl, hcl, hsc⟩

/-- **The grant was issued to the client the token names** — for every
authority. The check `Sound`'s second conjunct asks of an executor is, under a
certificate, a fact of the type: an authority whose grant belongs to another
client has no inhabitant. -/
theorem client_bound (a : Authority dec x) : a.view.grantClient = a.view.tokenClient :=
  a.granted.client

/-- **Who consented is what the AS recorded** — the active row's grantor, or
the signed answer's `grantor_iss`/`grantor_sub`; never anything the access
token itself says (its `sub` is the AS account, `tenant`). -/
theorem grantor_recorded (a : Authority dec x) :
    (∃ (jwks : Jose.JwkSet) (v : VerifiedAccess jwks x) (t : GrantTable D) (row : GrantRow D),
        t.grant? v.claims.grantId = some row ∧ row.status = .active ∧ a.view.grantor = row.grant.grantor) ∨
    (∃ (jwks : Jose.JwkSet) (r : RsIdentity) (i : IntrospectedAccess jwks r dec),
        a.view.grantor = ⟨i.claims.grantor.1, i.claims.grantor.2⟩) :=
  a.granted.grantor_recorded

/-- **The scopes are within the grant's AND within the token's** — for every
authority (equal to both, in fact: `backed`). -/
theorem scopes_within (a : Authority dec x) :
    (∃ (jwks : Jose.JwkSet) (v : VerifiedAccess jwks x) (t : GrantTable D) (row : GrantRow D),
        t.grant? v.claims.grantId = some row ∧ row.status = .active ∧
        a.view.scopes ⊆ row.grant.scopes ∧ a.view.scopes ⊆ v.claims.scope) ∨
    (∃ (jwks : Jose.JwkSet) (r : RsIdentity) (i : IntrospectedAccess jwks r dec) (g : Grant D),
        grantOf i.claims = .ok g ∧ a.view.scopes ⊆ g.scopes ∧ a.view.scopes ⊆ i.claims.scope) := by
  rcases a.backed with ⟨jwks, v, t, row, hrow, hact, -, -, hv, -, hsc, -⟩ | ⟨jwks, r, i, g, -, hg, -, hv, -, hsc⟩
  · refine .inl ⟨jwks, v, t, row, hrow, hact, ?_, ?_⟩ <;> rw [hv]
    · exact Oauth.ScopeSet.subset_refl _
    · simp only [viewOf]; rw [hsc]; exact Oauth.ScopeSet.subset_refl _
  · refine .inr ⟨jwks, r, i, g, hg, ?_, ?_⟩ <;> rw [hv]
    · exact Oauth.ScopeSet.subset_refl _
    · simp only [viewOf]; rw [hsc]; exact Oauth.ScopeSet.subset_refl _

/-! ### Delegation never widens -/

/-- **An authority minted from an exchanged (or refreshed) token is below
every grant its lineage passes through** — no scope a prior actor's grant did
not hold, the same consenting grantor — in a table where every derived row is
below its parent (`Authz.GrantTable.Attenuated`, which `Authz.exchange_attenuated`
keeps). At any delegation depth: the lineage is the whole chain back to the
consent. -/
theorem mint?_never_widens {o : Rar.Order D} {jwks : Jose.JwkSet} {v : VerifiedAccess jwks x}
    {t : GrantTable D} {a : Authority dec x} (h : mint? (.loaded v t) = .ok a)
    (ht : t.Attenuated o) {row : GrantRow D} (hrow : t.grant? v.claims.grantId = some row)
    {n : Nat} {l : List (GrantRow D)} (hl : t.lineage n row = some l) :
    ∀ anc ∈ l, a.view.scopes ⊆ anc.grant.scopes ∧ a.view.grantor = anc.grant.grantor := by
  obtain ⟨g, hg, hv⟩ := mint?_loaded_ok h
  obtain ⟨row', hrow', hrg, -⟩ := loadGrant_ok hg
  rw [hrow] at hrow'; cases hrow'
  intro anc hanc
  have hatt := ht.lineage (GrantTable.grant?_mem hrow) hl anc hanc
  rw [hv, ← hrg]
  exact ⟨hatt.scopes, hatt.grantor⟩

/-! ### The wall, as a theorem -/

/-- **A local authority's grantor is the TABLE's say-so.** For every verified
token whose subject is an account — one a grant row can name, below
`Authz.tenantBound` — and every identity `who`, some grant table
mints that token into an authority whose grantor is `who`. So "the grantor is
who consented" holds exactly when the table the mint was handed is the
authorization server's — a fact about the caller no type here can carry.
The real executor closes it by minting inside its own transaction from the
store it writes; this theorem is why that is a requirement, not a
style. -/
theorem grantor_is_the_tables {jwks : Jose.JwkSet} (v : VerifiedAccess jwks x) (who : Ident)
    {n : Nat} (hn : tenantSubject n = v.claims.sub) (hb : n < Authz.tenantBound) :
    ∃ (t : GrantTable D) (a : Authority dec x), mint? (.loaded v t) = .ok a ∧ a.view.grantor = who := by
  -- The row is found by its row id (the token's `grant_id`); the grant's own
  -- id is not compared by `loadGrant`, so any id serves.
  let g : Grant D := ⟨id% 0, n, hb, who, v.claims.clientId, [], v.claims.scope⟩
  let t : GrantTable D := [⟨v.claims.grantId, g, x.resource.toString, .active, none⟩]
  have hl : loadGrant t x v.claims = .ok g := by
    simp [loadGrant, t, GrantTable.grant?, g, hn]
  have hm := mint?_loaded (dec := dec) v t
  rw [hl] at hm
  cases ha : mint? (dec := dec) (.loaded v t) with
  | error e => rw [ha] at hm; cases hm
  | ok a =>
    rw [ha] at hm
    refine ⟨t, a, ha, ?_⟩
    have : a.view = viewOf v.claims.clientId g := by simpa [Except.map] using hm
    rw [this]; rfl

/-! ### Running an executor under a certificate -/

/-- **The framework runs an executor under a certificate** — the one way a
served tool call reaches an executor with authority (the dispatcher's theorem
lifts it onto its output). -/
def run (ex : Executor R V) (app : App R V) (a : Authority dec x) (t : AppTool R V) (i : t.In) :
    StateM (R → V) Unit :=
  ex app a.view t i

/-- **Soundness, read through the certificate**: under a `Sound` executor,
every resource a certified call changes is owned by the grantor the AS
recorded, held by the grant's scopes (which are the token's), and asked for —
and the grant is the presenting token's client's, by type. -/
theorem sound_certified {ex : Executor R V} (hs : Sound ex) (app : App R V) (a : Authority dec x)
    (t : AppTool R V) (i : t.In) (s : R → V) (r : R)
    (h : ((run ex app a t i).run s).2 r ≠ s r) :
    app.owner s r = some a.view.grantor ∧ app.order.Held a.view.scopes (app.need r) ∧
      (r, ((run ex app a t i).run s).2 r) ∈ t.plan i ∧
      a.view.grantClient = a.view.tokenClient := by
  obtain ⟨ho, -, hh, hp⟩ := hs app a.view t i s r h
  exact ⟨ho, hh, hp, a.client_bound⟩

end Authority

/-- **The client check cannot err under a certificate**: on every certified
authority, the executor that forgets the client check (`skipClient`) does
exactly what the reference executor does. The defect `skipClient_unsound`
exhibits needs a view whose grant is another client's, and no `Authority` has
one. -/
theorem skipClient_harmless (a : Authority dec x) (t : AppTool Bool Nat) (i : t.In) (s : Bool → Nat) :
    after skipClient toyApp a.view t i s = after guarded toyApp a.view t i s := by
  have hc := a.client_bound
  simp only [after, skipClient, guarded, permits, hc, decide_true, Bool.and_true]

/-! ## The mint has teeth: the pure minter, and the mistakes it rules out

The certificate cannot be built in a proof (its only witness is a signature
the kernel cannot check), so the Specs are stated over the PURE half of the
mint — verified claims and a grant table to a view — which the certificate's
mint is, on its verified claims (`Authority.mint?_loaded`). -/

/-- **The pure minter**: the view the local mint gives a token's claims under
a table. `Authority.mint?_loaded` is that the certificate's mint IS this, on
the verified claims. -/
def viewFor (t : GrantTable D) (x : Expected) (c : AccessClaims) : Except GrantRefusal View :=
  (loadGrant t x c).map (viewOf c.clientId)

/-- A view minter, as an implementation. -/
abbrev ViewMinter (D : Type) := GrantTable D → Expected → AccessClaims → Except GrantRefusal View

/-- **The property**: a minted view is the grant the token names — an ACTIVE
row of this resource, for this client — and its scopes are within the row's
AND within the token's. -/
def FromGrantAndToken (m : ViewMinter D) : Prop :=
  ∀ t x c w, m t x c = .ok w → ∃ row, t.grant? c.grantId = some row ∧ row.status = .active ∧
    row.resource = x.resource.toString ∧ w.grantor = row.grant.grantor ∧
    w.grantClient = row.grant.client ∧ w.tokenClient = c.clientId ∧ w.grantClient = c.clientId ∧
    w.scopes ⊆ row.grant.scopes ∧ w.scopes ⊆ c.scope

theorem viewFor_fromGrantAndToken : FromGrantAndToken (D := D) viewFor := by
  intro t x c w h
  cases hg : loadGrant t x c with
  | error e => simp [viewFor, hg, Except.map] at h
  | ok g =>
    simp only [viewFor, hg, Except.map, Except.ok.injEq] at h
    subst h
    obtain ⟨row, hrow, hrg, hact, hres, hcl, -, hsc⟩ := loadGrant_ok hg
    subst hrg
    refine ⟨row, hrow, hact, hres, rfl, rfl, rfl, hcl, Oauth.ScopeSet.subset_refl _, ?_⟩
    simp only [viewOf]; rw [hsc]; exact Oauth.ScopeSet.subset_refl _

/-- **Mistake 1: authority from the token alone** — the self-contained-JWT
habit: the grantor is the token's `(iss, sub)`, the scopes its `scope` claim,
and no grant row is consulted. A token whose grant was revoked, or never
existed, still acts; and the "grantor" is the AS account, not who consented. -/
def viewFromToken : ViewMinter D := fun _ _ c =>
  .ok ⟨⟨c.iss.toString, c.sub.wire⟩, c.clientId, c.clientId, c.scope⟩

/-- **Mistake 2: narrowing done wrong** — the K2 relaxation ("a token may
carry FEWER scopes than its row") with the row's scopes kept: everything
`loadGrant` checks, `⊆` in place of `=`, and the view's scopes the ROW's. A
token narrowed to `catalogue:read` acts with the row's `catalogue:write`. -/
def viewNarrowedFromRow : ViewMinter D := fun t x c =>
  match t.grant? c.grantId with
  | none => .error .noGrant
  | some row =>
    if row.status ≠ .active then .error .revoked
    else if row.grant.client ≠ c.clientId ∨ tenantSubject row.grant.tenant ≠ c.sub ∨
        row.resource ≠ x.resource.toString ∨ ¬ c.scope ⊆ row.grant.scopes then .error .mismatch
    else .ok (viewOf c.clientId row.grant)

namespace MintFixture
open Authz.Fixture Authz.DelegationFixture

/-- The root agent's token for `rootRow` (`catalogue:read`, client `claude`,
account 10). -/
def rootClaims : AccessClaims :=
  ⟨Oauth.AccessToken.sampleIssuer, tenantSubject 10, [.ofWire rs], .ofOpaque "claude", 0, 1000, "j", 1,
    readOnly, none, none, none⟩

/-- `rootRow`, but granting read AND write. -/
def wideRow : GrantRow Empty := { rootRow with grant := { specParent with scopes := readWrite } }

end MintFixture
open MintFixture Authz.Fixture Authz.DelegationFixture

/-- **The token alone is not authority.** Under an EMPTY table — no grant at
all — the token-only minter still mints. -/
def viewSpec : Formality.Spec (ViewMinter Empty) where
  prop := FromGrantAndToken
  impl := viewFor
  satisfies := viewFor_fromGrantAndToken
  counter := viewFromToken
  rejects := by
    intro h
    obtain ⟨row, hrow, -⟩ := h [] rsExpected rootClaims _ rfl
    cases hrow

/-- **A narrowed token holds only what it carries.** A row granting read and
write, a token carrying read: the row-scoped minter acts with write. -/
def narrowedSpec : Formality.Spec (ViewMinter Empty) where
  prop := FromGrantAndToken
  impl := viewFor
  satisfies := viewFor_fromGrantAndToken
  counter := viewNarrowedFromRow
  rejects := by
    intro h
    have hx : viewNarrowedFromRow [wideRow] rsExpected rootClaims = .ok (viewOf (.ofOpaque "claude") wideRow.grant) := by
      simp [viewNarrowedFromRow, GrantTable.grant?, wideRow, rootRow, rootClaims, specParent, rsExpected,
        Oauth.AccessToken.Expected.ofRemote, rs, tenantSubject]
      decide
    obtain ⟨-, -, -, -, -, -, -, -, -, hsub⟩ := h _ _ _ _ hx
    exact absurd (hsub tWrite (by decide)) (by decide)

/-- And the real minter refuses that token outright — the declared
strengthening (module doc): a token whose scope differs from its row is not an
authority. -/
theorem viewFor_refuses_narrowed :
    viewFor [wideRow] rsExpected rootClaims = .error .mismatch := by
  simp [viewFor, loadGrant, GrantTable.grant?, wideRow, rootRow, rootClaims, specParent, rsExpected,
    Oauth.AccessToken.Expected.ofRemote, rs, tenantSubject, Except.map,
    show readWrite ≠ readOnly from by decide]

end Certificate

end McpDelegation
