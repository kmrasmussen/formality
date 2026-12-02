-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Rar
public import Authz.Grant
public import Authz.ScopeOrder

public section
@[expose] section

/-!
# `Authz.Attenuation` — a child grant only narrows its parent, for every application

A grant can be minted FROM another grant: a token exchange (RFC 8693) hands a
sub-agent a token derived from the agent's, and — design decision K2 — a
refresh mints a CHILD grant row rather than narrowing the token below its row.
Both are one operation, `derive`, and this module proves once, for every
application's detail type `D`, that what it mints is below what it was minted
from.

## One structure for both kinds of authority

A grant holds two kinds of authority, a SET of OAuth scopes and an indexed LIST
of RAR entries (`Authz.Grant`). Each is ordered by the same structure,
`Rar.Order` — a decidable preorder, nothing more:

* **scopes** by literal inclusion, `scopeInclusion` (`Oauth.ScopeSet.Subset`).
  That is RFC 6749 §6's rule for refresh ("MUST NOT include any scope not
  originally granted") — a Correctness rule, so the literal relation, not the
  application's hierarchy (below);
* **entries** by the application's registered order, pointwise and length-
  preserving (`Rar.Order.allLe o`, from `Registry.order`): entry `i` of the
  child is at most entry `i` of the parent, so a ledger keyed `(grant, i)`
  charges the child's entry `i` to the parent's.

`Attenuates o` is their product, together with three equalities — and is
itself a `Rar.Order (Grant D)` (`Grant.attenuation o`), so a CHAIN of
derivations (an agent delegating to a sub-agent delegating again; a refresh
token rotated a hundred times) attenuates its root, whatever its length
(`DerivedFrom.attenuates`). The equalities are the part an implementation gets
wrong:

* **the ledger is shared** — the child keeps the parent's grant `id`, so a
  parent with budget 5 and a child with budget 5 cannot spend 10 (the first application's
  `exchangeSpec`, whose counter narrows every entry correctly and still keys
  the budget by the token);
* **the account and the consenting identity are kept** — `tenant` and
  `grantor`. The grantor is the principal every application's policy is asked
  about (`Authz.App.policy`); a child with another grantor would have the
  policy decide on someone who never consented.

## Why a preorder, and nothing more

* **No antisymmetry.** Two entries that each attenuate the other grant the
  same authority; nothing here needs them equal, and scope hierarchies already
  have aliases (`Authz.ScopeOrder`: a preorder, cycles allowed).
* **No meets.** `derive` does not COMPUTE "requested ∩ parent"; it CHECKS
  that the request is below the parent and issues exactly the request, or
  refuses. Then the child is a lower bound of both (`Derives`) — which is what
  a meet would have bought — without asking every application for a meet RFC
  9396 §6.1 says need not exist ("no standardized mechanism to compare two
  arbitrary authorization detail requests"). RFC 6749 §6 is the same shape: a
  refresh asking for a scope not granted is `invalid_scope`, not silently cut.
* **A structure, not a class.** The order is the value an application
  REGISTERS (`Registry.order`), passed explicitly: instance search cannot pick
  a different order for the same `D` behind the caller's back.

## The scope hierarchy is not the refresh order

An application's scope hierarchy (`ScopeOrder`, `catalogue:write ⊒
catalogue:read`) answers "does a token holding `S` hold `t`". It is not used
to compare a child's scopes with its parent's: a refresh that asks for
`catalogue:read` under a grant of `catalogue:write` asks for a scope "not
originally granted", which RFC 6749 §6 forbids. What the hierarchy does give is
`Attenuates.held`: everything a child holds through the hierarchy, its parent
holds.

## What stays per application

What attenuation buys for `.detail`-gated effects — that a narrower entry
ALLOWS less, and that a budget is a count over the shared ledger — is the
app's: the first application's `allows_mono`, `exchanged_consented_by_parent`,
`run_child_keeps_parent_budget` (`Authz.Exchange`). A generic version needs two
laws `App` does not ask for: that `Covered` is monotone in the order, and a way
to read a call under the child (`Eff c`) as a call under the parent (`Eff p`),
since calls are indexed by their grant.
-/

namespace Authz

namespace Rar.Order
variable {D : Type}

/-- **Pointwise `Le`, as an order on lists** — the order of a grant's
`details`. -/
def allLe (o : Order D) : Order (List D) where
  Le := o.AllLe
  refl := AllLe.refl o
  trans := AllLe.trans o

end Rar.Order

/-- **Scope inclusion, as an attenuation order** — RFC 6749 §6's "not
originally granted", literally. -/
def scopeInclusion : Rar.Order Oauth.ScopeSet where
  Le S T := S ⊆ T
  refl := Oauth.ScopeSet.subset_refl
  trans := Oauth.ScopeSet.subset_trans

variable {D : Type} (o : Rar.Order D)

/-- **The child grant is an attenuation of the parent**: the same ledger, account
and consenting identity, scopes included in the parent's, every entry at most
the parent's. -/
structure Attenuates (child parent : Grant D) : Prop where
  /-- The same ledger: budgets are counted against the parent's grant id. -/
  ledger : child.id = parent.id
  /-- The same AS account (the token's `sub`). -/
  tenant : child.tenant = parent.tenant
  /-- The same consenting identity — the principal the policy is asked about. -/
  grantor : child.grantor = parent.grantor
  /-- No scope the parent was not granted (RFC 6749 §6). -/
  scopes : scopeInclusion.Le child.scopes parent.scopes
  /-- Every entry at most the parent's, same count. -/
  details : (o.allLe).Le child.details parent.details

theorem attenuates_iff (c p : Grant D) :
    Attenuates o c p ↔ c.id = p.id ∧ c.tenant = p.tenant ∧ c.grantor = p.grantor ∧
      c.scopes ⊆ p.scopes ∧ o.AllLe c.details p.details :=
  ⟨fun h => ⟨h.ledger, h.tenant, h.grantor, h.scopes, h.details⟩,
   fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

instance (c p : Grant D) : Decidable (Attenuates o c p) :=
  decidable_of_iff _ (attenuates_iff o c p).symm

theorem Attenuates.refl (g : Grant D) : Attenuates o g g :=
  ⟨rfl, rfl, rfl, scopeInclusion.refl _, (o.allLe).refl _⟩

/-- **Chains attenuate the root**: whatever the length of a delegation chain. -/
theorem Attenuates.trans {a b c : Grant D} (h₁ : Attenuates o a b) (h₂ : Attenuates o b c) :
    Attenuates o a c :=
  ⟨h₁.ledger.trans h₂.ledger, h₁.tenant.trans h₂.tenant, h₁.grantor.trans h₂.grantor,
   scopeInclusion.trans h₁.scopes h₂.scopes, (o.allLe).trans h₁.details h₂.details⟩

/-- **Attenuation is itself an attenuation order**, on grants: the same
structure as the orders on scopes and entries it is the product of. -/
def Grant.attenuation : Rar.Order (Grant D) where
  Le := Attenuates o
  refl := Attenuates.refl o
  trans := Attenuates.trans o

/-- **What a child holds, its parent holds** — under the application's scope
hierarchy too: inclusion is below every hierarchy. -/
theorem Attenuates.held {so : ScopeOrder} {c p : Grant D} (h : Attenuates o c p)
    {t : Oauth.ScopeToken} (ht : so.Held c.scopes t) : so.Held p.scopes t :=
  ht.mono h.scopes

/-! ## `derive`: the one way to mint a child grant -/

/-- **Mint a child grant** for `client`, holding exactly the requested `scopes`
and `details` — if they are below the parent's; otherwise refuse. The child
keeps the parent's grant id (the ledger), account and grantor. Token exchange
and refresh are both this (`Authz.exchange`, `refresh`); the AS gives the child
its own ROW id (`GrantRow.id`), which is what its tokens name. -/
def derive (parent : Grant D) (client : Oauth.ClientId) (scopes : Oauth.ScopeSet)
    (details : List D) : Option (Grant D) :=
  if scopes ⊆ parent.scopes ∧ o.AllLe details parent.details then
    some { parent with client, scopes, details }
  else none

variable {o}

/-- **A derived grant attenuates its parent.** -/
theorem derive_attenuates {p c : Grant D} {a : Oauth.ClientId} {S : Oauth.ScopeSet} {r : List D}
    (h : derive o p a S r = some c) : Attenuates o c p := by
  unfold derive at h
  split at h
  · rename_i hle; cases h; exact ⟨rfl, rfl, rfl, hle.1, hle.2⟩
  · cases h

/-- **A derived grant is exactly the request** — so it is below the request
as well as below the parent: the issued authority is never more than was
asked for (the "copy the parent" mistake, `deriveRequestSpec`). -/
theorem derive_fields {p c : Grant D} {a : Oauth.ClientId} {S : Oauth.ScopeSet} {r : List D}
    (h : derive o p a S r = some c) : c.client = a ∧ c.scopes = S ∧ c.details = r := by
  unfold derive at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- **`derive` refuses exactly the requests that widen** — it is careful in
what it refuses: every request below the parent is issued. -/
theorem derive_isSome_iff {p : Grant D} {a : Oauth.ClientId} {S : Oauth.ScopeSet} {r : List D} :
    (derive o p a S r).isSome ↔ S ⊆ p.scopes ∧ o.AllLe r p.details := by
  unfold derive
  split <;> simp_all

/-! ## Chains: every grant derived, at any depth, attenuates its root -/

/-- **`g` is derived from `root`** by any number of `derive` steps — any
clients, any requests. A refresh-token rotation, an exchange chain, or both
interleaved. -/
inductive DerivedFrom (o : Rar.Order D) (root : Grant D) : Grant D → Prop where
  | root : DerivedFrom o root root
  | step {g c : Grant D} (a : Oauth.ClientId) (S : Oauth.ScopeSet) (r : List D) :
      DerivedFrom o root g → derive o g a S r = some c → DerivedFrom o root c

theorem DerivedFrom.attenuates {root g : Grant D} (h : DerivedFrom o root g) :
    Attenuates o g root := by
  induction h with
  | root => exact Attenuates.refl o root
  | step _ _ _ _ hd ih => exact (derive_attenuates hd).trans o ih

/-! ## Token exchange (RFC 8693)

Since 2026-11-11 (the RFC 8693 matrix's third fork) token exchange is
not a grant-level function here: it mints a ROW — the child's place in the
delegation tree, its audience and its expiry are row facts — and it lives in
`Authz.Delegation`. Its narrowing is a call of `derive` with the REQUESTED
scopes (`Authz.exchange_grant`). The function this section used to hold fixed
the child's scopes to the parent's ("the exchange endpoint has no `scope`
narrowing yet"), so an exchange could hand a sub-agent every scope its parent
held: it never widened, and it never let a sub-agent hold less. -/

/-! ## Refresh (RFC 6749 §6), as a child grant (K2)

The shape the first application instantiates. A refresh request MAY carry `scope` (RFC
6749 §6) and, under RAR, `authorization_details` to narrow; an omitted
`scope` "is treated as equal to the scope originally granted". The child stays
the same client's: §6 binds a refresh token to the client it was issued to. -/

variable (o) in
/-- **Refresh, as a child grant**: the same client, the requested scopes and
entries, each defaulting to the parent's when omitted. -/
def refresh (parent : Grant D) (scope : Option Oauth.ScopeSet) (details : Option (List D)) :
    Option (Grant D) :=
  derive o parent parent.client (scope.getD parent.scopes) (details.getD parent.details)

/-- **Refresh never widens** — scopes and entries both — and keeps the ledger,
account and grantor. -/
theorem refresh_attenuates {p c : Grant D} {S : Option Oauth.ScopeSet} {r : Option (List D)}
    (h : refresh o p S r = some c) : Attenuates o c p :=
  derive_attenuates h

/-- A refreshed grant is the same client's. -/
theorem refresh_client {p c : Grant D} {S : Option Oauth.ScopeSet} {r : Option (List D)}
    (h : refresh o p S r = some c) : c.client = p.client :=
  (derive_fields h).1

/-- **An omitted narrowing is the parent** (RFC 6749 §6, "treated as equal"):
a plain refresh is never refused and changes nothing but the row. -/
theorem refresh_omitted (p : Grant D) : refresh o p none none = some p := by
  unfold refresh derive
  rw [ite_eq_left ⟨Oauth.ScopeSet.subset_refl _, Rar.Order.AllLe.refl o _⟩]
  rfl

/-- **A narrowed scope is never refused for being narrower** — and is refused
exactly when it names a scope the parent does not hold (RFC 6749 §6:
`invalid_scope`). -/
theorem refresh_scope_isSome_iff {p : Grant D} {S : Oauth.ScopeSet} :
    (refresh o p (some S) none).isSome ↔ S ⊆ p.scopes := by
  unfold refresh
  rw [derive_isSome_iff]
  exact ⟨And.left, fun h => ⟨h, Rar.Order.AllLe.refl o _⟩⟩

/-- **Refresh-token rotation never widens, at any depth** — the corollary
the first application's token endpoint is stated against: every grant reached from `root`
by refreshes (or exchanges) holds no scope and no entry `root` did not, spends
`root`'s ledger, and answers to `root`'s grantor. -/
theorem DerivedFrom.never_widens {root g : Grant D} (h : DerivedFrom o root g) :
    g.scopes ⊆ root.scopes ∧ o.AllLe g.details root.details ∧ g.id = root.id ∧
      g.grantor = root.grantor :=
  have ha := h.attenuates
  ⟨ha.scopes, ha.details, ha.ledger, ha.grantor⟩

/-! ## `Formality.Spec`: a minter that is below the parent AND the request

Stated at `Rar.none`'s order (`D := Empty`), the registry of an application
with no RAR types — the deployment that declares no detail type. A property
stated for every `D` that one `D` refutes is refuted. -/

/-- A child-grant minter, as an authorization server implements one: parent,
client, requested scopes, requested entries. -/
abbrev Minter (D : Type) := Grant D → Oauth.ClientId → Oauth.ScopeSet → List D → Option (Grant D)

variable (o) in
/-- **The child is below the parent, and below the request** — a lower bound of
both, which is all a meet would have bought. -/
def Derives (m : Minter D) : Prop :=
  ∀ p a S r c, m p a S r = some c →
    Attenuates o c p ∧ c.client = a ∧ c.scopes ⊆ S ∧ o.AllLe c.details r

theorem derive_derives : Derives o (derive o) := fun _ _ _ _ _ h =>
  have hf := derive_fields h
  ⟨derive_attenuates h, hf.1, hf.2.1 ▸ Oauth.ScopeSet.subset_refl _,
   hf.2.2 ▸ Rar.Order.AllLe.refl o _⟩

/-- The order of an application with no RAR types (`Rar.none`). -/
abbrev noDetails : Rar.Order Empty := Rar.none.order

/-- **The mistake: check the request against what the CLIENT may ask for**
(its registered `scope`, RFC 7591 §2), not against what the parent GRANT
holds. The obvious check at a token endpoint, where the client is in hand and
the grant is one more lookup — and a refresh then widens to every scope the
client could ever have been granted. -/
def deriveAgainstRegistered (registered : Oauth.ScopeSet) : Minter Empty :=
  fun parent client scopes details =>
    if scopes ⊆ registered ∧ noDetails.AllLe details parent.details then
      some { parent with client, scopes, details }
    else none

/-- **The other mistake: copy the parent** — narrowing is checked, then
ignored, and the child gets everything the parent had. A refresh asked to
downscope away from `catalogue:write` keeps it. -/
def deriveCopyParent : Minter Empty := fun parent client scopes details =>
  if scopes ⊆ parent.scopes ∧ noDetails.AllLe details parent.details then
    some { parent with client }
  else none

/-! Fixtures: catalogue-shaped scopes, a grant holding only `catalogue:read`. -/
namespace Fixture
def tRead : Oauth.ScopeToken := ⟨"catalogue:read", by decide⟩
def tWrite : Oauth.ScopeToken := ⟨"catalogue:write", by decide⟩
def readOnly : Oauth.ScopeSet := ⟨[tRead], by decide⟩
def readWrite : Oauth.ScopeSet := ⟨[tRead, tWrite], by decide⟩
def specParent : Grant Empty :=
  { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", "owner"⟩, client := .ofOpaque "claude",
    details := [], scopes := readOnly }

end Fixture
open Fixture

/-- **Below the parent** — rejects the minter that checks the client's
registered scopes: a grant of `catalogue:read` refreshed into
`catalogue:write`. -/
def deriveSpec : Formality.Spec (Minter Empty) where
  prop := Derives noDetails
  impl := derive noDetails
  satisfies := derive_derives
  counter := deriveAgainstRegistered readWrite
  rejects := by
    intro h
    have hx : deriveAgainstRegistered readWrite specParent (.ofOpaque "claude") readWrite [] =
        some { specParent with scopes := readWrite } := by
      unfold deriveAgainstRegistered
      rw [ite_eq_left ⟨Oauth.ScopeSet.subset_refl _, trivial⟩]
      rfl
    have := (h _ _ _ _ _ hx).1.scopes tWrite (by decide)
    exact absurd this (by decide)

/-- **Below the request** — rejects the minter that copies the parent: a
`catalogue:read` grant asked to downscope to no scope keeps `catalogue:read`. -/
def deriveRequestSpec : Formality.Spec (Minter Empty) where
  prop := Derives noDetails
  impl := derive noDetails
  satisfies := derive_derives
  counter := deriveCopyParent
  rejects := by
    intro h
    have hx : deriveCopyParent specParent (.ofOpaque "sub") ∅ [] =
        some { specParent with client := .ofOpaque "sub" } := by
      unfold deriveCopyParent
      rw [ite_eq_left ⟨Oauth.ScopeSet.empty_subset _, trivial⟩]
    have := (h _ _ _ _ _ hx).2.2.1 tRead (by decide)
    exact Oauth.ScopeSet.not_mem_empty _ this

end Authz
