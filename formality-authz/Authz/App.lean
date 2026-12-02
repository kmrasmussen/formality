-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Grant
public import Authz.ScopeOrder

public section
@[expose] section

/-!
# `Authz.App` — what an application declares, once

Design decision K1: **authorization belongs to the operation**, and the
operation layer is generic over the application. An application declares,
in ONE value of `App`:

* its RAR entry type `Detail` and its tables `Data` (the grant table is the
  framework's, `Authz.Store`, and no effect can write it);
* its effect **kinds** (`Kind`, finite) and what each kind **needs** from the
  grant (`need`: a scope, or an `authorization_details` entry) — declared per
  kind, never per tool or route, so there is no per-handler flag to forget;
* its **scope hierarchy** (`scopeOrder`, D2): which of its scopes imply which
  (`catalogue:write ⊒ catalogue:read`), or `ScopeOrder.flat` — REQUIRED, with
  no default, like the policy. Every scope decision the framework makes for
  the app goes through it (`Authz.ScopeOrder`);
* its effect **calls** (`Eff g`, indexed by the grant so a call can carry an
  index INTO the grant's entries), their result types, and their kind;
* its policy decision `Covered` over an AuthZEN-shaped request it computes
  from the call (`request`) — budgets and filters ("cards created in 2025")
  live here (K1-b);
* its writes (`Write`, `apply`) and the model semantics of a permitted call
  (`denote`);
* its **policy** (`policy`): a decidable relation "may principal `p` do
  action `a` on resource `r`, given the tables before and after", and which
  `(action, resource)` pairs each write performs. The PEP checks it on EVERY
  write of EVERY call, with `p` the grant's recorded consenting identity
  (`Grant.grantor`, an OIDC `Ident`).

Everything else — the effect language `Prog`, the PEP, and the theorems — is
`Authz.Prog`'s, stated once for every `App`.

## The policy is a REQUIRED field, with no default

"Defaults are not good." `policy` has no default value, so an application
that states no policy does not elaborate (`AuthzExample.Negative` pins the
error). `Formality.Ownership.ownerOnly` is ONE ready-made, proved option an
app must name explicitly; it is not a fallback. Roles, teams or a Cedar
policy set are meant to plug into the same slot as further `Policy` values —
none is built here.

## Why the policy sees the tables before AND after a write

An effect's write need not be the grantor's: the first application's `send` puts a
message in the landlord's inbox. So admission is a property of what is
written, not of the call. And it must admit creation and deletion: a new card
has no owner before the write, a deleted one none after. `ownerOnly`'s rule
(`OwnerOk`): every touched resource is owned by the grantor before or after
the write, and by nobody else at either point. Updating your card, creating
one, deleting one pass; touching anyone else's — or an unowned thing that
stays unowned — does not.
-/

namespace Authz

/-- **What an effect kind needs from the grant.** -/
inductive Need where
  /-- The grant must hold this scope. -/
  | scope (t : Oauth.ScopeToken)
  /-- An `authorization_details` entry must cover the call: the app's
  `Covered`, decided against the LIVE store when the call runs. -/
  | detail
  deriving DecidableEq, Repr

/-- What the PEP knows that the body does not supply: where it runs (the
canonical URI RFC 8707 / MCP bind the token to) and the time. Both come from
the verified token (`ctxOf`), never from the caller. -/
structure Ctx where
  resourceServer : String
  now : Nat

/-- **An application's policy: the slot.** `touches w` is what write `w`
does — the `(action, resource)` pairs it performs; `May p a r before after`
whether principal `p` may perform action `a` on resource `r`, given the
application's tables before and after the call's writes. Decidable, because
the PEP decides it on every write. The principal is always the grant's
recorded consenting identity (`Grant.grantor`). -/
structure Policy (Data Write : Type) where
  Action : Type
  Res : Type
  touches : Write → List (Action × Res)
  May : Formality.Ownership.Ident → Action → Res → Data → Data → Prop
  [decMay : ∀ p a r before after, Decidable (May p a r before after)]

attribute [instance] Policy.decMay

/-- **Ownership of one resource across one effect**: `G` owns it before or
after, and nobody else does at either point. -/
def OwnerOk {P : Type} (G : P) (before after : Option P) : Prop :=
  (before = some G ∨ after = some G) ∧ (before = none ∨ before = some G) ∧
    (after = none ∨ after = some G)

instance {P : Type} [DecidableEq P] (G : P) (b a : Option P) : Decidable (OwnerOk G b a) := by
  unfold OwnerOk; infer_instance

end Authz

namespace Formality.Ownership
open Authz

/-- **`ownerOnly`: a principal may write exactly what it owns** — one
ready-made `Policy`, which an application must CHOOSE (it is no default).
`touches w` is the resources write `w` changes, `owner d r` who owns `r` in
tables `d` (`none`: nobody, or it does not exist). It has a single action:
ownership does not distinguish reading from writing because only writes are
checked. -/
def ownerOnly {Data Write Res : Type} (touches : Write → List Res)
    (owner : Data → Res → Option Ident) : Policy Data Write where
  Action := Unit
  Res := Res
  touches w := (touches w).map ((), ·)
  May p _ r before after := OwnerOk p (owner before r) (owner after r)

/-- What `ownerOnly` admits, unfolded. -/
theorem ownerOnly_may {Data Write Res : Type} (touches : Write → List Res)
    (owner : Data → Res → Option Ident) (p : Ident) (a : Unit) (r : Res) (d d' : Data) :
    (ownerOnly touches owner).May p a r d d' ↔ OwnerOk p (owner d r) (owner d' r) := Iff.rfl

theorem ownerOnly_touches {Data Write Res : Type} (touches : Write → List Res)
    (owner : Data → Res → Option Ident) (w : Write) (ar : Unit × Res) :
    ar ∈ (ownerOnly touches owner (Data := Data)).touches w ↔ ar.2 ∈ touches w := by
  obtain ⟨⟨⟩, r⟩ := ar
  show (PUnit.unit, r) ∈ (touches w).map (fun x => ((), x)) ↔ r ∈ touches w
  rw [List.mem_map]
  exact ⟨fun ⟨x, hx, he⟩ => by cases he; exact hx, fun h => ⟨r, h, rfl⟩⟩

end Formality.Ownership

namespace Authz

/-- **An application, declared once.** See the module docstring. -/
structure App where
  /-- The RAR `authorization_details` entry type. -/
  Detail : Type
  /-- The application's tables (the grant table is not among them). -/
  Data : Type
  /-- Effect kinds. -/
  Kind : Type
  [kindEq : DecidableEq Kind]
  /-- Every kind, for metadata (`scopesSupported`). -/
  kinds : List Kind
  mem_kinds : ∀ k, k ∈ kinds
  /-- **What each kind needs** — the one table that decides reachability. -/
  need : Kind → Need
  /-- **The scope hierarchy — REQUIRED, no default** (D2, 2026-10-20). A
  scope `need` names is held by a token holding any scope that implies it
  (`ScopeOrder.Held`); `ScopeOrder.flat` is the explicit "none". -/
  scopeOrder : ScopeOrder
  /-- Effect calls under grant `g`, with their arguments. -/
  Eff : Grant Detail → Type
  kind : {g : Grant Detail} → Eff g → Kind
  Ret : {g : Grant Detail} → Eff g → Type
  /-- The AuthZEN request a call is decided on. -/
  Req : Type
  /-- PEP/PDP agreement: the request is computed from the call and the PEP's
  context, never assembled by a handler. -/
  request : (g : Grant Detail) → Ctx → Eff g → Req
  /-- **The decision** for `.detail`-gated calls, over the live tables. -/
  Covered : Grant Detail → Data → Req → Prop
  [decCovered : ∀ g d q, Decidable (Covered g d q)]
  Write : Type
  apply : Data → Write → Data
  /-- The model semantics of a call the PEP has permitted: its result and its
  writes, or `none` (the call names nothing — refused as `denied`). -/
  denote : (g : Grant Detail) → Ctx → Data → (e : Eff g) → Option (Ret e × List Write)
  /-- **The policy — REQUIRED, no default.** -/
  policy : Policy Data Write
  /-- **The scopes whose consent governs a denied request**: when the app's
  decision does not cover request `q`, which
  scopes a client should ask for again so that the resource owner is shown
  the consent that would cover it. A surface that answers a denial with a
  step-up challenge (MCP's `403 insufficient_scope`, RFC 6750 §3.1) names
  these. The default — none — is right for an app whose `.detail` grants come
  only from clients that send `authorization_details` themselves:
  no scope helps such a denial. An app whose authorization server implies a
  detail from a scope (`Authz.Rar.Registry.implied`) names that scope, and
  proves the two agree (the card app's `stepUp_implies`). This is the one place
  the step-up BRIDGE for budgets is declared; it is an extension, not a
  standard (the RAR bridge). -/
  deniedScope : Req → Oauth.ScopeSet := fun _ => ∅

attribute [instance] App.kindEq App.decCovered

namespace App
variable (A : App)

/-- Apply writes in order. -/
def applyAll (d : A.Data) (ws : List A.Write) : A.Data := ws.foldl A.apply d

@[simp] theorem applyAll_nil (d : A.Data) : A.applyAll d [] = d := rfl

theorem applyAll_append (d : A.Data) (ws ws' : List A.Write) :
    A.applyAll d (ws ++ ws') = A.applyAll (A.applyAll d ws) ws' := by
  simp [applyAll, List.foldl_append]

/-- The scope a kind needs, if it is scope-gated. -/
def scopeOf (k : A.Kind) : Option Oauth.ScopeToken :=
  match A.need k with
  | .scope t => some t
  | .detail => none

/-- **`scopes_supported`** (RFC 9728 §2, RFC 8414 §2): every scope some kind
needs, and every scope the hierarchy mentions (a broader scope no kind names
directly — an `admin` implying the rest — is grantable, so it is supported) —
EACH ONCE. Several kinds may need one scope (the card app's five writes all need
`catalogue:write`); the document lists a set, so it goes through `ScopeSet`.

TheoDD-comment-required: made unrepresentable — the list is a `ScopeSet`'s,
whose `nodup` field is the property (`scopesSupported_nodup`). The bug: it was
`kinds.filterMap scopeOf`, which repeated a scope once per kind needing it —
the card app's metadata listed `catalogue:write` five times, and an MCP client
choosing scopes from it (`Discovery.initialScopes`) requested it five times.
Found by an end-to-end run's first protected-resource-metadata fetch. -/
def scopesSupported : List Oauth.ScopeToken :=
  (Oauth.ScopeSet.ofList (A.kinds.filterMap A.scopeOf ++ A.scopeOrder.scopes)).toList

theorem scopesSupported_nodup : A.scopesSupported.Nodup := (Oauth.ScopeSet.ofList _).nodup

/-- **`scopes_supported` is the declaration**: the scopes the needs table names
and the scopes the hierarchy mentions — nothing else. -/
theorem mem_scopesSupported (t : Oauth.ScopeToken) :
    t ∈ A.scopesSupported ↔ (∃ k, A.need k = .scope t) ∨ t ∈ A.scopeOrder.scopes := by
  unfold scopesSupported scopeOf
  rw [← Oauth.ScopeSet.mem_def, Oauth.ScopeSet.mem_ofList, List.mem_append]
  simp only [List.mem_filterMap]
  constructor
  · rintro (⟨k, _, hk⟩ | h)
    · refine .inl ⟨k, ?_⟩
      split at hk <;> simp_all
    · exact .inr h
  · rintro (⟨k, hk⟩ | h)
    · exact .inl ⟨k, A.mem_kinds k, by simp [hk]⟩
    · exact .inr h

/-- Every scope a kind needs is supported. -/
theorem need_mem_scopesSupported {k : A.Kind} {t : Oauth.ScopeToken} (h : A.need k = .scope t) :
    t ∈ A.scopesSupported :=
  (A.mem_scopesSupported t).mpr (.inl ⟨k, h⟩)

/-- **A scope a token holds through the hierarchy, and does not literally
contain, is supported** — the order cannot conjure a scope outside the
document. -/
theorem held_mem_scopesSupported {S : Oauth.ScopeSet} {t : Oauth.ScopeToken}
    (h : A.scopeOrder.Held S t) (hn : t ∉ S) : t ∈ A.scopesSupported :=
  (A.mem_scopesSupported t).mpr (.inr (h.mem_or_scopes.resolve_left hn))

end App

end Authz
