-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Graph.Decide
public import Oauth.Scope

public section
@[expose] section

/-!
# `Authz.ScopeOrder` — an application's scope hierarchy, declared once

The MCP authorization draft (2026-09-22, §Scope Challenge Handling; catalogue
row `idx#step-up#hierarchy`) says a server **MUST account for scope
hierarchies**: where a broader scope implies a narrower one, a token holding
the broader scope is sufficient for an operation needing the narrower. Until
2026-10-20 nothing in this stack had an order on scopes — the PEP's need check,
the MCP tool listing and the `403`'s missing set were each plain membership,
so a `catalogue:write` token was refused `list_cards`.

Since 2026-10-20: **an app-declared scope preorder.** Each
application declares which of its scopes imply which; the PEP's need check
(`Authz.NeedHeld`), the footprint's missing set (`Authz.missingFrom`) and the
MCP dispatcher's pre-call refusal (`McpAuthz.AuthorizedTool.permittedBy`) all decide through the one
relation here, `ScopeOrder.Held`. A flat vocabulary is the trivial
declaration, `ScopeOrder.flat`, and it must be SAID (`App.scopeOrder` has no
default).

## The shape

An order is given by its **generators**, `(broader, narrower)` pairs. The
relation `Implies` is their reflexive-transitive closure — reachability in
`Graph.Digraph.ofPairs` — so it is a preorder by construction
(`Implies.refl`, `Implies.trans`), it contains every generator
(`Implies.of_gen`), and it is the LEAST such relation (`Implies.least`): the
closure, characterised rather than asserted. Cycles are allowed (two scopes
that imply each other are aliases); it is a preorder, not necessarily a
partial order.

`Implies` is decided TOTALLY by `Graph.Digraph.reaches`, which is complete on
every finite digraph (`Graph.Digraph.reaches_iff`) — no certificate, no
"unknown".

`Held S t` — "a token holding the scopes `S` holds `t`" — is `∃ h ∈ S, h ⊒ t`.
It only ever WIDENS membership (`Held.of_mem`), and under the flat order it IS
membership (`flat_held_iff`): an application that declares no hierarchy
decides exactly as before.

## The vocabulary is not written again

The scopes an order mentions (`scopes`) are part of the application's
`scopes_supported` (`Authz.App.scopesSupported`), beside the scopes its kinds
need. There is no third list: the needs table and the generators are the
declaration, and the document is computed from them (an authorization
server's configured string would be a second copy).
-/

namespace Authz

open Graph

/-- **An application's scope hierarchy, by its generators.** `(b, n)` reads
"holding `b` implies holding `n`" — `catalogue:write ⊒ catalogue:read`. -/
structure ScopeOrder where
  implies : List (Oauth.ScopeToken × Oauth.ScopeToken)
  deriving Repr

namespace ScopeOrder

/-- **The flat vocabulary**: no scope implies another. Under it `Held` is
membership (`flat_held_iff`). An application with no hierarchy declares THIS —
explicitly. -/
def flat : ScopeOrder := ⟨[]⟩

variable (o : ScopeOrder)

/-- The generators as a digraph: an edge `b → n` per pair. -/
def graph : Digraph Oauth.ScopeToken := Digraph.ofPairs o.implies

/-- **`o.Implies b n`, "`b ⊒ n`"**: holding `b` implies holding `n` — the
reflexive-transitive closure of the generators. -/
def Implies (b n : Oauth.ScopeToken) : Prop := Reach o.graph b n

/-- `Implies`, decided — completely, cycles included (`Digraph.reaches_iff`). -/
instance (b n : Oauth.ScopeToken) : Decidable (o.Implies b n) := o.graph.decReach b n

variable {o}

/-! ## A preorder: the reflexive-transitive closure of the generators -/

theorem Implies.refl (t : Oauth.ScopeToken) : o.Implies t t := Reach.refl t

theorem Implies.trans {a b c : Oauth.ScopeToken} (h₁ : o.Implies a b) (h₂ : o.Implies b c) :
    o.Implies a c := Reach.trans h₁ h₂

instance : Trans o.Implies o.Implies o.Implies := ⟨Implies.trans⟩

/-- Every generator holds. -/
theorem Implies.of_gen {b n : Oauth.ScopeToken} (h : (b, n) ∈ o.implies) : o.Implies b n :=
  Reach.one (Digraph.mem_out_ofPairs.mpr h)

/-- **`Implies` is the LEAST preorder containing the generators** — so it adds
no implication the application did not declare or that a preorder would not
force. -/
theorem Implies.least {R : Oauth.ScopeToken → Oauth.ScopeToken → Prop} (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (hgen : ∀ e ∈ o.implies, R e.1 e.2)
    {b n : Oauth.ScopeToken} (h : o.Implies b n) : R b n :=
  Reach.least_ofPairs hrefl htrans hgen h

/-- **The scopes the order mentions** — part of `scopes_supported`. -/
def scopes (o : ScopeOrder) : List Oauth.ScopeToken := o.implies.flatMap fun e => [e.1, e.2]

theorem mem_scopes {t : Oauth.ScopeToken} : t ∈ o.scopes ↔ ∃ e ∈ o.implies, e.1 = t ∨ e.2 = t := by
  unfold scopes
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨e, he, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩
  · rintro ⟨e, he, h⟩; exact ⟨e, he, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩

/-- A strict implication relates two scopes the order mentions. -/
theorem Implies.eq_or_scopes {b n : Oauth.ScopeToken} (h : o.Implies b n) :
    b = n ∨ (b ∈ o.scopes ∧ n ∈ o.scopes) := by
  rcases Reach.ends_ofPairs h with h | ⟨⟨e, he, h1⟩, ⟨e', he', h2⟩⟩
  · exact .inl h
  · exact .inr ⟨mem_scopes.mpr ⟨e, he, .inl h1⟩, mem_scopes.mpr ⟨e', he', .inr h2⟩⟩

/-- Under the flat order a scope implies only itself. -/
theorem flat_implies_iff {b n : Oauth.ScopeToken} : flat.Implies b n ↔ b = n :=
  ⟨Reach.ofPairs_nil, fun h => h ▸ Implies.refl b⟩

/-! ## `Held`: THE relation every scope decision uses -/

/-- **`o.Held S t`: a token holding the scopes `S` holds `t`** — some scope in
`S` implies it. The PEP's need check, the missing set and the tool listing
are all this, and only this. -/
def Held (o : ScopeOrder) (S : Oauth.ScopeSet) (t : Oauth.ScopeToken) : Prop :=
  ∃ h ∈ S.toList, o.Implies h t

instance (S : Oauth.ScopeSet) (t : Oauth.ScopeToken) : Decidable (o.Held S t) :=
  inferInstanceAs (Decidable (∃ h ∈ S.toList, o.Implies h t))

/-- **A scope in the set is held** — the hierarchy only ever widens
membership; it never refuses what membership grants. -/
theorem Held.of_mem {S : Oauth.ScopeSet} {t : Oauth.ScopeToken} (h : t ∈ S) : o.Held S t :=
  ⟨t, h, Implies.refl t⟩

/-- What is held is held under every larger set. -/
theorem Held.mono {S S' : Oauth.ScopeSet} (hs : ∀ x ∈ S, x ∈ S') {t : Oauth.ScopeToken}
    (h : o.Held S t) : o.Held S' t := by
  obtain ⟨x, hx, hxt⟩ := h
  exact ⟨x, hs x hx, hxt⟩

/-- What a held scope implies is held. -/
theorem Held.implies {S : Oauth.ScopeSet} {a b : Oauth.ScopeToken} (h : o.Held S a)
    (hab : o.Implies a b) : o.Held S b := by
  obtain ⟨x, hx, hxa⟩ := h
  exact ⟨x, hx, hxa.trans hab⟩

/-- **The flat order is membership** — the trivial declaration decides as
the stack did before hierarchies. -/
theorem flat_held_iff {S : Oauth.ScopeSet} {t : Oauth.ScopeToken} : flat.Held S t ↔ t ∈ S := by
  constructor
  · rintro ⟨x, hx, hxt⟩
    exact (flat_implies_iff.mp hxt) ▸ hx
  · exact Held.of_mem

/-- A held scope the set does not contain is implied by a DIFFERENT scope the
set contains, which the order mentions. -/
theorem Held.mem_or_scopes {S : Oauth.ScopeSet} {t : Oauth.ScopeToken} (h : o.Held S t) :
    t ∈ S ∨ t ∈ o.scopes := by
  obtain ⟨x, hx, hxt⟩ := h
  rcases hxt.eq_or_scopes with rfl | ⟨_, ht⟩
  · exact .inl hx
  · exact .inr ht

/-- **A scope no generator names as its narrower side is implied only by
itself** — the fact every application used to re-prove for its write scope
(`held_write_iff`, `held_book_iff`, `held_vacation_iff`). -/
theorem implies_eq_of_not_narrower {b t : Oauth.ScopeToken} (ht : ∀ e ∈ o.implies, e.2 ≠ t)
    (h : o.Implies b t) : b = t := by
  unfold Implies at h
  induction h with
  | refl => rfl
  | step hp _ ih =>
    rename_i a b' c
    have hbc := ih ht
    subst hbc
    exact absurd rfl (ht _ (Digraph.mem_out_ofPairs.mp hp))

/-- **…so it is held exactly when it is granted.** `decide` proves the
premise for a concrete order (`∀ e ∈ o.implies, e.2 ≠ t`). -/
theorem held_iff_mem_of_not_narrower {S : Oauth.ScopeSet} {t : Oauth.ScopeToken}
    (ht : ∀ e ∈ o.implies, e.2 ≠ t) : o.Held S t ↔ t ∈ S := by
  constructor
  · rintro ⟨x, hx, hxt⟩
    exact (implies_eq_of_not_narrower ht hxt) ▸ hx
  · exact Held.of_mem

end ScopeOrder

end Authz
