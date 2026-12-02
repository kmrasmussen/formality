-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pep

public section
@[expose] section

/-!
# `Authz.Slice` — what the PEP can observe, and why that is the refinement

`run v s body` reads four things from `s`: the grant row the token names, the
listings, that grant's tenant's account, and the ledger rows charged to that
grant. Nothing else. `run_slice` states it: running against the **slice** of
the store made of exactly those rows gives the same outcome as running against
the whole store.

That is the step from the model to SQLite. The SQL binding's transaction
SELECTs exactly the slice, builds a model store from the rows, runs
the PEP, and INSERTs what it wrote — all inside one `BEGIN IMMEDIATE`. If the
rows decode to the model store's slice (that binding's stated assumption,
`Faithful`), then by `run_slice` the
INSERTs are exactly `(run v s body).written` — and every theorem about `run`
(`run_sound`, `sendEndpoint_exact`, `reachable_sound`) is about the statements
the database actually executes.

Why a slice rather than a statement-by-statement compilation:
the slice is four SELECTs whose meaning is a fact about the model, and the
PEP runs unchanged on the snapshot, so the model theorems transfer by ONE
lemma instead of a second semantics of `Prog`. The cost is that all listings
are read (a body may read any listing); per-statement compilation is the
scalable version and stays the plan for a large table.
-/

namespace Authz

open Oauth.AccessToken

/-- **The slice of the first application's tables a grant `gid` whose tenant is `t` can
observe**: every listing, the tenant's account, the ledger rows charged to
the grant. -/
def Tables.slice (s : Tables) (gid : GrantId) (t : Nat) : Tables :=
  { listings := s.listings
  , accounts := s.accounts.filter (·.id.val == t)
  , messages := s.messages.filter (·.grant == gid) }

/-- **The slice of the store**: that, and the grant row the token names. Two
ids, since D3: the token names a ROW (`rid`), the ledger is charged to that
row's GRANT (`gid`), which a superseding row shares with the rows it
continued. -/
def Store.slice (s : Store roomie) (rid : Nat) (gid : GrantId) (t : Nat) : Store roomie :=
  { grants := s.grants.filter (·.id == rid), data := s.data.slice gid t }

theorem slice_grant? (s : Store roomie) (rid : Nat) (gid : GrantId) (t : Nat) :
    (s.slice rid gid t).grants.grant? rid = s.grants.grant? rid := by
  simp only [GrantTable.grant?, Store.slice]
  exact find?_filter_self (fun r : GrantRow ContactLandlord => r.id == rid) s.grants

theorem slice_secrets? (s : Tables) (gid : GrantId) (t : Nat) : (s.slice gid t).secrets? t = s.secrets? t := by
  simp only [Tables.secrets?, Tables.slice]
  rw [find?_filter_self (·.id.val == t) s.accounts]

theorem slice_owner? (s : Tables) (gid : GrantId) (t : Nat) : (s.slice gid t).owner? t = s.owner? t := by
  simp only [Tables.owner?, Tables.slice]
  rw [find?_filter_self (·.id.val == t) s.accounts]

theorem slice_listing? (s : Tables) (gid : GrantId) (t : Nat) : (s.slice gid t).listing? = s.listing? := rfl

theorem slice_used (s : Tables) (gid : GrantId) (t i : Nat) : used (s.slice gid t) gid i = used s gid i := by
  simp only [used, Tables.slice, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro m _
  cases h : m.grant == gid <;> simp

/-- `loadGrant` reads only the grant row the token names. -/
theorem slice_loadGrant (s : Store roomie) (gid : GrantId) (t : Nat) (x : Expected) (c : AccessClaims) :
    loadGrant (s.slice c.grantId gid t).grants x c = loadGrant s.grants x c := by
  unfold loadGrant; rw [slice_grant?]

/-! ## Agreement: two table states the PEP cannot tell apart under grant `g` -/

/-- `s₁` and `s₂` agree on everything a step under `g` reads. The listings
through `listing?` only — the one way a step reads them — so two tables
holding the same listings in another order agree (the SQL binding's snapshot
canonicalises its answer's order, `Authz.Sql.canonical`). Until 2026-11-29
this clause was `s₁.listings = s₂.listings`, an order the PEP never reads. -/
def Agree (g : Grant ContactLandlord) (s₁ s₂ : Tables) : Prop :=
  s₁.listing? = s₂.listing? ∧ s₁.secrets? g.tenant = s₂.secrets? g.tenant ∧
    (∀ i, used s₁ g.id i = used s₂ g.id i) ∧ s₁.owner? g.tenant = s₂.owner? g.tenant

theorem Agree.listing? {g : Grant ContactLandlord} {s₁ s₂ : Tables} (h : Agree g s₁ s₂) :
    s₁.listing? = s₂.listing? := h.1

theorem Agree.insert {g : Grant ContactLandlord} {s₁ s₂ : Tables} (h : Agree g s₁ s₂) (m : Message) :
    Agree g (s₁.insert m) (s₂.insert m) := by
  refine ⟨h.1, h.2.1, fun i => ?_, h.2.2.2⟩
  rw [used_insert, used_insert, h.2.2.1 i]

theorem Agree.applyAll {g : Grant ContactLandlord} {s₁ s₂ : Tables} (h : Agree g s₁ s₂) (ms : List Message) :
    Agree g (roomie.applyAll s₁ ms) (roomie.applyAll s₂ ms) := by
  induction ms generalizing s₁ s₂ with
  | nil => exact h
  | cons m ms ih => exact ih (h.insert m)

/-- The decision is the same in agreeing tables. -/
theorem Agree.covered {g : Grant ContactLandlord} {s₁ s₂ : Tables} (h : Agree g s₁ s₂) (q : AccessRequest) :
    Covered g s₁ q = Covered g s₂ q := by
  unfold Covered
  rw [h.listing?, h.2.1]
  have hu : used s₁ g.id = used s₂ g.id := funext h.2.2.1
  rw [hu]

/-- Agreeing tables admit the same messages from the tenant's outbox — the
only outbox the application's denotation writes to (`messageOf`). -/
theorem Agree.admitted {g : Grant ContactLandlord} {s₁ s₂ : Tables} (h : Agree g s₁ s₂)
    (ms : List Message) (hs : ∀ m ∈ ms, m.sender.val = g.tenant) :
    Admitted (A := roomie) g s₁ ms ↔ Admitted (A := roomie) g s₂ ms := by
  rw [admitted_iff, admitted_iff]
  constructor
  · intro h1 m hm; rw [hs m hm, ← h.2.2.2, ← hs m hm]; exact h1 m hm
  · intro h2 m hm; rw [hs m hm, h.2.2.2, ← hs m hm]; exact h2 m hm

/-- **A step cannot tell agreeing tables apart.** -/
theorem step_agree {g : Grant ContactLandlord} {ctx : Ctx} {s₁ s₂ : Tables} (h : Agree g s₁ s₂)
    (e : Call g) : step (A := roomie) g ctx s₁ e = step (A := roomie) g ctx s₂ e := by
  have hn : NeedHeld (A := roomie) g ctx s₁ e ↔ NeedHeld (A := roomie) g ctx s₂ e := by
    cases e with
    | readListing id => exact Iff.rfl
    | send i => show Covered g s₁ _ ↔ Covered g s₂ _; rw [h.covered]
  have hd : Call.denote g ctx s₁ e = Call.denote g ctx s₂ e := by
    cases e with
    | readListing id => simp only [Call.denote, h.listing?]
    | send i => simp only [Call.denote, h.listing?]
  -- Whatever a call denotes is sent from the tenant's outbox.
  have hsend : ∀ r ws, Call.denote g ctx s₂ e = some (r, ws) → ∀ m ∈ ws, m.sender.val = g.tenant := by
    intro r ws hd' m hm
    have hw := congrArg (fun o => o.map Prod.snd) hd'
    cases e with
    | readListing id =>
      simp only [Call.denote, Option.map_some, Option.some.injEq] at hw
      rw [← hw] at hm; cases hm
    | send i =>
      simp only [Call.denote] at hw
      split at hw
      · cases hw
      · rename_i l _
        cases hmf : messageFor? g (i.request ctx) l with
        | none => rw [hmf] at hw; cases hw
        | some m' =>
          rw [hmf] at hw
          simp only [Option.map_some, Option.some.injEq] at hw
          rw [← hw] at hm
          obtain ⟨_, rfl⟩ := messageFor?_eq_some hmf
          rw [List.mem_singleton.mp hm]; rfl
  have hd' : roomie.denote g ctx s₁ e = roomie.denote g ctx s₂ e := hd
  unfold step
  rw [hd']
  by_cases hn₂ : NeedHeld (A := roomie) g ctx s₂ e
  · rw [ite_eq_left (hn.mpr hn₂), ite_eq_left hn₂]
    cases hd₂ : roomie.denote g ctx s₂ e with
    | none => rfl
    | some p =>
      obtain ⟨r, ws⟩ := p
      have ha := h.admitted ws (hsend r ws hd₂)
      by_cases h₂ : Admitted (A := roomie) g s₂ ws
      · simp only [ite_eq_left h₂, ite_eq_left (ha.mpr h₂)]
      · simp only [ite_eq_right h₂, ite_eq_right (mt ha.mp h₂)]
  · rw [ite_eq_right (mt hn.mp hn₂), ite_eq_right hn₂]

theorem slice_agree (s : Tables) (g : Grant ContactLandlord) : Agree g (s.slice g.id g.tenant) s :=
  ⟨rfl, slice_secrets? s g.id g.tenant, fun i => slice_used s g.id g.tenant i, slice_owner? s g.id g.tenant⟩

/-- **The PEP observes only the slice.** For a verified token naming a grant
row whose grant is `gid` and whose tenant is `t` (the row's), running against
the slice gives the same outcome as running against the whole store — same
result, same writes. -/
theorem run_slice {jwks : Jose.JwkSet} {x : Expected} {ε : Effects.Footprint Effect} {α : Type}
    (v : VerifiedAccess jwks x) (s : Store roomie) (body : Body roomie ε α) (gid : GrantId) (t : Nat)
    (ht : ∀ g, loadGrant s.grants x v.claims = .ok g → g.id = gid ∧ g.tenant = t) :
    run v (s.slice v.claims.grantId gid t) body = run v s body := by
  unfold run
  rw [slice_loadGrant]
  split
  · rfl
  · rename_i g hg
    unfold runUnder
    split
    · rw [← (ht g hg).2, ← (ht g hg).1]
      exact congrArg outcomeOf (interp_congr (Agree g) (fun _ _ e h => step_agree h e)
        (fun _ _ ws h => h.applyAll ws) (body g) (s.slice v.claims.grantId g.id g.tenant).data s.data (slice_agree s.data g))
    · rfl

end Authz
