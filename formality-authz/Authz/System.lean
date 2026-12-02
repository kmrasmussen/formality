-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Pep

public section
@[expose] section

/-!
# `Authz.System` — no message is ever stored that the tenant did not consent to

`run_sound` is about one transaction. The scenario's promise is about the
whole life of the grant: *whatever the agent does, over any number of tool
calls, interleaved with whatever else happens in the database, no message is
ever stored under the tenant's grant that they did not consent to — in kind,
count, recipient and window.*

## The model of the world

`Reachable g rs s log` — store `s` is reachable, and `log` records each
message written under `g` together with the store it was written against.
Three steps:

* `init` — a store with nothing charged to `g` yet (the moment of consent);
* `agent` — an agent presents **any verified access token** (for this resource
  server) and runs **any body at all**, at any time. The token may name `g`,
  another grant, or a grant that has been revoked; the PEP loads whichever row
  it names (F6(b), F11). The agent is the adversary here; the theorem
  quantifies over its behaviour;
* `world` — **anything else** happens: landlords edit listings, other tenants
  send messages, listings are deleted, **the tenant revokes the grant**. The
  restrictions: it leaves the ledger rows charged to `g` exactly as they were,
  the grant table's rows for `g.id` are still `g` (active or revoked — nothing
  rewrites what was consented), and revocation is absorbing (nothing un-revokes).

Since 2026-10-14 (F11), the agent step takes a `VerifiedAccess`, not a grant,
and two conclusions were added: every write happened against a store in which
`g`'s row was ACTIVE (`reachable_sound`, fourth conjunct), and once the row is
revoked the log never grows again (`revoked_log_frozen`). Together they are
S3 against CONCURRENT revocation: each transaction sees one store
(`SqliteSerializableWrites`), and a transaction serialized after the revoking
one sees it revoked.

## What the `world` restriction means, said plainly

It is the assumption `LedgerOnlyThroughPep`: **nothing but the PEP
writes or deletes rows charged to a grant.** Two consequences worth stating:

* **The ledger must be append-only.** If a tenant could delete a sent message
  and the budget were `COUNT(*)` over live messages, deletion would refund the
  budget: "at most 5" would become "at most 5 at a time". The model forbids
  that by the restriction; the real schema must forbid it by a separate,
  append-only ledger table that message deletion does not touch.
* **Another code path with raw DB access is outside the theorem.** In the real
  system this is the same wall as the first application's `Participant` ("nobody
  adds an unguarded query to `Chat.Persistence`") and the right fix is the same one:
  the ledger table's write capability is not exported outside the PEP. In the
  SQL layer that is a module boundary, not a theorem.
-/

namespace Authz

open Oauth.AccessToken

/-- The grant table's rows for `g.id` are `g` itself (in either status). -/
def RowsOf (g : Grant ContactLandlord) (s : Store roomie) : Prop := ∀ row ∈ s.grants, row.grant.id = g.id → row.grant = g

/-- `g` is revoked in `s`: every row of it is. (Rows are found by their own id,
which a token names; a grant may have several since D3 — `Authz.Supersede`.) -/
def IsRevoked (g : Grant ContactLandlord) (s : Store roomie) : Prop :=
  ∀ row ∈ s.grants, row.grant.id = g.id → row.status = .revoked

/-- `g` is active in `s`: some row of it is. -/
def IsActive (g : Grant ContactLandlord) (s : Store roomie) : Prop :=
  ∃ row ∈ s.grants, row.grant.id = g.id ∧ row.status = .active

/-- The messages of an outcome charged to `g`. -/
def chargedTo (g : Grant ContactLandlord) (ms : List Message) : List Message := ms.filter (·.grant == g.id)

/-- One step of the grant's life. -/
inductive Step (g : Grant ContactLandlord) (rs : String) : Store roomie → List (Store roomie × Message) → Store roomie → List (Store roomie × Message) → Prop where
  | agent {s : Store roomie} {log : List (Store roomie × Message)} {jwks : Jose.JwkSet} {x : Expected}
      {ε : Effects.Footprint Effect} (v : VerifiedAccess jwks x) (hx : x.resource.toString = rs)
      (body : Body roomie ε Unit) :
      Step g rs s log (s.commit (run v s body).written)
        (log ++ (chargedTo g (run v s body).written).map (s, ·))
  | world {s : Store roomie} {log : List (Store roomie × Message)} (s' : Store roomie) :
      s'.data.messages.filter (·.grant == g.id) = s.data.messages.filter (·.grant == g.id) →
      RowsOf g s' →
      (IsRevoked g s → IsRevoked g s') →
      Step g rs s log s' log

/-- The life of grant `g` at resource server `rs`. -/
inductive Reachable (g : Grant ContactLandlord) (rs : String) : Store roomie → List (Store roomie × Message) → Prop where
  | init (s : Store roomie) (fresh : ∀ m ∈ s.data.messages, m.grant ≠ g.id) (rows : RowsOf g s) :
      Reachable g rs s []
  | step {s s' : Store roomie} {log log' : List (Store roomie × Message)} :
      Reachable g rs s log → Step g rs s log s' log' → Reachable g rs s' log'

/-- `used` only looks at the rows charged to the grant. -/
theorem used_eq_filter (s : Tables) (gid : GrantId) (i : Nat) :
    used s gid i = ((s.messages.filter (·.grant == gid)).filter (·.detail == i)).length := by
  unfold used
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro m _
  simp [Bool.and_comm]

/-- A token whose grant loads under `RowsOf g` either IS `g` or has another id. -/
theorem loaded_is_g {g g' : Grant ContactLandlord} {s : Store roomie} {x : Expected} {c : AccessClaims}
    (rows : RowsOf g s) (hg : loadGrant s.grants x c = .ok g') (hid : g'.id = g.id) : g' = g := by
  obtain ⟨row, hrow, rfl, _⟩ := loadGrant_ok hg
  exact rows row (List.mem_of_find?_eq_some hrow) hid

/-- Writes under a grant with another id leave `g`'s ledger alone. -/
theorem filter_insertAll_other (g : Grant ContactLandlord) (s : Tables) (ms : List Message)
    (h : ∀ m ∈ ms, m.grant ≠ g.id) :
    (s.insertAll ms).messages.filter (·.grant == g.id) = s.messages.filter (·.grant == g.id) := by
  simp only [Tables.insertAll, List.filter_append]
  have : ms.filter (·.grant == g.id) = [] := by
    rw [List.filter_eq_nil_iff]; intro m hm; simp [h m hm]
  simp [this]

/-- What one agent step does to `g`: either the token loaded `g` (and `run_sound`
applies), or nothing it wrote is charged to `g`. -/
theorem agent_cases {g : Grant ContactLandlord} {s : Store roomie} {jwks : Jose.JwkSet} {x : Expected}
    {ε : Effects.Footprint Effect} (v : VerifiedAccess jwks x) (body : Body roomie ε Unit) (rows : RowsOf g s) :
    loadGrant s.grants x v.claims = .ok g ∨ ∀ m ∈ (run v s body).written, m.grant ≠ g.id := by
  cases hl : loadGrant s.grants x v.claims with
  | error e => right; intro m hm; rw [run_refused v s body hl] at hm; cases hm
  | ok g' =>
    by_cases hid : g'.id = g.id
    · left; rw [loaded_is_g rows hl hid]
    · right
      intro m hm
      obtain ⟨g'', hl', hm'⟩ := run_charged v s body m hm
      rw [hl] at hl'; cases hl'
      rw [hm']; exact hid

/-- **The end-to-end theorem.** In every reachable state:

1. no consented entry is overspent — "at most 5" holds, forever;
2. every message ever written under the grant was consented, against the
   store it was written in — right listing filter, right recipient, inside
   the window, not disclosing withheld data;
3. every message charged to the grant that is in the store is one of those —
   nothing charged to the tenant got there any other way;
4. every one of them was written against a store in which the grant's row was
   ACTIVE — no write under a revoked grant, ever. -/
theorem reachable_sound {g : Grant ContactLandlord} {rs : String} {s : Store roomie} {log : List (Store roomie × Message)}
    (h : Reachable g rs s log) :
    WithinBudget g s.data ∧ (∀ e ∈ log, Consented g e.1.data rs e.2) ∧
      (∀ m ∈ s.data.messages, m.grant = g.id → ∃ pre, (pre, m) ∈ log) ∧
      (∀ e ∈ log, IsActive g e.1) ∧ RowsOf g s := by
  induction h with
  | init s fresh rows =>
    refine ⟨?_, by simp, ?_, by simp, rows⟩
    · intro i d _
      have : used s.data g.id i = 0 := by
        unfold used
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro m hm
        simp [fresh m hm]
      omega
    · intro m hm hg; exact absurd hg (fresh m hm)
  | step _ hstep ih =>
    rename_i s s' log log' _
    obtain ⟨hb, hlog, hmem, hact, rows⟩ := ih
    cases hstep with
    | agent v hx body =>
      simp only [commit_data]
      rcases agent_cases v body rows with hg | hother
      · -- The token loaded `g`.
        obtain ⟨hb', hcons⟩ := run_sound v s body g hg hb
        obtain ⟨row, hrow, _, hrg, hst⟩ := loadGrant_mem hg
        refine ⟨hb', ?_, ?_, ?_, rows⟩
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact hlog e he
          · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
            have := hcons m (List.mem_filter.mp hm).1
            rw [← hx]; exact this
        · intro m hm hgm
          simp only [Tables.insertAll, List.mem_append] at hm
          rcases hm with hm | hm
          · obtain ⟨pre, hp⟩ := hmem m hm hgm
            exact ⟨pre, List.mem_append_left _ hp⟩
          · exact ⟨s, List.mem_append_right _ (List.mem_map.mpr
              ⟨m, List.mem_filter.mpr ⟨hm, by simp [hgm]⟩, rfl⟩)⟩
        · intro e he
          rcases List.mem_append.mp he with he | he
          · exact hact e he
          · obtain ⟨m, _, rfl⟩ := List.mem_map.mp he
            exact ⟨row, hrow, by rw [hrg], hst⟩
      · -- Nothing charged to `g`.
        have hnil : chargedTo g (run v s body).written = [] := by
          unfold chargedTo; rw [List.filter_eq_nil_iff]; intro m hm; simp [hother m hm]
        rw [hnil]
        simp only [List.map_nil, List.append_nil]
        have hsame := filter_insertAll_other g s.data _ hother
        refine ⟨?_, hlog, ?_, hact, rows⟩
        · intro i d hd
          rw [used_eq_filter, hsame, ← used_eq_filter]
          exact hb i d hd
        · intro m hm hgm
          have : m ∈ (s.data.insertAll (run v s body).written).messages.filter (·.grant == g.id) :=
            List.mem_filter.mpr ⟨hm, by simp [hgm]⟩
          rw [hsame] at this
          exact hmem m (List.mem_filter.mp this).1 hgm
    | world _ hsame rows' _ =>
      refine ⟨?_, hlog, ?_, hact, rows'⟩
      · intro i d hd
        rw [used_eq_filter, hsame, ← used_eq_filter]
        exact hb i d hd
      · intro m hm hg
        have : m ∈ s'.data.messages.filter (·.grant == g.id) := List.mem_filter.mpr ⟨hm, by simp [hg]⟩
        rw [hsame] at this
        exact hmem m (List.mem_filter.mp this).1 hg

/-- A revoked `g` loads for no token: whichever row a token names, the row
`loadGrant` would return `g` from is a row of `g`, and every one is revoked. -/
theorem revoked_no_load {g : Grant ContactLandlord} {s : Store roomie} {x : Expected} {c : AccessClaims}
    (hr : IsRevoked g s) : loadGrant s.grants x c ≠ .ok g := by
  intro hg
  obtain ⟨row, hrow, _, hrg, hst⟩ := loadGrant_mem hg
  have := hr row hrow (by rw [hrg])
  rw [hst] at this
  cases this

/-- **Revocation freezes the log.** One step from a store in which `g` is
revoked adds nothing charged to `g` and keeps it revoked — whatever the agent
presents and whatever else happens. -/
theorem step_revoked {g : Grant ContactLandlord} {rs : String} {s s' : Store roomie} {log log' : List (Store roomie × Message)}
    (rows : RowsOf g s) (hr : IsRevoked g s) (h : Step g rs s log s' log') :
    log' = log ∧ IsRevoked g s' := by
  cases h with
  | agent v hx body =>
    rcases agent_cases v body rows with hg | hother
    · exact absurd hg (revoked_no_load hr)
    · have hnil : chargedTo g (run v s body).written = [] := by
        unfold chargedTo; rw [List.filter_eq_nil_iff]; intro m hm; simp [hother m hm]
      refine ⟨by rw [hnil]; simp, hr⟩
  | world _ _ _ habs => exact ⟨rfl, habs hr⟩

/-- Many steps. -/
inductive Steps (g : Grant ContactLandlord) (rs : String) : Store roomie → List (Store roomie × Message) → Store roomie → List (Store roomie × Message) → Prop where
  | refl (s : Store roomie) (log : List (Store roomie × Message)) : Steps g rs s log s log
  | tail {s s' s'' : Store roomie} {log log' log'' : List (Store roomie × Message)} :
      Steps g rs s log s' log' → Step g rs s' log' s'' log'' → Steps g rs s log s'' log''

theorem step_rows {g : Grant ContactLandlord} {rs : String} {s s' : Store roomie} {log log' : List (Store roomie × Message)}
    (rows : RowsOf g s) (h : Step g rs s log s' log') : RowsOf g s' := by
  cases h with
  | agent v hx body => exact rows
  | world _ _ rows' _ => exact rows'

/-- **S3 against concurrent revocation.** From the moment `g`'s row is revoked,
no sequence of steps — any agent, any token, any body, any other database
activity — adds a single message charged to `g`. -/
theorem revoked_log_frozen {g : Grant ContactLandlord} {rs : String} {s s' : Store roomie} {log log' : List (Store roomie × Message)}
    (rows : RowsOf g s) (hr : IsRevoked g s) (h : Steps g rs s log s' log') :
    log' = log ∧ IsRevoked g s' ∧ RowsOf g s' := by
  induction h with
  | refl => exact ⟨rfl, hr, rows⟩
  | tail _ hstep ih =>
    obtain ⟨hl, hr', rows'⟩ := ih
    obtain ⟨hl', hr''⟩ := step_revoked rows' hr' hstep
    exact ⟨hl'.trans hl, hr'', step_rows rows' hstep⟩

end Authz
