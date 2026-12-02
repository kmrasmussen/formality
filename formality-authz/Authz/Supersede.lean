-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Grant

public section
@[expose] section

/-!
# `Authz.Supersede` — a re-consent replaces the grant it continues (decision D3)

## The defect

Every approved consent used to be a new, independent grant: the old row stayed
active, its tokens valid until expiry, and every ledger keyed by the grant's id
started from zero. An MCP client stepping up re-sends the same
`authorization_details`, so a delegated agent that had spent its
`messagesAtMost` budget could ask again and get the whole budget back: "at most
N in total" became "at most N per consent".

## The decision (2026-10-20): supersede + inherit

A consent for a **chain key** — the client, the principal who consents, the
resource (`ChainKey`) — that already has a grant:

* **supersedes** it: every ACTIVE row of the key is revoked in the approving
  transaction (`supersede`), so the old rows' tokens stop at their next request
  (the PEP reads the row per call, F6(b));
* **inherits** it: the new row continues the old grant's `Grant.id`
  (`chainId`), the key every application's ledger is charged to, so a budget
  counts across step-ups.

Which grant is continued is the NEWEST row of the key **whatever its status**
(`continues`). Continuing only an ACTIVE row would reopen the reset: an agent
can revoke its own grant (replaying its authorization code revokes the row,
RFC 6749 §4.1.2) and then ask again, and a consent with nothing active to
continue would start from zero. So a grant chain is per key, for good: the
consent screen shows what was already used, and a user who wants more approves
a higher cap.

Everything here is generic in the detail type `D`; what a budget IS (and the
theorem that it counts across consents) is the application's —
`OauthAs.StepUp` for the first application.
-/

namespace Authz

/-- **Which grant a consent continues** (D3): the OAuth client, the principal
who consented (`Grant.grantor`, the OIDC identity — not the account number),
and the resource server the grant is for (RFC 8707). -/
structure ChainKey where
  client : Oauth.ClientId
  grantor : Formality.Ownership.Ident
  resource : String
  deriving DecidableEq, Repr

section
variable {D : Type}

/-- A row's chain key. -/
def GrantRow.key (r : GrantRow D) : ChainKey := ⟨r.grant.client, r.grant.grantor, r.resource⟩

/-- The newest of some rows: the greatest row id. SQLite gives a table whose
rows are never deleted increasing row ids, and grant rows are never deleted
(revocation is a status change, F12). Ties keep the earlier row. -/
def newestRow : List (GrantRow D) → Option (GrantRow D)
  | [] => none
  | r :: rs =>
    match newestRow rs with
    | none => some r
    | some r' => if r'.id ≤ r.id then some r else some r'

theorem newestRow_mem : ∀ {l : List (GrantRow D)} {r : GrantRow D}, newestRow l = some r → r ∈ l
  | [], _, h => by cases h
  | a :: l, r, h => by
    unfold newestRow at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · rename_i r' hr'
      split at h
      · cases h; exact List.mem_cons_self ..
      · cases h; exact List.mem_cons_of_mem _ (newestRow_mem hr')

theorem newestRow_none : ∀ {l : List (GrantRow D)}, newestRow l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
    unfold newestRow at h
    split at h <;> (try split at h) <;> cases h

/-- The rows of a key, every status. -/
def GrantTable.ofKey (t : GrantTable D) (k : ChainKey) : GrantTable D := t.filter (·.key == k)

/-- **The row a consent for `k` continues**: the key's newest row, whatever its
status (see the module doc for why not only an active one). -/
def GrantTable.continues (t : GrantTable D) (k : ChainKey) : Option (GrantRow D) :=
  newestRow (t.ofKey k)

/-- **The grant id a new row for `k` carries**: the continued grant's, or — for
the key's first consent — the new row's own id `rid`. -/
def GrantTable.chainId (t : GrantTable D) (k : ChainKey) (rid : GrantId) : GrantId :=
  ((t.continues k).map (·.grant.id)).getD rid

/-- Whether the approval of a row of key `k` revokes `r`. -/
def supersedes (k : ChainKey) (r : GrantRow D) : Bool := r.key == k && r.status == .active

/-- **Supersede**: the table after approving `row` — every active row of
`row`'s key revoked, then `row` appended. The model of the approving
transaction's grant-table writes (`OauthAs.Db.answerTxn`). -/
def GrantTable.supersede (t : GrantTable D) (row : GrantRow D) : GrantTable D :=
  t.map (fun r => if supersedes row.key r then { r with status := .revoked } else r) ++ [row]

theorem mem_supersede {t : GrantTable D} {row r' : GrantRow D} :
    r' ∈ t.supersede row ↔
      r' = row ∨ ∃ r ∈ t, r' = if supersedes row.key r then { r with status := .revoked } else r := by
  simp only [GrantTable.supersede, List.mem_append, List.mem_map, List.mem_singleton]
  constructor
  · rintro (⟨r, hr, rfl⟩ | rfl)
    · exact .inr ⟨r, hr, rfl⟩
    · exact .inl rfl
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact .inr rfl
    · exact .inl ⟨r, hr, rfl⟩

/-- **The approved row is the only active row of its key afterwards.** Every
row the key held before is revoked — the old grants' tokens stop. -/
theorem supersede_only_active {t : GrantTable D} {row r' : GrantRow D}
    (h : r' ∈ t.supersede row) (hk : r'.key = row.key) (ha : r'.status = .active) : r' = row := by
  rcases mem_supersede.mp h with rfl | ⟨r, _, rfl⟩
  · rfl
  · by_cases hs : supersedes row.key r = true
    · rw [ite_eq_left hs] at ha; cases ha
    · rw [ite_eq_right hs] at hk ha
      exact absurd (by simp [supersedes, hk, ha]) hs

/-- Every row of the key that was active is revoked (by row id). -/
theorem supersede_revokes {t : GrantTable D} {row r : GrantRow D} (hr : r ∈ t)
    (hk : r.key = row.key) (ha : r.status = .active) :
    { r with status := .revoked } ∈ t.supersede row :=
  mem_supersede.mpr (.inr ⟨r, hr, by simp [supersedes, hk, ha]⟩)

/-- Rows of other keys are untouched. -/
theorem supersede_other {t : GrantTable D} {row r : GrantRow D} (hr : r ∈ t) (hk : r.key ≠ row.key) :
    r ∈ t.supersede row :=
  mem_supersede.mpr (.inr ⟨r, hr, by simp [supersedes, hk]⟩)

/-- Superseding changes nothing but statuses, and only to `revoked`. -/
theorem supersede_old {t : GrantTable D} {row r' : GrantRow D} (h : r' ∈ t.supersede row) (hne : r' ≠ row) :
    ∃ r ∈ t, r'.id = r.id ∧ r'.grant = r.grant ∧ r'.resource = r.resource ∧
      (r'.status = .active → r.status = .active ∧ r' = r) := by
  rcases mem_supersede.mp h with rfl | ⟨r, hr, rfl⟩
  · exact absurd rfl hne
  · refine ⟨r, hr, ?_⟩
    split
    · exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
    · exact ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩⟩

theorem continues_mem {t : GrantTable D} {k : ChainKey} {r : GrantRow D} (h : t.continues k = some r) :
    r ∈ t ∧ r.key = k := by
  have := newestRow_mem h
  simp only [GrantTable.ofKey, List.mem_filter, beq_iff_eq] at this
  exact this

theorem continues_none {t : GrantTable D} {k : ChainKey} (h : t.continues k = none) :
    ∀ r ∈ t, r.key ≠ k := by
  intro r hr hk
  have := newestRow_none h
  have hm : r ∈ t.ofKey k := List.mem_filter.mpr ⟨hr, by simp [hk]⟩
  rw [this] at hm; cases hm

/-- The new row's grant id is a grant id of its key — or, for the key's first
consent, its own row id. -/
theorem chainId_cases (t : GrantTable D) (k : ChainKey) (rid : GrantId) :
    (∃ r ∈ t, r.key = k ∧ t.chainId k rid = r.grant.id) ∨
      ((∀ r ∈ t, r.key ≠ k) ∧ t.chainId k rid = rid) := by
  unfold GrantTable.chainId
  cases h : t.continues k with
  | some r => exact .inl ⟨r, (continues_mem h).1, (continues_mem h).2, rfl⟩
  | none => exact .inr ⟨continues_none h, rfl⟩

end

end Authz
