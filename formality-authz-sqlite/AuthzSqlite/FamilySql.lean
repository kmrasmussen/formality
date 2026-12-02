-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Delegation
public import AuthzSqlite.SqlBinding

public section
@[expose] section

/-!
# `Authz.FamilySql` — family revocation on SQLite, tied to `GrantTable.revokeFamily`

`Authz.Sql.revokeFamilyUpdate` revokes a row and the rows derived from it, in
one statement: depth one, which was exact while only a refresh derived (from
its anchor, never from a child). A token exchange derives from a child, down
to the configured cap (`Authz.DelegationPolicy`), so revocation must walk the
family. Orm's `WHERE` has no `IN (SELECT …)` and no recursive CTE (FRAMEWORK
GAP, formality-orm), so the walk is a transaction:

1. **the frontier walk** (`familyTxn`): `SELECT id FROM authz_grants WHERE
   derived_from = ?₁ OR …` once per level, `pol.maxDepth` levels at most,
   stopping at an empty frontier — the SELECTs of `GrantTable.family`;
2. **one UPDATE** (`revokeIdsUpdate`): `status = 'revoked' WHERE id = ?₁ OR
   …` over every id found.

Both run inside the caller's `BEGIN IMMEDIATE` transaction, so no row can be
derived between the walk and the UPDATE: there is no instant at which a
parent is revoked and a descendant is not.

## How it is tied to the model, as the contact-landlord example's binding is

* **reads** — `familyTxn_value`: relative to `ChildrenFaithful` (SQLite
  answers each frontier SELECT with the ids of the model's children, in any
  order), the walk computes the model's `GrantTable.family`, up to order. A
  hypothesis about what SQLite answers, as `FaithfulAt` is, never an axiom.
* **write** — `revokeIds_exact`: under Orm's reference semantics
  (`Orm.Rows`), the UPDATE on the row image of any grant table is the row
  image of `GrantTable.revokeIds` — for ids below 2⁶³, which is where SQLite's
  `INTEGER` and the model's `Nat` agree.
* **together** — `revokeFamilyTxn_rows`: the transaction moves the image of a
  table to the image of `GrantTable.revokeFamily`, so `revokeFamily_revokes`
  and `revokeFamily_inactive` are statements about the rows SQLite holds.
* **the oracle** — `authzrace` runs the transaction on a real SQLite file and
  checks a grandchild three levels down is revoked and a sibling family is
  not (and that `revokeFamilyUpdate` leaves the grandchild live).
-/

namespace Authz.Sql

open Orm

/-! ## The statements -/

/-- `col = i OR col = j OR …` over a nonempty id list. -/
def idsCond (c : ColRef grantsT) (hc : c.col.type = .int) (i : Nat) (is : List Nat) : Cond grantsT :=
  is.foldl (fun acc j => .or acc (.eq c (hc ▸ Int64.ofNat j))) (.eq c (hc ▸ Int64.ofNat i))

/-- One level of the walk: the rows derived from any of `i :: is`. -/
def childrenSel (i : Nat) (is : List Nat) : Select grantsT :=
  { project := [gId], where? := some (idsCond gDerived rfl i is) }

/-- Revoke the rows `i :: is` — a status change, never a delete (F12). -/
def revokeIdsUpdate (i : Nat) (is : List Nat) : Update grantsT :=
  { set := [⟨gStatus, statusWire .revoked⟩], where? := some (idsCond gId rfl i is) }

/-- **The frontier walk**, `n` levels down from `f`: the family's ids, the
frontier first. -/
def familyTxn {ε : Type} (onCorrupt : String → ε) : Nat → List Nat → Txn ε (List Nat)
  | 0, f => .done f
  | _ + 1, [] => .done []
  | n + 1, i :: is => .step (.select (childrenSel i is)) fun rows =>
    match decodeAll (natOf "grant row id") rows with
    | .error w => .abort (onCorrupt w)
    | .ok cs => Txn.bind (familyTxn onCorrupt n cs) fun rest => .done ((i :: is) ++ rest)

/-- **Revoke the rows `f` and their families, down to the cap** — ONE walk
from the whole frontier, then ONE UPDATE. Returns the ids revoked. An empty
frontier issues nothing. (A step-up re-consent supersedes every active row of its key at once.) -/
def revokeFamiliesTxn {ε : Type} (pol : DelegationPolicy) (onCorrupt : String → ε) (f : List Nat) :
    Txn ε (List Nat) :=
  Txn.bind (familyTxn onCorrupt pol.maxDepth f) fun
    | [] => .done []
    | i :: is => .step (.update (revokeIdsUpdate i is)) fun _ => .done (i :: is)

/-- **Revoke row `rid` and its family, down to the cap** — the walk, then one
UPDATE. Returns the ids revoked. The one-row frontier of `revokeFamiliesTxn`. -/
def revokeFamilyTxn {ε : Type} (pol : DelegationPolicy) (onCorrupt : String → ε) (rid : Nat) :
    Txn ε (List Nat) :=
  revokeFamiliesTxn pol onCorrupt [rid]

/-! ## The model, up to order -/

section
variable {D : Type}

/-- **What SQLite is assumed to answer**: each frontier SELECT decodes to the
model's children of that frontier — in any order. A hypothesis, checked by
`authzrace`. -/
def ChildrenFaithful (ans : (s : Statement) → s.Result) (t : GrantTable D) : Prop :=
  ∀ i is, ∃ cs, decodeAll (natOf "grant row id") (ans (.select (childrenSel i is))) = .ok cs ∧
    SameIds cs (t.children (i :: is))

/-- **The walk computes the family**, up to order: no abort, the SELECTs it
issues are one per nonempty level, and the ids it returns are
`GrantTable.family`'s. -/
theorem familyTxn_value {ε : Type} {oc : String → ε} {ans : (s : Statement) → s.Result} {t : GrantTable D}
    (hf : ChildrenFaithful ans t) :
    ∀ n f, ∃ ids, Txn.value ans (familyTxn oc n f) = .ok ids ∧ SameIds ids (t.family n f)
  | 0, f => ⟨f, rfl, fun _ => Iff.rfl⟩
  | n + 1, [] => ⟨[], rfl, by rw [GrantTable.family_nil t]; exact fun _ => Iff.rfl⟩
  | n + 1, i :: is => by
    obtain ⟨cs, hcs, hsame⟩ := hf i is
    obtain ⟨rest, hrest, hrs⟩ := familyTxn_value (oc := oc) hf n cs
    refine ⟨(i :: is) ++ rest, ?_, ?_⟩
    · simp only [familyTxn, Txn.value, hcs, Txn.value_bind, hrest]
    · intro x
      have := GrantTable.family_congr t hsame n x
      simp only [GrantTable.family, List.mem_append, hrs x, this]

end

/-! ## The write half, on Orm's reference semantics -/

section
variable {D : Type}

/-- A nullable integer parameter. -/
def optInt : Option Int64 → Param
  | none => .null
  | some v => .int v

/-- **A grant row, column by column**, as `GrantCodec.insert` binds it. -/
theorem GrantCodec.insert_row (c : GrantCodec D) (r : GrantRow D) : (c.insert r).row =
    [("id", .int (Int64.ofNat r.id)), ("tenant", .int (Int64.ofNat r.grant.tenant)),
     ("client", .text r.grant.client.wire), ("resource", .text r.resource),
     ("status", .text (statusWire r.status)), ("details", .text (c.wire r.grant.details)),
     ("scopes", .text (scopesWire r.grant.scopes)), ("grantor_iss", .text r.grant.grantor.issuer),
     ("grantor_sub", .text r.grant.grantor.subject), ("chain", optInt (GrantCodec.chainWire r)),
     ("derived_from", optInt (r.derivedFrom.map Int64.ofNat))] := by
  simp only [GrantCodec.insert, Insert.row, Insert.params, paramsOfRow, colsOf, List.map,
    Array.toList_append, List.zip]
  rcases hc : GrantCodec.chainWire r with _ | v <;> rcases hd : r.derivedFrom with _ | p <;>
    simp [paramsOfRow.paramOfColumn, Param.ofType, optInt]

-- `GrantCodec.image`, the grant table's row image, is defined beside the
-- runner (`AuthzSqlite.SqlBinding`): the whole database's image
-- (`SqlBinding.rowImage`) puts it in front of the app's.

/-- `Int64.ofNat` is injective below 2⁶³ — where SQLite's `INTEGER` and `Nat`
agree. -/
theorem ofNat_inj_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have := congrArg Int64.toNatClampNeg h
  rwa [Int64.toNatClampNeg_ofNat_of_lt ha, Int64.toNatClampNeg_ofNat_of_lt hb] at this

/-- The `id = ?` test on a grant row's image decides the row id. -/
theorem idEq_compares (c : GrantCodec D) (r : GrantRow D) {j : Nat} (hr : r.id < 2 ^ 63) (hj : j < 2 ^ 63) :
    (c.insert r).row.compares "id" (.int (Int64.ofNat j)) .eq = (r.id == j) := by
  rw [GrantCodec.insert_row]
  simp only [Row.compares, Row.get?, List.find?, Option.map, Option.bind, Param.cmp]
  by_cases h : r.id = j
  · subst h; simp
  · have : Int64.ofNat r.id ≠ Int64.ofNat j := fun he => h (ofNat_inj_small hr hj he)
    have hx : compare (Int64.ofNat r.id) (Int64.ofNat j) ≠ .eq := fun he => this (Std.compare_eq_iff_eq.mp he)
    simp only [beq_self_eq_true]
    cases hc : compare (Int64.ofNat r.id) (Int64.ofNat j) <;> simp_all

/-- `idsCond` is membership, on a grant row's image. -/
theorem idsCond_holds (c : GrantCodec D) (r : GrantRow D) (hr : r.id < 2 ^ 63) :
    ∀ (is : List Nat) (acc : Cond grantsT), (∀ j ∈ is, j < 2 ^ 63) →
      (is.foldl (fun acc j => .or acc (.eq gId (Int64.ofNat j))) acc).holds (c.insert r).row =
        (acc.holds (c.insert r).row || is.contains r.id)
  | [], acc, _ => by simp
  | j :: is, acc, h => by
    simp only [List.foldl_cons]
    rw [idsCond_holds c r hr is _ (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    have he : (Cond.eq gId (Int64.ofNat j)).holds (c.insert r).row = (r.id == j) :=
      idEq_compares c r hr (h j (List.mem_cons_self ..))
    simp only [Cond.holds] at he ⊢
    rw [he, List.contains_cons]
    cases acc.holds (c.insert r).row <;> cases hb : (r.id == j) <;> simp_all

/-- Setting the status column of a grant row's image is the image of the row
with that status. -/
theorem revoke_applyTo (c : GrantCodec D) (r : GrantRow D) (i : Nat) (is : List Nat) :
    (revokeIdsUpdate i is).applyTo (c.insert r).row = (c.insert { r with status := .revoked }).row := by
  rw [GrantCodec.insert_row, GrantCodec.insert_row]
  simp [Update.applyTo, revokeIdsUpdate, Row.set, Assign.param, paramsOfRow.paramOfColumn, Param.ofType,
    GrantCodec.chainWire]

theorem modify_single (n : String) (rs : List Row) (f : List Row → List Row) :
    Rows.modify [(n, rs)] n f = [(n, f rs)] := by
  simp [Rows.modify]

/-- The revoking UPDATE's `WHERE` is membership, on a grant row's image. -/
theorem revoke_where (c : GrantCodec D) (r : GrantRow D) (i : Nat) (is : List Nat) (hr : r.id < 2 ^ 63)
    (hi : ∀ j ∈ i :: is, j < 2 ^ 63) :
    (revokeIdsUpdate i is).where?.all (·.holds (c.insert r).row) = (i :: is).contains r.id := by
  show (idsCond gId rfl i is).holds (c.insert r).row = _
  unfold idsCond
  rw [idsCond_holds c r hr is _ (fun j hj => hi j (List.mem_cons_of_mem _ hj))]
  have he : (Cond.eq gId (Int64.ofNat i)).holds (c.insert r).row = (r.id == i) :=
    idEq_compares c r hr (hi i (List.mem_cons_self ..))
  change ((Cond.eq gId (Int64.ofNat i)).holds (c.insert r).row || is.contains r.id) = _
  rw [he, List.contains_cons]

/-- **The write claim, proved**: the revoking UPDATE on the image of any grant
table is the image of `GrantTable.revokeIds` — for ids below 2⁶³. -/
theorem revokeIds_exact (c : GrantCodec D) (t : GrantTable D) (i : Nat) (is : List Nat)
    (ht : ∀ r ∈ t, r.id < 2 ^ 63) (hi : ∀ j ∈ i :: is, j < 2 ^ 63) :
    (c.image t).execAll [.update (revokeIdsUpdate i is)] = c.image (t.revokeIds (i :: is)) := by
  have hx : (c.image t).execAll [.update (revokeIdsUpdate i is)] =
      Rows.modify (c.image t) grantsT.name (·.map fun row =>
        if (revokeIdsUpdate i is).where?.all (·.holds row) then (revokeIdsUpdate i is).applyTo row else row) :=
    rfl
  rw [hx, GrantCodec.image, modify_single, GrantCodec.image, GrantTable.revokeIds, List.map_map,
    List.map_map]
  refine congrArg (fun rs => [(grantsT.name, rs)]) (List.map_congr_left fun r hr => ?_)
  simp only [Function.comp_apply]
  rw [revoke_where c r i is (ht r hr) hi]
  split <;> simp_all [revoke_applyTo]

/-! ## The transaction, on the rows -/

/-- The walk issues SELECTs and nothing else. -/
theorem familyTxn_reads {ε : Type} (oc : String → ε) (ans : (s : Statement) → s.Result) :
    ∀ n f, ∀ s ∈ Txn.trace ans (familyTxn oc n f), s.writes = false
  | 0, _ => by simp [familyTxn, Txn.trace]
  | n + 1, [] => by simp [familyTxn, Txn.trace]
  | n + 1, i :: is => by
    intro s hs
    simp only [familyTxn, Txn.trace] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · split at hs
      · simp [Txn.trace] at hs
      · rw [Txn.trace_bind] at hs
        rcases List.mem_append.mp hs with hs | hs
        · exact familyTxn_reads oc ans n _ s hs
        · split at hs <;> simp [Txn.trace] at hs

/-- **The database moves as the model does**, for a whole frontier:
relative to `ChildrenFaithful`, the statements `revokeFamiliesTxn` issues take
the row image of a grant table to the row image of
`GrantTable.revokeFamilies` — so `revokeFamilies_revokes` and
`revokeFamilies_inactive` are statements about the rows SQLite holds — and
the ids it reports are the family's. Ids below 2⁶³. -/
theorem revokeFamiliesTxn_rows {ε : Type} {oc : String → ε} {ans : (s : Statement) → s.Result}
    (c : GrantCodec D) (pol : DelegationPolicy) {t : GrantTable D} (hf : ChildrenFaithful ans t)
    (ht : ∀ r ∈ t, r.id < 2 ^ 63) {f : List Nat} (hfs : ∀ i ∈ f, i < 2 ^ 63) :
    (c.image t).execAll (Txn.trace ans (revokeFamiliesTxn pol oc f)) = c.image (t.revokeFamilies pol f) ∧
      ∃ ids, Txn.value ans (revokeFamiliesTxn pol oc f) = .ok ids ∧ SameIds ids (t.family pol.maxDepth f) := by
  obtain ⟨ids, hv, hs⟩ := familyTxn_value (oc := oc) hf pol.maxDepth f
  have hsmall : ∀ j ∈ ids, j < 2 ^ 63 := by
    intro j hj
    rcases GrantTable.mem_family t _ _ j ((hs j).mp hj) with h | ⟨r, hr, rfl⟩
    · exact hfs j h
    · exact ht r hr
  refine ⟨?_, ids, ?_, hs⟩
  · unfold revokeFamiliesTxn
    rw [Txn.trace_bind, hv, Rows.execAll_append,
      Rows.execAll_reads _ _ (familyTxn_reads oc ans _ _)]
    cases ids with
    | nil =>
      -- Nothing found: the frontier was empty, so the model revokes nothing.
      simp only [Txn.trace, Rows.execAll]
      rw [GrantTable.revokeFamilies, GrantTable.revokeIds_congr t (f := t.family pol.maxDepth f) (g := [])
        (fun x => ⟨fun h => (hs x).mpr h, fun h => (hs x).mp h⟩)]
      unfold GrantTable.revokeIds
      simp
    | cons i is =>
      simp only [Txn.trace]
      rw [revokeIds_exact c t i is ht hsmall, GrantTable.revokeFamilies, GrantTable.revokeIds_congr t hs]
  · unfold revokeFamiliesTxn
    rw [Txn.value_bind, hv]
    cases ids <;> rfl

/-- **The database moves as the model does**: relative to `ChildrenFaithful`,
the statements `revokeFamilyTxn` issues take the row image of a grant table
to the row image of `GrantTable.revokeFamily` — so `revokeFamily_revokes` and
`revokeFamily_inactive` are statements about the rows SQLite holds — and the
ids it reports are the family's. Ids below 2⁶³. The one-row case of
`revokeFamiliesTxn_rows`. -/
theorem revokeFamilyTxn_rows {ε : Type} {oc : String → ε} {ans : (s : Statement) → s.Result}
    (c : GrantCodec D) (pol : DelegationPolicy) {t : GrantTable D} (hf : ChildrenFaithful ans t)
    (ht : ∀ r ∈ t, r.id < 2 ^ 63) {rid : Nat} (hrid : rid < 2 ^ 63) :
    (c.image t).execAll (Txn.trace ans (revokeFamilyTxn pol oc rid)) = c.image (t.revokeFamily pol rid) ∧
      ∃ ids, Txn.value ans (revokeFamilyTxn pol oc rid) = .ok ids ∧ SameIds ids (t.family pol.maxDepth [rid]) :=
  revokeFamiliesTxn_rows c pol hf ht (fun _ hi => (List.mem_singleton.mp hi) ▸ hrid)

end

/-! ## The token exchange's reads and its write

The token endpoint's exchange transaction (the authorization server's
exchange transaction) reads `GrantTable.slice` — the subject row and its
ancestors, one SELECT by row id each — and writes the child with
`GrantCodec.insertDerived`. Tied to the model as the family walk is:

* **reads** — `sliceTxn_value`: relative to `RowFaithful` (SQLite answers a
  SELECT by row id with the model's row), the reads return the model's
  slice, so `Authz.exchange_slice` makes deciding on them deciding on the
  whole table;
* **write** — `insertDerived_row`: the INSERT binds exactly the child row's
  image (`GrantCodec.insert`) with the `id` column left to SQLite — "the
  image is `e.row` up to the id". -/

section
variable {D : Type}

/-- **The ancestors `n` levels above `r`**, one SELECT by row id each — the
lookups of `GrantTable.above`. -/
def aboveTxn {ε : Type} (c : GrantCodec D) (oc : String → ε) : Nat → GrantRow D → Txn ε (GrantTable D)
  | 0, _ => .done []
  | n + 1, r => match r.derivedFrom with
    | none => .done []
    | some p => Txn.bind (c.rowTxn p oc) fun
      | none => .done []
      | some q => Txn.bind (aboveTxn c oc n q) fun rest => .done (q :: rest)

/-- **The slice an exchange reads**: row `sid`, then its ancestors `n` levels up. -/
def sliceTxn {ε : Type} (c : GrantCodec D) (oc : String → ε) (n sid : Nat) : Txn ε (GrantTable D) :=
  Txn.bind (c.rowTxn sid oc) fun
    | none => .done []
    | some r => Txn.bind (aboveTxn c oc n r) fun rest => .done (r :: rest)

/-- **What SQLite is assumed to answer a SELECT by row id**: the model's row
(SQLite's `INTEGER PRIMARY KEY`: at most one). A hypothesis, as
`ChildrenFaithful` is. -/
def RowFaithful (c : GrantCodec D) (ans : (s : Statement) → s.Result) (t : GrantTable D) : Prop :=
  ∀ gid, ∃ rows, decodeAll c.decode (ans (.select (grantSel gid))) = .ok rows ∧ rows.head? = t.grant? gid

theorem rowTxn_value {ε : Type} {oc : String → ε} {c : GrantCodec D} {ans : (s : Statement) → s.Result}
    {t : GrantTable D} (hf : RowFaithful c ans t) (gid : Nat) :
    Txn.value ans (c.rowTxn gid oc) = .ok (t.grant? gid) := by
  obtain ⟨rows, hd, hh⟩ := hf gid
  simp only [GrantCodec.rowTxn, Txn.value, hd, hh]

theorem aboveTxn_value {ε : Type} {oc : String → ε} {c : GrantCodec D} {ans : (s : Statement) → s.Result}
    {t : GrantTable D} (hf : RowFaithful c ans t) :
    ∀ n r, Txn.value ans (aboveTxn c oc n r) = .ok (t.above n r)
  | 0, _ => rfl
  | n + 1, r => by
    unfold aboveTxn GrantTable.above
    cases r.derivedFrom with
    | none => rfl
    | some p =>
      simp only [Txn.value_bind, rowTxn_value hf p]
      cases t.grant? p with
      | none => rfl
      | some q => simp only [Txn.value_bind, aboveTxn_value hf n q, Txn.value]

/-- **The reads are the model's slice** — so, by `Authz.exchange_slice`, the
exchange decided on what the transaction read is the exchange on the whole
table. -/
theorem sliceTxn_value {ε : Type} {oc : String → ε} {c : GrantCodec D} {ans : (s : Statement) → s.Result}
    {t : GrantTable D} (hf : RowFaithful c ans t) (n sid : Nat) :
    Txn.value ans (sliceTxn c oc n sid) = .ok (t.slice n sid) := by
  unfold sliceTxn GrantTable.slice
  simp only [Txn.value_bind, rowTxn_value hf sid]
  cases t.grant? sid with
  | none => rfl
  | some r => simp only [Txn.value_bind, aboveTxn_value hf n r, Txn.value]

/-- **A derived row's INSERT binds its image, the id left to SQLite** — for a
row that is active, derived from `p`, and continues a grant other than its
own row id (the child of an exchange: `derive` keeps the parent's grant id,
`Attenuates.ledger`). -/
theorem insertDerived_row (c : GrantCodec D) (r : GrantRow D) {p : Nat} (hd : r.derivedFrom = some p)
    (hs : r.status = .active) (hc : r.grant.id.val ≠ r.id) :
    (c.insert r).row = ("id", .int (Int64.ofNat r.id)) :: (c.insertDerived r.grant r.resource p).row := by
  rw [GrantCodec.insert_row]
  have hw : GrantCodec.chainWire r = some r.grant.id.toInt64 := by
    simp [GrantCodec.chainWire, hc]
  simp only [hw, hd, hs, optInt, Option.map_some]
  simp [GrantCodec.insertDerived, Insert.row, Insert.params, paramsOfRow, colsOf, List.map,
    List.zip, paramsOfRow.paramOfColumn, Param.ofType]

/-- **The exchange's child, as SQLite stores it**: its image is the INSERT
the endpoint issues, with the id SQLite returned — `e.row` up to the id. -/
theorem exchange_insert {o : Rar.Order D} {pol : DelegationPolicy} {t : GrantTable D} {s : SubjectToken}
    {req : ExchangeRequest D} {rid : Nat} {e : Exchanged D} (c : GrantCodec D)
    (h : exchange o pol t s req rid = .ok e) (hc : e.row.grant.id.val ≠ rid) :
    (c.insert e.row).row = ("id", .int (Int64.ofNat rid)) :: (c.insertDerived e.row.grant e.row.resource s.grantId).row := by
  obtain ⟨hid, hact, hd⟩ := exchange_row h
  rw [← hid] at hc ⊢
  exact insertDerived_row c e.row hd hact hc

end

end Authz.Sql
