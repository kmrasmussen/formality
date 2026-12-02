-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.SqlBinding
public import AuthzSqlite.FamilySql
public import Authz.DelegatedWrite
public import Orm.Answers
public import Rfc8259.ValueRoundTrip

public section
@[expose] section

/-!
# `AuthzSqlite.Database` — SQLite as an `Authz.DelegatedWrite.Database`

formality-authz states delegated-write soundness once, over an abstract
database for a store binding (`Authz.DelegatedWrite.Database A B`), and proves
it of the model store. This module builds the SQL instance,
`SqlBinding.toDatabase`, and proves the sentence of it, `toDatabase_sound`:

> from every database state that IS the row image of a model store, a request
> to a token-protected operation leaves the row image of the store with exactly
> the model's writes committed — a covered plan, or none — answers the model's
> result, and a refused request leaves the rows EQUAL.

## The instance

* **States** are `Orm.Rows`, the reference semantics of the tables.
* **`exec`** is `Txn.commitOn ans`: the transaction run on the rows, each
  statement answered by `ans` at the rows it runs against, rolled back on an
  abort; a database error is rendered by `failureOf` (never reached here:
  `Orm.Rows` has no failing statement).
* **`Faithful db s`** says the rows ARE `s`'s row image (`rowImage`: the grant
  table, then the app's tables) and the grant table is STORABLE: every id it
  holds below `2^63`, so `Int64.ofNat` is exact on it, and row ids unique, as
  the `PRIMARY KEY` makes them. Serving preserves both: a request never writes
  the grant table (`Store.commit_grants`, at the rows `rowImage_execAll`).

`ans` is SQLite's answer function, a parameter. Unlike the per-request
`SqlBinding.Faithful` (one answer function at one moment), this `Faithful` is a
property of the STATE alone, which is what `Database.RefinesLoaded` needs — the
gap the package notes call G1 (b).

## What `toDatabase_sound` rests on (each a hypothesis, never an axiom)

1. **SQLite answers exactly** in every state: `∀ db, db.AnswersExactly (ans db)`
   (`Orm.Answers`). Satisfiable on every state (`Rows.exactAnswers_exact`), so
   the theorem is not vacuous on that account; an FFI assumption, checked by
   the differential oracle (`authzdiff`).
2. **`OmitsGrants`** — the app's image holds no grant table (gap (d)).
3. **`GrantReadExact`** — the grant read, answered exactly on a storable grant
   table's image, returns rows which, restricted to the token's row id, are the
   model's. Stated per binding but about the framework's own table: its
   one app-specific part is the `details` codec. Proved below
   (`grantReadExact`) for every codec with `GrantCodec.Lawful`.
4. **`SnapshotExact`** — the app's snapshot, answered exactly, decodes to the
   model's slice. The per-binding decode lemma (option 3 of G1 (b)). Each app
   proves it of its own SELECTs. It is unsatisfiable for a snapshot that
   decodes two or more rows into a list in answer order (an exact answer is
   exact up to order, `Rows.AnswersExactly.reverseSelects`); a snapshot that
   puts its answer in canonical order (`Orm.canonBy`) can meet it: the
   contact-landlord binding's is proved, `Authz.Sql.binding_snapshotExact`
   (refuted until v0.6.3).

### Why `GrantReadExact` restricts to the token's id

`grantSel rid` selects `id = Int64.ofNat rid`, and `rid` is the token's
`grant_id` claim: an unbounded `Nat`. A claim of `2^64 + 5` selects row 5,
which the model's `filter (·.id == rid)` does not. The PEP is still safe —
`loadGrant` re-checks the id (`loadGrant_filter`) — but the read is not EXACT,
so the per-request `SqlBinding.Faithful`, whose first clause says it is, has no
inhabitant on that request. The obligation here asks only what the PEP needs:
the rows re-filtered by the claim's id are the model's. The clean fix is a
bounded `grant_id` claim (or `grantSel` refusing an id at or above `2^63`),
which would let the obligation be the exact one.

### `GrantReadExact` is proved once, for every lawful codec

`grantReadExact`: on a storable table the slice of `grantSel rid` is the
rows whose id is the same 64-bit integer as `rid` — one row at most, by ids
unique below `2^63` (`GrantsStorable.eq_of_ofNat`); an exact answer's typed
row for it is the INSERT's values (`Select.projects_inj`), which `decode`
maps back to the row (`GrantCodec.decode_vals`). Its one premise beyond
storability is `GrantCodec.Lawful`, the `details` codec's round trip — a
`Prop` beside `GrantCodec` rather than a field, so no binding in the tree
breaks; a lawful registry gives a lawful column
(`Rar.Registry.grantCodec_lawful`), and the contact-landlord example's is one
(`Authz.Sql.roomieGrants_lawful`). With it,
`toDatabase_sound_of_lawful` leaves SQLite answering exactly,
`OmitsGrants` and the app's `SnapshotExact`.
-/

namespace Authz.Sql

open Orm Oauth.AccessToken Oauth.Introspection Effects Authz.DelegatedWrite

/-- The exclusive bound of a signed 64-bit `INTEGER`: below it `Int64.ofNat`
is exact. -/
abbrev intBound : Nat := 2 ^ 63

/-- **A grant table SQLite can hold exactly**: every row id and
`derived_from` below `2^63` (so `Int64.ofNat` does not wrap them), and row ids
unique (the column's `PRIMARY KEY`). The tenant and the grant id need no
clause: `Grant.tenant_lt` and `Grant.id : GrantId` (below `2^53`, since
v0.6.3) bound them by type. -/
def GrantsStorable {D : Type} (t : GrantTable D) : Prop :=
  (∀ r ∈ t, r.id < intBound ∧ ∀ p ∈ r.derivedFrom, p < intBound) ∧
    (t.map (·.id)).Nodup

/-! ## The grant read, exactly

The framework's own table, proved once: on a storable grant table, the read of
row `rid` answered exactly returns rows which, restricted to `rid`, are the
model's (`grantReadExact`). Its one app-specific premise is the `details`
codec's round trip, `GrantCodec.Lawful`. -/

section GrantRead
variable {D : Type}

/-- **The `details` codec round-trips**: what `wire` writes, `parse` reads back.
The law a binding's codec owes for its grant rows to decode to themselves. -/
def GrantCodec.Lawful (c : GrantCodec D) : Prop := ∀ ds, c.parse (c.wire ds) = .ok ds

/-- **The typed row the grant SELECT returns for a stored row** — the values
`GrantCodec.insert` binds, in the same column order. -/
def GrantCodec.vals (c : GrantCodec D) (r : GrantRow D) : (grantSel 0).RowT :=
  (Int64.ofNat r.id, Int64.ofNat r.grant.tenant, r.grant.client.wire, r.resource,
    statusWire r.status, c.wire r.grant.details, scopesWire r.grant.scopes,
    some r.grant.grantor.issuer, some r.grant.grantor.subject, GrantCodec.chainWire r,
    r.derivedFrom.map Int64.ofNat)

/-- The SELECT's image of those values is the row the INSERT binds. -/
theorem GrantCodec.image_vals (c : GrantCodec D) (r : GrantRow D) (rid : Nat) :
    (grantSel rid).image (c.vals r) = (c.insert r).row := rfl

/-- A grant row's image holds each of its own columns. -/
theorem GrantCodec.projects_insert (c : GrantCodec D) (r : GrantRow D) :
    (c.insert r).row.Projects (c.insert r).row := by
  rw [GrantCodec.insert_row]
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Row.get?]

/-- The `id = ?` test on a grant row's image compares the 64-bit integers — the
wrap included, so this needs no bound. -/
theorem GrantCodec.compares_id (c : GrantCodec D) (r : GrantRow D) (v : Int64) :
    (c.insert r).row.compares "id" (.int v) .eq = (Int64.ofNat r.id == v) := by
  rw [GrantCodec.insert_row]
  simp only [Row.compares, Row.get?, List.find?, Option.map, Option.bind, Param.cmp]
  by_cases h : Int64.ofNat r.id = v
  · subst h; simp
  · have hx : compare (Int64.ofNat r.id) v ≠ .eq := fun he => h (Std.compare_eq_iff_eq.mp he)
    simp only [beq_self_eq_true]
    cases hc : compare (Int64.ofNat r.id) v <;> simp_all

/-- `grantSel rid`'s WHERE, on a grant row's image. -/
theorem GrantCodec.where_insert (c : GrantCodec D) (r : GrantRow D) (rid : Nat) :
    ((grantSel rid).where?.all fun w => w.holds (c.insert r).row) = (Int64.ofNat r.id == Int64.ofNat rid) :=
  c.compares_id r (Int64.ofNat rid)

/-- A non-negative `INTEGER` below `2^63` reads back as itself. -/
theorem natOf_ofNat (w : String) {n : Nat} (h : n < 2 ^ 63) : natOf w (Int64.ofNat n) = .ok n := by
  have ht : (Int64.ofNat n).toInt = n := Int64.toInt_ofNat_of_lt h
  have hneg : ¬ Int64.ofNat n < 0 := by
    rw [Int64.lt_iff_toInt_lt, ht, Int64.toInt_zero]; omega
  simp [natOf, hneg, ht]

theorem tenantOf_ofNat (w : String) {n : Nat} (h : n < Authz.tenantBound) :
    tenantOf w (Int64.ofNat n) = .ok ⟨n, h⟩ := by
  have ht : (Int64.ofNat n).toInt = n := Int64.toInt_ofNat_of_lt h
  have hneg : ¬ Int64.ofNat n < 0 := by
    rw [Int64.lt_iff_toInt_lt, ht, Int64.toInt_zero]; omega
  simp only [tenantOf, hneg, ↓reduceIte]
  exact congrArg Except.ok (Subtype.ext (by simp [ht]))

/-- **The `scopes` column round-trips**, the empty set included (stored as
`""`, which `ScopeSet.parse` alone would refuse). -/
theorem scopesOf_scopesWire (s : Oauth.ScopeSet) : scopesOf (scopesWire s) = .ok s := by
  unfold scopesOf scopesWire
  by_cases hne : s.toList = []
  · have he : s = ∅ := Oauth.ScopeSet.ext hne
    subst he
    have hr : (∅ : Oauth.ScopeSet).render = "" := by
      simp [Oauth.ScopeSet.render, EmptyCollection.emptyCollection, Oauth.ScopeSet.empty, Oauth.joinWords]
    simp [hr]
  · have hp := Oauth.ScopeSet.parse_render s hne
    have hr : s.render ≠ "" := by
      intro h; rw [h] at hp; simp [Oauth.ScopeSet.parse] at hp
    simp [hr, hp, Except.mapError]

theorem statusOf_statusWire (st : GrantStatus) : statusOf (statusWire st) = .ok st := by
  cases st <;> rfl

/-- **A grant row decodes to itself**: its ids below `2^63`, its codec lawful. -/
theorem GrantCodec.decode_vals (c : GrantCodec D) (hc : c.Lawful) (r : GrantRow D)
    (h1 : r.id < 2 ^ 63) (h3 : ∀ p ∈ r.derivedFrom, p < 2 ^ 63) :
    c.decode (c.vals r) = .ok r := by
  obtain ⟨rid, ⟨⟨gid, glt⟩, ten, tlt, gr, cl, ds, sc⟩, res, st, der⟩ := r
  simp only at h1 h3
  have e8 : (der.map Int64.ofNat).mapM (natOf "derived_from") = .ok der := by
    cases der with
    | none => rfl
    | some p => (simp [Option.mapM, natOf_ofNat _ (h3 p rfl)]) <;> rfl
  by_cases hg : gid = rid
  · subst hg
    have hch : GrantCodec.chainWire
        (⟨gid, ⟨⟨gid, glt⟩, ten, tlt, gr, cl, ds, sc⟩, res, st, der⟩ : GrantRow D) = none := by
      simp [GrantCodec.chainWire]
    have hb : ∀ {α β : Type} (a : α) (f : α → Except String β), (Except.ok a >>= f) = f a :=
      fun _ _ => rfl
    (simp only [GrantCodec.decode, GrantCodec.vals, hch, natOf_ofNat _ h1, tenantOf_ofNat _ tlt, hb,
      Formality.BoundedId.ofNat?, dite_eq_left glt,
      statusOf_statusWire, hc ds, scopesOf_scopesWire, e8, Oauth.ClientId.ofWire_wire]) <;> rfl
  · have hch : GrantCodec.chainWire
        (⟨rid, ⟨⟨gid, glt⟩, ten, tlt, gr, cl, ds, sc⟩, res, st, der⟩ : GrantRow D) =
        some (Formality.BoundedId.toInt64 (⟨gid, glt⟩ : GrantId)) := by
      simp [GrantCodec.chainWire, hg]
    (simp only [GrantCodec.decode, GrantCodec.vals, hch, natOf_ofNat _ h1, idOf_toInt64,
      tenantOf_ofNat _ tlt, statusOf_statusWire, hc ds, scopesOf_scopesWire, e8,
      Oauth.ClientId.ofWire_wire]) <;> rfl

/-- The value of the grant read is its decode of the SELECT's answer. -/
theorem GrantCodec.rows_value (c : GrantCodec D) (rid : Nat) (ans : (st : Statement) → st.Result) :
    Txn.value ans (c.rows rid).toTxn = decodeAll c.decode (ans (.select (grantSel rid))) := by
  show Txn.value ans (Reads.ofExcept (decodeAll c.decode (ans (.select (grantSel rid))))).toTxn = _
  cases decodeAll c.decode (ans (.select (grantSel rid))) <;> rfl

theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, h, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (h.1 (by rw [he]; exact List.mem_map_of_mem hb')).elim
    · exact (h.1 (by rw [← he]; exact List.mem_map_of_mem ha')).elim
    · exact eq_of_nodup_map h.2 ha' hb' he

theorem nodup_of_nodup_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_nodup_map f h.2⟩

theorem length_le_one_of_nodup {α : Type} : ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a = b) →
    l.length ≤ 1
  | [], _, _ => Nat.zero_le _
  | [_], _, _ => Nat.le_refl _
  | a :: b :: _, h, he => by
    have hab : a = b := he a (by simp) b (by simp)
    subst hab
    exact ((List.nodup_cons.mp h).1 (List.mem_cons_self ..)).elim

theorem mapM_singleton_ok {α β ε : Type} (f : α → Except ε β) (a : α) (b : β) (h : f a = .ok b) :
    [a].mapM f = .ok [b] := by
  first
    | (rw [List.mapM_cons, h]; rfl)
    | rw [List.mapM_cons, h]

theorem eq_singleton_of_mem {α : Type} : ∀ {l : List α} {a : α}, a ∈ l → l.length ≤ 1 → l = [a]
  | [], _, hm, _ => nomatch hm
  | [b], _, hm, _ => by rw [List.mem_singleton.mp hm]
  | _ :: _ :: _, _, _, hl => by simp only [List.length_cons] at hl; omega

/-- On a storable table, two rows whose ids are the same 64-bit integer are
the same row. -/
theorem GrantsStorable.eq_of_ofNat {t : GrantTable D} (hst : GrantsStorable t) {a b : GrantRow D}
    (ha : a ∈ t) (hb : b ∈ t) (h : Int64.ofNat a.id = Int64.ofNat b.id) : a = b :=
  eq_of_nodup_map hst.2 ha hb (ofNat_inj_small (hst.1 a ha).1 (hst.1 b hb).1 h)

/-- **The grant read, on an exact answer** — the heart of `grantReadExact`,
over any exact answer `xs` to `grantSel rid` on the grant table `t`'s image. -/
theorem GrantCodec.decode_exact (c : GrantCodec D) (hc : c.Lawful) {t : GrantTable D}
    (hst : GrantsStorable t) (rid : Nat) (db : Rows)
    (htab : db.table grantsT.name = t.map fun r => (c.insert r).row)
    (xs : Array (grantSel rid).RowT) (hx : (grantSel rid).ExactAnswer db xs) :
    ∃ R, decodeAll c.decode xs = .ok R ∧ R.filter (·.id == rid) = t.filter (·.id == rid) := by
  have hslice : (grantSel rid).slice db =
      (t.filter fun r => Int64.ofNat r.id == Int64.ofNat rid).map fun r => (c.insert r).row := by
    unfold Select.slice
    rw [htab, List.filter_map]
    exact congrArg (List.map _) (List.filter_congr fun r _ => c.where_insert r rid)
  -- the rows the WHERE admits are one row at most
  have hle : (t.filter fun r => Int64.ofNat r.id == Int64.ofNat rid).length ≤ 1 := by
    refine length_le_one_of_nodup ((nodup_of_nodup_map _ hst.2).filter _) ?_
    intro a ha b hb
    obtain ⟨ha, hpa⟩ := List.mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := List.mem_filter.mp hb
    exact hst.eq_of_ofNat ha hb ((beq_iff_eq.mp hpa).trans (beq_iff_eq.mp hpb).symm)
  have hsize : xs.toList.length = (t.filter fun r => Int64.ofNat r.id == Int64.ofNat rid).length := by
    have h1 := hx.size
    rw [Select.cap_none (s := grantSel rid) rfl, hslice, List.length_map] at h1
    rw [Array.length_toList]
    exact h1
  -- a row with the claimed id is in the slice
  have hin : ∀ a ∈ t, a.id = rid → a ∈ t.filter fun r => Int64.ofNat r.id == Int64.ofNat rid := by
    intro a ha hid
    exact List.mem_filter.mpr ⟨ha, by simp [hid]⟩
  match hxl : xs.toList with
  | [] =>
    refine ⟨[], by unfold decodeAll; rw [hxl]; rfl, ?_⟩
    rw [List.filter_nil]
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hat, hid⟩ := List.mem_filter.mp ha
    have := List.length_pos_of_mem (hin a hat (beq_iff_eq.mp hid))
    simp only [hxl, List.length_nil] at hsize
    omega
  | [x] =>
    have hxm : x ∈ xs := Array.mem_toList_iff.mp (by rw [hxl]; exact List.mem_singleton_self x)
    obtain ⟨row, hrow, hw, hpr⟩ := hx.sound x hxm
    rw [htab] at hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    have hxr : x = c.vals r :=
      Select.projects_inj (grantSel rid) hpr (by rw [c.image_vals r rid]; exact c.projects_insert r)
    have hP : Int64.ofNat r.id = Int64.ofNat rid := beq_iff_eq.mp ((c.where_insert r rid).symm.trans hw)
    have hdec : c.decode x = .ok r := by
      rw [hxr]
      exact c.decode_vals hc r (hst.1 r hr).1 (hst.1 r hr).2
    refine ⟨[r], ?_, ?_⟩
    · unfold decodeAll; rw [hxl]
      exact mapM_singleton_ok c.decode x r hdec
    · by_cases hrid : r.id = rid
      · have hl : [r].filter (·.id == rid) = [r] := by simp [hrid]
        rw [hl]
        have hsub : ∀ a ∈ t.filter (·.id == rid), a = r := by
          intro a ha
          obtain ⟨hat, hid⟩ := List.mem_filter.mp ha
          exact hst.eq_of_ofNat hat hr (by rw [beq_iff_eq.mp hid, hrid])
        have hmem : r ∈ t.filter (·.id == rid) := List.mem_filter.mpr ⟨hr, by simp [hrid]⟩
        have hlen : (t.filter (·.id == rid)).length ≤ 1 :=
          length_le_one_of_nodup ((nodup_of_nodup_map _ hst.2).filter _)
            (fun a ha b hb => (hsub a ha).trans (hsub b hb).symm)
        exact (eq_singleton_of_mem hmem hlen).symm
      · have hl : [r].filter (·.id == rid) = [] := by simp [hrid]
        rw [hl]
        symm
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨hat, hid⟩ := List.mem_filter.mp ha
        have hid' : a.id = rid := beq_iff_eq.mp hid
        have : a = r := hst.eq_of_ofNat hat hr (by rw [hid', hP])
        exact hrid (by rw [← this]; exact hid')
  | _ :: _ :: _ =>
    simp only [hxl, List.length_cons] at hsize
    omega

/-! ## A lawful registry gives a lawful `details` column -/

/-- The printer writes the empty array as `[]`. -/
theorem print_emptyArr : Rfc8259.JsonValue.print (.arr []) = some "[]" := by
  rw [Rfc8259.JsonValue.print_eq, show Rfc8259.defaultMaxDepth = 511 + 1 from rfl, Rfc8259.JsonValue.print?_arr]
  simp

/-- …and `[]` reads back as the empty array. -/
theorem parse_emptyArr : Jose.Json.parse "[]" = some (.arr []) := by
  rw [Jose.Json.parse_eq, Rfc8259.JsonValue.parse_print print_emptyArr]
  rfl

/-- **What is printed within the depth bound reads back.** -/
theorem parse_printD {v : Rfc8259.JsonValue} (h : v.depth ≤ Rfc8259.defaultMaxDepth) :
    Jose.Json.parse (Rfc8259.JsonValue.printD v) = some v := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Rfc8259.JsonValue.print_isSome_of_depth_le h)
  rw [Jose.Json.parse_eq, Rfc8259.JsonValue.printD_eq, hs]
  simp [Rfc8259.JsonValue.parse_print hs, Except.toOption]

/-- **A lawful registry's `details` column round-trips** — every grant's
entries, the empty list (stored as `[]`) included. -/
theorem _root_.Authz.Rar.Registry.grantCodec_lawful {D : Type} (R : Rar.Registry D) (h : R.Lawful) :
    R.grantCodec.Lawful := by
  intro ds
  show (R.decodeStored (if ds.isEmpty then "[]" else (R.encodeList ds).printD)).mapError (·.describe) = .ok ds
  have hd : R.decodeStored (R.encodeList ds).printD = .ok ds := by
    unfold Rar.Registry.decodeStored
    rw [parse_printD (h.encodeList_depth ds)]
    exact h.decodeStoredJson_encodeList ds
  cases ds with
  | nil =>
    have he : R.decodeStored "[]" = .ok [] := by
      unfold Rar.Registry.decodeStored
      (rw [parse_emptyArr]) <;> rfl
    simp [he, Except.mapError]
  | cons d ds' => simp [hd, Except.mapError]

end GrantRead

namespace SqlBinding
variable {A : App} (B : SqlBinding A)

/-- **The grant read is exact up to the token's id** (obligation 3): answered
exactly on the image of a store with a storable grant table, the read of row
`rid` succeeds, and its rows with id `rid` are the model's. -/
def GrantReadExact : Prop :=
  ∀ (s : Store A) (ans : (st : Statement) → st.Result),
    (B.rowImage s).AnswersExactly ans → GrantsStorable s.grants → ∀ rid : Nat,
      ∃ R, Txn.value ans (B.grants.rows rid).toTxn = .ok R ∧
        R.filter (·.id == rid) = s.grants.filter (·.id == rid)

/-- **The app's snapshot decodes to the model's slice** (obligation 4):
answered exactly on the image of a store with a storable grant table, the
snapshot for every grant is faithful to the store's tables — on data that
holds the app's invariant (`SqlBinding.Inv`, its keys unique), as every
database's does. -/
def SnapshotExact : Prop :=
  ∀ (s : Store A) (ans : (st : Statement) → st.Result),
    (B.rowImage s).AnswersExactly ans → GrantsStorable s.grants → B.Inv s.data →
      ∀ g, B.FaithfulAt ans s.data g

/-- **SQLite as a database for the binding** — the instance. `ans` is the
database's answer function. -/
def toDatabase (ans : Rows → (st : Statement) → st.Result) : Authz.DelegatedWrite.Database A B.toStore where
  Db := Rows
  Faithful db s := db = B.rowImage s ∧ GrantsStorable s.grants ∧ B.Inv s.data
  exec t db := ((Txn.commitOn ans t db).1.mapError failureOf, (Txn.commitOn ans t db).2)

theorem toDatabase_exec (ans : Rows → (st : Statement) → st.Result) {ε α : Type} (t : Txn ε α) (db : Rows) :
    (B.toDatabase ans).exec t db = ((Txn.commitOn ans t db).1.mapError failureOf, (Txn.commitOn ans t db).2) := rfl

/-- An abort is the same abort across the interface, as an `Except`. -/
theorem mapError_aborted {ε α : Type} (r : Except ε α) :
    (r.mapError TxnErr.aborted).mapError failureOf = r.mapError Authz.TxnFailure.aborted := by
  cases r <;> rfl

/-- **The local producer on the rows, with the grant read exact up to the
token's id**: `txnLoaded_onRows` with the weaker grant-read premise — what the
PEP needs, since `loadGrant` reads only the token's row id. -/
theorem txnLoaded_onRows_filter {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result)
    (s : Store A) (db : Rows) {R : GrantTable A.Detail}
    (hR : Txn.value (ans db) (B.grants.rows v.claims.grantId).toTxn = .ok R)
    (hfil : R.filter (·.id == v.claims.grantId) = s.grants.filter (·.id == v.claims.grantId))
    (hd : ∀ g, loadGrant s.grants x v.claims = .ok g → B.FaithfulAt (ans db) s.data g) :
    (B.txnLoaded v body).onRows ans db =
      ((run v s body).result, db.execAll ((run v s body).written.flatMap B.write)) := by
  have hl' : loadGrant R x v.claims = loadGrant s.grants x v.claims := by
    rw [← loadGrant_filter R, hfil, loadGrant_filter]
  unfold txnLoaded
  rw [Txn.onRows_bind, Txn.onRows_mapError, Reads.onRows_toTxn, hR]
  simp only [Except.mapError, hl']
  unfold run
  cases hl : loadGrant s.grants x v.claims with
  | error e => rfl
  | ok g => exact B.txnUnder_onRows g _ (body g) ans s.data db (hd g hl)

variable {B}

/-- **The local producer's law, on SQLite**: `Database.RefinesLoaded` of the
instance, under the four hypotheses of the module docstring. -/
theorem toDatabase_refinesLoaded (ans : Rows → (st : Statement) → st.Result)
    (hans : ∀ db : Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hgr : B.GrantReadExact)
    (hsnap : B.SnapshotExact) : (B.toDatabase ans).RefinesLoaded := by
  intro jwks x ε α v body db s hf
  have hf' : db = B.rowImage s ∧ GrantsStorable s.grants ∧ B.Inv s.data := hf
  obtain ⟨hdb, hst, hinv⟩ := hf'
  subst hdb
  obtain ⟨R, hR, hfil⟩ := hgr s (ans (B.rowImage s)) (hans _) hst v.claims.grantId
  have ho := B.txnLoaded_onRows_filter v body ans s (B.rowImage s) hR hfil
    (fun g _ => hsnap s (ans (B.rowImage s)) (hans _) hst hinv g)
  have hc : (B.txnLoaded v body).commitOn ans (B.rowImage s) =
      ((run v s body).result.mapError TxnErr.aborted, B.rowImage (s.commit (run v s body).written)) := by
    unfold Txn.commitOn
    rw [ho, B.rowImage_execAll hom]
    cases hr : (run v s body).result with
    | error e => rw [run_error_written v s body hr]; rfl
    | ok a => rfl
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  refine ⟨?_, ⟨?_, hst, B.inv_applyAll _ _ hinv⟩, ?_⟩
  · show (Txn.commitOn ans (B.txnLoaded v body) (B.rowImage s)).1.mapError failureOf = _
    rw [h1]
    exact mapError_aborted _
  · exact h2
  · rintro ⟨e, he⟩
    refine h2.trans ?_
    exact congrArg (fun ws => B.rowImage (s.commit ws)) (run_error_written v s body he)

/-- **The introspection producer's law, on SQLite**: `Database.RefinesIntrospected`
of the instance. The grant is the answer's, so the grant read plays no part. -/
theorem toDatabase_refinesIntrospected (ans : Rows → (st : Statement) → st.Result)
    (hans : ∀ db : Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hsnap : B.SnapshotExact) :
    (B.toDatabase ans).RefinesIntrospected := by
  intro jwks r dec ε α w i now hf body db s hfa
  have hf' : db = B.rowImage s ∧ GrantsStorable s.grants ∧ B.Inv s.data := hfa
  obtain ⟨hdb, hst, hinv⟩ := hf'
  subst hdb
  have hc : (B.txnIntrospected w i now hf body).commitOn ans (B.rowImage s) =
      ((runIntrospected w i now hf s.data body).result.mapError TxnErr.aborted,
        B.rowImage (s.commit (runIntrospected w i now hf s.data body).written)) := by
    cases hg : grantOf i.claims with
    | ok g => exact B.serveIntrospected hom w i now hf body ans s hg (hsnap s _ (hans _) hst hinv g)
    | error e =>
      have hrun : runIntrospected w i now hf s.data body = ⟨.error (.grant e), []⟩ := by
        simp [runIntrospected, hg]
      have htx : B.txnIntrospected w i now hf body = .abort (.grant e) := by
        simp [txnIntrospected, hg]
      rw [hrun, htx]
      rfl
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  refine ⟨?_, ⟨?_, hst, B.inv_applyAll _ _ hinv⟩, ?_⟩
  · show (Txn.commitOn ans (B.txnIntrospected w i now hf body) (B.rowImage s)).1.mapError failureOf = _
    rw [h1]
    exact mapError_aborted _
  · exact h2
  · rintro ⟨e, he⟩
    refine h2.trans ?_
    exact congrArg (fun ws => B.rowImage (s.commit ws))
      (runIntrospected_error_written w i now hf s.data body he)

/-- **Delegated-write soundness on SQLite, local producer** — the sentence of
`Authz.DelegatedWrite`, of the SQL instance: from every database state that is
a storable store's row image, the rows committed are exactly the model's
writes, those writes are a covered plan or none, and a refused request leaves
the rows equal. -/
theorem toDatabase_sound (ans : Rows → (st : Statement) → st.Result)
    (hans : ∀ db : Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hgr : B.GrantReadExact)
    (hsnap : B.SnapshotExact) : DelegatedWriteSound (B.toDatabase ans) :=
  delegatedWriteSound _ (toDatabase_refinesLoaded ans hans hom hgr hsnap)

/-- **…introspection producer.** -/
theorem toDatabase_soundIntrospected (ans : Rows → (st : Statement) → st.Result)
    (hans : ∀ db : Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hsnap : B.SnapshotExact) :
    DelegatedWriteSoundIntrospected (B.toDatabase ans) :=
  delegatedWriteSoundIntrospected _ (toDatabase_refinesIntrospected ans hans hom hsnap)

/-- **The grant read is exact up to the token's id, for every binding whose
`details` codec is lawful** — obligation 3, discharged once. -/
theorem grantReadExact (hc : B.grants.Lawful) : B.GrantReadExact := by
  intro s ans hex hst rid
  have htab : (B.rowImage s).table grantsT.name = s.grants.map fun r => (B.grants.insert r).row := by
    rw [B.rowImage_cons s]; simp [Rows.table]
  have hfits : (grantSel rid).Fits (B.rowImage s) := by
    intro row hrow
    have hs : (grantSel rid).slice (B.rowImage s) ⊆ s.grants.map fun r => (B.grants.insert r).row := by
      intro q hq; unfold Select.slice at hq; rw [htab] at hq; exact (List.mem_filter.mp hq).1
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp (hs hrow)
    exact ⟨B.grants.vals r, by rw [B.grants.image_vals r rid]; exact B.grants.projects_insert r⟩
  rw [GrantCodec.rows_value]
  exact B.grants.decode_exact hc hst rid (B.rowImage s) htab _ (hex.select (grantSel rid) hfits)

/-- **Delegated-write soundness on SQLite, with the grant read discharged**:
what remains is SQLite answering exactly, `OmitsGrants`, the codec's round
trip and the app's own snapshot. -/
theorem toDatabase_sound_of_lawful (ans : Rows → (st : Statement) → st.Result)
    (hans : ∀ db : Rows, db.AnswersExactly (ans db)) (hom : B.OmitsGrants) (hc : B.grants.Lawful)
    (hsnap : B.SnapshotExact) : DelegatedWriteSound (B.toDatabase ans) :=
  toDatabase_sound ans hans hom (grantReadExact hc) hsnap

end SqlBinding

end Authz.Sql
