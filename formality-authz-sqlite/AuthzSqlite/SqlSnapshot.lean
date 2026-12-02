-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.Sql
public import AuthzSqlite.Database

public section
@[expose] section

/-!
# `AuthzSqlite.SqlSnapshot` — the contact-landlord binding's snapshot obligation, PROVED

The delegated-write sentence on SQLite (`SqlBinding.toDatabase_sound_of_lawful`)
and its composition on the production MCP path (ndugueo-mcp's
`McpAuthz.programExecCertified_sound`, `compiledTool_sound`) leave one
obligation per application: `SqlBinding.SnapshotExact` — answered exactly on
the image of a store with a storable grant table whose data holds the
schema's invariant, the app's snapshot decodes to the model's slice, for
every grant. `binding_snapshotExact` proves it for the contact-landlord
binding (`Authz.Sql.binding`, the contact-landlord example's, the one `oauth-as` serves at
`/mcp`).

## History: it was FALSE until v0.6.3

`binding_not_snapshotExact` (2026-11-29, deleted here, as its TheoDD line
asked) refuted it, for two independent reasons:

1. **Order.** `Orm.Rows.AnswersExactly` is exact up to order (SQLite gives
   none without `ORDER BY`; `Rows.AnswersExactly.reverseSelects`), and the
   snapshot decoded the answer into a list compared by EQUALITY with the
   slice. Fixed by a canonical order on both sides: the snapshot and the
   binding's slice sort every table by a key holding every field
   (`Tables.canon`, `Orm.canonBy`), and permutations have one canonical form
   (`Orm.canonBy_eq_of_perm`). The slice still agrees with its store for the
   PEP because the schema's keys are unique (`KeysUnique`, the binding's
   `Inv`; `canon_slice_agree`).
2. **Range.** The model's numbers were unbounded `Nat`s bound through
   `Int64.ofNat`, which wraps (`Int64.ofNat (2^64 + 1) = Int64.ofNat 1`).
   Fixed in the types: every id is a `Formality.BoundedId` (`GrantId`,
   `ListingId`, `AccountId`, below `2^53`) and every other number carries a
   bound below `Formality.idBound`; numbers taken from a request (an entry
   index, the clock) or a grant (the tenant) that do not fit are a PEP
   refusal (`Authz.Fits`).

## The proof, per table

Each of the snapshot's three SELECTs follows `GrantCodec.decode_exact`'s
shape, made generic in `select_decode`: name, for each row of the SELECT's
slice, the typed row projecting it (the INSERT's values, `listingVals` …);
`Orm.Rows.AnswersExactly.perm_of_pairing` makes the answer a permutation of
those; each decodes to its model value (`decodeListing_vals` …); so the
decoded list is a permutation of the model's filtered list
(`decodeAll_of_perm`), and sorting erases the difference. The WHERE clauses
compare 64-bit integers; below `2^63` that is comparing the numbers
(`accountWhere`, `ledgerWhere`).
-/

namespace Authz.Sql

open Orm

attribute [local instance] lexOrd

/-! ## Generic: reading a decoded, exact answer -/

section Generic

/-- A `mapM` into `Except` that succeeds on a cons: the head and the tail succeeded. -/
theorem mapM_cons_ok {α β ε : Type} {f : α → Except ε β} {a : α} {l : List α} {M : List β} :
    (a :: l).mapM f = .ok M → ∃ b bs, f a = .ok b ∧ l.mapM f = .ok bs ∧ M = b :: bs := by
  rw [List.mapM_cons]
  cases ha : f a with
  | error e => intro h; cases h
  | ok b =>
    cases hl : l.mapM f with
    | error e => intro h; cases h
    | ok bs =>
      intro h
      exact ⟨b, bs, rfl, rfl, (Except.ok.inj h).symm⟩

theorem mapM_cons_of_ok {α β ε : Type} {f : α → Except ε β} {a : α} {l : List α} {b : β} {bs : List β}
    (ha : f a = .ok b) (hl : l.mapM f = .ok bs) : (a :: l).mapM f = .ok (b :: bs) := by
  rw [List.mapM_cons, ha, hl]; rfl

/-- **Decoding commutes with permuting, up to permutation.** -/
theorem mapM_perm {α β ε : Type} (f : α → Except ε β) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ {M₂ : List β}, l₂.mapM f = .ok M₂ → ∃ M₁, l₁.mapM f = .ok M₁ ∧ M₁.Perm M₂ := by
  induction h with
  | nil => intro M₂ h; exact ⟨M₂, h, .refl _⟩
  | cons x _ ih =>
    intro M₂ h
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_ok h
    obtain ⟨M₁, hM₁, hp⟩ := ih hbs
    exact ⟨b :: M₁, mapM_cons_of_ok hb hM₁, hp.cons b⟩
  | swap x y l =>
    intro M₂ h
    obtain ⟨b, bs, hb, hbs, rfl⟩ := mapM_cons_ok h
    obtain ⟨c, cs, hc, hcs, rfl⟩ := mapM_cons_ok hbs
    exact ⟨c :: b :: cs, mapM_cons_of_ok hc (mapM_cons_of_ok hb hcs), .swap b c cs⟩
  | trans _ _ ih₁ ih₂ =>
    intro M₃ h
    obtain ⟨M₂, h₂, hp₂⟩ := ih₂ h
    obtain ⟨M₁, h₁, hp₁⟩ := ih₁ h₂
    exact ⟨M₁, h₁, hp₁.trans hp₂⟩

/-- Decoding the encodings of a list gives the list back. -/
theorem mapM_map_enc {α β ε : Type} (f : α → Except ε β) (enc : β → α) :
    ∀ (L : List β), (∀ b ∈ L, f (enc b) = .ok b) → (L.map enc).mapM f = .ok L
  | [], _ => rfl
  | b :: L, h =>
    mapM_cons_of_ok (h b (List.mem_cons_self ..))
      (mapM_map_enc f enc L fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- **An answer that is a permutation of encodings decodes to a permutation of
the encoded values.** -/
theorem decodeAll_of_perm {α β : Type} (f : α → Except String β) (enc : β → α) {L : List β}
    (hf : ∀ b ∈ L, f (enc b) = .ok b) {xs : Array α} (h : xs.toList.Perm (L.map enc)) :
    ∃ M, decodeAll f xs = .ok M ∧ M.Perm L :=
  mapM_perm f h (mapM_map_enc f enc L hf)

/-- **One SELECT, read exactly and decoded**: if its slice is the image of the
model list `L` (each row projecting its value's encoding, each encoding
decoding back), the decoded answer is a permutation of `L`. -/
theorem select_decode {β : Type} {t : Table} (s : Select t) (hl : s.limit? = none) {db : Rows}
    {ans : (st : Statement) → st.Result} (hans : db.AnswersExactly ans)
    (dec : s.RowT → Except String β) (vals : β → s.RowT) (row : β → Row) (L : List β)
    (hslice : s.slice db = L.map row) (hproj : ∀ b ∈ L, (row b).Projects (s.image (vals b)))
    (hdec : ∀ b ∈ L, dec (vals b) = .ok b) :
    ∃ M, decodeAll dec (ans (.select s)) = .ok M ∧ M.Perm L := by
  have hp := hans.perm_of_pairing s hl (L.map fun b => (vals b, row b))
    (by rw [hslice, List.map_map]; rfl)
    (fun q hq => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact hproj b hb)
  rw [List.map_map] at hp
  exact decodeAll_of_perm dec vals hdec hp

/-- An integer column compared for equality is the 64-bit integers compared. -/
theorem compares_int (r : Row) (c : String) {x : Int64} (v : Int64) (h : r.get? c = some (.int x)) :
    r.compares c (.int v) .eq = (x == v) := by
  simp only [Row.compares, h, Option.bind, Param.cmp]
  by_cases hx : x = v
  · subst hx; simp
  · have : compare x v ≠ .eq := fun he => hx (Std.compare_eq_iff_eq.mp he)
    cases hc : compare x v <;> simp_all

/-- A row whose column names are distinct holds each of its own columns. -/
theorem projects_self : ∀ (r : Row), (r.map (·.1)).Nodup → r.Projects r
  | [], _ => fun _ h => nomatch h
  | e :: r, h => by
    rw [List.map_cons, List.nodup_cons] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [Row.get?]
    · have hne : (e.1 == p.1) = false := by
        simp only [beq_eq_false_iff_ne]
        intro he; exact h.1 (he ▸ List.mem_map_of_mem hp)
      have := projects_self r h.2 p hp
      simp only [Row.get?, List.find?_cons, hne] at this ⊢
      exact this

end Generic

/-! ## The contact-landlord rows, column by column -/

/-- A nullable text parameter. -/
def optText : Option String → Param
  | none => .null
  | some v => .text v

theorem listingInsert_row (l : Listing) : (listingInsert l).row =
    [("id", .int l.id.toInt64), ("landlord", .int l.landlord.toInt64),
     ("district", .text (ContactLandlord.districtWire l.district)), ("rent_dkk", .int (Int64.ofNat l.rentDkk))] := by
  simp [listingInsert, Insert.row, Insert.params, paramsOfRow, colsOf, List.map, List.zip,
    paramsOfRow.paramOfColumn, Param.ofType]

theorem accountInsert_row (a : Account) : (accountInsert a).row =
    [("id", .int a.id.toInt64), ("phone", .text a.secrets.phone), ("email", .text a.secrets.email),
     ("owner_iss", optText (a.owner.map (·.issuer))), ("owner_sub", optText (a.owner.map (·.subject)))] := by
  simp only [accountInsert, Insert.row, Insert.params, paramsOfRow, colsOf, List.map, Array.toList_append, List.zip]
  rcases a.owner with _ | o <;> simp [paramsOfRow.paramOfColumn, Param.ofType, optText]

theorem ledgerInsert_row (m : Message) : (ledgerInsert m).row =
    [("grant_id", .int m.grant.toInt64), ("detail", .int (Int64.ofNat m.detail)),
     ("listing_id", .int m.listing.toInt64), ("sender", .int m.sender.toInt64),
     ("recipient", .int m.recipient.toInt64), ("body", .text m.body), ("sent_at", .int (Int64.ofNat m.sentAt))] := by
  simp [ledgerInsert, Insert.row, Insert.params, paramsOfRow, colsOf, List.map, List.zip,
    paramsOfRow.paramOfColumn, Param.ofType]

/-- The typed row the listing SELECT returns for a stored listing: the values
`listingInsert` binds, in the same column order. -/
def listingVals (l : Listing) : listingSel.RowT :=
  (l.id.toInt64, l.landlord.toInt64, ContactLandlord.districtWire l.district, Int64.ofNat l.rentDkk)

/-- …an account's, for the account SELECT. -/
def accountVals (a : Account) : (accountSel 0).RowT :=
  (a.id.toInt64, a.secrets.phone, a.secrets.email, a.owner.map (·.issuer), a.owner.map (·.subject))

/-- …a message's, for the ledger SELECT. -/
def messageVals (m : Message) : (ledgerSel (id% 0)).RowT :=
  (m.grant.toInt64, Int64.ofNat m.detail, m.listing.toInt64, m.sender.toInt64, m.recipient.toInt64, m.body,
    Int64.ofNat m.sentAt)

theorem listing_projects (l : Listing) : (listingInsert l).row.Projects (listingSel.image (listingVals l)) := by
  have : listingSel.image (listingVals l) = (listingInsert l).row := rfl
  rw [this]
  exact projects_self _ (by
    rw [listingInsert_row]
    exact (by decide : (["id", "landlord", "district", "rent_dkk"] : List String).Nodup))

theorem account_projects (t : Nat) (a : Account) :
    (accountInsert a).row.Projects ((accountSel t).image (accountVals a)) := by
  have : (accountSel t).image (accountVals a) = (accountInsert a).row := rfl
  rw [this]
  exact projects_self _ (by
    rw [accountInsert_row]
    exact (by decide : (["id", "phone", "email", "owner_iss", "owner_sub"] : List String).Nodup))

theorem message_projects (gid : GrantId) (m : Message) :
    (ledgerInsert m).row.Projects ((ledgerSel gid).image (messageVals m)) := by
  have : (ledgerSel gid).image (messageVals m) = (ledgerInsert m).row := rfl
  rw [this]
  exact projects_self _ (by
    rw [ledgerInsert_row]
    exact (by decide :
      (["grant_id", "detail", "listing_id", "sender", "recipient", "body", "sent_at"] : List String).Nodup))

/-! ## Each stored value decodes to itself -/

theorem decodeListing_vals (l : Listing) : decodeListing (listingVals l) = .ok l := by
  obtain ⟨i, ll, d, r, hr⟩ := l
  simp only [decodeListing, listingVals, ContactLandlord.districtOfWire_wire, boundedOf_ofNat _ hr,
    idOf_toInt64]
  rfl

theorem decodeAccount_vals (a : Account) : decodeAccount (accountVals a) = .ok a := by
  obtain ⟨i, sec, o⟩ := a
  cases o <;> simp only [decodeAccount, accountVals, idOf_toInt64, Option.map] <;> rfl

theorem decodeMessage_vals (m : Message) : decodeMessage (messageVals m) = .ok m := by
  obtain ⟨g, d, l, s, r, b, t, hd, ht⟩ := m
  simp only [decodeMessage, messageVals, boundedOf_ofNat _ hd, boundedOf_ofNat _ ht, idOf_toInt64]
  rfl

/-! ## The WHERE clauses, on the model -/

/-- `accountSel t` admits exactly the accounts with id `t` — for `t` below
`2^63`, where `Int64.ofNat` is injective. -/
theorem accountWhere (t : Nat) (ht : t < 2 ^ 63) (a : Account) :
    ((accountSel t).where?.all fun w => w.holds (accountInsert a).row) = (a.id.val == t) := by
  have hg : (accountInsert a).row.get? "id" = some (.int a.id.toInt64) := by
    rw [accountInsert_row]; rfl
  show (accountInsert a).row.compares "id" (.int (Int64.ofNat t)) .eq = _
  rw [compares_int _ _ _ hg]
  have hiff : a.id.toInt64 = Int64.ofNat t ↔ a.id.val = t :=
    ⟨ofNat_inj_small a.id.val_lt_int64 ht, fun h => by rw [← h]; rfl⟩
  by_cases h : a.id.val = t
  · simp [h, hiff.mpr h]
  · have : a.id.toInt64 ≠ Int64.ofNat t := fun he => h (hiff.mp he)
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

/-- `ledgerSel gid` admits exactly the messages charged to `gid` — the ids'
64-bit integers are equal only for equal ids (`BoundedId.toInt64_injective`). -/
theorem ledgerWhere (gid : GrantId) (m : Message) :
    ((ledgerSel gid).where?.all fun w => w.holds (ledgerInsert m).row) = (m.grant == gid) := by
  have hg : (ledgerInsert m).row.get? "grant_id" = some (.int m.grant.toInt64) := by
    rw [ledgerInsert_row]; rfl
  show (ledgerInsert m).row.compares "grant_id" (.int gid.toInt64) .eq = _
  rw [compares_int _ _ _ hg]
  by_cases h : m.grant = gid
  · simp [h]
  · have : m.grant.toInt64 ≠ gid.toInt64 := fun he => h (Formality.BoundedId.toInt64_injective he)
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

/-! ## The snapshot's value -/

theorem value_rows_bind {β : Type} (ans : (st : Statement) → st.Result) {t : Table} (s : Select t)
    (k : Array s.RowT → Reads β) :
    Txn.value ans (Reads.rows s >>= k).toTxn = Txn.value ans (k (ans (.select s))).toTxn := rfl

theorem value_ofExcept_ok_bind {β γ : Type} (ans : (st : Statement) → st.Result) (b : β) (k : β → Reads γ) :
    Txn.value ans (Reads.ofExcept (.ok b) >>= k).toTxn = Txn.value ans (k b).toTxn := rfl

/-- **What the snapshot reads, given what each SELECT decodes to.** -/
theorem snapshot_value (ans : (st : Statement) → st.Result) (g : Grant ContactLandlord) {L : List Listing}
    {A : List Account} {M : List Message}
    (hL : decodeAll decodeListing (ans (.select listingSel)) = .ok L)
    (hA : decodeAll decodeAccount (ans (.select (accountSel g.tenant))) = .ok A)
    (hM : decodeAll decodeMessage (ans (.select (ledgerSel g.id))) = .ok M) :
    Txn.value ans (snapshot g).toTxn = .ok (Tables.canon ⟨L, A, M⟩) := by
  unfold snapshot
  simp only [value_rows_bind, hL, hA, hM, value_ofExcept_ok_bind]
  rfl

/-! ## The obligation, proved -/

/-- The app's tables in the whole database's image. -/
theorem rowImage_table_listings (s : Store roomie) :
    (binding.rowImage s).table "authz_listings" = s.data.listings.map fun l => (listingInsert l).row := by
  simp [SqlBinding.rowImage, binding, image, GrantCodec.image, Rows.table, List.find?]

theorem rowImage_table_accounts (s : Store roomie) :
    (binding.rowImage s).table "authz_accounts" = s.data.accounts.map fun a => (accountInsert a).row := by
  simp [SqlBinding.rowImage, binding, image, GrantCodec.image, Rows.table, List.find?]

theorem rowImage_table_ledger (s : Store roomie) :
    (binding.rowImage s).table "authz_ledger" = s.data.messages.map fun m => (ledgerInsert m).row := by
  simp [SqlBinding.rowImage, binding, image, GrantCodec.image, Rows.table, List.find?]

/-- The listing SELECT's slice of the image: every listing's row. -/
theorem listingSel_slice (s : Store roomie) :
    listingSel.slice (binding.rowImage s) = s.data.listings.map fun l => (listingInsert l).row := by
  simp only [Select.slice, rowImage_table_listings]
  refine List.filter_eq_self.mpr ?_
  intro _ _
  rfl

/-- The account SELECT's slice of the image: the rows of the accounts with id `t`. -/
theorem accountSel_slice (s : Store roomie) (t : Nat) (ht : t < 2 ^ 63) :
    (accountSel t).slice (binding.rowImage s) =
      (s.data.accounts.filter (·.id.val == t)).map fun a => (accountInsert a).row := by
  -- `Function.comp_def` first: unifying a composition with `accountWhere`'s
  -- left side otherwise unfolds the WHERE clause's evaluation (a whnf timeout).
  simp only [Select.slice, rowImage_table_accounts, List.filter_map, Function.comp_def]
  exact congrArg (List.map _) (List.filter_congr fun a _ => accountWhere t ht a)

/-- The ledger SELECT's slice of the image: the rows of the messages charged to `gid`. -/
theorem ledgerSel_slice (s : Store roomie) (gid : GrantId) :
    (ledgerSel gid).slice (binding.rowImage s) =
      (s.data.messages.filter (·.grant == gid)).map fun m => (ledgerInsert m).row := by
  simp only [Select.slice, rowImage_table_ledger, List.filter_map, Function.comp_def]
  exact congrArg (List.map _) (List.filter_congr fun m _ => ledgerWhere gid m)

/-- **The contact-landlord binding's snapshot is exact** — `SnapshotExact`, the
obligation `binding_not_snapshotExact` refuted until v0.6.3. -/
theorem binding_snapshotExact : binding.SnapshotExact := by
  intro s ans hans _ hinv g
  refine ⟨hinv, ?_⟩
  obtain ⟨L, hL, hLp⟩ := select_decode listingSel rfl hans decodeListing listingVals
    (fun l => (listingInsert l).row) s.data.listings
    (listingSel_slice s)
    (fun l _ => listing_projects l) (fun l _ => decodeListing_vals l)
  obtain ⟨A, hA, hAp⟩ := select_decode (accountSel g.tenant) rfl hans decodeAccount accountVals
    (fun a => (accountInsert a).row) (s.data.accounts.filter (·.id.val == g.tenant))
    (accountSel_slice s g.tenant g.tenant_lt)
    (fun a _ => account_projects g.tenant a) (fun a _ => decodeAccount_vals a)
  obtain ⟨M, hM, hMp⟩ := select_decode (ledgerSel g.id) rfl hans decodeMessage messageVals
    (fun m => (ledgerInsert m).row) (s.data.messages.filter (·.grant == g.id))
    (ledgerSel_slice s g.id)
    (fun m _ => message_projects g.id m) (fun m _ => decodeMessage_vals m)
  show Txn.value ans (snapshot g).toTxn = .ok ((s.data.slice g.id g.tenant).canon)
  rw [snapshot_value ans g hL hA hM]
  show Except.ok (Tables.canon ⟨L, A, M⟩) = .ok ((s.data.slice g.id g.tenant).canon)
  simp only [Tables.canon, Tables.slice]
  rw [canonBy_eq_of_perm listingKey_inj hLp, canonBy_eq_of_perm accountKey_inj hAp,
    canonBy_eq_of_perm messageKey_inj hMp]

end Authz.Sql
