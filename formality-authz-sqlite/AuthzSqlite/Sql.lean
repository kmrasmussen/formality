-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.SqlBinding
public import AuthzSqlite.Database
public import Authz.Slice
public import Authz.Endpoint
public import Authz.Pep.Introspected

public section
@[expose] section

/-!
# `Authz.Sql` — the contact-landlord example on SQLite: the first instance of `SqlBinding`

Since 2026-10-18 the database path is generic (`Authz.SqlBinding`): the
runner, the refinement theorems and the grant table are the framework's. This
file is what the contact-landlord example DECLARES to use it — its tables, its snapshot, its
one write — and its own corollaries under the names the rest of the tree
already uses (`sendTxn`, `sendTxn_trace`, `sendEndpoint_inserts`,
`sendTxnIntrospected`, `sendTxnIntrospected_trace`).

## The binding

* **snapshot** (`snapshot g`): three SELECTs — every listing, the grant's
  tenant's account, the ledger rows charged to the grant — decoded into a
  model `Tables`. The grant row itself is the framework's SELECT, before it.
* **slice**: `Tables.slice g.id g.tenant`; `Agree`/`step_agree`/`slice_agree`
  (`Authz.Slice`) are the proof that the PEP cannot tell it from the whole
  store.
* **image**: listings, accounts and the ledger, each row exactly what its
  INSERT binds (`Insert.row`), so the image and the SQL cannot disagree.
* **write**: a message is ONE ledger INSERT. `write_exact` is proved:
  executing it on the image of any tables is the image of `Tables.insert`.

`writeSpec` is the teeth: its counter is the same binding writing one extra
row per message — an audit row in the same transaction, the kind of thing
added on purpose — and `WritesExact` rejects it.

## Append-only (F12)

No code in this tree issues an UPDATE or DELETE on `authz_ledger`; the module
exports `ledgerInsert` and nothing else that writes it. Orm has no trigger
declarations (FRAMEWORK GAP), so `appendOnlyDdl` adds SQLite triggers that
make UPDATE and DELETE on the ledger fail — a database-level guard behind the
module boundary, checked by `txnrace`.
-/

namespace Authz.Sql

open Orm Oauth.AccessToken Oauth.Introspection

-- The canonical order's keys are products, ordered lexicographically.
attribute [local instance] lexOrd

/-! ## Schema -/

@[reducible] def listingsT : Table := {
  name := "authz_listings"
  columns := [
    { name := "id",       type := .int, primaryKey := true },
    { name := "landlord", type := .int },
    { name := "district", type := .text },
    { name := "rent_dkk", type := .int } ] }

@[reducible] def accountsT : Table := {
  name := "authz_accounts"
  columns := [
    { name := "id",    type := .int, primaryKey := true },
    { name := "phone", type := .text },
    { name := "email", type := .text },
    -- Whose account it is: the OIDC identity linked to it.
    -- Nullable because an account that predates the link has none, and
    -- inventing one would be a lie; an unlinked account is nobody's
    -- (`Account.owner`), so the contact-landlord example's policy admits no send from it.
    { name := "owner_iss", type := .text, nullable := true },
    { name := "owner_sub", type := .text, nullable := true } ] }

/-- The ledger: one row per message sent under a grant. Append-only (F12). -/
@[reducible] def ledgerT : Table := {
  name := "authz_ledger"
  columns := [
    { name := "id",         type := .int, primaryKey := true },
    { name := "grant_id",   type := .int },
    { name := "detail",     type := .int },
    { name := "listing_id", type := .int },
    { name := "sender",     type := .int },
    { name := "recipient",  type := .int },
    { name := "body",       type := .text },
    { name := "sent_at",    type := .int } ]
  indexes := [ { name := "authz_ledger_grant", columns := ["grant_id", "detail"], unique := false } ] }

def schema : List Table := [grantsT, listingsT, accountsT, ledgerT]

example : schemaWellFormed schema = true := by decide

/-- SQLite triggers that make the ledger append-only. Orm cannot declare a
trigger (FRAMEWORK GAP), so these are DDL strings run once at setup. -/
def appendOnlyDdl : List String :=
  [ "CREATE TRIGGER IF NOT EXISTS authz_ledger_no_update BEFORE UPDATE ON authz_ledger " ++
      "BEGIN SELECT RAISE(ABORT, 'authz_ledger is append-only'); END"
  , "CREATE TRIGGER IF NOT EXISTS authz_ledger_no_delete BEFORE DELETE ON authz_ledger " ++
      "BEGIN SELECT RAISE(ABORT, 'authz_ledger is append-only'); END" ]

@[reducible] def lId : ColRef listingsT := col% listingsT "id"
@[reducible] def lLandlord : ColRef listingsT := col% listingsT "landlord"
@[reducible] def lDistrict : ColRef listingsT := col% listingsT "district"
@[reducible] def lRent : ColRef listingsT := col% listingsT "rent_dkk"
@[reducible] def aId : ColRef accountsT := col% accountsT "id"
@[reducible] def aPhone : ColRef accountsT := col% accountsT "phone"
@[reducible] def aEmail : ColRef accountsT := col% accountsT "email"
@[reducible] def aOwnerIss : ColRef accountsT := col% accountsT "owner_iss"
@[reducible] def aOwnerSub : ColRef accountsT := col% accountsT "owner_sub"
@[reducible] def mGrant : ColRef ledgerT := col% ledgerT "grant_id"
@[reducible] def mDetail : ColRef ledgerT := col% ledgerT "detail"
@[reducible] def mListing : ColRef ledgerT := col% ledgerT "listing_id"
@[reducible] def mSender : ColRef ledgerT := col% ledgerT "sender"
@[reducible] def mRecipient : ColRef ledgerT := col% ledgerT "recipient"
@[reducible] def mBody : ColRef ledgerT := col% ledgerT "body"
@[reducible] def mSentAt : ColRef ledgerT := col% ledgerT "sent_at"

/-! ## The snapshot's SELECTs -/

def listingSel : Select listingsT := { project := [lId, lLandlord, lDistrict, lRent] }

def accountSel (t : Nat) : Select accountsT :=
  { project := [aId, aPhone, aEmail, aOwnerIss, aOwnerSub], where? := some (.eq aId (Int64.ofNat t)) }

def ledgerSel (gid : GrantId) : Select ledgerT :=
  { project := [mGrant, mDetail, mListing, mSender, mRecipient, mBody, mSentAt]
  , where? := some (.eq mGrant gid.toInt64) }

/-! ## Decoding rows into the model -/

/-- **the contact-landlord example's naming of its `contact-landlord` type**: the deployment's
value, not the library's (RFC 9396 §2: a URI the issuer controls).
`legacy` is empty because this deployment has never renamed its type; changing
`typeUri` here is a row-surface act — add the old spelling to `legacy` and
retire the releases that write it (`Migrate.RowSurface`), and the grants stored
under the old name stay readable (`Rar.Registry.decodeStoredEntry_renamed`). -/
def roomieNaming : Rar.Naming := { typeUri := "https://roomieloomie.dk/authz/contact-landlord" }

/-- **the contact-landlord example's registration** at that naming. -/
def roomieRegistry : Rar.Registry ContactLandlord := ContactLandlord.registryOf roomieNaming

/-- The `details` column: the contact-landlord example's registry's column codec
(`Rar.Registry.grantCodec`). A stored grant may hold NO entries (a scope-only
grant, 2026-10-18), stored as `[]`. Until 2026-10-20 this was special-cased
HERE (`if s = "[]"`) because the only decoder was the REQUEST decoder, which
refuses `[]` — a call-site fix that left the rule unstated, so the
introspection decoder kept the bug (`Rar.Registry.storedSpec`). The rule now
lives in the registry: `decodeStored`. -/
def detailsWire (ds : List ContactLandlord) : String := roomieRegistry.grantCodec.wire ds

def detailsOf (s : String) : Except String (List ContactLandlord) := roomieRegistry.grantCodec.parse s

/-- the contact-landlord example's `details` column codec. -/
def roomieGrants : GrantCodec ContactLandlord := roomieRegistry.grantCodec

def decodeGrant : (grantSel 0).RowT → Except String (GrantRow ContactLandlord) := roomieGrants.decode

def decodeListing : listingSel.RowT → Except String Listing
  | (id, landlord, district, rent) => do
    let some d := ContactLandlord.districtOfWire? district | throw s!"unknown district {district}"
    let r ← boundedOf "rent" rent
    return ⟨← idOf "listing id" id, ← idOf "landlord" landlord, d, r.val, r.property⟩

def decodeAccount : (accountSel 0).RowT → Except String Account
  | (id, phone, email, iss, sub) => do
    let owner ← match iss, sub with
      | some i, some s => pure (some ⟨i, s⟩)
      | none, none => pure none
      | _, _ => throw "account owner is half recorded (one of owner_iss, owner_sub is NULL)"
    return ⟨← idOf "account id" id, ⟨phone, email⟩, owner⟩

def decodeMessage : (ledgerSel (id% 0)).RowT → Except String Message
  | (g, d, l, s, r, b, t) => do
    let d ← boundedOf "detail" d
    let t ← boundedOf "sent_at" t
    return ⟨← idOf "grant_id" g, d.val, ← idOf "listing_id" l, ← idOf "sender" s,
      ← idOf "recipient" r, b, t.val, d.property, t.property⟩

/-! ## Encoding -/

/-- The one INSERT into the ledger. The only ledger-writing value this module
exports. -/
def ledgerInsert (m : Message) : Insert ledgerT :=
  { target := [mGrant, mDetail, mListing, mSender, mRecipient, mBody, mSentAt]
  , values := (m.grant.toInt64, Int64.ofNat m.detail, m.listing.toInt64,
      m.sender.toInt64, m.recipient.toInt64, m.body, Int64.ofNat m.sentAt) }

/-- A grant row, as the AS writes it at consent. -/
def grantInsert (r : GrantRow ContactLandlord) : Insert grantsT := roomieGrants.insert r

/-- A new grant row, its id assigned by SQLite (`INSERT … RETURNING id`, so
the id is this statement's, never a re-query's), continuing grant `continues`
if the consent supersedes one (D3). -/
def grantInsertNew (g : Grant ContactLandlord) (resource : String) (continues : Option GrantId) : Insert grantsT :=
  roomieGrants.insertNew g resource continues

/-- **The ledger rows charged to grant `gid`**, decoded — what a consent that
continues `gid` inherits (D3): the AS reads it to show the user what was
already used and to refuse a cap below it (`OauthAs.decideConsent`). The same
SELECT the PEP's snapshot reads. -/
def ledgerOf (gid : GrantId) : Reads (List Message) := do
  Reads.ofExcept (decodeAll decodeMessage (← Reads.rows (ledgerSel gid)))

/-- **The uses charged to grant `gid`, per entry** (`Authz.used` over
`ledgerOf`): the contact-landlord example's ledger as an AS reads it for a re-consent (D3,
`OauthAs.Db.Ledger`). -/
def usedOf (gid : GrantId) : Reads (Nat → Nat) := do
  let ms ← ledgerOf gid
  return used ⟨[], [], ms⟩ gid

/-- Read one grant row inside a transaction (the AS's token endpoint checks the
row's status in the same transaction that redeems the code). -/
def grantRowTxn {ε : Type} (gid : Nat) (onCorrupt : String → ε) : Txn ε (Option (GrantRow ContactLandlord)) :=
  roomieGrants.rowTxn gid onCorrupt

def listingInsert (l : Listing) : Insert listingsT :=
  { target := [lId, lLandlord, lDistrict, lRent]
  , values := (l.id.toInt64, l.landlord.toInt64, ContactLandlord.districtWire l.district,
      Int64.ofNat l.rentDkk) }

def accountInsert (a : Account) : Insert accountsT :=
  { target := [aId, aPhone, aEmail, aOwnerIss, aOwnerSub]
  , values := (a.id.toInt64, a.secrets.phone, a.secrets.email, a.owner.map (·.issuer),
      a.owner.map (·.subject)) }

/-! ## The binding -/

/-! ## The canonical order of a table

A SELECT without `ORDER BY` has no order (`Orm.Rows.AnswersExactly` is exact
up to order, `reverseSelects`), and `Tables` holds lists. Until v0.6.3 the
snapshot kept the answer's order, so it could equal the model's slice for at
most one of the answers SQLite may give, and `SqlBinding.SnapshotExact` was
FALSE for this binding (the deleted `binding_not_snapshotExact`). Now both
sides are put in ONE order: sorted (`Orm.canonBy`) by a key that is every
field of the row, lexicographically, so the order is antisymmetric on whole
values and a permutation has exactly one canonical form
(`Orm.canonBy_eq_of_perm`). Duplicate rows (two identical messages) are fine:
they sort next to each other. -/

section Canonical

/-- A listing's sort key: every field. -/
def listingKey (l : Listing) : Nat × Nat × String × Nat :=
  (l.id.val, l.landlord.val, ContactLandlord.districtWire l.district, l.rentDkk)

/-- An account's sort key: every field. -/
def accountKey (a : Account) : Nat × String × String × Option (String × String) :=
  (a.id.val, a.secrets.phone, a.secrets.email, a.owner.map fun o => (o.issuer, o.subject))

/-- A message's sort key: every field. -/
def messageKey (m : Message) : Nat × Nat × Nat × Nat × Nat × String × Nat :=
  (m.grant.val, m.detail, m.listing.val, m.sender.val, m.recipient.val, m.body, m.sentAt)

theorem listingKey_inj : ∀ a b : Listing, listingKey a = listingKey b → a = b := by
  intro ⟨⟨i, _⟩, ⟨l, _⟩, d, r, _⟩ ⟨⟨i', _⟩, ⟨l', _⟩, d', r', _⟩ h
  simp only [listingKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hd, rfl⟩ := h
  have : d = d' := by
    have := congrArg ContactLandlord.districtOfWire? hd
    rw [ContactLandlord.districtOfWire_wire, ContactLandlord.districtOfWire_wire] at this
    exact Option.some.inj this
  subst this; rfl

theorem accountKey_inj : ∀ a b : Account, accountKey a = accountKey b → a = b := by
  intro ⟨⟨i, _⟩, ⟨p, e⟩, o⟩ ⟨⟨i', _⟩, ⟨p', e'⟩, o'⟩ h
  simp only [accountKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, ho⟩ := h
  have : o = o' := by
    cases o with
    | none => cases o' with
      | none => rfl
      | some _ => simp at ho
    | some x => cases o' with
      | none => simp at ho
      | some y =>
        cases x; cases y
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
        rw [ho.1, ho.2]
  subst this; rfl

theorem messageKey_inj : ∀ a b : Message, messageKey a = messageKey b → a = b := by
  intro ⟨⟨g, _⟩, d, ⟨l, _⟩, ⟨s, _⟩, ⟨r, _⟩, b, t, _, _⟩ ⟨⟨g', _⟩, d', ⟨l', _⟩, ⟨s', _⟩, ⟨r', _⟩, b', t', _, _⟩ h
  simp only [messageKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The canonical form of a table state**: every table in its one order. -/
def _root_.Authz.Tables.canon (d : Tables) : Tables :=
  { listings := canonBy listingKey d.listings
  , accounts := canonBy accountKey d.accounts
  , messages := canonBy messageKey d.messages }

end Canonical

/-- The slice grant `g` can observe: every listing, its tenant's account, the
ledger rows charged to it — each table in its canonical order, so the value is
a function of the rows, whatever order SQLite returns them in. -/
def snapshot (g : Grant ContactLandlord) : Reads Tables := do
  let listings ← Reads.ofExcept (decodeAll decodeListing (← Reads.rows listingSel))
  let accounts ← Reads.ofExcept (decodeAll decodeAccount (← Reads.rows (accountSel g.tenant)))
  let messages ← Reads.ofExcept (decodeAll decodeMessage (← Reads.rows (ledgerSel g.id)))
  return Tables.canon { listings, accounts, messages }

/-- **How the contact-landlord example's tables map to the model store**: each row exactly what
its INSERT binds. -/
def image (s : Tables) : Rows :=
  [ (listingsT.name, s.listings.map fun l => (listingInsert l).row)
  , (accountsT.name, s.accounts.map fun a => (accountInsert a).row)
  , (ledgerT.name, s.messages.map fun m => (ledgerInsert m).row) ]

/-- A message is one ledger INSERT. -/
def write (m : Message) : List Statement := [.insert (ledgerInsert m)]

/-- **The write claim, proved**: one ledger INSERT on the image is the image of
`Tables.insert`. -/
theorem write_exact : WritesExact Tables.insert image write := by
  intro d m
  simp [write, image, Rows.execAll, Statement.exec, Rows.modify, Tables.insert]

/-! ### A binding that writes the grant table — `grantsSpec`'s counter

Defined before `binding` so that a mutation can bind it (`tool/mutations.sh`,
DW5); the Spec and its explanation are at the end of the file. -/

/-- "Make sure the grant is active before sending": the UPDATE a binding author
could add on purpose — it undoes a revocation. -/
def reactivate (gid : Nat) : Update grantsT :=
  { set := [⟨gStatus, statusWire .active⟩], where? := some (.eq gId (Int64.ofNat gid)) }

/-- An image that claims an EMPTY `authz_grants` as one of the app's tables —
so that `write_exact` can be proved for a write that touches it. -/
def imageClaimingGrants (d : Tables) : Rows := (grantsT.name, []) :: image d

/-- **The plausible wrong binding**: each message first reactivates its grant. -/
def writeReactivating (m : Message) : List Statement := [.update (reactivate m.grant.val), .insert (ledgerInsert m)]

/-- **`write_exact` does not catch it**: against an image whose grant table is
empty, the UPDATE matches nothing, so the write is exact. -/
theorem writeReactivating_exact : WritesExact Tables.insert imageClaimingGrants writeReactivating := by
  intro d m
  simp [writeReactivating, imageClaimingGrants, image, Rows.execAll, Statement.exec, Rows.modify, Tables.insert]

/-! ### The invariant: listing and account ids are keys

`authz_listings.id` and `authz_accounts.id` are `PRIMARY KEY`s; the model's
lists are not. `Inv` is their twin, and what `agree_slice` needs: the slice
is in canonical order, the store in insertion order, and `listing?`/`secrets?`
(`find?`) agree on two orders of one list only when the key they look up is
held once. -/

/-- The schema's keys, on the model. -/
def KeysUnique (d : Tables) : Prop :=
  (d.listings.map (·.id)).Nodup ∧ (d.accounts.map (·.id)).Nodup

/-- `find?` agrees on two orders of a list in which at most one element
satisfies the predicate. -/
theorem find?_eq_of_perm {α : Type} {p : α → Bool} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (hu : ∀ a ∈ l₂, ∀ b ∈ l₂, p a = true → p b = true → a = b) : l₁.find? p = l₂.find? p := by
  cases h₂ : l₂.find? p with
  | none =>
    rw [List.find?_eq_none] at h₂ ⊢
    exact fun x hx => h₂ x (h.subset hx)
  | some x =>
    have hx := List.mem_of_find?_eq_some h₂
    have hpx := List.find?_some h₂
    cases h₁ : l₁.find? p with
    | none =>
      rw [List.find?_eq_none] at h₁
      exact absurd hpx (h₁ x (h.symm.subset hx))
    | some y =>
      have hy := List.mem_of_find?_eq_some h₁
      rw [hu y (h.subset hy) x hx (List.find?_some h₁) hpx]

/-- **The canonical slice agrees with its store**, on data whose keys are unique. -/
theorem canon_slice_agree (d : Tables) (g : Grant ContactLandlord) (hk : KeysUnique d) :
    Agree g (d.slice g.id g.tenant).canon d := by
  have hl : (d.slice g.id g.tenant).canon.listing? = d.listing? := by
    funext n
    exact find?_eq_of_perm (canonBy_perm _ _) fun a ha b hb hpa hpb =>
      eq_of_nodup_map hk.1 ha hb (Formality.BoundedId.ext ((beq_iff_eq.mp hpa).trans (beq_iff_eq.mp hpb).symm))
  have hacc : ∀ t, (canonBy accountKey (d.accounts.filter (·.id.val == t))).find? (·.id.val == t) =
      d.accounts.find? (·.id.val == t) := by
    intro t
    rw [find?_eq_of_perm (canonBy_perm _ _) fun a ha b hb hpa hpb =>
      eq_of_nodup_map hk.2 (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
        (Formality.BoundedId.ext ((beq_iff_eq.mp hpa).trans (beq_iff_eq.mp hpb).symm))]
    exact find?_filter_self _ _
  refine ⟨hl, ?_, fun i => ?_, ?_⟩
  · simp only [Tables.secrets?, Tables.canon, Tables.slice]; rw [hacc]
  · rw [← slice_used d g.id g.tenant i]
    simp only [used, Tables.canon]
    exact ((canonBy_perm _ _).filter _).length_eq
  · simp only [Tables.owner?, Tables.canon, Tables.slice]; rw [hacc]

/-- **the contact-landlord example, bound to SQL.** -/
def binding : SqlBinding roomie where
  grants := roomieGrants
  tables := [listingsT, accountsT, ledgerT]
  image := image
  write := write
  write_exact := write_exact
  snapshot := snapshot
  slice := fun g d => (d.slice g.id g.tenant).canon
  Agree := Agree
  agree_step := fun _ _ _ _ e h => step_agree h e
  agree_apply := fun _ _ _ ws h => h.applyAll ws
  Inv := KeysUnique
  -- A message changes neither the listings nor the accounts.
  inv_apply := fun _ _ h => h
  agree_slice := fun g d hk => canon_slice_agree d g hk

/-! ## The transactions, under the names the tree uses -/

/-- **The PEP as one transaction** (local producer): read the grant row and the
slice, run the model PEP on them, write what it wrote — or roll back. -/
def sendTxn {jwks : Jose.JwkSet} {x : Expected} {ε : Effects.Footprint Effect} (v : VerifiedAccess jwks x)
    (body : Body roomie ε α) : Txn (Refusal Req) α :=
  binding.txnLoaded v body

/-- **The introspected PEP as one transaction.** -/
def sendTxnIntrospected {jwks : Jose.JwkSet} {r : RsIdentity} {ε : Effects.Footprint Effect}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r (detailsDecoder roomieRegistry)) (now : Nat)
    (hf : Fresh w i now) (body : Body roomie ε α) : Txn (Refusal Req) α :=
  binding.txnIntrospected w i now hf body

/-- `SqliteRefinesModel` for the contact-landlord example, local producer. -/
abbrev Faithful {jwks : Jose.JwkSet} {x : Expected} (ans : (st : Statement) → st.Result) (s : Store roomie)
    (v : VerifiedAccess jwks x) : Prop :=
  binding.Faithful ans s v

theorem write_flatMap (ms : List Message) :
    ms.flatMap binding.write = ms.map (fun m => Statement.insert (ledgerInsert m)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl

/-- **The refinement theorem** (now a corollary of `txnLoaded_trace`): under
`Faithful`, the statements `sendTxn` issues are the grant and slice SELECTs
followed by exactly one ledger INSERT per message `run v s body` writes — on the
WHOLE store — and nothing else. -/
theorem sendTxn_trace {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    {ε : Effects.Footprint Effect} (body : Body roomie ε α) (ans : (st : Statement) → st.Result)
    (s : Store roomie) (hf : Faithful ans s v) :
    Txn.trace ans (sendTxn v body) =
      binding.loadedReads ans s v ++ (run v s body).written.map (fun m => Statement.insert (ledgerInsert m)) := by
  rw [sendTxn, binding.txnLoaded_trace v body ans s hf, write_flatMap]

/-- **The headline on the database.** For the `send_message` endpoint, under
`Faithful`, the ledger INSERTs the transaction issues are exactly the messages
the verified token's grant permits for this request. -/
theorem sendEndpoint_inserts {jwks : Jose.JwkSet} {x : Expected} (v : VerifiedAccess jwks x)
    (req : SendReq) (ans : (st : Statement) → st.Result) (s : Store roomie) (hf : Faithful ans s v) :
    Txn.trace ans (sendTxn v (sendEndpoint · req)) =
      binding.loadedReads ans s v ++ (permittedFor v s req).map (fun m => Statement.insert (ledgerInsert m)) := by
  rw [sendTxn_trace v _ ans s hf, sendEndpoint_exact]

/-- **The refinement, under introspection.** -/
theorem sendTxnIntrospected_trace {jwks : Jose.JwkSet} {r : RsIdentity} {ε : Effects.Footprint Effect}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r (detailsDecoder roomieRegistry)) (now : Nat)
    (hfr : Fresh w i now)
    (body : Body roomie ε α) (ans : (st : Statement) → st.Result) (s : Tables)
    {g : Grant ContactLandlord} (hg : grantOf i.claims = .ok g) (hf : binding.FaithfulAt ans s g) :
    Txn.trace ans (sendTxnIntrospected w i now hfr body) =
      Txn.trace ans (snapshot g).toTxn ++
        (runIntrospected w i now hfr s body).written.map (fun m => Statement.insert (ledgerInsert m)) := by
  rw [sendTxnIntrospected, binding.txnIntrospected_trace w i now hfr body ans s hg hf, write_flatMap]; rfl

/-! ## The teeth: a binding writing one row beyond the model -/

/-- An audit table — the kind of thing added "in the same transaction" on
purpose. -/
@[reducible] def auditT : Table := {
  name := "authz_audit"
  columns := [
    { name := "id",       type := .int, primaryKey := true },
    { name := "grant_id", type := .int },
    { name := "sent_at",  type := .int } ] }

def auditInsert (m : Message) : Insert auditT :=
  { target := [col% auditT "grant_id", col% auditT "sent_at"]
  , values := (m.grant.toInt64, Int64.ofNat m.sentAt) }

/-- **The plausible wrong binding**: each message also writes an audit row. Its
SQL is still "the ledger INSERT the model asked for" — plus a row no grant
authorized and the model does not hold. -/
def writeAudited (m : Message) : List Statement := [.insert (ledgerInsert m), .insert (auditInsert m)]

def someMessage : Message := ⟨id% 1, 0, id% 10, id% 1, id% 100, "hi", 0, by decide, by decide⟩

/-- **`Formality.Spec`**: `WritesExact` — the database moves exactly as the
model does — holds of the contact-landlord example's binding and rejects the one writing an
extra row. -/
def writeSpec : Formality.Spec (Message → List Statement) where
  prop := WritesExact Tables.insert image
  impl := write
  satisfies := write_exact
  counter := writeAudited
  rejects := by
    intro h
    have := congrArg List.length (h ⟨[], [], []⟩ someMessage)
    simp [writeAudited, image, Rows.execAll, Statement.exec, Rows.modify] at this

/-- The duplicate INSERT (a retried write) is rejected too. -/
example : ¬ WritesExact Tables.insert image (fun m => [.insert (ledgerInsert m), .insert (ledgerInsert m)]) := by
  intro h
  have := congrArg (fun r : Rows => (r.map (·.2.length))) (h ⟨[], [], []⟩ someMessage)
  simp [image, Rows.execAll, Statement.exec, Rows.modify, Tables.insert] at this

/-! ## The grant table is not the contact-landlord example's to write (G1 (d))

`OmitsGrants` is what makes `SqlBinding.txnLoaded_grants` and `serveLoaded`
hold of this binding: its image names its three tables and not
`authz_grants`. `grantsSpec` shows the obligation has teeth that `write_exact`
alone does not: a binding that claims an (empty) grant table in its image can
write an UPDATE to `authz_grants` and still be EXACT, because on its own image
the UPDATE matches no row — while on the database, where the grant rows live,
it rewrites them (`reactivate_revives`). -/

/-- **the contact-landlord example's image omits the grant table.** -/
theorem binding_omitsGrants : binding.OmitsGrants := by
  intro d
  simp [binding, image, Rows.names]

/-- **…while on a database holding the revoked row, it brings the row back.** -/
theorem reactivate_revives :
    (Rows.execAll [(grantsT.name, [[("id", .int 7), ("status", .text "revoked")]])]
      [.update (reactivate 7)]).table grantsT.name = [[("id", .int 7), ("status", .text "active")]] := by
  rfl

/-- **`Formality.Spec`**: a binding's image omits the grant table, with its
writes exact. the contact-landlord example's satisfies it; the reactivating binding is exact
(`writeReactivating_exact`) and is rejected only by `OmitsGrants`. -/
def grantsSpec : Formality.Spec ((Tables → Rows) × (Message → List Statement)) where
  prop p := WritesExact Tables.insert p.1 p.2 ∧ ∀ d, grantsT.name ∉ (p.1 d).names
  impl := (image, write)
  satisfies := ⟨write_exact, binding_omitsGrants⟩
  counter := (imageClaimingGrants, writeReactivating)
  rejects := fun ⟨_, h⟩ => h ⟨[], [], []⟩ (by simp [imageClaimingGrants, Rows.names])

/-- **The contact-landlord example's `details` column is lawful**: every grant
row's entries decode back to themselves — the codec premise of
`SqlBinding.grantReadExact`, so `toDatabase_sound_of_lawful` applies to this
binding with only `OmitsGrants` (`binding_omitsGrants`), SQLite answering
exactly, and the snapshot's decode (`SnapshotExact`) left. -/
theorem roomieGrants_lawful : roomieGrants.Lawful :=
  roomieRegistry.grantCodec_lawful (ContactLandlord.registryOf_lawful _)

end Authz.Sql
