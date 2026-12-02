-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Introspected
public import Authz.Store
public import Authz.Rar
public import Authz.Supersede
public import Orm.Rows
public import Orm.Reads
public import Orm.Txn
public import Orm.Cost
public import Orm.TableFootprint

public section
@[expose] section

/-!
# `Authz.SqlBinding` — the PEP on a real database, for EVERY application

The operation layer is generic (`Authz.App`, `Authz.Prog`): every theorem
is proved over the MODEL store. Until this module the real database path was
the contact-landlord example's alone (`Authz.Sql.sendTxn`). This is the generic one. An
application supplies a **binding** once; the framework supplies the runner and
the refinement theorem.

## What an application supplies (`SqlBinding A`)

| field | what | status |
|---|---|---|
| `grants` | the codec of the grant table's `details` column (the table itself is the framework's) | data |
| `snapshot g` | the SELECTs reading the slice of the app's tables grant `g` can observe, decoded into the model's `A.Data` | a `Reads` value: SELECTs only, **by type** |
| `slice g d` | that slice, on the model side | data |
| `Agree`, `agree_step`, `agree_apply`, `agree_slice` | the PEP cannot tell the slice from the whole store (`interp_congr`'s two premises) | **proved** per app |
| `image d` | how the app's tables map to the model store: the rows a model state IS | data |
| `write w` | each model write, as SQL statements — a pure `Orm.Statement` list | data |
| `write_exact` | executing `write w` on `image d` gives `image (A.apply d w)`, under `Orm.Rows`' reference semantics | **proved** per app |

There is no per-EFFECT SQL: an effect's semantics is its `denote`, which yields
model writes, and the PEP checks those writes (need, `Covered`, ownership)
before any reaches the binding. So the claim relating the SQL to `denote` is the
per-WRITE `write_exact` composed with `denote` — `outcome_op_done` gives one
call's writes; `txnUnder_rows` gives their effect on the rows.

## The runner (one transaction, one snapshot)

`txnUnder B g ctx body`: run the snapshot's SELECTs, run the model PEP
(`runUnder`: the footprint pre-check, then need / `Covered` / ownership per
call) ON THAT SNAPSHOT, then issue `write` for each model write — or abort with
the refusal, writing nothing. The checks are decided on exactly the state the
writes are computed from, which is what `interp_congr` needs; the transaction
is `BEGIN IMMEDIATE` (`Orm.Conn.transaction`), so it is also the state the
writes land on (`SqliteSerializableWrites`, measured by `authzrace`).

Two producers of the grant, as in `Authz.Introspected`:

* `txnLoaded B v body` — the grant row the verified token names, SELECTed in
  the same transaction (F6(b)) and checked by `loadGrant`;
* `txnIntrospected B w i now hf body` — the grant the AS's signed answer
  describes (`grantOf`), fresh by proof.

## What is proved, for every application, relative to `Faithful`

* `txnUnder_trace`, `txnLoaded_trace`, `txnIntrospected_trace`: the statements
  the transaction issues are its SELECTs followed by `write w` for each `w` the
  MODEL run on the WHOLE store writes (`run` / `runIntrospected` /
  `runUnder`), in order, and nothing else. So `run_trace`, `run_admitted`, and
  every app's own theorems are statements about the SQL issued.
* `txnUnder_rows`, `txnLoaded_rows`, `txnIntrospected_rows`: replaying that
  whole trace on the store's row image gives the row image of the model's
  committed store. **The database trace equals the model trace**, at the level
  of rows.

`Faithful` is a hypothesis in each statement, never an axiom: it says the
SELECTs, as the database answers them, decode to the model's slice. What it
rests on is stated by `Faithful`, and the differential oracle
(`AuthzSqlite.SqlDiff`, run by `authzdiff`) tests it.
-/

namespace Authz.Sql

open Orm Oauth.AccessToken Oauth.Introspection Effects

/-! ## Read-only by construction

A binding's snapshot is an `Orm.Reads`: SELECTs and decoding, nothing else, so
"the snapshot writes nothing" is not a proof obligation — there is no
constructor that writes (`Orm.Reads.trace_reads`). The type was defined here,
as `Authz.Sql.Reads`, until 2026-11-10; it moved down to formality-orm when
its second client arrived (the effect signature). `open Orm` makes `Reads` below that one type. -/

/-! ## The grant table — the framework's, generic in the RAR detail type -/

@[reducible] def grantsT : Table := {
  name := "authz_grants"
  columns := [
    { name := "id",       type := .int, primaryKey := true },
    { name := "tenant",   type := .int },
    { name := "client",   type := .text },
    { name := "resource", type := .text },
    { name := "status",   type := .text },
    { name := "details",  type := .text },
    -- RFC 6749 §3.3 wire form (`Oauth.ScopeSet.render`); "" for no scopes.
    { name := "scopes",   type := .text },
    -- Who consented: the signed-in identity that answered the
    -- consent screen. NULLABLE only because a row written before the column
    -- existed has no recorded grantor and nothing true to backfill it with
    -- (the migration adds it empty, `OauthAs.Migrations`). Such a row does not
    -- DECODE (`GrantCodec.decode`): a grant whose grantor is unknown cannot be
    -- checked against any policy, so it is refused, never defaulted.
    { name := "grantor_iss", type := .text, nullable := true },
    { name := "grantor_sub", type := .text, nullable := true },
    -- The GRANT this row is a version of (D3): `Grant.id`, the
    -- ledger key. NULL means "this row's own id" — a row that began its
    -- grant: every first consent, and every row written before the column
    -- existed (which is what each of them was). A consent that supersedes
    -- writes the continued grant's id here (`Authz.Supersede`).
    { name := "chain", type := .int, nullable := true },
    -- The ROW this row was minted from by `Authz.derive`: a
    -- refresh that narrows its grant's scopes mints a child row whose parent
    -- is the row its refresh token is bound to. NULL: the row was minted by a
    -- consent (every row written before the column existed was). It is what
    -- makes revoking a row reach its children (`revokeFamilyUpdate`): the
    -- child's tokens name the CHILD's row id, so revoking the parent by id
    -- alone would leave them standing.
    { name := "derived_from", type := .int, nullable := true } ] }

@[reducible] def gId : ColRef grantsT := col% grantsT "id"
@[reducible] def gTenant : ColRef grantsT := col% grantsT "tenant"
@[reducible] def gClient : ColRef grantsT := col% grantsT "client"
@[reducible] def gResource : ColRef grantsT := col% grantsT "resource"
@[reducible] def gStatus : ColRef grantsT := col% grantsT "status"
@[reducible] def gDetails : ColRef grantsT := col% grantsT "details"
@[reducible] def gScopes : ColRef grantsT := col% grantsT "scopes"
@[reducible] def gGrantorIss : ColRef grantsT := col% grantsT "grantor_iss"
@[reducible] def gGrantorSub : ColRef grantsT := col% grantsT "grantor_sub"
@[reducible] def gChain : ColRef grantsT := col% grantsT "chain"
@[reducible] def gDerived : ColRef grantsT := col% grantsT "derived_from"

/-- The grant row with this ROW id — the one a token's `grant_id` names. -/
def grantSel (rid : Nat) : Select grantsT :=
  { project := [gId, gTenant, gClient, gResource, gStatus, gDetails, gScopes, gGrantorIss, gGrantorSub, gChain,
      gDerived]
  , where? := some (.eq gId (Int64.ofNat rid)) }

/-- **Every row of a chain key** (D3), whatever its status: the client, the
consenting identity and the resource. A row with no recorded grantor (NULL)
matches no key — SQL's `NULL = x` is not true — and would not decode anyway. -/
def keySel (k : ChainKey) : Select grantsT :=
  { (grantSel 0) with
    where? := some (.and (.eq gClient k.client.wire)
      (.and (.eq gResource k.resource) (.and (.eq gGrantorIss k.grantor.issuer) (.eq gGrantorSub k.grantor.subject)))) }

/-- **Every row one person consented to** (the owner's grants
page), whatever its client, resource or status — the rows a token exchange
derived from them included, since a derived grant keeps its parent's grantor
(`Authz.derive`: `{ parent with client, scopes, details }`). A row with no
recorded grantor (NULL) matches no identity, as for `keySel`. -/
def grantorSel (who : Formality.Ownership.Ident) : Select grantsT :=
  { (grantSel 0) with
    where? := some (.and (.eq gGrantorIss who.issuer) (.eq gGrantorSub who.subject)) }

/-- A non-negative integer column. A negative value is a storage error, never
clamped to 0. -/
def natOf (what : String) (i : Int64) : Except String Nat :=
  if i < 0 then .error s!"{what} is negative" else .ok i.toInt.toNat

/-- **Every non-negative `INTEGER` is a valid account** (`< Authz.tenantBound`):
a signed 64-bit column holds nothing at or above `2^63`, so the bound
`Authz.Grant.tenant_lt` asks for is the column's own, and decoding needs no
range check. -/
theorem toNat_lt_tenantBound (i : Int64) : i.toInt.toNat < Authz.tenantBound := by
  have h := Int64.toInt_lt i
  show i.toInt.toNat < 2 ^ 63
  omega

/-- The account column: `natOf`, with the bound its type carries. -/
def tenantOf (what : String) (i : Int64) : Except String { n : Nat // n < Authz.tenantBound } :=
  if i < 0 then .error s!"{what} is negative" else .ok ⟨i.toInt.toNat, toNat_lt_tenantBound i⟩

/-- **An id column, read through its type's boundary decoder**
(`Formality.BoundedId.ofInt64?`): the stored number itself, or a refusal
naming the column — never wrapped, never clamped. -/
def idOf {tag : Lean.Name} (what : String) (i : Int64) : Except String (Formality.BoundedId tag) :=
  (Formality.BoundedId.ofInt64? i).mapError fun _ => s!"{what} is out of range"

/-- **A bounded number column** (a rent, an index, a time): as `idOf`, the
number below `Formality.idBound` or a refusal. -/
def boundedOf (what : String) (i : Int64) : Except String { n : Nat // n < Formality.idBound } :=
  (idOf (tag := `Authz.Sql.bounded) what i).map fun x => ⟨x.val, x.isLt⟩

/-- An id column reads back what its encoder wrote. -/
theorem idOf_toInt64 {tag : Lean.Name} (what : String) (x : Formality.BoundedId tag) :
    idOf what x.toInt64 = .ok x := by
  simp [idOf, Formality.BoundedId.ofInt64?_toInt64, Except.mapError]

/-- A bounded number column reads back what was written. -/
theorem boundedOf_ofNat (what : String) {n : Nat} (h : n < Formality.idBound) :
    boundedOf what (Int64.ofNat n) = .ok ⟨n, h⟩ := by
  have := idOf_toInt64 (tag := `Authz.Sql.bounded) what ⟨n, h⟩
  simp only [Formality.BoundedId.toInt64] at this
  simp [boundedOf, this, Except.map]

def statusWire : GrantStatus → String
  | .active => "active" | .revoked => "revoked"

def statusOf : String → Except String GrantStatus
  | "active" => .ok .active
  | "revoked" => .ok .revoked
  | s => .error s!"unknown grant status {s}"

/-- The `scopes` column: RFC 6749 §3.3's wire form, `""` for none. Decoded
strictly (`Oauth.ScopeSet.parse`): a malformed column is a storage error. -/
def scopesWire (s : Oauth.ScopeSet) : String := s.render

def scopesOf (t : String) : Except String Oauth.ScopeSet :=
  if t = "" then .ok ∅ else (Oauth.ScopeSet.parse t).mapError (·.describe)

/-- The grantor columns. Both present, or the row predates identity recording
and is refused: there is no identity to ask the policy about. -/
def grantorOf : Option String → Option String → Except String Formality.Ownership.Ident
  | some iss, some sub => .ok ⟨iss, sub⟩
  | _, _ => .error "grant row has no recorded grantor (consented before identities were recorded); the user must consent again"

def decodeAll {α β : Type} (f : α → Except String β) (rows : Array α) : Except String (List β) :=
  rows.toList.mapM f

/-- **The `details` column's codec** — the one app-specific part of the grant
table: the app's RAR entries, as stored. -/
structure GrantCodec (D : Type) where
  wire : List D → String
  parse : String → Except String (List D)

namespace GrantCodec
variable {D : Type} (c : GrantCodec D)

def decode : (grantSel 0).RowT → Except String (GrantRow D)
  | (id, tenant, client, resource, status, details, scopes, gIss, gSub, chain, derived) => do
    let rid ← natOf "grant row id" id
    -- NULL: the row began its grant, whose id is the row's own — which must
    -- then be a `GrantId` (below `2^53`), refused otherwise.
    let gid ← match chain with
      | none => (Formality.BoundedId.ofNat? rid).mapError fun _ => "grant row id is out of range for a grant id"
      | some k => idOf "grant chain" k
    let tenant ← tenantOf "tenant" tenant
    let status ← statusOf status
    let ds ← c.parse details
    let sc ← scopesOf scopes
    let grantor ← grantorOf gIss gSub
    -- NULL: minted by a consent. Decoded since 2026-11-11: the
    -- model needs it to compute a row's lineage (`Authz.Delegation`).
    let parent ← derived.mapM (natOf "derived_from")
    -- `client` is the wire string; `ofWire` is a bijection (`ClientId.wire_ofWire`).
    return ⟨rid, ⟨gid, tenant.val, tenant.property, grantor, Oauth.ClientId.ofWire client, ds, sc⟩, resource, status, parent⟩

/-- The rows with this ROW id, decoded. -/
def rows (rid : Nat) : Reads (GrantTable D) := do
  Reads.ofExcept (decodeAll c.decode (← Reads.rows (grantSel rid)))

/-- The rows of a chain key, decoded (`keySel`). -/
def keyRows (k : ChainKey) : Reads (GrantTable D) := do
  Reads.ofExcept (decodeAll c.decode (← Reads.rows (keySel k)))

/-- The rows one person consented to, decoded (`grantorSel`). -/
def grantorRows (who : Formality.Ownership.Ident) : Reads (GrantTable D) := do
  Reads.ofExcept (decodeAll c.decode (← Reads.rows (grantorSel who)))

/-- The `chain` column of a row: NULL when the row began its grant. -/
def chainWire (r : GrantRow D) : Option Int64 :=
  if r.grant.id.val = r.id then none else some r.grant.id.toInt64

/-- A whole grant row, its row id included — `derived_from` is the row's
`derivedFrom` (NULL for a consent's row), so the image of a model table is
exactly what these INSERTs bind (`Authz.Sql.grantImage`). -/
def insert (r : GrantRow D) : Insert grantsT :=
  { target := [gId, gTenant, gClient, gResource, gStatus, gDetails, gScopes, gGrantorIss, gGrantorSub, gChain,
      gDerived]
  , values := (Int64.ofNat r.id, Int64.ofNat r.grant.tenant, r.grant.client.wire, r.resource,
      statusWire r.status, c.wire r.grant.details, scopesWire r.grant.scopes,
      some r.grant.grantor.issuer, some r.grant.grantor.subject, chainWire r,
      r.derivedFrom.map Int64.ofNat) }

/-- A new grant row, its row id assigned by SQLite (`INSERT … RETURNING id`):
every field of `g` but its id. `continues` is the grant it supersedes and
continues (D3, `Authz.GrantTable.continues`) — `none` for a key's first
consent, whose grant id is then the new row's own (`chain` NULL). Takes the
GRANT, not its fields one by one, so the consenting identity the decision
recorded (`OauthAs.decideConsent_grantor`) is the one written. -/
def insertNew (g : Grant D) (resource : String) (continues : Option GrantId) : Insert grantsT :=
  { target := [gTenant, gClient, gResource, gStatus, gDetails, gScopes, gGrantorIss, gGrantorSub, gChain,
      gDerived]
  , values := (Int64.ofNat g.tenant, g.client.wire, resource, statusWire .active,
      c.wire g.details, scopesWire g.scopes, some g.grantor.issuer, some g.grantor.subject,
      continues.map (·.toInt64), none) }

/-- **A row minted from row `parent` by `Authz.derive`** (a narrowing refresh,
a token exchange when the AS grows one), its row id assigned by
SQLite. It continues the child grant's id — `derive` keeps the parent's
(`Attenuates.ledger`), so the ledger is shared — and records `parent` in
`derived_from`, so revoking the parent's family reaches it
(`revokeFamilyUpdate`). Takes the derived GRANT, so what is written is what
`derive` returned. -/
def insertDerived (g : Grant D) (resource : String) (parent : Nat) : Insert grantsT :=
  { target := [gTenant, gClient, gResource, gStatus, gDetails, gScopes, gGrantorIss, gGrantorSub, gChain,
      gDerived]
  , values := (Int64.ofNat g.tenant, g.client.wire, resource, statusWire .active,
      c.wire g.details, scopesWire g.scopes, some g.grantor.issuer, some g.grantor.subject,
      some g.id.toInt64, some (Int64.ofNat parent)) }

/-- Read one grant row inside a transaction. -/
def rowTxn {ε : Type} (gid : Nat) (onCorrupt : String → ε) : Txn ε (Option (GrantRow D)) :=
  .step (.select (grantSel gid)) fun rows =>
    match decodeAll c.decode rows with
    | .ok rs => .done rs.head?
    | .error w => .abort (onCorrupt w)

end GrantCodec

/-- **The `details` column's codec, from the application's RAR registry**
(`Authz.Rar`): the same entry codec as the request parameter and the
introspection answer, so a row can hold only what `/authorize` could have
accepted. `[]` is a grant with no entries (scope-only), stored as `"[]"`. An
application with a registry has nothing to write here by hand. -/
def _root_.Authz.Rar.Registry.grantCodec {D : Type} (R : Rar.Registry D) : GrantCodec D where
  wire ds := if ds.isEmpty then "[]" else (R.encodeList ds).printD
  parse s := (R.decodeStored s).mapError (·.describe)

/-- Revocation: the one UPDATE of a grant row — by ROW id. A status change,
never a delete. Revokes the row alone: a row that may have derived children
(`insertDerived`) is revoked with `revokeFamilyUpdate`. -/
def revokeUpdate (rid : Nat) : Update grantsT :=
  { set := [⟨gStatus, statusWire .revoked⟩], where? := some (.eq gId (Int64.ofNat rid)) }

/-- **Revoke a row and every row derived from it**: `status =
'revoked' WHERE id = rid OR derived_from = rid`. One statement, so there is
no instant at which the parent is revoked and a child is not. Depth one, and
that is exact for what mints derived rows today: a refresh derives from the
row its token is BOUND to — the consent's row, never a child — so no child
has children (`OauthAs.refresh_anchor_root`). A token exchange that derives
from a child would need the transitive closure (a recursive CTE, which Orm
cannot express — stated, not built). -/
def revokeFamilyUpdate (rid : Nat) : Update grantsT :=
  { set := [⟨gStatus, statusWire .revoked⟩]
  , where? := some (.or (.eq gId (Int64.ofNat rid)) (.eq gDerived (Int64.ofNat rid))) }

/-- **What `revokeFamilyUpdate` does** (Orm's reference semantics, `Orm.Rows`):
in `authz_grants`, every row whose `id` or `derived_from` is `rid` gets
`status = 'revoked'`, and every other row is untouched. That SQLite executes
the statement so is the `Orm.Rows` assumption every binding rests on (checked
by `authzdiff`). -/
theorem revokeFamilyUpdate_exec (db : Orm.Rows) (rid : Nat) :
    db.execAll [.update (revokeFamilyUpdate rid)] =
      db.modify "authz_grants" (·.map fun r =>
        if r.compares "id" (.int (Int64.ofNat rid)) .eq || r.compares "derived_from" (.int (Int64.ofNat rid)) .eq
        then r.set "status" (.text "revoked") else r) := by
  rfl

/-- Setting a column a row holds reads back the value set. -/
theorem _root_.Orm.Row.get?_set_self (r : Orm.Row) (c : String) (p : Orm.Param) (hs : (r.get? c).isSome) :
    (r.set c p).get? c = some p := by
  induction r with
  | nil => simp [Orm.Row.get?] at hs
  | cons e r ih =>
    by_cases he : e.1 = c
    · simp [Orm.Row.set, Orm.Row.get?, he]
    · have hs' : (Orm.Row.get? r c).isSome := by simpa [Orm.Row.get?, he] using hs
      have := ih hs'
      simpa [Orm.Row.set, Orm.Row.get?, he] using this

/-- …so a row of the family that holds a `status` column reads back revoked. -/
theorem revokeFamilyUpdate_revokes (r : Orm.Row) (rid : Nat) (hs : (r.get? "status").isSome)
    (hfam : (r.compares "id" (.int (Int64.ofNat rid)) .eq ||
      r.compares "derived_from" (.int (Int64.ofNat rid)) .eq) = true) :
    ((if r.compares "id" (.int (Int64.ofNat rid)) .eq || r.compares "derived_from" (.int (Int64.ofNat rid)) .eq
      then r.set "status" (.text "revoked") else r).get? "status") = some (.text "revoked") := by
  rw [hfam]
  exact r.get?_set_self _ _ hs

/-! ## The binding -/

/-- **The write claim**: executing a write's statements on the row image of
any model state gives the row image of the state after the write. One extra
row — in any table, mapped or not — breaks it (`Rows.modify` adds a table the
image does not hold). -/
def WritesExact {Data Write : Type} (apply : Data → Write → Data) (image : Data → Rows)
    (write : Write → List Statement) : Prop :=
  ∀ d w, (image d).execAll (write w) = image (apply d w)

/-- **What an application supplies to run its operations on SQL.** See the
module docstring for each field. -/
structure SqlBinding (A : App) where
  grants : GrantCodec A.Detail
  /-- The app's tables (for DDL and the differential test's dump). -/
  tables : List Table
  /-- How the app's tables map to the model store. -/
  image : A.Data → Rows
  /-- Each model write, as SQL. -/
  write : A.Write → List Statement
  /-- **The claim relating the SQL to the model's writes.** -/
  write_exact : WritesExact A.apply image write
  /-- The SELECTs reading the slice grant `g` can observe. -/
  snapshot : Grant A.Detail → Reads A.Data
  /-- That slice, on the model side. -/
  slice : Grant A.Detail → A.Data → A.Data
  /-- What a step under `g` cannot tell apart. -/
  Agree : Grant A.Detail → A.Data → A.Data → Prop
  agree_step : ∀ g ctx d₁ d₂ (e : A.Eff g), Agree g d₁ d₂ → step g ctx d₁ e = step g ctx d₂ e
  agree_apply : ∀ g d₁ d₂ ws, Agree g d₁ d₂ → Agree g (A.applyAll d₁ ws) (A.applyAll d₂ ws)
  /-- **What the app's schema enforces that its model type does not**: the
  model twin of a `PRIMARY KEY` or `UNIQUE` (a listing id held once), stated
  of the app's data. The database refuses a row that breaks it; the model
  cannot, so a store that breaks it is not the image of any database, and the
  instance's `Faithful` requires it (`Database.toDatabase`). Default: nothing. -/
  Inv : A.Data → Prop := fun _ => True
  /-- Every model write preserves it, so the next request is in the domain too. -/
  inv_apply : ∀ d w, Inv d → Inv (A.apply d w) := by intros; trivial
  /-- The slice agrees with the data it was cut from — on data holding the
  invariant: a slice in canonical order agrees with its store only where keys
  are unique (the contact-landlord binding, `Authz.Sql.binding`; v0.6.3). -/
  agree_slice : ∀ g d, Inv d → Agree g (slice g d) d

namespace SqlBinding
variable {A : App} (B : SqlBinding A)

/-- **The invariant survives a whole plan.** -/
theorem inv_applyAll (d : A.Data) (ws : List A.Write) (h : B.Inv d) : B.Inv (A.applyAll d ws) := by
  induction ws generalizing d with
  | nil => exact h
  | cons w ws ih => exact ih _ (B.inv_apply d w h)

/-- Every write's statements, in order: the image moves as the model does. -/
theorem execAll_writes (d : A.Data) (ws : List A.Write) :
    (B.image d).execAll (ws.flatMap B.write) = B.image (A.applyAll d ws) := by
  induction ws generalizing d with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, Rows.execAll_append, B.write_exact, ih]
    rfl

/-- **The PEP observes only the slice** — for every body. -/
theorem runUnder_slice {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (d : A.Data) (body : Prog A ε g α) (hinv : B.Inv d) :
    runUnder g ctx (B.slice g d) body = runUnder g ctx d body := by
  unfold runUnder
  split
  · exact congrArg outcomeOf (interp_congr (B.Agree g) (fun d₁ d₂ e h => B.agree_step g ctx d₁ d₂ e h)
      (fun d₁ d₂ ws h => B.agree_apply g d₁ d₂ ws h) body _ _ (B.agree_slice g d hinv))
  · rfl

/-! ## The runner -/

/-- Issue statements, in order. Results are not consulted: the model already
decided what each write is. -/
def issue {ε : Type} : List Statement → Txn ε Unit
  | [] => .done ()
  | s :: ss => .step s (fun _ => issue ss)

theorem trace_issue {ε α : Type} (ans : (st : Statement) → st.Result) (ss : List Statement)
    (k : Unit → Txn ε α) : Txn.trace ans (Txn.bind (issue ss) k) = ss ++ Txn.trace ans (k ()) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [issue, Txn.bind, Txn.trace, List.cons_append]; rw [ih]

/-- Commit an outcome: its writes as SQL, or roll back with its refusal. -/
def commit {α : Type} (o : Outcome A α) : Txn (Refusal A.Req) α :=
  match o.result with
  | .error e => .abort e
  | .ok a => Txn.bind (issue (o.written.flatMap B.write)) fun _ => .done a

/-- **The core: the grant is known.** Read the snapshot, run the model PEP on
it, commit. -/
def txnUnder {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (body : Prog A ε g α) : Txn (Refusal A.Req) α :=
  Txn.bind ((B.snapshot g).toTxn.mapError .storage) fun d => B.commit (runUnder g ctx d body)

/-- **The local producer**: the grant row the verified token names, read in the
SAME transaction (F6(b)), so a revocation committed before it is seen. -/
def txnLoaded {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) : Txn (Refusal A.Req) α :=
  Txn.bind ((B.grants.rows v.claims.grantId).toTxn.mapError .storage) fun rows =>
    match loadGrant rows x v.claims with
    | .error e => .abort (.grant e)
    | .ok g => B.txnUnder g (ctxOf x v.verifiedAt) (body g)

/-- **The introspection producer**: the grant the AS's signed answer describes,
fresh by proof. The ledger and the app tables are the RS's own. -/
def txnIntrospected {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (_hf : Fresh w i now) (body : Body A ε α) : Txn (Refusal A.Req) α :=
  match grantOf i.claims with
  | .error e => .abort (.grant e)
  | .ok g => B.txnUnder g (ctxOf r.expected now) (body g)

/-! ## Append-only through the PEP, for every database

An application whose every model write is issued as statements that change
or remove no row (`WritesAppendOnly`, e.g. INSERTs only) is append-only
THROUGH the PEP: every transaction the runner builds for it — under either
producer — issues no UPDATE and no DELETE, along every path, for every answer
the database could give (`txnLoaded_appendOnly`, `txnIntrospected_appendOnly`;
with `Orm.Txn.Bounded.trace_noMutation`, a statement about the trace).

Unlike `txnUnder_trace`, this needs no `Faithful`: it is a property of the
transaction's SHAPE (the snapshot is a `Reads`, the commit issues only
`write w`), so it holds whatever the database answers. Added 2026-11-07 for an
application whose history is append-only; stated here
because it is true of every binding, not of one app. -/

/-- Every model write is issued as statements that change or remove nothing. -/
def WritesAppendOnly : Prop := ∀ w, ∀ s ∈ B.write w, Statement.mutation s = 0

theorem issue_appendOnly {ε α : Type} (ss : List Statement) (hs : ∀ s ∈ ss, Statement.mutation s = 0)
    (k : Unit → Txn ε α) (hk : Txn.Bounded Statement.mutation 0 (k ())) :
    Txn.Bounded Statement.mutation 0 (Txn.bind (issue ss) k) := by
  induction ss with
  | nil => exact hk
  | cons s ss ih =>
    have h0 := hs s List.mem_cons_self
    refine .step _ _ _ (Nat.le_of_eq h0) (fun _ => ?_)
    simp only [Nat.zero_sub]
    exact ih (fun s' h' => hs s' (List.mem_cons_of_mem _ h'))

theorem commit_appendOnly (hw : B.WritesAppendOnly) {α : Type} (o : Outcome A α) :
    Txn.Bounded Statement.mutation 0 (B.commit o) := by
  unfold commit
  split
  · exact .abort _ _
  · refine issue_appendOnly _ (fun s hs => ?_) _ (.done _ _)
    obtain ⟨w, _, hs'⟩ := List.mem_flatMap.mp hs
    exact hw w s hs'

/-- **The core runner is append-only** when the binding's writes are. -/
theorem txnUnder_appendOnly (hw : B.WritesAppendOnly) {ε : Footprint A.Kind} {α : Type}
    (g : Grant A.Detail) (ctx : Ctx) (body : Prog A ε g α) :
    Txn.Bounded Statement.mutation 0 (B.txnUnder g ctx body) := by
  unfold txnUnder
  exact Txn.Bounded.zeroThen (m := ((B.snapshot g).toTxn.mapError Refusal.storage))
    ((Reads.toTxn_appendOnly _).mapError _) (fun _ => B.commit_appendOnly hw _)

/-- **Under the local producer.** -/
theorem txnLoaded_appendOnly (hw : B.WritesAppendOnly) {jwks : Jose.JwkSet} {x : Expected}
    {ε : Footprint A.Kind} {α : Type} (v : VerifiedAccess jwks x) (body : Body A ε α) :
    Txn.Bounded Statement.mutation 0 (B.txnLoaded v body) := by
  unfold txnLoaded
  refine Txn.Bounded.zeroThen (m := ((B.grants.rows v.claims.grantId).toTxn.mapError Refusal.storage))
    ((Reads.toTxn_appendOnly _).mapError _) (fun rows => ?_)
  split
  · exact .abort _ _
  · exact B.txnUnder_appendOnly hw _ _ _

/-- **Under the introspection producer.** -/
theorem txnIntrospected_appendOnly (hw : B.WritesAppendOnly) {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now) (body : Body A ε α) :
    Txn.Bounded Statement.mutation 0 (B.txnIntrospected w i now hf body) := by
  unfold txnIntrospected
  split
  · exact .abort _ _
  · exact B.txnUnder_appendOnly hw _ _ _

/-! ## The stated assumption -/

/-- **`Faithful` for the app's snapshot**: `d` is a state a database can be in
(it holds the schema's invariant, `SqlBinding.Inv`), and the SELECTs, as the
database answers them, decode to the model's slice of it for grant `g`. The
invariant is here since v0.6.3: a slice in canonical order agrees with its
store only where keys are unique (`agree_slice`). -/
def FaithfulAt (ans : (st : Statement) → st.Result) (d : A.Data) (g : Grant A.Detail) : Prop :=
  B.Inv d ∧ Txn.value ans (B.snapshot g).toTxn = .ok (B.slice g d)

/-- **`Faithful` for the local producer**: the grant SELECT answers the model's
rows with the token's grant id, and — for the grant that loads — the app's
snapshot is faithful. -/
def Faithful {jwks : Jose.JwkSet} {x : Expected} (ans : (st : Statement) → st.Result) (s : Store A)
    (v : VerifiedAccess jwks x) : Prop :=
  Txn.value ans (B.grants.rows v.claims.grantId).toTxn = .ok (s.grants.filter (·.id == v.claims.grantId)) ∧
    ∀ g, loadGrant s.grants x v.claims = .ok g → B.FaithfulAt ans s.data g

/-- The SELECTs a loaded run issues: the grant row, then — if it loaded — the
app's snapshot. -/
def loadedReads {jwks : Jose.JwkSet} {x : Expected} (ans : (st : Statement) → st.Result) (s : Store A)
    (v : VerifiedAccess jwks x) : List Statement :=
  Txn.trace ans (B.grants.rows v.claims.grantId).toTxn ++
    match loadGrant s.grants x v.claims with
    | .ok g => Txn.trace ans (B.snapshot g).toTxn
    | .error _ => []

/-! ## The refinement, for every application -/

/-- `loadGrant` reads only the rows with the token's (row) id. -/
theorem loadGrant_filter {D : Type} (t : GrantTable D) (x : Expected) (c : AccessClaims) :
    loadGrant (t.filter (·.id == c.grantId)) x c = loadGrant t x c := by
  unfold loadGrant GrantTable.grant?
  rw [find?_filter_self]

theorem trace_commit {α : Type} (ans : (st : Statement) → st.Result) (o : Outcome A α)
    (h : o.result.isOk = false → o.written = []) :
    Txn.trace ans (B.commit o) = o.written.flatMap B.write := by
  unfold commit
  split
  · rename_i e he
    rw [h (by rw [he]; rfl)]; rfl
  · rw [trace_issue]; simp [Txn.trace]

theorem runUnder_error_written {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (d : A.Data) (body : Prog A ε g α) :
    (runUnder g ctx d body).result.isOk = false → (runUnder g ctx d body).written = [] := by
  unfold runUnder
  split
  · unfold outcomeOf; split
    · intro h; cases h
    · intro _; rfl
  · intro _; rfl

/-- **The core refinement.** If the snapshot is faithful to `d`, the statements
are the snapshot's SELECTs then `write w` for every `w` the model PEP writes on
the WHOLE `d` — and nothing else. -/
theorem txnUnder_trace {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (body : Prog A ε g α) (ans : (st : Statement) → st.Result) (d : A.Data)
    (hf : B.FaithfulAt ans d g) :
    Txn.trace ans (B.txnUnder g ctx body) =
      Txn.trace ans (B.snapshot g).toTxn ++ (runUnder g ctx d body).written.flatMap B.write := by
  unfold txnUnder
  rw [Txn.trace_bind, Txn.trace_mapError, Txn.value_mapError, hf.2]
  simp only [Except.mapError]
  rw [B.runUnder_slice _ _ _ _ hf.1, B.trace_commit ans _ (runUnder_error_written g ctx d body)]

/-- **Every write of the trace lands as the model says**: replaying the
transaction on the row image of `d` gives the image of `d` after the model's
writes. -/
theorem txnUnder_rows {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (body : Prog A ε g α) (ans : (st : Statement) → st.Result) (d : A.Data)
    (hf : B.FaithfulAt ans d g) :
    (B.image d).execAll (Txn.trace ans (B.txnUnder g ctx body)) =
      B.image (A.applyAll d (runUnder g ctx d body).written) := by
  rw [B.txnUnder_trace g ctx body ans d hf, Rows.execAll_append,
    Rows.execAll_reads (B.image d) _ (Reads.trace_reads ans _), execAll_writes]

/-- **The local producer's refinement** (generalises the contact-landlord example's
`sendTxn_trace`): under `Faithful`, the statements are the grant SELECT, the
snapshot, and `write w` for each `w` that `run v s body` — the model PEP on the
WHOLE store — writes. -/
theorem txnLoaded_trace {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (ans : (st : Statement) → st.Result) (s : Store A)
    (hf : B.Faithful ans s v) :
    Txn.trace ans (B.txnLoaded v body) = B.loadedReads ans s v ++ (run v s body).written.flatMap B.write := by
  obtain ⟨hg, hd⟩ := hf
  unfold txnLoaded loadedReads
  rw [Txn.trace_bind, Txn.trace_mapError, Txn.value_mapError, hg]
  simp only [Except.mapError, loadGrant_filter, List.append_assoc]
  congr 1
  unfold run
  cases hl : loadGrant s.grants x v.claims with
  | error e => rfl
  | ok g => exact B.txnUnder_trace g _ (body g) ans s.data (hd g hl)

/-- **The database trace equals the model trace, at the rows** — for every
application, under the local producer. -/
theorem txnLoaded_rows {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (ans : (st : Statement) → st.Result) (s : Store A)
    (hf : B.Faithful ans s v) :
    (B.image s.data).execAll (Txn.trace ans (B.txnLoaded v body)) =
      B.image (A.applyAll s.data (run v s body).written) := by
  have hr : ∀ st ∈ B.loadedReads ans s v, st.writes = false := by
    intro st hst
    unfold loadedReads at hst
    rcases List.mem_append.mp hst with h | h
    · exact Reads.trace_reads ans _ st h
    · split at h
      · exact Reads.trace_reads ans _ st h
      · cases h
  rw [B.txnLoaded_trace v body ans s hf, Rows.execAll_append, Rows.execAll_reads _ _ hr, execAll_writes]

/-- **The introspection producer's refinement**: under `FaithfulAt` for the
answer's grant, the statements are the snapshot and the writes of
`runIntrospected` on the WHOLE tables. -/
theorem txnIntrospected_trace {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hfr : Fresh w i now) (body : Body A ε α) (ans : (st : Statement) → st.Result) (d : A.Data)
    {g : Grant A.Detail} (hg : grantOf i.claims = .ok g) (hf : B.FaithfulAt ans d g) :
    Txn.trace ans (B.txnIntrospected w i now hfr body) =
      Txn.trace ans (B.snapshot g).toTxn ++ (runIntrospected w i now hfr d body).written.flatMap B.write := by
  unfold txnIntrospected
  simp only [hg]
  rw [B.txnUnder_trace g _ (body g) ans d hf, runIntrospected_eq w i now hfr d body hg]

theorem txnIntrospected_rows {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hfr : Fresh w i now) (body : Body A ε α) (ans : (st : Statement) → st.Result) (d : A.Data)
    {g : Grant A.Detail} (hg : grantOf i.claims = .ok g) (hf : B.FaithfulAt ans d g) :
    (B.image d).execAll (Txn.trace ans (B.txnIntrospected w i now hfr body)) =
      B.image (A.applyAll d (runIntrospected w i now hfr d body).written) := by
  rw [B.txnIntrospected_trace w i now hfr body ans d hg hf, Rows.execAll_append,
    Rows.execAll_reads (B.image d) _ (Reads.trace_reads ans _), execAll_writes]

/-! ## The whole database: the grant table, the app's tables, and `commitOn`

Everything above is relative to ONE answer function and the app's image
alone: `txnLoaded_rows` replays `Txn.trace ans` on `B.image s.data`. A
database is neither. It answers each statement from the rows it runs against
(`Txn.onRows`/`Txn.commitOn`), and its rows hold the framework's grant table
next to the app's. This section closes the three gaps between the two —
the model package's G1 (a), (c) and (d):

* **(a) the grant table's row image** — `GrantCodec.image`, each row exactly
  what `GrantCodec.insert` binds, and `rowImage s`, the whole database a model
  store `s` IS: the grant table in front of the app's image.
* **(c) `trace` vs `commitOn`** — `txnLoaded_onRows`: run on the rows, the
  transaction answers its reads at the rows it started from (no statement
  before the writes moves them, `Reads.onRows_toTxn`) and never consults a
  write's answer (`onRows_issue`). So under `Faithful` at THOSE answers it
  ends with the model's result and the model's writes executed —
  `txnLoaded_commitOn`, the rollback included.
* **(d) a binding cannot write the grant table** — `OmitsGrants`: the app's
  image holds no table named `authz_grants`. With `write_exact` that is enough
  (`write_spares_grants`): a write to `authz_grants`, even an UPDATE that
  matches nothing, makes the image NAME the table, which `image (A.apply d w)`
  does not. And then every request, under either producer, leaves the grant
  table's rows as they were — whatever the database answers, no `Faithful`
  needed (`txnLoaded_grants`): `Store.commit_grants`, at the database.

The composition is `serveLoaded`/`serveIntrospected`: from the row image of
`s`, under `Faithful` at the answers the database gives THERE, the transaction
commits exactly `rowImage (s.commit (run v s body).written)`, with the model's
result — and a refused request leaves the rows equal. That is
`Authz.DelegatedWrite.Database.RefinesLoaded`, per request, at the rows.

What is NOT here: `SqlBinding.toDatabase`. `RefinesLoaded` quantifies over
every request from every faithful state, and so needs `Faithful` to be a
property of the database's STATE that serving preserves — the answers of the
next request, at the new rows. `FaithfulAt` is per answer function, and
nothing in Orm says what a SELECT answers beyond soundness
(`Rows.AnswersSoundly`). Closing that is G1 (b), an open design question. -/

/-- **The grant table's row image**: each row exactly what its INSERT binds
(moved here from `AuthzSqlite.FamilySql`, whose revocation theorems are
stated over it, so that the whole database's image can use it). -/
def _root_.Authz.Sql.GrantCodec.image {D : Type} (c : GrantCodec D) (t : GrantTable D) : Rows :=
  [(grantsT.name, t.map fun r => (c.insert r).row)]

/-- **The whole database a model store IS**: the framework's grant table, in
front of the app's tables. -/
def rowImage (s : Store A) : Rows := B.grants.image s.grants ++ B.image s.data

theorem rowImage_cons (s : Store A) :
    B.rowImage s = (grantsT.name, s.grants.map fun r => (B.grants.insert r).row) :: B.image s.data := rfl

/-- **(d) The app's image does not hold the grant table.** The obligation a
binding owes for its writes to be unable to reach `authz_grants`: a table the
image holds is one `write_exact` lets the binding write, and the grant table
is the framework's. Decidable per app by unfolding `image`. -/
def OmitsGrants : Prop := ∀ d, grantsT.name ∉ (B.image d).names

/-- **No write statement targets `authz_grants`**: `write_exact` against an
image that does not name the table. -/
theorem write_spares_grants (h : B.OmitsGrants) (d : A.Data) (w : A.Write) :
    ∀ st ∈ B.write w, st.Spares grantsT.name :=
  Rows.spares_of_not_mem_names (db := B.image d) (by rw [B.write_exact]; exact h _)

theorem writes_spare_grants (h : B.OmitsGrants) (d : A.Data) (ws : List A.Write) :
    ∀ st ∈ ws.flatMap B.write, st.Spares grantsT.name := by
  intro st hst
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hst
  exact B.write_spares_grants h d w st hw

/-- **The whole database moves as the model store does**: the model's writes,
as SQL, on `rowImage s` give `rowImage (s.commit ws)` — the grant table
untouched (`Store.commit_grants`). -/
theorem rowImage_execAll (h : B.OmitsGrants) (s : Store A) (ws : List A.Write) :
    (B.rowImage s).execAll (ws.flatMap B.write) = B.rowImage (s.commit ws) := by
  rw [rowImage_cons, rowImage_cons, Rows.execAll_cons (B.writes_spare_grants h s.data ws), B.execAll_writes]
  rfl

/-! ### (c) The transaction, run on the rows -/

/-- Issued statements' answers are never consulted: on the rows, `issue ss`
executes `ss` and continues from there, whatever the database answers. -/
theorem onRows_issue {ε α : Type} (ans : Rows → (st : Statement) → st.Result) (ss : List Statement)
    (k : Unit → Txn ε α) (db : Rows) :
    (Txn.bind (issue ss) k).onRows ans db = (k ()).onRows ans (db.execAll ss) := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih => exact ih (s.exec db)

theorem commit_onRows {α : Type} (ans : Rows → (st : Statement) → st.Result) (o : Outcome A α)
    (h : o.result.isOk = false → o.written = []) (db : Rows) :
    (B.commit o).onRows ans db = (o.result, db.execAll (o.written.flatMap B.write)) := by
  unfold commit
  split
  · rename_i e he
    rw [he, h (by rw [he]; rfl)]
    rfl
  · rename_i a ha
    rw [onRows_issue, ha]
    rfl

/-- **The core, on the rows**: if the snapshot, answered at the rows the
transaction starts from, is faithful to `d`, the transaction ends with the
model PEP's result on the WHOLE `d` and its writes executed. -/
theorem txnUnder_onRows {ε : Footprint A.Kind} {α : Type} (g : Grant A.Detail) (ctx : Ctx)
    (body : Prog A ε g α) (ans : Rows → (st : Statement) → st.Result) (d : A.Data) (db : Rows)
    (hf : B.FaithfulAt (ans db) d g) :
    (B.txnUnder g ctx body).onRows ans db =
      ((runUnder g ctx d body).result, db.execAll ((runUnder g ctx d body).written.flatMap B.write)) := by
  unfold txnUnder
  rw [Txn.onRows_bind, Txn.onRows_mapError, Reads.onRows_toTxn]
  unfold FaithfulAt at hf
  rw [hf.2]
  simp only [Except.mapError]
  rw [B.runUnder_slice _ _ _ _ hf.1, B.commit_onRows ans _ (runUnder_error_written g ctx d body)]

/-- **(c) The local producer, on the rows** — the connecting lemma between
`txnLoaded_trace` (one answer function) and a database (answers from the
rows): under `Faithful` at the answers given at `db`, the transaction ends with
`run`'s result and `run`'s writes executed on `db`. -/
theorem txnLoaded_onRows {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result)
    (s : Store A) (db : Rows) (hf : B.Faithful (ans db) s v) :
    (B.txnLoaded v body).onRows ans db =
      ((run v s body).result, db.execAll ((run v s body).written.flatMap B.write)) := by
  obtain ⟨hg, hd⟩ := hf
  unfold txnLoaded
  rw [Txn.onRows_bind, Txn.onRows_mapError, Reads.onRows_toTxn, hg]
  simp only [Except.mapError, loadGrant_filter]
  unfold run
  cases hl : loadGrant s.grants x v.claims with
  | error e => rfl
  | ok g => exact B.txnUnder_onRows g _ (body g) ans s.data db (hd g hl)

/-- …as a transaction: the model's result (an abort as `TxnErr.aborted`), and
the model's writes executed — on a refusal, none, so the rows are `db`. -/
theorem txnLoaded_commitOn {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (v : VerifiedAccess jwks x) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result)
    (s : Store A) (db : Rows) (hf : B.Faithful (ans db) s v) :
    (B.txnLoaded v body).commitOn ans db =
      ((run v s body).result.mapError TxnErr.aborted, db.execAll ((run v s body).written.flatMap B.write)) := by
  unfold Txn.commitOn
  rw [B.txnLoaded_onRows v body ans s db hf]
  cases hr : (run v s body).result with
  | error e => rw [run_error_written v s body hr]; rfl
  | ok a => rfl

/-- **The introspection producer, on the rows.** -/
theorem txnIntrospected_commitOn {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat)
    (hfr : Fresh w i now) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result) (d : A.Data)
    (db : Rows) {g : Grant A.Detail} (hg : grantOf i.claims = .ok g) (hf : B.FaithfulAt (ans db) d g) :
    (B.txnIntrospected w i now hfr body).commitOn ans db =
      ((runIntrospected w i now hfr d body).result.mapError TxnErr.aborted,
        db.execAll ((runIntrospected w i now hfr d body).written.flatMap B.write)) := by
  have ho : (B.txnIntrospected w i now hfr body).onRows ans db =
      ((runIntrospected w i now hfr d body).result,
        db.execAll ((runIntrospected w i now hfr d body).written.flatMap B.write)) := by
    unfold txnIntrospected
    simp only [hg]
    rw [B.txnUnder_onRows g _ (body g) ans d db hf, runIntrospected_eq w i now hfr d body hg]
  unfold Txn.commitOn
  rw [ho]
  cases hr : (runIntrospected w i now hfr d body).result with
  | error e => rw [runIntrospected_error_written w i now hfr d body hr]; rfl
  | ok a => rfl

/-! ### The composition: `RefinesLoaded`, per request, at the rows -/

/-- **Serving a request on the database `rowImage s` commits the model's
writes, and only them.** Under `OmitsGrants` and `Faithful` at the answers the
database gives at `rowImage s`: the transaction ends with `run`'s result and
leaves exactly `rowImage (s.commit (run v s body).written)` — the grant table
as it was, the app's tables as the model's. -/
theorem serveLoaded {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (h : B.OmitsGrants) (v : VerifiedAccess jwks x) (body : Body A ε α)
    (ans : Rows → (st : Statement) → st.Result) (s : Store A) (hf : B.Faithful (ans (B.rowImage s)) s v) :
    (B.txnLoaded v body).commitOn ans (B.rowImage s) =
      ((run v s body).result.mapError TxnErr.aborted, B.rowImage (s.commit (run v s body).written)) := by
  rw [B.txnLoaded_commitOn v body ans s _ hf, B.rowImage_execAll h]

/-- **A refused request leaves the database EQUAL** — not merely faithful to
the same store: `RefinesLoaded`'s second clause. -/
theorem serveLoaded_refused {jwks : Jose.JwkSet} {x : Expected} {ε : Footprint A.Kind} {α : Type}
    (h : B.OmitsGrants) (v : VerifiedAccess jwks x) (body : Body A ε α)
    (ans : Rows → (st : Statement) → st.Result) (s : Store A) (hf : B.Faithful (ans (B.rowImage s)) s v)
    {e : Refusal A.Req} (he : (run v s body).result = .error e) :
    ((B.txnLoaded v body).commitOn ans (B.rowImage s)).2 = B.rowImage s := by
  rw [B.serveLoaded h v body ans s hf, run_error_written v s body he]
  rfl

theorem serveIntrospected {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (h : B.OmitsGrants) (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hfr : Fresh w i now) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result)
    (s : Store A) {g : Grant A.Detail} (hg : grantOf i.claims = .ok g)
    (hf : B.FaithfulAt (ans (B.rowImage s)) s.data g) :
    (B.txnIntrospected w i now hfr body).commitOn ans (B.rowImage s) =
      ((runIntrospected w i now hfr s.data body).result.mapError TxnErr.aborted,
        B.rowImage (s.commit (runIntrospected w i now hfr s.data body).written)) := by
  rw [B.txnIntrospected_commitOn w i now hfr body ans s.data _ hg hf, B.rowImage_execAll h]

theorem serveIntrospected_refused {jwks : Jose.JwkSet} {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)}
    {ε : Footprint A.Kind} {α : Type} (h : B.OmitsGrants) (w : AnswerWindow) (i : IntrospectedAccess jwks r dec)
    (now : Nat) (hfr : Fresh w i now) (body : Body A ε α) (ans : Rows → (st : Statement) → st.Result)
    (s : Store A) {g : Grant A.Detail} (hg : grantOf i.claims = .ok g)
    (hf : B.FaithfulAt (ans (B.rowImage s)) s.data g) {e : Refusal A.Req}
    (he : (runIntrospected w i now hfr s.data body).result = .error e) :
    ((B.txnIntrospected w i now hfr body).commitOn ans (B.rowImage s)).2 = B.rowImage s := by
  rw [B.serveIntrospected h w i now hfr body ans s hg hf, runIntrospected_error_written w i now hfr s.data body he]
  rfl

/-! ### (d) at the database: no request writes the grant table, whatever SQLite answers -/

theorem issue_writesOnly {ε α : Type} {P : Statement → Prop} (ss : List Statement) (hs : ∀ st ∈ ss, P st)
    (k : Unit → Txn ε α) (hk : Txn.WritesOnly P (k ())) : Txn.WritesOnly P (Txn.bind (issue ss) k) := by
  induction ss with
  | nil => exact hk
  | cons s ss ih =>
    exact .step _ _ (hs s List.mem_cons_self) fun _ => ih (fun st h => hs st (List.mem_cons_of_mem _ h))

theorem txnUnder_spares (h : B.OmitsGrants) (d₀ : A.Data) {ε : Footprint A.Kind} {α : Type}
    (g : Grant A.Detail) (ctx : Ctx) (body : Prog A ε g α) :
    Txn.WritesOnly (Statement.Spares grantsT.name) (B.txnUnder g ctx body) := by
  unfold txnUnder
  refine Txn.WritesOnly.bind (Txn.WritesOnly.mapError
    (Txn.WritesOnly.ofReadOnly (Reads.toTxn_readOnly _) fun _ hw hw' => by simp [hw] at hw')) fun d => ?_
  unfold commit
  split
  · exact .abort _
  · exact issue_writesOnly _ (B.writes_spare_grants h d₀ _) _ (.done _)

/-- **No request under the local producer changes the grant table** — on
every path, for every answer the database gives, committed or rolled back.
`Store.commit_grants` at the database, so a request cannot widen (or
reactivate) its own grant. Needs only `OmitsGrants`, no `Faithful`; `d₀` is
any app state (to apply `write_exact` at). -/
theorem txnLoaded_grants (h : B.OmitsGrants) (d₀ : A.Data) {jwks : Jose.JwkSet} {x : Expected}
    {ε : Footprint A.Kind} {α : Type} (v : VerifiedAccess jwks x) (body : Body A ε α)
    (ans : Rows → (st : Statement) → st.Result) (db : Rows) :
    ((B.txnLoaded v body).commitOn ans db).2.table grantsT.name = db.table grantsT.name := by
  refine Txn.commitOn_table ans ?_ db
  unfold txnLoaded
  refine Txn.WritesOnly.bind (Txn.WritesOnly.mapError
    (Txn.WritesOnly.ofReadOnly (Reads.toTxn_readOnly _) fun _ hw hw' => by simp [hw] at hw')) fun rows => ?_
  split
  · exact .abort _
  · exact B.txnUnder_spares h d₀ _ _ _

theorem txnIntrospected_grants (h : B.OmitsGrants) (d₀ : A.Data) {jwks : Jose.JwkSet} {r : RsIdentity}
    {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type} (w : AnswerWindow)
    (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now) (body : Body A ε α)
    (ans : Rows → (st : Statement) → st.Result) (db : Rows) :
    ((B.txnIntrospected w i now hf body).commitOn ans db).2.table grantsT.name = db.table grantsT.name := by
  refine Txn.commitOn_table ans ?_ db
  unfold txnIntrospected
  split
  · exact .abort _
  · exact B.txnUnder_spares h d₀ _ _ _

end SqlBinding

/-! ## SQLite is one instance of `Authz.StoreBinding`

formality-authz states the store the PEP runs against as an interface
(`Authz.StoreBinding`: a type of transactions and the two producers), so the
callers above it — MCP's tool compiler — name no database. A SQL binding is the
instance whose transactions are `Orm.Txn`; its producers are `txnLoaded` and
`txnIntrospected` above, unchanged, so every refinement theorem about them
(`txnLoaded_trace`, `txnLoaded_rows`, …) is the instance's contract. -/

/-- **A transaction's failure, as the interface tells it**: the body's own
abort is kept; a database error is rendered to the text the MCP surface reports
(`storage: …`). -/
def failureOf {ε : Type} : TxnErr ε → Authz.TxnFailure ε
  | .aborted e => .aborted e
  | .db e => .storage s!"{repr e}"

/-- An abort is the same abort across the interface: the refusal the body chose
is the refusal the caller sees. -/
theorem failureOf_aborted {ε : Type} (e : ε) : failureOf (TxnErr.aborted e) = .aborted e := rfl

/-- **A SQL binding is a store binding**: transactions are `Orm.Txn`, the
producers are the runner's, unchanged. -/
def SqlBinding.toStore {A : App} (B : SqlBinding A) : Authz.StoreBinding A where
  Tx := Orm.Txn
  txnLoaded := B.txnLoaded
  txnIntrospected := B.txnIntrospected

/-- The instance's producers ARE the runner's: not a re-implementation, so the
refinement theorems about `txnLoaded` are about what the interface runs. -/
theorem SqlBinding.toStore_txnLoaded {A : App} (B : SqlBinding A) {jwks : Jose.JwkSet} {x : Expected}
    {ε : Footprint A.Kind} {α : Type} (v : VerifiedAccess jwks x) (body : Body A ε α) :
    B.toStore.txnLoaded v body = B.txnLoaded v body := rfl

theorem SqlBinding.toStore_txnIntrospected {A : App} (B : SqlBinding A) {jwks : Jose.JwkSet}
    {r : RsIdentity} {dec : DetailsDecoder (List A.Detail)} {ε : Footprint A.Kind} {α : Type}
    (w : AnswerWindow) (i : IntrospectedAccess jwks r dec) (now : Nat) (hf : Fresh w i now)
    (body : Body A ε α) :
    B.toStore.txnIntrospected w i now hf body = B.txnIntrospected w i now hf body := rfl

end Authz.Sql
