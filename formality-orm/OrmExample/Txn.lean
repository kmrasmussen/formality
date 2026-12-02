-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmExample.Txn — two races a marketplace app found, written against this layer.

These are the tables and transaction bodies an app with photos and chat should
adopt; `test/TxnRace.lean` runs them concurrently against a real file and
asserts the outcome. They mirror the app's own declarations
(its photos and chat schemas) with the constraints those files
listed as gaps now stated.

THE PHOTO CAP. "At most twelve photos per listing" cannot be a constraint —
UNIQUE and FOREIGN KEY constrain single rows, and no declarative SQLite
constraint counts rows. So it is a transaction: count and insert as one unit,
which `BEGIN IMMEDIATE` plus the connection lock serialises. The S3 copy is NOT
in the body (it cannot be: it is not a `Statement`), so the confirm flow is

    copy staging → final            (irreversible; outside)
    transaction: count; insert      (the body below)
    on commit:   delete staging     (after; failure leaves an orphan, logged)
    on .tooMany: delete final       (the compensation for the copy)

"One photo recorded twice" IS a constraint: `photos_object_key`, a UNIQUE
index on the final key. With it the second confirm of one ticket is an
`insertUnlessConflict` that returns `none` — "already recorded" — rather than a
duplicate row.

THE CHAT PAIR. "One conversation per (listing, tenant)" is a UNIQUE index on
the pair. The chat branch encoded the pair into a TEXT primary key
`"<listing>:<tenant>"` precisely because a composite UNIQUE was not
expressible; with it, the id can be the usual INTEGER PRIMARY KEY and the pair
two typed columns, with no string to parse back.
-/
public import Orm.Txn

public section
@[expose] section

namespace OrmExample.Txn

open Orm

/-! ## Schema, with the constraints stated -/

@[reducible] def listings : Table := {
  name := "listings"
  columns := [
    { name := "id",       type := .int, primaryKey := true },
    { name := "owner_id", type := .int }
  ]
}

@[reducible] def photos : Table := {
  name := "listing_photos"
  columns := [
    { name := "id",         type := .int,  primaryKey := true },
    { name := "listing_id", type := .int },
    { name := "object_key", type := .text },
    { name := "created_at", type := .int }
  ]
  indexes := [
    -- "one row per stored object" — the duplicate-confirm race, closed in the DB
    { name := "listing_photos_object_key", columns := ["object_key"], unique := true },
    -- the cap's COUNT reads by listing; an index, not a constraint
    { name := "listing_photos_listing", columns := ["listing_id"], unique := false }
  ]
  foreignKeys := [
    { columns := ["listing_id"], refTable := "listings", refColumns := ["id"],
      onDelete := .cascade }
  ]
}

@[reducible] def conversations : Table := {
  name := "conversations"
  columns := [
    { name := "id",         type := .int, primaryKey := true },
    { name := "listing_id", type := .int },
    { name := "tenant_id",  type := .int },
    { name := "created_at", type := .int }
  ]
  indexes := [
    { name := "conversations_listing_tenant", columns := ["listing_id", "tenant_id"],
      unique := true }
  ]
  foreignKeys := [
    { columns := ["listing_id"], refTable := "listings", refColumns := ["id"],
      onDelete := .cascade }
  ]
}

/-- Accounts, keyed by OIDC identity: a marketplace app's `users`, reduced to the
columns the race is about. -/
@[reducible] def users : Table := {
  name := "users"
  columns := [
    { name := "id",           type := .int,  primaryKey := true },
    { name := "oidc_issuer",  type := .text },
    { name := "oidc_subject", type := .text },
    { name := "created_at",   type := .int }
  ]
  indexes := [
    { name := "users_identity", columns := ["oidc_issuer", "oidc_subject"], unique := true }
  ]
}

def schema : List Table := [listings, photos, conversations, users]

/-- Each declaration's constraints name real columns, and every foreign key
resolves — a compile error otherwise. -/
example : schemaWellFormed schema = true := by decide

@[reducible] def lId : ColRef listings := col% listings "id"
@[reducible] def lOwner : ColRef listings := col% listings "owner_id"
@[reducible] def pId : ColRef photos := col% photos "id"
@[reducible] def pListing : ColRef photos := col% photos "listing_id"
@[reducible] def pKey : ColRef photos := col% photos "object_key"
@[reducible] def pCreatedAt : ColRef photos := col% photos "created_at"
@[reducible] def cId : ColRef conversations := col% conversations "id"
@[reducible] def cListing : ColRef conversations := col% conversations "listing_id"
@[reducible] def cTenant : ColRef conversations := col% conversations "tenant_id"
@[reducible] def cCreatedAt : ColRef conversations := col% conversations "created_at"
@[reducible] def uId : ColRef users := col% users "id"
@[reducible] def uIssuer : ColRef users := col% users "oidc_issuer"
@[reducible] def uSubject : ColRef users := col% users "oidc_subject"
@[reducible] def uCreatedAt : ColRef users := col% users "created_at"

/-- The conflict target, checked against the declaration. -/
def photoKeyUnique : UniqueRef photos := unique% photos "listing_photos_object_key"
def pairUnique : UniqueRef conversations := unique% conversations "conversations_listing_tenant"
def identityUnique : UniqueRef users := unique% users "users_identity"

/-! ## The photo confirm -/

def maxPhotosPerListing : Nat := 12

/-- Why a confirm did not record a photo — decisions, not failures. -/
inductive RecordRefused where
  | tooMany
deriving Repr, DecidableEq

/-- What a confirm that committed did. -/
inductive Recorded where
  /-- A new row, with its id (from `RETURNING`, not a re-query). -/
  | recorded (id : Int64)
  /-- A row for this object already existed: a second confirm of one ticket. -/
  | alreadyRecorded
deriving Repr, DecidableEq

/-- **The body.** Count, refuse at the cap, insert unless the object is already
recorded. Every line is a database statement; there is nothing else a `Txn`
can say. -/
def recordPhotoTxn (listing : Int64) (key : String) (now : Int64) :
    Txn RecordRefused Recorded := do
  -- "Already recorded" BEFORE the cap: the caller compensates `tooMany` by
  -- deleting the final object, so a duplicate confirm on a full listing must
  -- not reach the cap check — it would delete the recorded photo's object.
  let same ← Txn.select { project := [pId], where? := some (.eq pKey key), limit? := some 1 }
  if !same.isEmpty then return .alreadyRecorded else
  let existing ← Txn.select { project := [pId], where? := some (.eq pListing listing) }
  if existing.size ≥ maxPhotosPerListing then Txn.fail .tooMany
  else
    match ← Txn.insertUnlessConflict
        { target := [pListing, pKey, pCreatedAt], values := (listing, key, now) }
        photoKeyUnique pId with
    | some id => return .recorded id
    | none => return .alreadyRecorded

/-! ## Opening a conversation -/

/-- The one way opening a conversation can be refused: the insert reported a
conflict on the pair and no row with the pair exists. Impossible while the
UNIQUE index exists — the conflict WAS that row — so reaching it means the
database is not what `Orm.Drift` verified at boot. Named and returned rather
than papered over with a sentinel id. -/
inductive OpenRefused where
  | conflictWithoutRow
deriving Repr, DecidableEq

/-- **The body.** Insert the pair unless it exists; either way, return THE
conversation's id. Both branches run in one transaction, so the re-read sees
the row that won the conflict and cannot see it disappear. -/
def openConversationTxn (listing tenant : Int64) (now : Int64) : Txn OpenRefused Int64 := do
  match ← Txn.insertUnlessConflict
      { target := [cListing, cTenant, cCreatedAt], values := (listing, tenant, now) }
      pairUnique cId with
  | some id => return id
  | none =>
    let byPair : Select conversations :=
      { project := [cId], where? := some (.and (.eq cListing listing) (.eq cTenant tenant)) }
    match ← Txn.selectFirst byPair with
    | some id => return id
    | none => Txn.fail .conflictWithoutRow

/-! ## First sign-in -/

/-- The one way a first sign-in can be refused: the identity's index reported a
conflict and no row has the identity. Impossible on a verified database. -/
inductive SignInRefused where
  | conflictWithoutRow
deriving Repr, DecidableEq

/-- **The body** the app's account transaction has (minus binding the
row to a principal): insert the identity unless it exists, then read THE row's
id. Two concurrent first sign-ins make one row and both get its id. -/
def signInTxn (issuer subject : String) (now : Int64) : Txn SignInRefused Int64 := do
  let _ ← Txn.insertUnlessConflict
    { target := [uIssuer, uSubject, uCreatedAt], values := (issuer, subject, now) }
    identityUnique uId
  match ← Txn.selectFirst
      { project := [uId], where? := some (.and (.eq uIssuer issuer) (.eq uSubject subject)) } with
  | some id => return id
  | none => Txn.fail .conflictWithoutRow

end OrmExample.Txn
