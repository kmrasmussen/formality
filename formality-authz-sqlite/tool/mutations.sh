#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-authz-sqlite's hand mutations, as a table.
#
# The SQL entries of formality-authz's table (moved with the
# modules they mutate): the generic runner (`AuthzSqlite/SqlBinding.lean`),
# the contact-landlord example's binding (`AuthzSqlite/Sql.lean`) and family revocation
# (`AuthzSqlite/FamilySql.lean`). Each entry is the plausible wrong
# implementation; each must BREAK the build of `AuthzSqlite` (N4 and D10 must
# not — they mutate a SELECT, whose correctness is a fact about what SQLite
# answers, and `authzdiff` / `authzrace` catch them instead). The driver is
# formality-core/tool/mutation-driver.sh, which says what `--check`, `ONLY=`
# and the exit codes 0/1/2/3 mean.
MUT_LIBS=(AuthzSqlite AuthzSqliteExample)
mutations() {
# Re-targeted 2026-11-10: the contact-landlord example's `sendTxn` became the generic SQL binding's
# commit (`Authz.SqlBinding`); the double insert is now made there.
mutate "N3 the commit inserts what the model wrote twice (was sendTxn)" AuthzSqlite/SqlBinding.lean \
  "  | .ok a => Txn.bind (issue (o.written.flatMap B.write)) fun _ => .done a" \
  "  | .ok a => Txn.bind (issue ((o.written ++ o.written).flatMap B.write)) fun _ => .done a" breaks
# v0.6.3 (2026-11-29): BREAKS again — `SnapshotExact` is now a theorem of this
# binding (`binding_snapshotExact`), so a snapshot reading another grant's
# ledger no longer type-checks against it. History, kept:
# Re-targeted 2026-11-10: the snapshot is a `Reads`,
# no longer a `.step` — and it now BUILDS, on purpose: since the generic binding,
# "the snapshot's SELECTs read this grant's slice" is the hypothesis `FaithfulAt`
# every SQL theorem is relative to, not a theorem (it is a fact about what SQLite
# answers). It is checked by the differential oracle `authzdiff` ("before: the
# snapshot SQLite answers is not the model's slice"), which fails under this
# mutation (checked 2026-11-10). Before the generic binding it broke
# the build: that kill is gone, and this entry records where the check went.
mutate "N4 snapshot reads the ledger of another grant" AuthzSqlite/Sql.lean \
  "  let messages ← Reads.ofExcept (decodeAll decodeMessage (← Reads.rows (ledgerSel g.id)))" \
  "  let messages ← Reads.ofExcept (decodeAll decodeMessage (← Reads.rows (ledgerSel (id% 0))))" breaks:binding_snapshotExact
# --- the SQL binding (2026-10-18): the generic runner and the contact-landlord example's binding
# Re-targeted 2026-11-10: `auditInsert` is defined AFTER `write`
# (it is `writeSpec`'s counter), so the old mutant died of "Unknown identifier
# `auditInsert`" — killed for the wrong reason. The typeable form of the same
# defect, one statement per message beyond the ledger row, breaks `write_exact`.
mutate "Q1 the contact-landlord example's binding writes a second row per message" AuthzSqlite/Sql.lean \
  "def write (m : Message) : List Statement := [.insert (ledgerInsert m)]" \
  "def write (m : Message) : List Statement := [.insert (ledgerInsert m), .insert (ledgerInsert m)]" breaks
mutate "Q2 the runner commits the model's writes in reverse" AuthzSqlite/SqlBinding.lean "  | .ok a => Txn.bind (issue (o.written.flatMap B.write)) fun _ => .done a" "  | .ok a => Txn.bind (issue (o.written.reverse.flatMap B.write)) fun _ => .done a" breaks
mutate "Q3 the local producer ignores the grant rows it read" AuthzSqlite/SqlBinding.lean "    match loadGrant rows x v.claims with" "    match loadGrant ([] : GrantTable A.Detail) x v.claims with" breaks
# Re-targeted 2026-11-12: the walk is `revokeFamiliesTxn`'s, from a whole frontier.
mutate "D8 the family transaction walks one level" AuthzSqlite/FamilySql.lean \
  "  Txn.bind (familyTxn onCorrupt pol.maxDepth f) fun" \
  "  Txn.bind (familyTxn onCorrupt 1 f) fun" breaks
mutate "D9 the revoking UPDATE matches derived_from instead of id" AuthzSqlite/FamilySql.lean \
  "  { set := [⟨gStatus, statusWire .revoked⟩], where? := some (idsCond gId rfl i is) }" \
  "  { set := [⟨gStatus, statusWire .revoked⟩], where? := some (idsCond gDerived rfl i is) }" breaks
# BUILDS on purpose, like N4: the frontier SELECT is what `ChildrenFaithful`
# (the hypothesis every family-revocation theorem is relative to) says SQLite
# answers, so no theorem can refuse a wrong SELECT. `authzrace` does: under
# this mutation its "AFTER: every row's status is the model's" check fails
# (checked 2026-11-11).
mutate "D10 the frontier SELECT reads ids, not derived_from (caught by authzrace)" AuthzSqlite/FamilySql.lean \
  "  { project := [gId], where? := some (idsCond gDerived rfl i is) }" \
  "  { project := [gId], where? := some (idsCond gId rfl i is) }" builds
mutate "D13 a derived row's INSERT forgets derived_from (the family walk cannot find it)" AuthzSqlite/SqlBinding.lean \
  "      some g.id.toInt64, some (Int64.ofNat parent)) }" \
  "      some g.id.toInt64, none) }" breaks:insertDerived_row
# --- G1 (d) (2026-11-28): the grant table is not a binding's to write. `OmitsGrants`
# is the obligation; `write_exact` alone does not refuse either mutant, since an
# image claiming an EMPTY `authz_grants` lets an UPDATE to it be exact.
# Seen killed 2026-11-28 by hand through fbz-service (the --service run returned NOT JUDGED
# for both): DW4 by binding_omitsGrants alone (write_exact still held); DW5 by
# binding_omitsGrants, with write_flatMap and grantsSpec downstream.
mutate "DW4 the contact-landlord example's image claims the grant table as one of its own" AuthzSqlite/Sql.lean \
  "  [ (listingsT.name, s.listings.map fun l => (listingInsert l).row)" \
  "  (grantsT.name, []) :: [ (listingsT.name, s.listings.map fun l => (listingInsert l).row)" breaks:binding_omitsGrants
mutate "DW5 the contact-landlord example's binding reactivates the grant before each message" AuthzSqlite/Sql.lean \
  $'  image := image\n  write := write\n  write_exact := write_exact' \
  $'  image := imageClaimingGrants\n  write := writeReactivating\n  write_exact := writeReactivating_exact' breaks:binding_omitsGrants
# --- SQLite as an `Authz.DelegatedWrite.Database` (`AuthzSqlite/Database.lean`, G1 (b))
mutate "DB1 the database reports a refusal as a storage failure" AuthzSqlite/Database.lean \
  "  exec t db := ((Txn.commitOn ans t db).1.mapError failureOf, (Txn.commitOn ans t db).2)" \
  "  exec t db := ((Txn.commitOn ans t db).1.mapError (fun _ => Authz.TxnFailure.storage \"rolled back\"), (Txn.commitOn ans t db).2)" breaks:toDatabase_refinesLoaded
mutate "DB2 Faithful forgets that the grant table must be storable" AuthzSqlite/Database.lean \
  "  Faithful db s := db = B.rowImage s ∧ GrantsStorable s.grants ∧ B.Inv s.data" \
  "  Faithful db s := db = B.rowImage s ∧ B.Inv s.data" breaks:toDatabase_refinesLoaded
mutate "DB4 Faithful forgets the app's schema invariant (a store holding a listing id twice)" AuthzSqlite/Database.lean \
  "  Faithful db s := db = B.rowImage s ∧ GrantsStorable s.grants ∧ B.Inv s.data" \
  "  Faithful db s := db = B.rowImage s ∧ GrantsStorable s.grants" breaks:toDatabase_refinesLoaded
mutate "DB3 a storable grant table may hold a row id at or above 2^63 (Int64.ofNat wraps it)" AuthzSqlite/Database.lean \
  "  (∀ r ∈ t, r.id < intBound ∧ ∀ p ∈ r.derivedFrom, p < intBound) ∧" \
  "  (∀ r ∈ t, ∀ p ∈ r.derivedFrom, p < intBound) ∧" breaks:GrantCodec.decode_exact
mutate "SNAP1 the snapshot keeps SQLite's answer order (no canonical order)" AuthzSqlite/Sql.lean \
  "  return Tables.canon { listings, accounts, messages }" \
  "  return { listings, accounts, messages }" breaks:binding_snapshotExact
mutate "SNAP2 the binding's invariant forgets that listing and account ids are keys" AuthzSqlite/Sql.lean \
  "  Inv := KeysUnique" \
  "  Inv := fun _ => True" breaks:binding
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
