-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import AuthzSqlite

/-!
# `AuthzSqliteExample.Audit` — the axiom footprint of the SQL theorems

The `#print axioms` pins on the SQL theorems that used to sit in formality-authz's
`AuthzExample.Audit`, moved with their statements. Plain on
purpose: `#print axioms` reads only the exported summary inside a `module`. Every theorem keeps its name — the namespaces are `Authz.Sql`.
-/

/-- info: 'Authz.Sql.sendTxn_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.sendTxn_trace

/-- info: 'Authz.Sql.sendEndpoint_inserts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.sendEndpoint_inserts

/-- info: 'Authz.Sql.SqlBinding.txnLoaded_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.txnLoaded_rows

/-- info: 'Authz.Sql.SqlBinding.txnIntrospected_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.txnIntrospected_rows

/-- info: 'Authz.Sql.sendTxnIntrospected_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.sendTxnIntrospected_trace

/-- info: 'Authz.Sql.writeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.writeSpec

/-- info: 'Authz.Sql.familyTxn_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.familyTxn_value

/-- info: 'Authz.Sql.revokeIds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.revokeIds_exact

/-- info: 'Authz.Sql.revokeFamilyTxn_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.revokeFamilyTxn_rows

/-- info: 'Authz.Sql.revokeFamiliesTxn_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.revokeFamiliesTxn_rows

-- G1 (a), (c), (d): the whole database, `commitOn`, the grant table untouched.

/-- info: 'Authz.Sql.SqlBinding.serveLoaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.serveLoaded

/-- info: 'Authz.Sql.SqlBinding.serveLoaded_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.serveLoaded_refused

/-- info: 'Authz.Sql.SqlBinding.serveIntrospected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.serveIntrospected

/-- info: 'Authz.Sql.SqlBinding.serveIntrospected_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.serveIntrospected_refused

/-- info: 'Authz.Sql.SqlBinding.txnLoaded_commitOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.txnLoaded_commitOn

/-- info: 'Authz.Sql.SqlBinding.txnLoaded_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.txnLoaded_grants

/-- info: 'Authz.Sql.SqlBinding.txnIntrospected_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.txnIntrospected_grants

/-- info: 'Authz.Sql.SqlBinding.write_spares_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.write_spares_grants

/-- info: 'Authz.Sql.binding_omitsGrants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.binding_omitsGrants

/-- info: 'Authz.Sql.grantsSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.grantsSpec

-- G1 (b): SQLite as an `Authz.DelegatedWrite.Database`, and the grant read exact.

/-- info: 'Authz.Sql.SqlBinding.toDatabase_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.toDatabase_sound

/-- info: 'Authz.Sql.SqlBinding.toDatabase_soundIntrospected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.toDatabase_soundIntrospected

/-- info: 'Authz.Sql.SqlBinding.grantReadExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.grantReadExact

/-- info: 'Authz.Sql.SqlBinding.toDatabase_sound_of_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.SqlBinding.toDatabase_sound_of_lawful

/-- info: 'Authz.Sql.binding_snapshotExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Sql.binding_snapshotExact
