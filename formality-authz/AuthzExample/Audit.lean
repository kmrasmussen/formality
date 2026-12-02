-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Authz
import AuthzExample.Cards
import AuthzExample.Paint

/-!
# Axiom audit — pinned

Every headline result rests on Lean's standard axioms only: no `sorry`, no
`native_decide` (`Lean.ofReduceBool`), no FFI. A new axiom in any of them
changes the output and fails the build.

`Classical.choice` enters through `omega`/`simp` in the budget arithmetic and
is one of the three standard axioms; `render_injective` does not need it.

The theorems are relative to the MODEL store. The assumptions that connect the
model to SQLite, the clock and the rest of the code base are named where the
SQL binding states them and are not Lean axioms — stating them as `axiom`s
would make every dependent result say so in this audit, which is the right next
step once the PEP runs over a database transaction.
-/

/-- info: 'Authz.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_sound
/-- info: 'Authz.sendEndpoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.sendEndpoint_exact
/-- info: 'Authz.sendEndpoint_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.sendEndpoint_headline
/-- info: 'Authz.reachable_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.reachable_sound
/-- info: 'Authz.exchanged_consented_by_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchanged_consented_by_parent
/-- info: 'Authz.run_child_keeps_parent_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_child_keeps_parent_budget
/-- info: 'Authz.ContactLandlord.render_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms Authz.ContactLandlord.render_injective
/-- info: 'Authz.allows_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.allows_mono
/-- info: 'Authz.pepSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.pepSpec
/-- info: 'Authz.exactVsSilent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exactVsSilent
/-- info: 'Authz.exactVsFirstEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exactVsFirstEntry
/-- info: 'Authz.exchangeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchangeSpec
/-- info: 'Authz.ContactLandlord.consentSpec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Authz.ContactLandlord.consentSpec

/-- info: 'Authz.run_revoked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_revoked

/-- info: 'Authz.run_charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_charged

/-- info: 'Authz.revoked_log_frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.revoked_log_frozen

/-- info: 'Authz.run_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_slice

/-- info: 'Authz.ContactLandlord.unknownTypeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.ContactLandlord.unknownTypeSpec
/-- info: 'Authz.Rar.Registry.renameSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.renameSpec
/-- info: 'Authz.Rar.Registry.decodeStoredEntry_typeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeStoredEntry_typeOf
/-- info: 'Authz.Rar.Registry.decodeStoredJson_typeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeStoredJson_typeOf
/-- info: 'Authz.Rar.Registry.decodeStoredEntry_renamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeStoredEntry_renamed
/-- info: 'Authz.Rar.Registry.sum_decodeStoredEntry_renamed_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.sum_decodeStoredEntry_renamed_inl

/-! ### The RAR registry, for every application

`Classical.choice` appears even where the proof is a term (`render_injective`):
`#print axioms` follows the constants in the STATEMENT, and `Registry`'s
`encode : D → Lean.Json` reaches `Lean.Json`'s library proofs. Still only the
three standard axioms. -/

/-- info: 'Authz.Rar.Registry.decodeRequestJson_refuses_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeRequestJson_refuses_unknown
/-- info: 'Authz.Rar.Registry.decodeStoredJson_refuses_unknown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeStoredJson_refuses_unknown
/-- info: 'Authz.Rar.Registry.unknownTypeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.unknownTypeSpec
/-- info: 'Authz.Rar.Registry.storedSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.storedSpec
/-- info: 'Authz.Rar.Registry.render_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.render_injective
/-- info: 'Authz.Rar.Registry.decodeEntry_registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_registered
/-- info: 'Authz.Rar.Registry.decodeEntry_typeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_typeOf
/-- info: 'Authz.Rar.Registry.narrow_allLe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.narrow_allLe
/-- info: 'Authz.Rar.Order.AllLe.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms Authz.Rar.Order.AllLe.trans

/-! ### Two applications' registries in one AS (`Authz.Rar.Sum`) -/

/-- info: 'Authz.Rar.Registry.decodeEntry_sum_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_sum_inl
/-- info: 'Authz.Rar.Registry.decodeEntry_sum_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_sum_inr
/-- info: 'Authz.Rar.Registry.decodeEntry_sum_ok_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_sum_ok_inl
/-- info: 'Authz.Rar.Registry.decodeEntry_sum_ok_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.decodeEntry_sum_ok_inr
/-- info: 'Authz.Rar.Registry.allLe_map_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.allLe_map_inl
/-- info: 'Authz.Rar.Registry.allLe_map_inr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.allLe_map_inr
/-- info: 'Authz.Rar.Registry.sum_implied_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.sum_implied_both
/-- info: 'Authz.Rar.Registry.sumDecodeMembers_keepsSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Rar.Registry.sumDecodeMembers_keepsSecond
/-- info: 'Authz.Paint.disjointSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Paint.disjointSpec

/-- info: 'Authz.scopeAgreementSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.scopeAgreementSpec

/-- info: 'Authz.readGateSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.readGateSpec

/-- info: 'Authz.run_read_needs_row_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_read_needs_row_scope

/-- info: 'Authz.interp_read_needs_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.interp_read_needs_scope

/-! ## K1 (2026-10-18): the generic operation layer, for every application

`Classical.choice` reaches these through `Oauth.ScopeToken` (Lean 4.33's
`String.toList`; 2026-10-18), not through the proofs. -/

/-- info: 'Authz.interp_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.interp_trace

/-- info: 'Authz.interp_needs_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.interp_needs_scope

/-- info: 'Authz.interp_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.interp_admitted

/-- info: 'Authz.outcome_op_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.outcome_op_done

/-- info: 'Authz.run_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_trace

/-- info: 'Authz.run_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_admitted

/-- info: 'Authz.run_footprint_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_footprint_refused

/-- info: 'Authz.mem_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.mem_missing

/-- info: 'Authz.interp_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.interp_congr

/-- info: 'Authz.footprintSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.footprintSpec

/-- info: 'Authz.Cards.ownershipSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Cards.ownershipSpec

/-- info: 'Authz.Cards.grantorSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Cards.grantorSpec

/-- info: 'Authz.Granted.grantor_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Granted.grantor_recorded

/-- info: 'Formality.Ownership.Delegated.grantor_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Formality.Ownership.Delegated.grantor_owns

/-- info: 'Authz.Cards.filterSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Cards.filterSpec

/-! ### Attenuation, for every application -/

/-- info: 'Authz.exchange_attenuates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_attenuates
/-- info: 'Authz.Attenuates.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Attenuates.trans
/-- info: 'Authz.derive_attenuates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.derive_attenuates
/-- info: 'Authz.derive_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.derive_fields
/-- info: 'Authz.derive_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.derive_isSome_iff
/-- info: 'Authz.DerivedFrom.attenuates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DerivedFrom.attenuates
/-- info: 'Authz.DerivedFrom.never_widens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DerivedFrom.never_widens
/-- info: 'Authz.refresh_attenuates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.refresh_attenuates
/-- info: 'Authz.refresh_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.refresh_omitted
/-- info: 'Authz.refresh_scope_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.refresh_scope_isSome_iff
/-- info: 'Authz.Attenuates.held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.Attenuates.held
/-- info: 'Authz.deriveSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.deriveSpec
/-- info: 'Authz.deriveRequestSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.deriveRequestSpec

/-! ### Scope hierarchies (D2, 2026-10-20) -/

/-- info: 'Authz.runUnder_scope_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.runUnder_scope_iff

/-- info: 'Authz.missingFrom_stepUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.missingFrom_stepUp

/-- info: 'Authz.missingFrom_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.missingFrom_least

/-- info: 'Authz.ScopeOrder.Implies.least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.ScopeOrder.Implies.least

/-- info: 'Graph.Digraph.reaches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Graph.Digraph.reaches_iff

/-! ### Token exchange as a row: act chain, depth cap, expiry, family revocation -/

/-- info: 'Authz.exchange_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_ok
/-- info: 'Authz.exchange_isOk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_isOk_iff
/-- info: 'Authz.exchange_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_grant
/-- info: 'Authz.exchange_resource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_resource
/-- info: 'Authz.exchange_target_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_target_refused
/-- info: 'Authz.exchange_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_exp_le
/-- info: 'Authz.exchange_lineage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_lineage
/-- info: 'Authz.exchange_actChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_actChain
/-- info: 'Authz.exchange_actChain_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_actChain_suffix
/-- info: 'Authz.exchange_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchange_bounded
/-- info: 'Authz.loadGrant_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.loadGrant_congr
/-- info: 'Authz.loadGrant_current_actor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.loadGrant_current_actor
/-- info: 'Authz.run_congr_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.run_congr_grants
/-- info: 'Authz.GrantTable.Descends.le_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.GrantTable.Descends.le_cap
/-- info: 'Authz.GrantTable.revokeFamily_revokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.GrantTable.revokeFamily_revokes
/-- info: 'Authz.GrantTable.revokeFamily_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.GrantTable.revokeFamily_inactive
/-- info: 'Authz.lineageSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.lineageSpec
/-- info: 'Authz.currentActorSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.currentActorSpec
/-- info: 'Authz.audienceSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.audienceSpec
/-- info: 'Authz.depthSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.depthSpec
/-- info: 'Authz.expSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.expSpec
/-- info: 'Authz.familySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.familySpec
/-- info: 'Authz.exchangeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.exchangeSpec
/-- info: 'Authz.GrantTable.revokeFamilies_revokes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.GrantTable.revokeFamilies_revokes
/-- info: 'Authz.GrantTable.revokeFamilies_inactive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.GrantTable.revokeFamilies_inactive

/-! ## Delegated-write soundness -/

/-- info: 'Authz.DelegatedWrite.run_soundWrites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.run_soundWrites
/-- info: 'Authz.DelegatedWrite.delegatedWriteSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.delegatedWriteSound
/-- info: 'Authz.DelegatedWrite.modelDatabase_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.modelDatabase_sound
/-- info: 'Authz.DelegatedWrite.modelDatabase_soundIntrospected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.modelDatabase_soundIntrospected
/-- info: 'Authz.DelegatedWrite.refused_commits_nothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.refused_commits_nothing
/-- info: 'Authz.DelegatedWrite.atomicSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.atomicSpec
/-- info: 'Authz.DelegatedWrite.grantorSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.grantorSpec
/-- info: 'Authz.DelegatedWrite.Database.execLoaded_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.Database.execLoaded_eq
/-- info: 'Authz.DelegatedWrite.Database.execIntrospected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.Database.execIntrospected_eq
/-- info: 'Authz.DelegatedWrite.Database.write_refinesLoaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.Database.write_refinesLoaded
/-- info: 'Authz.DelegatedWrite.Database.write_refinesIntrospected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.Database.write_refinesIntrospected
/-- info: 'Authz.DelegatedWrite.modelDatabase_refinesLoaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.modelDatabase_refinesLoaded
/-- info: 'Authz.DelegatedWrite.modelDatabase_refinesIntrospected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Authz.DelegatedWrite.modelDatabase_refinesIntrospected
