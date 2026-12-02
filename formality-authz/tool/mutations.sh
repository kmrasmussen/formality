#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-authz's hand mutations, as a table.
#
# Each entry is the plausible wrong implementation; each must BREAK the build
# of `Authz` + `AuthzExample` (M13 must not — it mutates the specification
# itself and is caught by `authztest` instead). Run from anywhere inside
# `nix develop`; the driver is formality-core/tool/mutation-driver.sh, which
# says what `--check`, `ONLY=` and the exit codes 0/1/2/3 mean. The gate runs
# `--check` (the workspace gate's mutation check, declared in this package's
# manifest row), so an entry whose code moved fails the gate in the commit
# that moved it.
MUT_LIBS=(Authz AuthzExample)
mutations() {
# --- 2026-10-18: the PEP is generic (Authz/Prog.lean); each G-mutation
# breaks the GENERIC interpreter, and must break the build -- the generic
# theorems and every instance's results rest on them.
# Re-targeted 2026-11-10: the pattern also occurred in two of the Spec counters below
# (`interpIgnoringOwner`, `interpAsTokenSubject`), so it mutated whichever came
# first. Now anchored on `step`'s denotation, which is the PEP itself.
mutate "G1 (was M1) PEP lets a call through without deciding its need" Authz/Prog.lean \
  "  if NeedHeld g ctx d e then
    match A.denote g ctx d e with
    | none => .error (.denied (A.request g ctx e))
    | some (r, ws) => if Admitted" \
  "  if True then
    match A.denote g ctx d e with
    | none => .error (.denied (A.request g ctx e))
    | some (r, ws) => if Admitted" breaks
# Re-targeted 2026-11-10: a scope need is held under the app's scope hierarchy
# (`ScopeOrder.Held`, D2), no longer by plain membership.
mutate "G2 (was S3) PEP serves scope-gated calls without the scope" Authz/Prog.lean \
  "  | .scope t => A.scopeOrder.Held g.scopes t" \
  "  | .scope t => True" breaks
mutate "G3 (was M4) PEP decides the next call against the stale tables" Authz/Prog.lean "      match interp g ctx (A.applyAll d ws) (k r) with" "      match interp g ctx d (k r) with" breaks
# Re-targeted 2026-11-10: ownership became the app's POLICY, asked about the grantor
# (`Admitted`); the check the PEP can forget is that one.
mutate "G4 PEP forgets the policy check on its writes (was: the ownership check)" Authz/Prog.lean \
  "    | some (r, ws) => if Admitted g d ws then .ok (r, ws) else .error (.notAdmitted (A.request g ctx e))" \
  "    | some (r, ws) => .ok (r, ws)" breaks
mutate "G5 runner skips the footprint pre-check" Authz/Prog.lean "  if (missing g ε).toList = [] then outcomeOf (interp g ctx d body)" "  if True then outcomeOf (interp g ctx d body)" breaks
# Re-targeted 2026-11-10: `missing` is now `missingFrom` over the scope hierarchy.
mutate "G6 the footprint's missing scopes are not computed" Authz/Prog.lean \
  "  Oauth.ScopeSet.ofList ((ε.filterMap A.scopeOf).filter (fun t => !decide (A.scopeOrder.Held S t)))" \
  "  Oauth.ScopeSet.ofList []" breaks
mutate "G7 (was N7) run takes its context from the caller's clock, not the certificate" Authz/Prog.lean "  | .ok g => runUnder g (ctxOf x v.verifiedAt) s.data (body g)" "  | .ok g => runUnder g (ctxOf x 0) s.data (body g)" breaks
# --- the first application's instance
mutate "M2 decision ignores the budget" Authz/Pdp.lean "Allows d (actOf q l sec) ∧ used s g.id q.context.detail < d.maxMessages" "Allows d (actOf q l sec)" breaks
mutate "M3 decision ignores the RAR entry" Authz/Pdp.lean "Allows d (actOf q l sec) ∧ used s g.id q.context.detail < d.maxMessages" "used s g.id q.context.detail < d.maxMessages" breaks
mutate "M5 endpoint charges entry 0" Authz/Endpoint.lean "    sendMessage ⟨⟨req.detail, h⟩, req.listing, req.body⟩" "    sendMessage ⟨⟨0, by omega⟩, req.listing, req.body⟩" breaks
mutate "M6 endpoint sends twice" Authz/Endpoint.lean "    sendMessage ⟨⟨req.detail, h⟩, req.listing, req.body⟩" "    do sendMessage ⟨⟨req.detail, h⟩, req.listing, req.body⟩; sendMessage ⟨⟨req.detail, h⟩, req.listing, req.body⟩" breaks
mutate "M7 consent template drops withhold" Authz/Consent.lean "    .neverDisclose d.withhold ]" "    .neverDisclose [] ]" breaks
# M8/M9 moved with `exchange` to the generic minter: exchange
# and refresh are both `derive`, so each mutation hits both.
# Re-targeted 2026-11-10: the pattern also occurred in `deriveAgainstRegistered` (a
# Spec counter); anchored on `derive`'s `else none`.
mutate "M8 derive gives a fresh ledger" Authz/Attenuation.lean \
  "    some { parent with client, scopes, details }
  else none" \
  "    some { parent with id := parent.id + 1, client, scopes, details }
  else none" breaks
mutate "M9 derive issues the request unchecked" Authz/Attenuation.lean "  if scopes ⊆ parent.scopes ∧ o.AllLe details parent.details then
    some { parent with client, scopes, details }" "  if True then
    some { parent with client, scopes, details }" breaks
mutate "M15 derive does not check scopes (refresh widens scope)" Authz/Attenuation.lean "  if scopes ⊆ parent.scopes ∧ o.AllLe details parent.details then
    some { parent with client, scopes, details }" "  if o.AllLe details parent.details then
    some { parent with client, scopes, details }" breaks
# Re-targeted 2026-11-10: as M8: anchored on `derive`, not its counter.
mutate "M16 derive copies the parent (refresh ignores downscoping)" Authz/Attenuation.lean \
  "    some { parent with client, scopes, details }
  else none" \
  "    some { parent with client }
  else none" breaks
# Re-targeted 2026-11-10: deleting the field line alone left its
# docstring dangling, so the mutant died of a PARSE error ("unexpected token
# '/--'") — killed for the wrong reason, which the first-error line showed.
# Field and docstring now go together.
mutate "M17 attenuation forgets the grantor" Authz/Attenuation.lean "  /-- The same consenting identity — the principal the policy is asked about. -/
  grantor : child.grantor = parent.grantor
" "" breaks
mutate "M10 order: withholding not reversed" Authz/Detail.lean "d.window.within e.window ∧ e.withhold ⊆ d.withhold" "d.window.within e.window ∧ d.withhold ⊆ e.withhold" breaks
mutate "M11 world steps may touch the ledger" Authz/System.lean "      s'.data.messages.filter (·.grant == g.id) = s.data.messages.filter (·.grant == g.id) →
      RowsOf g s' →" "      RowsOf g s' →" breaks
# Re-targeted v0.6.3: the recipient is an `AccountId`, so "the request's listing
# number" no longer type-checks there (it would die for the wrong reason); the
# typeable form of the same defect is a recipient not read from the listing.
mutate "M12 recipient is not the listing's landlord" Authz/Pdp.lean "    sender := ⟨g.tenant, h.2.2⟩, recipient := l.landlord," "    sender := ⟨g.tenant, h.2.2⟩, recipient := ⟨g.tenant, h.2.2⟩," breaks
mutate "M13 discloses always false (spec mutation; authztest catches it)" Authz/Detail.lean "def discloses (w : Withheld) (sec : Secrets) (body : String) : Bool :=
  match w with" "def discloses (w : Withheld) (sec : Secrets) (body : String) : Bool := false && match w with" builds
# Re-targeted 2026-11-10: the first application's ownership is now its explicitly chosen policy
# (`ownerOnly` over each message's sender).
mutate "M14 the application's policy: the agent may send as anyone" Authz/Pep.lean \
  "  Formality.Ownership.ownerOnly (fun m => [m.sender.val]) Tables.owner?" \
  "  Formality.Ownership.ownerOnly (fun _ => []) Tables.owner?" breaks
# --- the grant layer (generic since K1: Authz/Grant.lean)
mutate "N1 loadGrant ignores the row's status (revocation)" Authz/Grant.lean "    if row.status ≠ .active then .error .revoked" "    if False then .error .revoked" breaks
mutate "N2 loadGrant ignores client/sub/resource" Authz/Grant.lean "    else if row.grant.client ≠ c.clientId ∨ tenantSubject row.grant.tenant ≠ c.sub ∨
        row.resource ≠ x.resource.toString ∨ row.grant.scopes ≠ c.scope then .error .mismatch" "    else if row.grant.scopes ≠ c.scope then .error .mismatch" breaks
mutate "N5 the slice drops the ledger" Authz/Slice.lean "  , messages := s.messages.filter (·.grant == gid)" "  , messages := []" breaks
mutate "N6 revocation is not absorbing (world may un-revoke)" Authz/System.lean "      (IsRevoked g s → IsRevoked g s') →
      Step g rs s log s' log" "      Step g rs s log s' log" breaks
mutate "S1 loadGrant ignores the token's scope claim" Authz/Grant.lean "        row.resource ≠ x.resource.toString ∨ row.grant.scopes ≠ c.scope then .error .mismatch" "        row.resource ≠ x.resource.toString then .error .mismatch" breaks
mutate "S2 loadGrant takes the scopes from the token" Authz/Grant.lean "        row.resource ≠ x.resource.toString ∨ row.grant.scopes ≠ c.scope then .error .mismatch
    else .ok row.grant" "        row.resource ≠ x.resource.toString then .error .mismatch
    else .ok { row.grant with scopes := c.scope }" breaks
mutate "S4 a revoked row still serves reads (scope-gated effects under revocation)" Authz/Grant.lean "    if row.status ≠ .active then .error .revoked" "    if row.status ≠ .active ∧ row.grant.scopes = ∅ then .error .revoked" breaks
# --- the second instance: the "write my cards from last year"
# Re-targeted 2026-11-10: the card app's ownership is now its explicitly chosen policy
# (`ownerOnly` over each card's owner).
mutate "C1 the card app's policy touches no resource" AuthzExample/Cards.lean \
  "  policy := Formality.Ownership.ownerOnly (fun w => [w.id]) cardOwner" \
  "  policy := Formality.Ownership.ownerOnly (fun _ => []) cardOwner" breaks
mutate "C2 the card filter ignores the year" AuthzExample/Cards.lean "  | some c => ∃ f ∈ g.details, f.createdIn = c.createdIn
  | none => False" "  | some _ => True
  | none => False" breaks
# Re-targeted 2026-12-02: the window is now `windowJson` (encodeFields/windowJson/strs).
# 2026-11-11: the registry encoder left `Lean.Json`; it lists
# members sorted, as `Json.mkObj` wrote them, and the stored `details` column's
# bytes are the old ones (`AuthzExample.LeanJsonBytes.printD_wire`).
mutate "W1 the window's members written in the old source order (not_before first): every stored details row's bytes change" Authz/Detail/Registry.lean \
  '  .obj [("not_after", .num (.ofNat w.notAfter)), ("not_before", .num (.ofNat w.notBefore))]' \
  '  .obj [("not_before", .num (.ofNat w.notBefore)), ("not_after", .num (.ofNat w.notAfter))]' breaks
# --- 2026-11-11: one AS for two apps' RAR types (`Authz.Rar.Sum`).
mutate "R1 the composed registry hands every entry to the first app" Authz/Rar/Sum.lean \
  "  if t ∈ R₁.types then Sum.inl <\$> R₁.decodeMembers t fields" \
  "  if True then Sum.inl <\$> R₁.decodeMembers t fields" breaks
mutate "R2 the composed order lets one app's entry attenuate to another's" Authz/Rar/Sum.lean \
  "    | .inr a, .inr b => R₂.order.Le a b
    | _, _ => False" \
  "    | .inr a, .inr b => R₂.order.Le a b
    | _, _ => True" breaks
mutate "R3 a scope both apps imply picks the first app's entry" Authz/Rar/Sum.lean \
  "  | Option.none, some e => some (.inr e)
  | _, _ => Option.none" \
  "  | Option.none, some e => some (.inr e)
  | some d, _ => some (.inl d)
  | _, _ => Option.none" breaks
# --- 2026-11-11: token exchange as a row (Authz/Delegation.lean) and
# family revocation on SQLite (the separate SQLite package's FamilySql module, whose
# entries D8-D10 and D13 are in that package's table). D = delegation.
mutate "D1 exchange replaces the act chain (the child is attached to nothing)" Authz/Delegation.lean \
  "          | some g => .ok ⟨⟨rid, g, parent.resource, .active, some parent.id⟩, min req.exp s.exp⟩" \
  "          | some g => .ok ⟨⟨rid, g, parent.resource, .active, none⟩, min req.exp s.exp⟩" breaks
mutate "D2 exchange does not refuse a foreign target (3a)" Authz/Delegation.lean \
  "    else if !targetOk req.target parent.resource then .error .target" \
  "    else if False then .error .target" breaks
mutate "D3 exchange does not consult the depth cap (3b)" Authz/Delegation.lean \
  "        if pol.maxDepth < l.length then .error .depth" \
  "        if False then .error .depth" breaks
mutate "D4 the child gets the AS's fresh lifetime, not min with the parent's" Authz/Delegation.lean \
  "          | some g => .ok ⟨⟨rid, g, parent.resource, .active, some parent.id⟩, min req.exp s.exp⟩" \
  "          | some g => .ok ⟨⟨rid, g, parent.resource, .active, some parent.id⟩, req.exp⟩" breaks
mutate "D5 exchange from a revoked subject row" Authz/Delegation.lean \
  "    if parent.status ≠ .active then .error .subject" \
  "    if False then .error .subject" breaks
mutate "D6 exchange fixes the scopes to the parent's (F3, the pre-2026-11-11 exchange)" Authz/Delegation.lean \
  "        else match derive o parent.grant req.actor req.scopes req.details with" \
  "        else match derive o parent.grant req.actor parent.grant.scopes req.details with" breaks
mutate "D7 family revocation stops at the children (today's revokeFamilyUpdate)" Authz/Delegation.lean \
  "  t.revokeIds (t.family pol.maxDepth [rid])" \
  "  t.revokeIds (t.family 1 [rid])" breaks
# --- 2026-11-12: what the token endpoint reads and writes ---
mutate "D11 the slice stops at the subject row (no ancestors read)" Authz/Delegation.lean \
  "  | some r => r :: t.above n r" \
  "  | some r => [r]" breaks:exchange_slice
mutate "D12 the act claim may drop the current actor (root omitted from a one-actor chain)" Authz/Delegation.lean \
  "  | .omitted, a :: rest => a :: rest.dropLast" \
  "  | .omitted, c => c.dropLast" breaks:actors_head
# --- 2026-11-20: the grant table stays attenuated, so an
# authority minted from any row is below its whole lineage
# (`McpDelegation.Authority.mint?_never_widens`). Seen failing 2026-11-20
# (under `fbz build //formality-authz:Authz`): refused at `exchange_ok` /
# `exchange_isOk_iff`, which `exchange_attenuated` is proved from.
mutate "D14 exchange checks only the entries, then installs the requested scopes" Authz/Delegation.lean \
  "        else match derive o parent.grant req.actor req.scopes req.details with" \
  "        else match (derive o parent.grant req.actor ∅ req.details).map (fun g => { g with scopes := req.scopes }) with" breaks
# --- 2026-11-12: what a Worker can link. P1 puts the native
# access-token check back on the PEP's closure, P2 the native introspection
# check; the closure pins in `Authz.All` refuse both.
mutate "P1 the grant model imports the native access-token check again" Authz/Grant.lean \
  "public import Oauth.Rfc.Rfc9068.Core
" \
  "public import Oauth.Rfc.Rfc9068
" breaks
mutate "P2 the introspected PEP imports the native introspection check again" Authz/Introspected.lean \
  "public import Oauth.Rfc.Rfc7662.Core
" \
  "public import Oauth.Rfc.Rfc7662
" breaks
# --- 2026-11-23: the RAR `type` URI is the deployment's, and a rename's
# stored rows are read (`Authz/Rar.lean`, `Naming`). B = the migration path.
# B1 is the upgrade that would refuse EVERY grant stored before a rename: the
# stored decoder stops resolving a retired spelling, so an old row is
# `unknownType`. It breaks `renameTo?_find` / `decodeStoredEntry_renamed` /
# `sum_renameTo?_left` (and `authztest`'s renames suite would fail).
mutate "B1 a retired spelling is not resolved (a renamed type's stored grants become unknown)" Authz/Rar.lean \
  "    match R.renames.find? (·.1 == t) with
    | some p => if p.2 ∈ R.types then some p.2 else none
    | none => none" \
  "    match R.renames.find? (·.1 == t) with
    | some p => if p.2 ∈ R.types then Option.none else none
    | none => none" breaks
# B2 trusts the rename table: a recorded target is followed even if this
# registry does not register it, so a spelling can be rewritten into a type the
# decoder then refuses (or, across a composed registry, into another app's).
# It breaks `renameTo?_mem_types`, which the migration theorems rest on.
mutate "B2 a rename into nowhere is followed (the target need not be registered)" Authz/Rar.lean \
  "    | some p => if p.2 ∈ R.types then some p.2 else none" \
  "    | some p => if True then some p.2 else none" breaks
# --- 2026-11-27: delegated-write soundness, stated once (Authz/DelegatedWrite*.lean)
# DW1: the model database commits nothing: `Refines` (rows = the model's writes) no longer holds.
# Re-targeted: `serve` is derived from `exec` since the store binding got its
# semantics; the model's commit is now `ModelTx.exec`'s success branch.
mutate "DW1 the model database commits no writes (the rows are not the plan's)" Authz/DelegatedWrite.lean \
  "  | (.ok a, ws) => (.ok a, db.commit ws)" \
  "  | (.ok a, _) => (.ok a, db.commit [])" breaks
# DW2: the plan-soundness property forgets "a refused request commits nothing": the commit-as-you-go runner is no longer rejected.
mutate "DW2 PlanSound drops the refused-commits-nothing clause" Authz/DelegatedWrite.lean \
  "    ((r g ctx d body).result.isOk = false → (r g ctx d body).written = [])" \
  "    True" breaks
# DW3: it forgets the plan clause: the runner that forgets the grantor is no longer rejected.
mutate "DW3 PlanSound drops the plan clause (footprint, need, grantor)" Authz/DelegatedWrite.lean \
  "    ((r g ctx d body).written = [] ∨ Plan g ctx ε d (r g ctx d body).written) ∧" \
  "    True ∧" breaks
# DW4: `serve` ignores the binding's transaction (keeps the state as it was):
# the state the PEP's one write leaves is no longer `serve`, so every theorem
# about `serve` stops being about what the PEP commits. `Database.execLoaded_eq` breaks.
mutate "DW4 serve ignores the binding's transaction" Authz/DelegatedWrite.lean \
  "    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) : D.Db :=
  (D.exec (B.txnLoaded v body) db).2" \
  "    (v : VerifiedAccess jwks x) (body : Body A ε α) (db : D.Db) : D.Db :=
  db" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
