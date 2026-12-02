-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Settings
import all Ndugueo.Settings
public import Spec
import KernelDecide
meta import KernelDecide

public section

/-!
# What is proved about the settings snapshot

`Ndugueo.Settings`' claim, in two halves:

1. **Pure, proved here.** The snapshot of a list of settings reads every setting
   as the environment has it *exactly when* the list covers every setting
   (`faithful_iff_covers`). `Settings.all` covers every setting by the
   instance's `complete` field, so the snapshot `Env.ofProcess` takes is
   faithful (`snapshot_all`). `snapshotSpec` bundles it with its counter: the
   declared list with any one setting erased, which is the 2026-11-10 outage
   (`OAUTH_AS_RESOURCES_FILE` erased from an authorization server's list) for any app and
   any setting.
2. **One line, not provable.** That `Env.ofProcess` hands `Settings.all` to
   `fetch` rather than some other list. A property of an `IO` result cannot say
   which list it consulted. It is one line in one module, no app can reach
   `fetch`, and mutation S1 (`tool/mutations.sh`) replaces the line with the
   erased list and is recorded as `builds` — the honest wall, stated, rather
   than a theorem that would pass under the mutation.

`faithful_iff_covers` is the reason the Spec has teeth for every app at once:
it is not "this list works", it is "a list works iff it misses nothing", so
the counter for *any* dropped name is rejected by the same proof.
-/

namespace Ndugueo
namespace SettingsTheory

open Formality

variable {σ : Type} [Settings σ] [DecidableEq σ]

/-- **A snapshot of `vars` is faithful**: every setting reads as the environment
has it, whatever the environment. -/
def Faithful (vars : List σ) : Prop :=
  ∀ (lookup : String → Option String) (s : σ),
    Env.snapshotValue vars lookup s = lookup (Settings.name s)

/-- **Exactly the lists that cover every setting are faithful.** The `←`
direction is the snapshot working; the `→` direction is the defect's shape: a
setting missing from the list is witnessed unfaithful by an environment that
sets it. -/
theorem faithful_iff_covers (vars : List σ) : Faithful vars ↔ ∀ s, s ∈ vars := by
  constructor
  · intro h s
    have := h (fun _ => some "") s
    simp only [Env.snapshotValue] at this
    by_cases hs : s ∈ vars
    · exact hs
    · simp [hs] at this
  · intro h lookup s
    simp [Env.snapshotValue, h s]

/-- **The snapshot `Env.ofProcess` takes is complete.** -/
theorem snapshot_all : Faithful (Settings.all (σ := σ)) :=
  (faithful_iff_covers _).mpr Settings.complete

/-- The declared list with `dropped` erased misses `dropped`: the declared list
has no duplicates (`Settings.all_nodup`, from `namesNodup`), so erasing removes
its only occurrence. Without `namesNodup` this would be false — a duplicated
entry survives one erase — which is why the field is in the class. -/
theorem erased_misses (dropped : σ) : dropped ∉ (Settings.all (σ := σ)).erase dropped :=
  List.Nodup.not_mem_erase Settings.all_nodup

/-- **The spec**, for any app `σ` and any setting `dropped`. The counter is the
2026-11-10 outage in general form: the snapshot list as a merge left it, one
name short. -/
def snapshotSpec (dropped : σ) : Spec (List σ) :=
  { prop := Faithful
  , impl := Settings.all
  , satisfies := snapshot_all
  , counter := (Settings.all (σ := σ)).erase dropped
  , rejects := fun h => erased_misses dropped ((faithful_iff_covers _).mp h dropped) }

/-- **A component of the snapshot is the component's own snapshot**: through
`Env.component`, the environment a component reads is exactly what
`Env.ofProcess` would have taken for the component's type alone — every one of
its settings, under its own declared name. So an app that embeds a component's
settings type takes one snapshot, and the component cannot see a stale or
partial one. -/
theorem component_snapshot {τ : Type} [Settings τ] [DecidableEq τ] (f : τ → σ)
    (h : ∀ t, Settings.setting (f t) = Settings.setting t)
    (lookup : String → Option String) :
    (Env.snapshot (Settings.all (σ := σ)) lookup).component f h
      = Env.snapshot (Settings.all (σ := τ)) lookup := by
  simp only [Env.component, Env.snapshot]
  congr 1; funext t
  simp [Env.snapshotValue, Settings.complete, Settings.name, h]

/-! ## A worked instance

The general `snapshotSpec` instantiated at a three-setting declaration shaped
like the outage: an optional registry file whose absence has a meaning, which
is exactly the kind whose omission is silent. -/

/-- Three settings, one of each kind. -/
inductive Example where
  | issuer | key | resourcesFile
  deriving DecidableEq

instance : Settings Example where
  setting
    | .issuer => .required "EX_ISSUER" "the issuer" "https://…"
    | .key => .derived "EX_KEY" "the signing key" "a generated key is a real key"
    | .resourcesFile => .optional "EX_RESOURCES_FILE" "the resource registry"
        "no resource is registered"
  all := [.issuer, .key, .resourcesFile]
  complete := by intro s; cases s <;> decide
  namesNodup := by kernel_decide

/-- The outage, at the example: the list without the registry file. -/
def exampleSpec : Spec (List Example) := snapshotSpec .resourcesFile

/-- And the counter is the list one would actually have shipped — the first
two entries, in order — not an artefact of `erase`. -/
theorem exampleSpec_counter : exampleSpec.counter = [.issuer, .key] := by decide

/-- The readers report the declared prose: the refusal for a missing required
setting names its declared variable, `what` and remedy, with no string at the
call site. -/
theorem required_reports_declaration :
    (Env.ofList ([] : List (Example × String))).required .issuer
      = .errors [.missing "EX_ISSUER" "the issuer" "https://…"] := by
  kernel_decide

/-- An optional setting reads as the operator gave it, and absent as `none`. -/
theorem optional_reads_value :
    (Env.ofList [(Example.resourcesFile, "/etc/r.json")]).optional .resourcesFile
      = some "/etc/r.json" ∧
    (Env.ofList ([] : List (Example × String))).optional .resourcesFile = none := by
  kernel_decide

#print axioms faithful_iff_covers
#print axioms snapshot_all
#print axioms component_snapshot
#print axioms erased_misses
#print axioms exampleSpec_counter
#print axioms required_reports_declaration
#print axioms optional_reads_value

end SettingsTheory
end Ndugueo
