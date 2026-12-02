-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.DelegatedWrite
public import Authz.Pep
public import Spec

public section
@[expose] section

/-!
# `Authz.DelegatedWriteTeeth` — the sentence rejects the plausible wrong executors

`Authz.DelegatedWrite.PlanSound` is a property of RUNNERS: whatever a runner
commits is no writes or a covered plan, and a refused run commits nothing. A
property of that shape is easy to state vacuously, so — as the project rule
asks — each clause is paired with the wrong runner someone would actually write,
and a `Formality.Spec` whose `rejects` field is a proof the property fails on it.

| clause | the wrong runner | what it does |
|---|---|---|
| a refused request commits nothing | `runUnderPartial` | the "commit as you go" executor: it applies each permitted call's writes and, when a LATER call is refused, keeps the earlier writes. Every write it commits is individually permitted — the plan clause accepts it — and the request was refused. |
| every write is admitted for the GRANTOR | `runIgnoringGrantor` | checks the footprint, the need and `Covered`, and never asks the policy whose resource is written: a grant whose consenting identity does not own the account still sends from it. |

Both are on the first application because a `Spec` needs a concrete world
in which the wrong runner commits something the property forbids; the property
itself (`PlanSound`) is stated for every `App`, and the `impl` satisfies it by
`planSound_runUnder`, generically.

## What cannot be a `Spec` here, and why

The database half (`Database.RefinesLoaded`) is quantified over a
`VerifiedAccess`, a certificate whose constructor is private (`#mints`-pinned),
so a test cannot build one to feed a wrong `Database` and watch `Refines` fail.
Its teeth are the SQL package's: the differential test and the mutations on
`write_exact`. See the package notes.

TheoDD-comment-required: regression theorem added — `atomicSpec` and
`grantorSpec` (each `rejects` field is the proof), and each fails under
mutation (`tool/mutations.sh`, DW1–DW3).
-/

namespace Authz.DelegatedWrite

open Effects

section Wrong
variable {A : App} {ε : Footprint A.Kind}

/-- **The commit-as-you-go interpreter**: as `interp`, but a refusal keeps the
writes of the calls before it. -/
def interpPartial (g : Grant A.Detail) (ctx : Ctx) {α : Type} :
    A.Data → Prog A ε g α → Outcome A α
  | _, .done a => ⟨.ok a, []⟩
  | _, .abort w => ⟨.error (.aborted w), []⟩
  | d, .op e _ k =>
    match step g ctx d e with
    | .error x => ⟨.error x, []⟩
    | .ok (r, ws) =>
      let o := interpPartial g ctx (A.applyAll d ws) (k r)
      ⟨o.result, ws ++ o.written⟩

/-- **The commit-as-you-go runner**: the footprint pre-check, then `interpPartial`. -/
def runUnderPartial {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) :
    Outcome A α :=
  if (missing g ε).toList = [] then interpPartial g ctx d body
  else ⟨.error (.scope (missing g ε)), []⟩

/-- **The runner that forgets the grantor**: `interpIgnoringOwner` behind the
footprint pre-check. -/
def runIgnoringGrantor {α : Type} (g : Grant A.Detail) (ctx : Ctx) (d : A.Data) (body : Prog A ε g α) :
    Outcome A α :=
  if (missing g ε).toList = [] then outcomeOf (interpIgnoringOwner g ctx d body)
  else ⟨.error (.scope (missing g ε)), []⟩

end Wrong

/-! ## The concrete world

One listing, one account linked to `https://op.example`'s `tenant`, and a grant
whose single entry allows ONE message. -/

private def entry1 : ContactLandlord :=
  ⟨["rs"], [.sendMessage], [.norrebro], 8000, 1, ⟨0, 100, by decide, by decide⟩, [], by decide, by decide, by decide⟩

private def grantBy (who : String) : Grant ContactLandlord :=
  { id := id% 1, tenant := 10, grantor := ⟨"https://op.example", who⟩, client := .ofOpaque "agent",
    scopes := ∅, details := [entry1] }

private def world : Tables :=
  { listings := [⟨id% 7, id% 20, .norrebro, 7000, by decide⟩],
    accounts := [⟨id% 10, ⟨"", ""⟩, some ⟨"https://op.example", "tenant"⟩⟩], messages := [] }

private def ctx0 : Ctx := ⟨"rs", 1⟩

/-- Two sends against a one-message budget: the first is permitted, the second
is refused. -/
private def sendTwice : Prog roomie [.send] (grantBy "tenant") Unit := do
  sendMessage ⟨⟨0, by decide⟩, 7, "hi"⟩
  sendMessage ⟨⟨0, by decide⟩, 7, "again"⟩

/-- One send, under a grant whose consenting identity is NOT the account's owner. -/
private def sendOnce : Prog roomie [.send] (grantBy "stranger") Unit :=
  sendMessage ⟨⟨0, by decide⟩, 7, "hi"⟩

/-- **A refused request commits nothing — rejects the commit-as-you-go runner.** -/
def atomicSpec : Formality.Spec (Runner [.send]) where
  prop := PlanSound (A := roomie)
  impl := fun g ctx d body => runUnder g ctx d body
  satisfies := planSound_runUnder
  counter := fun g ctx d body => runUnderPartial g ctx d body
  rejects := by
    intro h
    have h2 := (h (grantBy "tenant") ctx0 world sendTwice).2 (by decide)
    revert h2
    decide

/-- No account owner is the stranger: the world's one owner is `tenant`. -/
private theorem world_owner_ne (x : Nat) :
    world.owner? x ≠ some ⟨"https://op.example", "stranger"⟩ := by
  intro h
  unfold Tables.owner? at h
  simp only [world, List.find?] at h
  split at h <;> simp_all

/-- **Every write is admitted for the grantor — rejects the runner that forgets
it.** The runner commits a message the grantor's identity does not own the
outbox of; a plan cannot contain it (`Plan.admitted`). -/
def grantorSpec : Formality.Spec (Runner [.send]) where
  prop := PlanSound (A := roomie)
  impl := fun g ctx d body => runUnder g ctx d body
  satisfies := planSound_runUnder
  counter := fun g ctx d body => runIgnoringGrantor g ctx d body
  rejects := by
    intro h
    have h1 := (h (grantBy "stranger") ctx0 world sendOnce).1
    have hne : ((fun g ctx d body => runIgnoringGrantor g ctx d body) (grantBy "stranger") ctx0 world
        sendOnce).written ≠ [] := by decide
    rcases h1 with h1 | hp
    · exact hne h1
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨pre, ws₁, hw₁, ho⟩ := hp.admitted w hw
      have := (admitted_iff _ _ _).mp ho w hw₁
      rw [Tables.applyAll_owner?] at this
      exact world_owner_ne _ this

end Authz.DelegatedWrite
