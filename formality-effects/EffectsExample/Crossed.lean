-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import EffectsExample.Redeem
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all EffectsExample.Redeem

public section

/-!
# `EffectsExample.Crossed` — why projection is per property

It was recorded, without a proof, that the obvious strengthening of
the theorem is false: "each request touches each key in at most one
transaction, so the run is serializable". Here it is refuted, kernel-checked,
on `EffectsExample.Redeem`'s two-table database.

Two requests each take a flag in both tables — one transaction per table —
in opposite orders: `jThenC` takes the `jti` table's flag, then the code
table's; `cThenJ` the code table's, then the `jti` table's. Each answers
which of the two flags it found already taken.

* `naive_hypotheses` — both requests perform at most one transaction on each
  table: the naive side condition holds.
* `crossed_responses` — interleaved `J₀ C₁ C₀ J₁`, each request finds one of
  the flags taken: `(false, true)` and `(true, false)`.
* `crossed_not_serializable` — no sequential run in any order gives those
  responses: run alone, a request finds both flags free, and in a sequential
  run some request runs first. A conflict cycle: on the `jti` table request 0
  precedes request 1, on the code table request 1 precedes request 0.
* `crossed_serializable_on_codes`, `crossed_serializable_on_jtis` — and yet,
  seen through EITHER table, every interleaving is serializable
  (`Serial.serializable_projected`): one order per table, not one order.

So the corollary's side condition is not "disjoint keys", and its conclusion
is about one part at a time: a property that mentions both tables needs one
transaction on both together.
-/

namespace EffectsExample.Crossed

open Effects Effects.Serial Effects.Step EffectsExample.Redeem

/-- A request answering which of the two flags it found taken. -/
abbrev Pair := Program sig ε (Bool × Bool)

/-- Take the `jti` table's flag 0, answering whether it was taken. -/
def takeJ : sig.Op := .jtis fun js => (fun i => i == 0 || js i, js 0)

/-- Take the code table's flag (code 0 spent), answering whether it was taken. -/
def takeC : sig.Op := .codes fun cs => (fun k => if k = 0 then some .spent else cs k, decide (cs 0 = some .spent))

/-- The `jti` table's flag, then the code table's: one transaction each. -/
def jThenC : Pair := do
  let j : Bool ← Program.perform (σ := sig) takeJ db_mem
  let c : Bool ← Program.perform (σ := sig) takeC db_mem
  pure (j, c)

/-- The code table's flag, then the `jti` table's. -/
def cThenJ : Pair := do
  let c : Bool ← Program.perform (σ := sig) takeC db_mem
  let j : Bool ← Program.perform (σ := sig) takeJ db_mem
  pure (j, c)

/-- Both flags free; request 0 is `jThenC`, request 1 `cThenJ`. -/
def world : World host 2 (Bool × Bool) :=
  ⟨(fun _ => false, fun _ => none), fun i => if i = 0 then jThenC.toStep else cThenJ.toStep⟩

/-- `J₀ C₁ C₀ J₁`. -/
def schedule : List (Fin 2 × Nat) := [(0, 0), (1, 0), (0, 0), (1, 0)]

/-- The `jti` table, as a part of the database. -/
def jtisPart : Part Db Jtis where
  get s := s.1
  set s j := (j, s.2)
  get_set _ _ := rfl
  set_get _ := rfl

/-- The classification a property of the `jti` table uses. -/
def onJtis : sig.Op → Locus
  | .jtis _ => .store
  | _ => .env

theorem keeps_jtis : Keeps onJtis host jtisPart := by
  intro o hl e s
  cases o with
  | random => rfl
  | codes t => rfl
  | jtis t => exact absurd hl Locus.env_ne_store.symm

/-- **The naive side condition holds**: on each table, each request performs
at most one transaction. -/
theorem naive_hypotheses :
    (∀ i, AtMostOne onCodes (world.progs i)) ∧ (∀ i, AtMostOne onJtis (world.progs i)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · match i with
    | ⟨0, _⟩ => exact .env _ _ rfl fun _ => .store _ _ rfl fun _ => .done _
    | ⟨1, _⟩ => exact .store _ _ rfl fun _ => .ask _ _ rfl fun _ => .done _
    | ⟨n + 2, h⟩ => exact absurd h (by omega)
  · match i with
    | ⟨0, _⟩ => exact .store _ _ rfl fun _ => .ask _ _ rfl fun _ => .done _
    | ⟨1, _⟩ => exact .env _ _ rfl fun _ => .store _ _ rfl fun _ => .done _
    | ⟨n + 2, h⟩ => exact absurd h (by omega)

/-- **Interleaved, each request finds one flag taken.** -/
theorem crossed_responses :
    ((run schedule world).progs 0).result? = some (false, true) ∧
    ((run schedule world).progs 1).result? = some (true, false) := by
  decide

/-- The non-repeating orders of two requests. -/
theorem nodup_fin2 : ∀ π : List (Fin 2), π.Nodup →
    π = [] ∨ π = [0] ∨ π = [1] ∨ π = [0, 1] ∨ π = [1, 0]
  | [], _ => by simp
  | [a], _ => by revert a; decide
  | [a, b], h => by revert a b; decide
  | a :: b :: c :: _, h => by
      have ⟨ha, h'⟩ := List.nodup_cons.mp h
      have ⟨hb, _⟩ := List.nodup_cons.mp h'
      have hab : a ≠ b := fun e => ha (e ▸ List.mem_cons_self ..)
      have hac : a ≠ c := fun e => ha (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hbc : b ≠ c := fun e => hb (e ▸ List.mem_cons_self ..)
      exact ((by decide : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False) a b c hab hac hbc).elim

/-- **One transaction per table is not one sequential run.** The interleaving
equals no sequential run, in any order. -/
theorem crossed_not_serializable :
    ¬ ∃ π : List (Fin 2), π.Nodup ∧ run schedule world = serial π schedule world := by
  rintro ⟨π, hnd, he⟩
  have h := congrArg (fun w : World host 2 (Bool × Bool) => ((w.progs 0).result?, (w.progs 1).result?)) he
  rcases nodup_fin2 π hnd with rfl | rfl | rfl | rfl | rfl <;> exact absurd h (by decide)

/-- **Through the code table, it is serializable** — every interleaving. -/
theorem crossed_serializable_on_codes (sch : List (Fin 2 × Nat)) :
    ∃ π : List (Fin 2), π.Perm (List.finRange 2) ∧
      (run sch world).view codesPart onCodes = serial π (trail sch world) (world.view codesPart onCodes) :=
  serializable_projected keeps_codes world naive_hypotheses.1 sch

/-- **And through the `jti` table** — in its own order. -/
theorem crossed_serializable_on_jtis (sch : List (Fin 2 × Nat)) :
    ∃ π : List (Fin 2), π.Perm (List.finRange 2) ∧
      (run sch world).view jtisPart onJtis = serial π (trail sch world) (world.view jtisPart onJtis) :=
  serializable_projected keeps_jtis world naive_hypotheses.2 sch

end EffectsExample.Crossed
