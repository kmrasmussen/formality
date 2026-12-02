-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Locus
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Locus

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `SurvivesAlone`, `AloneKeeps`, `project`;
and, exposed until a dependent's migration lands, `solo`, `step`, `run`, `view`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Serializable` — every interleaving is some sequential run

The serial-execution result, proved here
on the step machines a host actually holds (`Effects.Step`, from
`Program.toStep`), against a `Host` whose classification is checked
(`Effects.Locus`). The proof is ported from a smaller model of the same
result; nothing here imports that model.

* **`serializable`** — the theorem: if every request performs at most one
  store operation (`Step.AtMostOne`), then for EVERY schedule — every
  interleaving of every number of requests, finished or not — there is an order
  `π` of the requests such that the run equals the sequential run in order `π`,
  each request fed exactly the inputs the schedule fed it: the same store, every
  request at the same step, hence the same responses
  (`serializable_responses`).
* **`lift`** — the obligation a route author discharges: an invariant that
  survives ONE request running ALONE from its initial step, against any world
  where the invariant holds, survives every interleaving. `lift_store` is the
  form for an invariant of the store alone (`AloneKeeps`).
* **`serializable_projected`** — the projection corollary: one store
  operation per request on the PART of the store a property mentions
  suffices, if every other operation leaves that part as it was (`Keeps`).
  Operations on the rest become environment steps whose answers are what they
  returned. The naive form — "one transaction per key, so the run is fine" —
  is false (`EffectsExample.Crossed`): projection is per property.
* **`model_serializable`** — a concurrent run against ONE shared `Model`
  state, whose kind table is `Located`, equals a sequential run on the part `L`.

## The assumption

That the host performs a store operation as one indivisible step against the
one store — `Host.step`'s `txn` clause, which is what a `store` operation
MEANS here. It is not an `axiom`; it is the host's obligation:
`BEGIN IMMEDIATE` under the connection lock on SQLite (`SqliteSerializableWrites`,
measured by a race harness), `callsSerialised` plus a synchronous storage
transaction on a Durable Object.

## The proof

`World.solo_comm`: a stretch of request `j`'s steps that reaches no store
operation (`Quiet`) commutes with any stretch of another request's. In
Lipton's terms (1975) every environment step is a both-mover; a request is
`env* · store · env*`, so it reduces to one atomic action. The induction runs
over the schedule keeping it in the serial form `F ++ N` (`Inv`): `F` the
requests whose store operation has fired, in firing order; `N` the rest, whose
steps so far are quiet.
-/

namespace Effects

universe u v

/-! ## Worlds, schedules, runs -/

/-- **The store and where each of `n` requests is.** Requests share a result
type, as the requests a host holds do (`Slots β`). -/
structure World {σ : Sig.{u}} {cls : σ.Op → Locus} (H : Host.{u, v} σ cls) (n : Nat) (α : Type) where
  store : H.S
  progs : Fin n → Step σ α

namespace Serial

variable {σ : Sig.{u}} {cls : σ.Op → Locus} {H : Host.{u, v} σ cls} {n : Nat} {α : Type}

/-- Replace request `i`'s step. -/
def upd (f : Fin n → Step σ α) (i : Fin n) (p : Step σ α) : Fin n → Step σ α :=
  fun j => if j = i then p else f j

@[simp] theorem upd_same (f : Fin n → Step σ α) (i : Fin n) (p : Step σ α) : upd f i p i = p := by
  simp [upd]

@[simp] theorem upd_ne (f : Fin n → Step σ α) {i j : Fin n} (p : Step σ α) (h : j ≠ i) :
    upd f i p j = f j := by simp [upd, h]

theorem upd_upd_same (f : Fin n → Step σ α) (i : Fin n) (p q : Step σ α) :
    upd (upd f i p) i q = upd f i q := by
  funext j; by_cases h : j = i <;> simp [upd, h]

theorem upd_self (f : Fin n → Step σ α) (i : Fin n) : upd f i (f i) = f := by
  funext j; by_cases h : j = i <;> simp [upd, h]

theorem upd_comm (f : Fin n → Step σ α) {i j : Fin n} (h : i ≠ j) (p q : Step σ α) :
    upd (upd f i p) j q = upd (upd f j q) i p := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · exact absurd (hi.symm.trans hj) h
  · subst hi; simp [upd, h]
  · subst hj; simp [upd, Ne.symm h]
  · simp [upd, hi, hj]

end Serial

namespace World

open Serial

variable {σ : Sig.{u}} {cls : σ.Op → Locus} {H : Host.{u, v} σ cls} {n : Nat} {α : Type}

/-- **Request `i` alone runs the inputs `es`**: the store and its step move,
nothing else does. -/
-- Exposed, pending a dependent's migration: it reasons about the scheduler by
-- reducing this body, and the migration will cite the equations stated here
-- (`solo_store`, `solo_progs_*`). Hide once that lands.
@[expose] def solo (w : World H n α) (i : Fin n) (es : List H.E) : World H n α :=
  ⟨((w.progs i).runAt H es w.store).1, upd w.progs i ((w.progs i).runAt H es w.store).2⟩

/-- One event of a schedule: request `x.1` takes one step on input `x.2`. -/
-- Exposed, pending a dependent's migration: one of its theorems shows through
-- this body to `solo`, and the migration will cite `step_eq` (below). Hide once
-- that lands.
@[expose] def step (w : World H n α) (x : Fin n × H.E) : World H n α := w.solo x.1 [x.2]

/-- An event is its request run alone on its one input. -/
theorem step_eq (w : World H n α) (x : Fin n × H.E) : w.step x = w.solo x.1 [x.2] := (rfl)

@[simp] theorem solo_store (w : World H n α) (i : Fin n) (es : List H.E) :
    (w.solo i es).store = ((w.progs i).runAt H es w.store).1 := (rfl)

@[simp] theorem solo_progs_same (w : World H n α) (i : Fin n) (es : List H.E) :
    (w.solo i es).progs i = ((w.progs i).runAt H es w.store).2 := by simp [solo]

theorem solo_progs_ne (w : World H n α) {i j : Fin n} (es : List H.E) (h : j ≠ i) :
    (w.solo i es).progs j = w.progs j := by simp [solo, h]

@[simp] theorem solo_nil (w : World H n α) (i : Fin n) : w.solo i [] = w := by
  cases w; simp [solo, upd_self]

theorem solo_append (w : World H n α) (i : Fin n) (es fs : List H.E) :
    w.solo i (es ++ fs) = (w.solo i es).solo i fs := by
  simp [solo, Step.runAt_append, upd_upd_same]

/-- **The commutation lemma.** A stretch of request `j`'s steps that reaches no
store operation commutes with any stretch of another request's steps. -/
theorem solo_comm (w : World H n α) {i j : Fin n} (hij : i ≠ j) (es fs : List H.E)
    (hq : Step.Quiet H (w.progs j) fs) : (w.solo i es).solo j fs = (w.solo j fs).solo i es := by
  have hs := Step.runAt_quiet H (w.progs j) fs hq
  simp only [solo, upd_ne _ _ (Ne.symm hij), upd_ne _ _ hij, (hs _ w.store).1,
    (hs ((w.progs i).runAt H es w.store).1 w.store).2]
  rw [upd_comm _ hij]

/-- Its mirror image: the quiet stretch may be the first one. -/
theorem solo_comm' (w : World H n α) {i j : Fin n} (hij : i ≠ j) (es fs : List H.E)
    (hq : Step.Quiet H (w.progs i) es) : (w.solo i es).solo j fs = (w.solo j fs).solo i es :=
  (solo_comm w (Ne.symm hij) fs es hq).symm

end World

namespace Serial

open Step

variable {σ : Sig.{u}} {cls : σ.Op → Locus} {H : Host.{u, v} σ cls} {n : Nat} {α : Type}

/-- **Run a schedule** — any interleaving. -/
-- Exposed, pending a dependent's migration: it reasons about the scheduler by
-- reducing this body, and the migration will cite the equations stated here
-- (`run_nil`, `run_cons`). Hide once that lands.
@[expose] def run (sch : List (Fin n × H.E)) (w : World H n α) : World H n α := sch.foldl World.step w

/-- The inputs a schedule feeds request `i`, in order. -/
def inputs (sch : List (Fin n × H.E)) (i : Fin n) : List H.E :=
  sch.filterMap fun x => if x.1 = i then some x.2 else none

/-- **The sequential run**: the requests one at a time, in the order `π`, each
fed exactly the inputs the schedule fed it. -/
def serial (π : List (Fin n)) (sch : List (Fin n × H.E)) (w : World H n α) : World H n α :=
  π.foldl (fun w i => w.solo i (inputs sch i)) w

@[simp] theorem run_nil (w : World H n α) : run [] w = w := (rfl)

theorem run_cons (x : Fin n × H.E) (sch : List (Fin n × H.E)) (w : World H n α) :
    run (x :: sch) w = run sch (w.step x) := (rfl)

theorem run_snoc (sch : List (Fin n × H.E)) (x : Fin n × H.E) (w : World H n α) :
    run (sch ++ [x]) w = (run sch w).step x := by simp [run, List.foldl_append]

@[simp] theorem serial_nil (sch : List (Fin n × H.E)) (w : World H n α) : serial [] sch w = w := (rfl)

@[simp] theorem serial_cons (i : Fin n) (π : List (Fin n)) (sch : List (Fin n × H.E)) (w : World H n α) :
    serial (i :: π) sch w = serial π sch (w.solo i (inputs sch i)) := (rfl)

theorem serial_append (π ρ : List (Fin n)) (sch : List (Fin n × H.E)) (w : World H n α) :
    serial (π ++ ρ) sch w = serial ρ sch (serial π sch w) := by simp [serial, List.foldl_append]

@[simp] theorem inputs_nil (i : Fin n) : inputs ([] : List (Fin n × H.E)) i = [] := (rfl)

theorem inputs_snoc_same (sch : List (Fin n × H.E)) (i : Fin n) (e : H.E) :
    inputs (sch ++ [(i, e)]) i = inputs sch i ++ [e] := by simp [inputs, List.filterMap_append]

theorem inputs_snoc_ne (sch : List (Fin n × H.E)) {i j : Fin n} (e : H.E) (h : j ≠ i) :
    inputs (sch ++ [(i, e)]) j = inputs sch j := by
  simp [inputs, List.filterMap_append, Ne.symm h]

/-- A sequential run only reads the inputs of the requests it runs. -/
theorem serial_congr {sch sch' : List (Fin n × H.E)} :
    ∀ (π : List (Fin n)), (∀ j ∈ π, inputs sch j = inputs sch' j) → ∀ (w : World H n α),
      serial π sch w = serial π sch' w
  | [], _, _ => rfl
  | j :: π, h, w => by
      simp only [serial_cons, h j (List.mem_cons_self ..)]
      exact serial_congr π (fun k hk => h k (List.mem_cons_of_mem _ hk)) _

/-- A request a sequential run does not run is left where it was. -/
theorem serial_progs_not_mem (sch : List (Fin n × H.E)) {i : Fin n} :
    ∀ (π : List (Fin n)), i ∉ π → ∀ (w : World H n α), (serial π sch w).progs i = w.progs i
  | [], _, _ => rfl
  | j :: π, h, w => by
      have hij : i ≠ j := fun e => h (e ▸ List.mem_cons_self ..)
      rw [serial_cons, serial_progs_not_mem sch π (fun hm => h (List.mem_cons_of_mem _ hm)),
        World.solo_progs_ne _ _ hij]

/-- **Slide a stretch of request `i` past a sequential run of other requests**,
when either side is quiet. -/
theorem serial_solo_comm (sch : List (Fin n × H.E)) {i : Fin n} (es : List H.E) :
    ∀ (π : List (Fin n)), i ∉ π → π.Nodup → ∀ (w : World H n α),
      (Quiet H (w.progs i) es ∨ ∀ j ∈ π, Quiet H (w.progs j) (inputs sch j)) →
      (serial π sch w).solo i es = serial π sch (w.solo i es)
  | [], _, _, _, _ => rfl
  | j :: π, hi, hnd, w, hq => by
      have hij : i ≠ j := fun e => hi (e ▸ List.mem_cons_self ..)
      have hi' : i ∉ π := fun hm => hi (List.mem_cons_of_mem _ hm)
      have ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
      rw [serial_cons, serial_cons]
      rw [serial_solo_comm sch es π hi' hnd' _ ?_]
      · congr 1
        rcases hq with hq | hq
        · exact (World.solo_comm' w hij _ _ hq).symm
        · exact (World.solo_comm w hij _ _ (hq j (List.mem_cons_self ..))).symm
      · rcases hq with hq | hq
        · left; rwa [World.solo_progs_ne _ _ hij]
        · right; intro k hk
          have hkj : k ≠ j := fun e => hj (e ▸ hk)
          rw [World.solo_progs_ne _ _ hkj]; exact hq k (List.mem_cons_of_mem _ hk)

/-- In a sequential run that runs `i` once, `i` ends where running its own
inputs alone, from some store, takes it. -/
theorem serial_progs_mem (sch : List (Fin n × H.E)) {i : Fin n} (π : List (Fin n)) (hnd : π.Nodup)
    (hi : i ∈ π) (w : World H n α) :
    ∃ s, (serial π sch w).progs i = ((w.progs i).runAt H (inputs sch i) s).2 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hi
  have ⟨_, hnd2, hdis⟩ := List.nodup_append.mp hnd
  have hpre : i ∉ pre := fun hm => hdis i hm i (List.mem_cons_self ..) rfl
  have hpost : i ∉ post := (List.nodup_cons.mp hnd2).1
  refine ⟨(serial pre sch w).store, ?_⟩
  rw [serial_append, serial_cons, serial_progs_not_mem sch post hpost, World.solo_progs_same,
    serial_progs_not_mem sch pre hpre]

/-! ## The invariant -/

/-- **The serial form of a schedule's prefix.** `F`: the requests whose store
operation has fired, in firing order. `N`: the others, whose steps so far
reached no store operation. -/
structure Inv (w : World H n α) (sch : List (Fin n × H.E)) (F N : List (Fin n)) : Prop where
  perm : (F ++ N).Perm (List.finRange n)
  eq : run sch w = serial (F ++ N) sch w
  quiet : ∀ i ∈ N, Quiet H (w.progs i) (inputs sch i)
  free : ∀ i ∈ F, StoreFree cls ((run sch w).progs i)
  one : ∀ i, AtMostOne cls ((run sch w).progs i)

theorem Inv.nodup {w : World H n α} {sch F N} (h : Inv w sch F N) : (F ++ N).Nodup :=
  h.perm.nodup_iff.mpr (List.nodup_finRange n)

theorem inv_nil (w : World H n α) (h : ∀ i, AtMostOne cls (w.progs i)) :
    Inv w [] [] (List.finRange n) where
  perm := List.Perm.refl _
  eq := by
    show w = serial (List.finRange n) [] w
    suffices ∀ (π : List (Fin n)) (w : World H n α), serial π [] w = w from (this _ w).symm
    intro π; induction π with
    | nil => intro; rfl
    | cons j π ih => intro w; rw [serial_cons, inputs_nil, World.solo_nil, ih]
  quiet := fun i _ => quiet_nil H _
  free := fun _ h => absurd h List.not_mem_nil
  one := h

/-- **The step.** Appending one event keeps the prefix in serial form. -/
theorem inv_snoc {w : World H n α} {sch : List (Fin n × H.E)} {F N : List (Fin n)}
    (h : Inv w sch F N) (i : Fin n) (e : H.E) : ∃ F' N', Inv w (sch ++ [(i, e)]) F' N' := by
  have hnd := h.nodup
  have hmem : i ∈ F ++ N := h.perm.mem_iff.mpr (List.mem_finRange i)
  have hrun : run (sch ++ [(i, e)]) w = (run sch w).solo i [e] := run_snoc sch (i, e) w
  have hcongr : ∀ (π : List (Fin n)), i ∉ π → ∀ (w' : World H n α),
      serial π (sch ++ [(i, e)]) w' = serial π sch w' := fun π hπ w' =>
    serial_congr π (fun j hj => inputs_snoc_ne sch e (fun h : j = i => hπ (h ▸ hj))) w'
  -- the new step of every request
  have hprogs : ∀ j, (run (sch ++ [(i, e)]) w).progs j =
      if j = i then ((run sch w).progs i).stepAt H e (run sch w).store |>.2 else (run sch w).progs j := by
    intro j; rw [hrun]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, World.solo_progs_ne _ _ hj]
  have hone : ∀ j, AtMostOne cls ((run (sch ++ [(i, e)]) w).progs j) := by
    intro j; rw [hprogs]; split
    · exact (h.one i).stepAt H _ _
    · exact h.one j
  cases htx : ((run sch w).progs i).isStore cls with
  | false =>
    -- An environment step (or a finished request's no-op): slide it back to `i`'s block.
    refine ⟨F, N, ⟨h.perm, ?_, ?_, ?_, hone⟩⟩
    · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      have hnd' := hnd; rw [hsplit] at hnd'
      have ⟨_, hnd2, hdis⟩ := List.nodup_append.mp hnd'
      have hpre : i ∉ pre := fun hm => hdis i hm i (List.mem_cons_self ..) rfl
      have ⟨hpost, hndpost⟩ := List.nodup_cons.mp hnd2
      have hL : serial (F ++ N) sch w = serial post sch ((serial pre sch w).solo i (inputs sch i)) := by
        rw [hsplit, serial_append, serial_cons]
      have hR : serial (F ++ N) (sch ++ [(i, e)]) w =
          serial post sch (((serial pre sch w).solo i (inputs sch i)).solo i [e]) := by
        rw [hsplit, serial_append, serial_cons, hcongr pre hpre, hcongr post hpost,
          inputs_snoc_same, World.solo_append]
      have hq : Quiet H (((serial pre sch w).solo i (inputs sch i)).progs i) [e] := by
        have : ((serial pre sch w).solo i (inputs sch i)).progs i = (run sch w).progs i := by
          rw [h.eq, hL, serial_progs_not_mem sch post hpost]
        rw [this]; exact quiet_single H htx e
      rw [hrun, h.eq, hL, hR]
      exact serial_solo_comm sch [e] post hpost hndpost _ (Or.inl hq)
    · intro j hj
      by_cases hji : j = i
      · subst hji
        rw [inputs_snoc_same]
        obtain ⟨s, hs⟩ := serial_progs_mem sch (F ++ N) hnd hmem w
        rw [← h.eq] at hs
        exact quiet_snoc H _ _ s (h.quiet j hj) (by rw [← hs]; exact htx) e
      · rw [inputs_snoc_ne sch e hji]; exact h.quiet j hj
    · intro j hj; rw [hprogs]; split
      · next hji => subst hji; exact (h.free j hj).stepAt H _ _
      · exact h.free j hj
  | true =>
    -- `i`'s store operation fires: move its block from `N` to the end of `F`.
    have hiF : i ∉ F := fun hm => by rw [(h.free i hm).not_isStore] at htx; cases htx
    have hiN : i ∈ N := (List.mem_append.mp hmem).resolve_left hiF
    have ⟨_, hndN, hdisFN⟩ := List.nodup_append.mp hnd
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hiN
    have hndN' := hndN; rw [hsplit] at hndN'
    have ⟨hndpre, hnd2, hdis⟩ := List.nodup_append.mp hndN'
    have hpre : i ∉ pre := fun hm => hdis i hm i (List.mem_cons_self ..) rfl
    have ⟨hpost, hndpost⟩ := List.nodup_cons.mp hnd2
    have herase : N.erase i = pre ++ post := by
      rw [hsplit, List.erase_append_right _ hpre, List.erase_cons_head]
    have hjF : ∀ j ∈ N, j ∉ F := fun j hj hjF => hdisFN j hjF j hj rfl
    -- a request of `N` is untouched before its own block
    have hfresh : ∀ j ∈ N, (serial F sch w).progs j = w.progs j := fun j hj =>
      serial_progs_not_mem sch F (hjF j hj) w
    refine ⟨F ++ [i], N.erase i, ⟨?_, ?_, ?_, ?_, hone⟩⟩
    · -- a permutation still
      have : (F ++ [i]) ++ N.erase i = F ++ (i :: N.erase i) := by simp
      rw [this]
      exact ((List.perm_cons_erase hiN).symm.append_left F).trans h.perm
    · -- the run is the sequential run in the new order
      have hL : serial (F ++ N) sch w =
          serial post sch ((serial pre sch (serial F sch w)).solo i (inputs sch i)) := by
        rw [hsplit, serial_append, serial_append, serial_cons]
      have hR : serial (F ++ [i] ++ N.erase i) (sch ++ [(i, e)]) w =
          serial post sch (serial pre sch ((serial F sch w).solo i (inputs sch i ++ [e]))) := by
        rw [herase]; simp only [serial_append, serial_cons, serial_nil]
        rw [hcongr post hpost, hcongr pre hpre, hcongr F hiF, inputs_snoc_same]
      have hpreq : ∀ j ∈ pre, Quiet H ((serial F sch w).progs j) (inputs sch j) := by
        intro j hj
        have hjN : j ∈ N := hsplit ▸ List.mem_append_left _ hj
        rw [hfresh j hjN]; exact h.quiet j hjN
      have hpostq : ∀ j ∈ post,
          Quiet H (((serial pre sch (serial F sch w)).solo i (inputs sch i)).progs j) (inputs sch j) := by
        intro j hj
        have hjN : j ∈ N := hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hj)
        have hji : j ≠ i := fun e => hpost (e ▸ hj)
        have hjpre : j ∉ pre := fun hm => hdis j hm j (List.mem_cons_of_mem _ hj) rfl
        rw [World.solo_progs_ne _ _ hji, serial_progs_not_mem sch pre hjpre, hfresh j hjN]
        exact h.quiet j hjN
      rw [hrun, h.eq, hL, hR, serial_solo_comm sch [e] post hpost hndpost _ (Or.inr hpostq),
        ← World.solo_append, serial_solo_comm sch _ pre hpre hndpre _ (Or.inr hpreq)]
    · intro j hj
      have ⟨hji, hjN⟩ := (List.Nodup.mem_erase_iff hndN).mp hj
      rw [inputs_snoc_ne sch e hji]; exact h.quiet j hjN
    · intro j hj
      rw [hprogs]
      rcases List.mem_append.mp hj with hjF' | hji
      · have hji : j ≠ i := fun e => hiF (e ▸ hjF')
        simp only [hji, ↓reduceIte]; exact h.free j hjF'
      · have hji : j = i := List.mem_singleton.mp hji
        subst hji; simp only [↓reduceIte]; exact (h.one j).after_store H htx _ _

/-- Every prefix of every schedule is in serial form. -/
theorem inv_run (w : World H n α) (h : ∀ i, AtMostOne cls (w.progs i)) :
    ∀ sch : List (Fin n × H.E), ∃ F N, Inv w sch F N := by
  intro sch
  rw [← List.reverse_reverse sch]
  induction sch.reverse with
  | nil => exact ⟨[], List.finRange n, inv_nil w h⟩
  | cons x τ ih =>
    obtain ⟨F, N, hinv⟩ := ih
    rw [List.reverse_cons]
    exact inv_snoc hinv x.1 x.2

/-! ## The theorem -/

/-- **Every interleaving is some sequential run.** If every request performs at
most one store operation, then every schedule's run IS a sequential run: some
order `π` of all `n` requests, each run alone on exactly the inputs the
schedule gave it, yields the same store and leaves every request at the same
step — so the same responses. For every `n`, every schedule, finished or not. -/
theorem serializable (w : World H n α) (h : ∀ i, AtMostOne cls (w.progs i))
    (sch : List (Fin n × H.E)) :
    ∃ π : List (Fin n), π.Perm (List.finRange n) ∧ run sch w = serial π sch w := by
  obtain ⟨F, N, hinv⟩ := inv_run w h sch
  exact ⟨F ++ N, hinv.perm, hinv.eq⟩

/-- **The same, read as the issue states it**: the final store, and every
request's response. -/
theorem serializable_responses (w : World H n α) (h : ∀ i, AtMostOne cls (w.progs i))
    (sch : List (Fin n × H.E)) :
    ∃ π : List (Fin n), π.Perm (List.finRange n) ∧
      (run sch w).store = (serial π sch w).store ∧
      ∀ i, ((run sch w).progs i).result? = ((serial π sch w).progs i).result? := by
  obtain ⟨π, hp, he⟩ := serializable w h sch
  exact ⟨π, hp, by rw [he], fun i => by rw [he]⟩

/-- The sequential run is itself the run of a schedule: the serial schedule,
each request's events in one block. -/
theorem run_block (i : Fin n) : ∀ (es : List H.E) (w : World H n α),
    run (es.map (i, ·)) w = w.solo i es
  | [], w => (World.solo_nil w i).symm
  | e :: es, w => by
      show run (es.map (i, ·)) (w.solo i [e]) = _
      rw [run_block i es, ← World.solo_append]; rfl

theorem serial_eq_run (sch : List (Fin n × H.E)) :
    ∀ (π : List (Fin n)) (w : World H n α),
      serial π sch w = run (π.flatMap fun i => (inputs sch i).map (i, ·)) w
  | [], _ => rfl
  | i :: π, w => by
      have : run ((inputs sch i).map (i, ·) ++ π.flatMap fun i => (inputs sch i).map (i, ·)) w =
          run (π.flatMap fun i => (inputs sch i).map (i, ·)) (run ((inputs sch i).map (i, ·)) w) := by
        simp only [run, List.foldl_append]
      rw [serial_cons, List.flatMap_cons, this, run_block, serial_eq_run sch π]

/-! ## The reasoning principle -/

/-- **The obligation a route author discharges** for an invariant `P` of
worlds: run ALONE, from its initial step, any request takes a world where `P`
holds to one where it holds. No interleaving appears in it. -/
@[expose] def SurvivesAlone (P : World H n α → Prop) (w : World H n α) : Prop :=
  ∀ (w' : World H n α) i es, w'.progs i = w.progs i → P w' → P (w'.solo i es)

/-- An invariant that survives each request run alone survives every
sequential run that runs each request at most once. -/
theorem serial_preserves (P : World H n α → Prop) (w : World H n α) (hstep : SurvivesAlone P w)
    (sch : List (Fin n × H.E)) :
    ∀ (π : List (Fin n)), π.Nodup → ∀ (w' : World H n α),
      (∀ i ∈ π, w'.progs i = w.progs i) → P w' → P (serial π sch w')
  | [], _, _, _, hP => hP
  | j :: π, hnd, w', hfresh, hP => by
      have ⟨hj, hnd'⟩ := List.nodup_cons.mp hnd
      rw [serial_cons]
      refine serial_preserves P w hstep sch π hnd' _ (fun i hi => ?_)
        (hstep w' j _ (hfresh j (by simp)) hP)
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      rw [World.solo_progs_ne _ _ hij]; exact hfresh i (List.mem_cons_of_mem _ hi)

/-- **Lifting, given a serialization** — whatever produced the equation. -/
theorem lift_of_serial (P : World H n α → Prop) (w : World H n α) (h0 : P w)
    (hstep : SurvivesAlone P w) (sch : List (Fin n × H.E))
    (hser : ∃ π : List (Fin n), π.Nodup ∧ run sch w = serial π sch w) : P (run sch w) := by
  obtain ⟨π, hnd, heq⟩ := hser
  rw [heq]; exact serial_preserves P w hstep sch π hnd w (fun _ _ => rfl) h0

/-- **The lift.** For requests that perform at most one store operation each:
an invariant that holds initially and survives any one request run alone from
its initial step holds after EVERY interleaving. -/
theorem lift (P : World H n α → Prop) (w : World H n α)
    (hone : ∀ i, AtMostOne cls (w.progs i)) (h0 : P w) (hstep : SurvivesAlone P w)
    (sch : List (Fin n × H.E)) : P (run sch w) := by
  obtain ⟨π, hperm, heq⟩ := serializable w hone sch
  exact lift_of_serial P w h0 hstep sch ⟨π, hperm.nodup_iff.mpr (List.nodup_finRange n), heq⟩

/-- **The route author's obligation, for an invariant of the store**: run
alone from any store where `I` holds, on any inputs, `p` leaves one where it
holds. A statement about one program and one store; no world, no schedule. -/
@[expose] def AloneKeeps (H : Host.{u, v} σ cls) (I : H.S → Prop) (p : Step σ α) : Prop :=
  ∀ s es, I s → I (p.runAt H es s).1

/-- **The lift, for an invariant of the store.** Every request disciplined and
keeping `I` alone: `I` holds of the store after every interleaving. -/
theorem lift_store (I : H.S → Prop) (w : World H n α) (hone : ∀ i, AtMostOne cls (w.progs i))
    (hk : ∀ i, AloneKeeps H I (w.progs i)) (h0 : I w.store) (sch : List (Fin n × H.E)) :
    I (run sch w).store :=
  lift (fun w' => I w'.store) w hone h0 (fun w' i es hi hI => by
    show I ((w'.progs i).runAt H es w'.store).1
    rw [hi]; exact hk i _ es hI) sch

end Serial

/-! ## The projection corollary -/

namespace Host

variable {σ : Sig.{u}} {c : σ.Op → Locus}

/-- **A host, seen through a part of its store**, under a finer classification
`cls`: the store is the part `L`; the environment's input is the host's input
together with the WHOLE store at that moment, so an operation `cls` calls
`env` — one on the rest of the store, or one that only reads `L` — is
answered from what the store was, as an adversary would choose. A `store`
operation runs on the recorded store with the part spliced in. -/
@[reducible, expose] def project (H : Host.{u, v} σ c) {A : Type v} (L : Part H.S A) (cls : σ.Op → Locus) :
    Host.{u, v} σ cls where
  S := A
  E := H.E × H.S
  answer o _ x := (H.step o x.1 x.2).1
  txn o _ x a := ((H.step o x.1 (L.set x.2 a)).1, L.get (H.step o x.1 (L.set x.2 a)).2)

end Host

namespace World

variable {σ : Sig.{u}} {c : σ.Op → Locus} {H : Host.{u, v} σ c} {n : Nat} {α : Type}

/-- A world, seen through a part of its store. -/
-- Exposed, pending a dependent's migration: it reasons about the scheduler by
-- reducing this body, and the migration will cite the equations stated here
-- (`view_store`, `view_progs`). Hide once that lands.
@[expose] def view {A : Type v} (L : Part H.S A) (cls : σ.Op → Locus) (w : World H n α) :
    World (H.project L cls) n α :=
  ⟨L.get w.store, w.progs⟩

/-- The view's two fields: what a proof cites in place of the body. -/
@[simp] theorem view_store {A : Type v} (L : Part H.S A) (cls : σ.Op → Locus) (w : World H n α) :
    (w.view L cls).store = L.get w.store := (rfl)

@[simp] theorem view_progs {A : Type v} (L : Part H.S A) (cls : σ.Op → Locus) (w : World H n α) :
    (w.view L cls).progs = w.progs := (rfl)

end World

namespace Serial

open Step

variable {σ : Sig.{u}} {c : σ.Op → Locus} {H : Host.{u, v} σ c} {n : Nat} {α : Type}

/-- **A schedule, with the store recorded at each event**: the inputs the
projected host is fed. -/
def trail : List (Fin n × H.E) → World H n α → List (Fin n × (H.E × H.S))
  | [], _ => []
  | x :: sch, w => (x.1, (x.2, w.store)) :: trail sch (w.step x)

/-- The trail forgets to the schedule. -/
theorem trail_forget : ∀ (sch : List (Fin n × H.E)) (w : World H n α),
    (trail sch w).map (fun x => (x.1, x.2.1)) = sch
  | [], _ => rfl
  | x :: sch, w => by simp only [trail, List.map_cons, trail_forget sch]

/-- **One step of one request, seen through the part**: when every operation
`cls` calls `env` keeps the part, a step of the host is a step of the
projected host fed the recorded store. -/
theorem stepAt_project {A : Type v} {L : Part H.S A} {cls : σ.Op → Locus} (hk : Keeps cls H L)
    (p : Step σ α) (e : H.E) (s : H.S) :
    p.stepAt (H.project L cls) ((e, s) : H.E × H.S) (L.get s) =
      (L.get (p.stepAt H e s).1, (p.stepAt H e s).2) := by
  cases p with
  | done a => rfl
  | ask o k =>
    cases hl : cls o with
    | env =>
      rw [stepAt_ask_env (H.project L cls) hl]
      show (L.get s, k (H.step o e s).1) = (L.get (H.step o e s).2, k (H.step o e s).1)
      rw [hk o hl e s]
    | store =>
      rw [stepAt_ask_store (H.project L cls) hl]
      simp only [Host.project, Step.stepAt, L.set_get]

theorem step_view {A : Type v} {L : Part H.S A} {cls : σ.Op → Locus} (hk : Keeps cls H L)
    (w : World H n α) (x : Fin n × H.E) :
    (w.view L cls).step (x.1, ((x.2, w.store) : H.E × H.S)) = (w.step x).view L cls := by
  obtain ⟨i, e⟩ := x
  show World.solo _ i [((e, w.store) : H.E × H.S)] = World.view L cls (w.solo i [e])
  show World.mk ((w.progs i).stepAt (H.project L cls) ((e, w.store) : H.E × H.S) (L.get w.store)).1
      (Serial.upd w.progs i
        ((w.progs i).stepAt (H.project L cls) ((e, w.store) : H.E × H.S) (L.get w.store)).2) =
    World.mk (L.get ((w.progs i).stepAt H e w.store).1) (Serial.upd w.progs i ((w.progs i).stepAt H e w.store).2)
  rw [stepAt_project hk]

/-- **The run, seen through the part, is the projected host's run** on the
trail. -/
theorem run_view {A : Type v} {L : Part H.S A} {cls : σ.Op → Locus} (hk : Keeps cls H L) :
    ∀ (sch : List (Fin n × H.E)) (w : World H n α),
      run (trail sch w) (w.view L cls) = (run sch w).view L cls
  | [], _ => rfl
  | x :: sch, w =>
      (congrArg (run (trail sch (w.step x))) (step_view hk w x)).trans (run_view hk sch (w.step x))

/-- **The projection corollary.** If every operation `cls` calls `env` leaves
the part `L` as it was (`Keeps`) — it may READ `L`; its answer is then the
adversary's — and every request performs at most one operation `cls` calls
`store`, then every schedule's run, seen through `L`, is a sequential run of
the projected host: the part of the store, and EVERY request's step (so every
response), equal those of running the requests one at a time in some order
`π`, each fed the inputs the schedule fed it together with what the whole
store was when it took them.

This is the form the earlier design asked for, with the side condition made
exact: not "the other transactions touch disjoint keys" — reading `L` is
allowed — but "they do not WRITE `L`". The naive global form is false
(`EffectsExample.Crossed.crossed_not_serializable`). -/
theorem serializable_projected {A : Type v} {L : Part H.S A} {cls : σ.Op → Locus}
    (hk : Keeps cls H L) (w : World H n α) (hone : ∀ i, AtMostOne cls (w.progs i))
    (sch : List (Fin n × H.E)) :
    ∃ π : List (Fin n), π.Perm (List.finRange n) ∧
      (run sch w).view L cls = serial π (trail sch w) (w.view L cls) := by
  obtain ⟨π, hp, he⟩ := serializable (w.view L cls) hone (trail sch w)
  exact ⟨π, hp, (run_view hk sch w).symm.trans he⟩

/-- **The lift, through a part.** The obligation is about the projected host:
one request alone, its environment answers — the rest of the store's
included — arbitrary. -/
theorem lift_projected {A : Type v} {L : Part H.S A} {cls : σ.Op → Locus} (hk : Keeps cls H L)
    (P : World (H.project L cls) n α → Prop) (w : World H n α)
    (hone : ∀ i, AtMostOne cls (w.progs i)) (h0 : P (w.view L cls))
    (hstep : SurvivesAlone P (w.view L cls)) (sch : List (Fin n × H.E)) :
    P ((run sch w).view L cls) := by
  rw [← run_view hk sch w]
  exact lift P (w.view L cls) hone h0 hstep (trail sch w)

/-! ## A shared model -/

/-- **A concurrent run against one shared model state is serializable on a
located part.** `M.host` steps each request against the one state (a
`Model`'s clock and entropy included); if the kind table is `Located` on `L`
and every request performs at most one operation of a `store` kind, then the
run seen through `L` is a sequential run of the projected host — the clock
readings, draws and peers' answers each request got become its environment
inputs. The form a web framework's model takes, with `L` the rows. -/
theorem model_serializable {M : Model σ} {loc : σ.Kind → Locus} {A : Type} {L : Part M.State A}
    (hl : Located loc M L) (w : World M.host n α)
    (hone : ∀ i, AtMostOne (Locus.ofKind σ loc) (w.progs i)) (sch : List (Fin n × Unit)) :
    ∃ π : List (Fin n), π.Perm (List.finRange n) ∧
      (run sch w).view L (Locus.ofKind σ loc) = serial π (trail sch w) (w.view L (Locus.ofKind σ loc)) :=
  serializable_projected hl w hone sch

end Serial

end Effects
