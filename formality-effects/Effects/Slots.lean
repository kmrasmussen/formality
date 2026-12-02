-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Boundary
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Boundary

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `Dead`, `SlotTable.StaleSafe`, `Slots.indexOnly`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Slots` — many programs in flight, and resuming one touches no other

A Worker instance serves many requests at once. Each is a `Step` suspended at
the boundary, waiting for its host operation; the host resumes whichever's
answer arrives first. An earlier experiment kept them in a C array indexed by
an integer. This module is that table, in Lean, with the property it exists for
stated and proved.

## Handles carry a generation

A slot is reused after its request finishes. In the experiment a freed slot was
tagged so that a stale id was refused — until the slot was handed out again,
at which point the stale id was valid **for the new occupant**: a late or
duplicated answer for request A would be fed to request B. Here a handle is an
index *and a generation*; freeing a slot bumps its generation, so a handle
from before the free names nothing, forever (`dead_alloc`, `dead_modify`,
`dead_free`, `get_of_dead`). `stale` is the `Formality.Spec`: its counter is
the earlier experiment's index-only table, which the property rejects.

TheoDD-comment-required: made unrepresentable — a `Handle` carries the
generation it was issued at, so the cross-request delivery the earlier
experiment's index-only slot ids admitted has no inhabitant once a slot is
freed; the
`stale` Spec pins it, with the index-only table as its rejected counter.

## What is proved

* **Isolation** — `get_modify_ne`, `get_alloc_ne`, `get_free_ne`: an operation
  on one handle leaves every other handle's view exactly as it was. For the
  boundary: `get_resume_ne` — resuming slot `i` never affects slot `j`.
* **Interleaving does not matter** — `get_runSchedule`: after any interleaving
  of resumes across slots, each slot holds what feeding it ITS answers, in
  order, would give — the other slots' answers do not appear. So 200
  requests in flight compute what 200 requests one at a time would.
* **Stale handles are dead** — above.

The free list is checked when used: a free index whose slot is occupied (which
the operations never produce) is skipped rather than overwritten, so no
theorem depends on an invariant about it.
-/

namespace Effects

universe u

/-- **A slot's name**: its index, and the generation it was issued at. -/
structure Handle where
  index : Nat
  gen : Nat
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- **A table of slots**: each cell its current generation and occupant, and
the indices free for reuse. -/
structure Slots (β : Type u) where
  cells : Array (Nat × Option β)
  freeList : List Nat

namespace Slots

variable {β : Type u}

/-- The empty table. -/
def empty : Slots β := ⟨#[], []⟩

/-- What a cell shows a handle of generation `gen`: its occupant, if `gen` is
the cell's current generation. -/
def view : Option (Nat × Option β) → Nat → Option β
  | some (g, x), gen => if g = gen then x else none
  | none, _ => none

/-- **What a handle names**: the occupant, if the handle's generation is the
slot's current one. -/
def get (t : Slots β) (h : Handle) : Option β := view t.cells[h.index]? h.gen

/-- The handles currently live, in index order. -/
def live (t : Slots β) : List Handle :=
  (t.cells.toList.zipIdx).filterMap fun ((g, x), i) => x.map fun _ => ⟨i, g⟩

/-- Append a fresh slot. -/
def push (t : Slots β) (rest : List Nat) (x : β) : Handle × Slots β :=
  (⟨t.cells.size, 0⟩, ⟨t.cells.push (0, some x), rest⟩)

/-- **Put `x` in a free slot**, reusing a freed one at its current generation,
or appending one. -/
def alloc (t : Slots β) (x : β) : Handle × Slots β :=
  match t.freeList with
  | [] => t.push [] x
  | i :: rest =>
    match t.cells[i]? with
    | some (g, none) => (⟨i, g⟩, ⟨t.cells.setIfInBounds i (g, some x), rest⟩)
    | _ => t.push rest x

/-- **Update the occupant `h` names**, if `h` is live; otherwise nothing. -/
def modify (t : Slots β) (h : Handle) (f : β → β) : Slots β :=
  match t.cells[h.index]? with
  | some (g, some x) =>
    if g = h.gen then { t with cells := t.cells.setIfInBounds h.index (g, some (f x)) } else t
  | _ => t

/-- **Free the slot `h` names**, if `h` is live: empty it and move it to the
next generation. Otherwise nothing. -/
def free (t : Slots β) (h : Handle) : Slots β :=
  match t.cells[h.index]? with
  | some (g, some _) =>
    if g = h.gen then ⟨t.cells.setIfInBounds h.index (g + 1, none), h.index :: t.freeList⟩ else t
  | _ => t

/-! ### Isolation -/

theorem get_empty (h : Handle) : (empty : Slots β).get h = none := by
  simp [get, empty, view]

private theorem setAt {cs : Array (Nat × Option β)} {i j : Nat} {c c' : Nat × Option β}
    (hc : cs[i]? = some c) : (cs.setIfInBounds i c')[j]? = if i = j then some c' else cs[j]? := by
  have : i < cs.size := (Array.getElem?_eq_some_iff.mp hc).1
  simp [Array.getElem?_setIfInBounds, this]

/-- A write at a present index changes what that index shows, nothing else. -/
private theorem view_set {cs : Array (Nat × Option β)} {i : Nat} {c c' : Nat × Option β}
    (hc : cs[i]? = some c) (h : Handle) :
    view (cs.setIfInBounds i c')[h.index]? h.gen
      = if i = h.index then view (some c') h.gen else view cs[h.index]? h.gen := by
  rw [setAt hc]; split <;> rfl

private theorem view_push (cs : Array (Nat × Option β)) (c : Nat × Option β) (h : Handle) :
    view (cs.push c)[h.index]? h.gen
      = if h.index = cs.size then view (some c) h.gen else view cs[h.index]? h.gen := by
  rw [Array.getElem?_push]; split <;> rfl

private theorem view_size (cs : Array (Nat × Option β)) (gen : Nat) : view cs[cs.size]? gen = none := by
  simp [view]

private theorem handle_ne {h : Handle} {i g : Nat} (hne : h ≠ ⟨i, g⟩) (hi : i = h.index) : g ≠ h.gen :=
  fun e => hne (by cases h; simp_all)

theorem get_alloc_self (t : Slots β) (x : β) : (t.alloc x).2.get (t.alloc x).1 = some x := by
  unfold alloc
  split
  · simp [push, get, view]
  · split
    · rename_i hc
      simp [get, setAt hc, view]
    · simp [push, get, view]

theorem get_alloc_ne (t : Slots β) (x : β) {h : Handle} (hne : h ≠ (t.alloc x).1) :
    (t.alloc x).2.get h = t.get h := by
  revert hne
  unfold alloc
  split
  · intro hne
    simp only [push, get, view_push]
    split
    · rename_i hi
      rw [hi, view_size]
      simp [view, handle_ne hne hi.symm]
    · rfl
  · split
    · rename_i i rest g hc
      intro hne
      simp only [get, view_set hc]
      split
      · rename_i hi
        rw [← hi, hc]
        simp [view, handle_ne hne hi]
      · rfl
    · intro hne
      simp only [push, get, view_push]
      split
      · rename_i hi
        rw [hi, view_size]
        simp [view, handle_ne hne hi.symm]
      · rfl

theorem get_modify_self (t : Slots β) (h : Handle) (f : β → β) :
    (t.modify h f).get h = (t.get h).map f := by
  unfold modify get
  split
  · rename_i g x hc
    split
    · rename_i hg
      simp only [view_set hc]
      simp [hc, view, hg]
    · rename_i hg
      simp [hc, view, hg]
  · rename_i hc
    cases e : t.cells[h.index]? with
    | none => rfl
    | some c =>
      obtain ⟨g, x⟩ := c
      cases x with
      | none => simp [view]
      | some x => exact absurd e (hc g x)

theorem get_modify_ne (t : Slots β) {h h' : Handle} (f : β → β) (hne : h' ≠ h) :
    (t.modify h f).get h' = t.get h' := by
  unfold modify
  split
  · rename_i g x hc
    split
    · rename_i hg
      simp only [get, view_set hc]
      split
      · rename_i hi
        rw [← hi, hc]
        simp [view, hg, handle_ne hne.symm hi.symm |>.symm]
      · rfl
    · rfl
  · rfl

theorem get_free_self (t : Slots β) (h : Handle) : (t.free h).get h = none := by
  unfold free get
  split
  · rename_i g x hc
    split
    · rename_i hg
      simp only [view_set hc]
      simp [view, hg]
    · rename_i hg
      simp [hc, view, hg]
  · rename_i hc
    cases e : t.cells[h.index]? with
    | none => rfl
    | some c =>
      obtain ⟨g, x⟩ := c
      cases x with
      | none => simp [view]
      | some x => exact absurd e (hc g x)

theorem get_free_ne (t : Slots β) {h h' : Handle} (hne : h' ≠ h) : (t.free h).get h' = t.get h' := by
  unfold free
  split
  · rename_i g x hc
    split
    · rename_i hg
      simp only [get, view_set hc]
      split
      · rename_i hi
        rw [← hi, hc]
        have : h.gen ≠ h'.gen := handle_ne (h := h') (i := h.index) (g := h.gen)
          (fun e => hne (by rw [e])) hi
        simp [view, hg, this]
      · rfl
    · rfl
  · rfl

/-! ### Stale handles are dead forever -/

/-- **`h` is dead in `t`**: its slot has moved past `h`'s generation. -/
@[expose] def Dead (t : Slots β) (h : Handle) : Prop :=
  ∃ g x, t.cells[h.index]? = some (g, x) ∧ h.gen < g

theorem get_of_dead {t : Slots β} {h : Handle} (hd : t.Dead h) : t.get h = none := by
  obtain ⟨g, x, hc, hlt⟩ := hd
  simp [get, hc, view, Nat.ne_of_gt hlt]

/-- **Freeing a live handle kills it.** -/
theorem dead_free {t : Slots β} {h : Handle} (hl : (t.get h).isSome) : (t.free h).Dead h := by
  unfold get at hl
  cases hc : t.cells[h.index]? with
  | none => simp [hc, view] at hl
  | some c =>
    obtain ⟨g, x⟩ := c
    rw [hc] at hl
    simp only [view] at hl
    split at hl
    · rename_i hg
      subst hg
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hl
      refine ⟨h.gen + 1, none, ?_, Nat.lt_succ_self _⟩
      simp [free, hc, setAt hc]
    · cases hl


/-- A generation-preserving or -raising write keeps a handle dead. -/
private theorem dead_set {cs : Array (Nat × Option β)} {i : Nat} {c c' : Nat × Option β}
    (hc : cs[i]? = some c) (hg : c.1 ≤ c'.1) {h : Handle}
    (hd : ∃ g x, cs[h.index]? = some (g, x) ∧ h.gen < g) :
    ∃ g x, (cs.setIfInBounds i c')[h.index]? = some (g, x) ∧ h.gen < g := by
  obtain ⟨g, x, hx, hlt⟩ := hd
  rw [setAt hc]
  split
  · rename_i hi
    subst hi
    rw [hc] at hx
    cases hx
    exact ⟨c'.1, c'.2, rfl, Nat.lt_of_lt_of_le hlt hg⟩
  · exact ⟨g, x, hx, hlt⟩

private theorem dead_push {cs : Array (Nat × Option β)} {c : Nat × Option β} {h : Handle}
    (hd : ∃ g x, cs[h.index]? = some (g, x) ∧ h.gen < g) :
    ∃ g x, (cs.push c)[h.index]? = some (g, x) ∧ h.gen < g := by
  obtain ⟨g, x, hx, hlt⟩ := hd
  have : h.index < cs.size := (Array.getElem?_eq_some_iff.mp hx).1
  exact ⟨g, x, by simp [Array.getElem?_push, Nat.ne_of_lt this, hx], hlt⟩

/-- An allocation never revives a dead handle. -/
theorem dead_alloc {t : Slots β} {h : Handle} (x : β) (hd : t.Dead h) : (t.alloc x).2.Dead h := by
  unfold alloc
  split
  · exact dead_push hd
  · split
    · rename_i hc
      unfold Dead
      exact dead_set hc (by exact Nat.le_refl _) hd
    · exact dead_push hd

/-- An update never revives a dead handle. -/
theorem dead_modify {t : Slots β} {h : Handle} (h' : Handle) (f : β → β) (hd : t.Dead h) :
    (t.modify h' f).Dead h := by
  unfold modify
  split
  · rename_i hc
    split
    · unfold Dead
      exact dead_set hc (by exact Nat.le_refl _) hd
    · exact hd
  · exact hd

/-- A free never revives a dead handle. -/
theorem dead_free' {t : Slots β} {h : Handle} (h' : Handle) (hd : t.Dead h) : (t.free h').Dead h := by
  unfold free
  split
  · rename_i hc
    split
    · unfold Dead
      exact dead_set hc (by exact Nat.le_succ _) hd
    · exact hd
  · exact hd

/-- **Once freed, a handle names nothing after a later allocation** — the
property the earlier experiment's index-only table did not have. With `dead_alloc`,
`dead_modify` and `dead_free'`, it names nothing after ANY later sequence of
operations. -/
theorem get_alloc_free {t : Slots β} {h : Handle} (hl : (t.get h).isSome) (x : β) :
    ((t.free h).alloc x).2.get h = none :=
  get_of_dead (dead_alloc x (dead_free hl))

/-! ### Interleaving -/

/-- Apply updates to slots, in order. -/
def runSchedule {γ : Type} (upd : γ → β → β) (t : Slots β) (sched : List (Handle × γ)) : Slots β :=
  sched.foldl (fun t (h, g) => t.modify h (upd g)) t

/-- The updates a schedule makes to one handle, in order. -/
def forHandle {γ : Type} (sched : List (Handle × γ)) (h : Handle) : List γ :=
  (sched.filter (fun e => e.1 = h)).map (·.2)

/-- **Interleaving does not matter**: after any schedule, a slot holds what
applying ITS updates, in order, gives; no other slot's update appears. -/
theorem get_runSchedule {γ : Type} (upd : γ → β → β) (t : Slots β) (sched : List (Handle × γ))
    (h : Handle) :
    (runSchedule upd t sched).get h = (t.get h).map fun x => (forHandle sched h).foldl (fun x g => upd g x) x := by
  induction sched generalizing t with
  | nil => simp [runSchedule, forHandle]
  | cons e rest ih =>
    obtain ⟨h₀, g₀⟩ := e
    simp only [runSchedule, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases he : h₀ = h
    · subst he
      rw [get_modify_self]
      cases t.get h₀ <;> simp [forHandle]
    · rw [get_modify_ne _ _ (Ne.symm he)]
      simp [forHandle, he]

end Slots

/-! ## Steps in slots: the boundary's table -/

/-- What a slot of the boundary holds: a step, or the fault it stopped at. -/
abbrev Run (σ : Sig.{u}) (α : Type) := Except Fault (Step σ α)

namespace Slots

variable {σ : Sig.{u}} [Sig.Wire σ] {α : Type}

/-- Feed answer bytes to a run; a faulted run stays faulted. -/
def feedRun (b : ByteArray) (r : Run σ α) : Run σ α := r.bind (·.feed b)

/-- **Start a program** in a fresh slot. -/
def start (t : Slots (Run σ α)) (s : Step σ α) : Handle × Slots (Run σ α) := t.alloc (.ok s)

/-- **Resume slot `h`** with the host's answer bytes. A dead or unknown handle
changes nothing. -/
def resume (t : Slots (Run σ α)) (h : Handle) (b : ByteArray) : Slots (Run σ α) :=
  t.modify h (feedRun b)

/-- **Resuming slot `i` never affects slot `j`.** -/
theorem get_resume_ne (t : Slots (Run σ α)) {h h' : Handle} (b : ByteArray) (hne : h' ≠ h) :
    (t.resume h b).get h' = t.get h' :=
  get_modify_ne t _ hne

/-- Resuming a slot feeds it. -/
theorem get_resume_self (t : Slots (Run σ α)) (h : Handle) (b : ByteArray) :
    (t.resume h b).get h = (t.get h).map (feedRun b) :=
  get_modify_self t h _

/-- **Any interleaving of answers across slots** leaves each slot where feeding
it its own answers, in order, leaves it. -/
theorem get_resumes (t : Slots (Run σ α)) (sched : List (Handle × ByteArray)) (h : Handle) :
    (runSchedule feedRun t sched).get h
      = (t.get h).map fun r => (forHandle sched h).foldl (fun r b => feedRun b r) r :=
  get_runSchedule feedRun t sched h

end Slots

/-! ## The `Spec`: a stale handle must not reach a slot's next occupant -/

/-- **A slot table, as an interface**: what a host does with one. -/
structure SlotTable (β : Type u) : Type (u + 1) where
  S : Type u
  H : Type
  empty : S
  alloc : S → β → H × S
  free : S → H → S
  get : S → H → Option β

/-- **Freed means gone**: after a live handle is freed, no later allocation
makes it name anything. -/
@[expose] def SlotTable.StaleSafe {β : Type u} (T : SlotTable β) : Prop :=
  ∀ (t : T.S) (h : T.H) (x : β), (T.get t h).isSome → T.get (T.alloc (T.free t h) x).2 h = none

/-- This module's table. -/
def Slots.table (β : Type u) : SlotTable β where
  S := Slots β
  H := Handle
  empty := .empty
  alloc := Slots.alloc
  free := Slots.free
  get := Slots.get

/-- **The earlier experiment's table**: a slot is named by its index alone.
Freeing empties it (so the freed id is refused — until the slot is reused). -/
@[expose] def Slots.indexOnly (β : Type u) : SlotTable β where
  S := Slots β
  H := Nat
  empty := .empty
  alloc t x := let (h, t') := t.alloc x; (h.index, t')
  free t i := match t.cells[i]? with
    | some (g, _) => Slots.free t ⟨i, g⟩
    | none => t
  get t i := match t.cells[i]? with
    | some (_, x) => x
    | none => none

/-- **`Formality.Spec`**: generations make a freed handle dead; the
index-only table hands the next request's slot to the old handle. -/
def Slots.stale {β : Type u} (x : β) : Formality.Spec (SlotTable β) where
  prop := SlotTable.StaleSafe
  impl := Slots.table β
  satisfies t h y hl := Slots.get_alloc_free hl y
  counter := Slots.indexOnly β
  rejects hs := by
    -- One request in slot 0; it finishes and is freed; the next request is
    -- given slot 0; the old id now names the new request.
    have h := hs (⟨#[(0, some x)], []⟩ : Slots β) (0 : Nat) x rfl
    change some x = none at h
    cases h

end Effects
