-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Tool

public section

/-!
# `EffectsExample.Tool` — two tools from two signatures, linked under their sum

The shape an agent loop links (`harness`, the linked-tools slice): a clock tool
over a one-operation signature and two note tools over another, as tools of
ONE signature, `clock.sig.sum notes.sig`. What this file checks, by building:

* the hints of a lifted tool are the ones it had alone (`decide`, through the
  reducible `Sig.sum`/`Classified.sum`);
* a set of tools' footprint is computed, and a set holding a writer is not
  read-only;
* the axioms of the package's tool theorems.
-/

namespace EffectsExample.Tool

open Effects

/-! ## A clock: one observation -/

inductive ClockOp where
  | nowMs

inductive ClockKind where
  | clock
  deriving DecidableEq

abbrev clockSig : Sig where
  Op := ClockOp
  Ret _ := Nat
  Kind := ClockKind
  kind _ := .clock
  kinds := [.clock]
  mem_kinds k := by cases k; decide

abbrev clock : Classified where
  sig := clockSig
  safety _ := .observe
  reachesOut _ := false
  name _ := "clock"

/-! ## Notes: a read and a write -/

inductive NotesOp where
  | get (key : String)
  | put (key value : String)

inductive NotesKind where
  | notesRead | notesWrite
  deriving DecidableEq

abbrev NotesOp.Ret : NotesOp → Type
  | .get _ => Option String
  | .put _ _ => Unit

abbrev notesSig : Sig where
  Op := NotesOp
  Ret := NotesOp.Ret
  Kind := NotesKind
  kind | .get _ => .notesRead | .put _ _ => .notesWrite
  kinds := [.notesRead, .notesWrite]
  mem_kinds k := by cases k <;> decide

abbrev notes : Classified where
  sig := notesSig
  safety | .notesRead => .observe | .notesWrite => .mutate
  reachesOut _ := false
  name | .notesRead => "notes.read" | .notesWrite => "notes.write"

/-- The linked signature. -/
abbrev linked : Classified := clock.sum notes

/-- No wire here: the input interface is a trivial class. -/
class NoApi (α : Type) where

instance : NoApi Unit := ⟨⟩
instance : NoApi String := ⟨⟩

/-! ## The tools -/

def labTime : Tool clockSig Unit NoApi String :=
  { In := Unit, name := "lab_time", description := some "the time, in ms"
    footprint := [.clock]
    body := fun _ _ => do
      let t ← Program.perform (σ := clockSig) (ε := [.clock]) .nowMs
      pure (toString t) }

def getNote : Tool notesSig Unit NoApi String :=
  { In := String, name := "get_note", description := none
    footprint := [.notesRead]
    body := fun k _ => do
      let v ← Program.perform (σ := notesSig) (ε := [.notesRead]) (.get k)
        (List.mem_singleton_self _)
      pure (v.getD "") }

def putNote : Tool notesSig Unit NoApi String :=
  { In := String, name := "put_note", description := none
    footprint := [.notesWrite]
    body := fun k _ => do
      Program.perform (σ := notesSig) (ε := [.notesWrite]) (.put k "x")
        (List.mem_singleton_self _)
      pure "ok" }

/-- The three, as tools of the linked signature. -/
def linkedTools : List (Tool linked.sig Unit NoApi String) :=
  [labTime.inl, getNote.inr, putNote.inr]

/-! ## What the types decide -/

/-- `lab_time` is read-only alone, and still is next to the notes. -/
example : (labTime.inl (τ := notesSig)).hints (C := linked) = { readOnly := true, openWorld := false } := by
  decide

/-- `put_note` writes, alone and linked: the right summand's classification
came through the sum. -/
example : (putNote.inr (σ := clockSig)).hints (C := linked) = { readOnly := false, openWorld := false } := by
  decide

/-- The set's footprint is computed; with a writer in it, it is not read-only. -/
example : (Footprint.hints linked (Tool.footprintOf linkedTools)).readOnly = false := by
  decide

/-- Without the writer, it is. -/
example : (Footprint.hints linked (Tool.footprintOf [labTime.inl, getNote.inr])).readOnly = true := by
  decide

/-! ## Axioms -/

/-- info: 'Effects.Tool.readOnly_invisible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Effects.Tool.readOnly_invisible

/-- info: 'Effects.Tool.hints_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Effects.Tool.hints_inl

/-- info: 'Effects.Tool.hints_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Effects.Tool.hints_inr

/-- info: 'Effects.WellClassified.sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Effects.WellClassified.sum

/-- info: 'Effects.Program.trace_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Effects.Program.trace_inl

/-- info: 'Effects.Program.run_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Effects.Program.run_inl

/-- info: 'Effects.Tool.subsumes_footprintOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Effects.Tool.subsumes_footprintOf

/-- info: 'Effects.Tool.footprintOf_least' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Effects.Tool.footprintOf_least

end EffectsExample.Tool
