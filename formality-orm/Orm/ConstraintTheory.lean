-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.ConstraintTheory — what the constraint half of the boot gate provably does.

The drift check READS the catalogue in `IO` and DECIDES purely
(`Orm.checkIndexes`, `Orm.checkForeignKeys`). These theorems are about the pure
half, quantified over every table and every catalogue the database could
report. That the `PRAGMA`s report what is on disk is SQLite's behaviour —
measured in `research/txn-probe.out` M6, not proved.
-/
public import Orm.Drift.Portable
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm.ConstraintTheory

open Orm Formality

/-- An index-drift checker: a declared table and the physical indexes, to
findings. -/
abbrev IndexChecker := Table → List PhysicalIndex → List Drift

/-- **The property**: if a table declares a UNIQUE index and the database has
no index of that name, the checker reports something FATAL — so the server does
not start against a database that would accept the duplicates the code relies
on it to refuse. -/
def RefusesMissingUnique (check : IndexChecker) : Prop :=
  ∀ (t : Table) (ps : List PhysicalIndex) (ix : Index),
    ix ∈ t.indexes → ix.unique = true → (∀ p ∈ ps, p.name ≠ ix.name) →
      ∃ d ∈ check t ps, d.isFatal = true

theorem checkIndexes_refuses_missing_unique : RefusesMissingUnique checkIndexes := by
  intro t ps ix hmem huniq habsent
  refine ⟨.missingUnique t.name ix.name ix.columns, ?_, rfl⟩
  have hnone : ps.find? (·.name == ix.name) = none := by
    rw [List.find?_eq_none]
    intro p hp
    simpa using habsent p hp
  unfold checkIndexes
  apply List.mem_append_left
  rw [List.mem_flatMap]
  exact ⟨ix, hmem, by simp [hnone, huniq]⟩

/-- **The plausible wrong checker is the one this file replaced**: the boot
gate as it was until 2026-10-11, which compared columns and nothing else — so
its constraint findings were always empty. Every database passed it with its
UNIQUE indexes missing. -/
def columnsOnly : IndexChecker := fun _ _ => []

/-- A table declaring one UNIQUE index, against an empty catalogue. -/
def witness : Table :=
  { name := "conversations"
    columns := [{ name := "listing_id", type := .int }, { name := "tenant_id", type := .int }]
    indexes := [{ name := "conversations_pair", columns := ["listing_id", "tenant_id"],
                  unique := true }] }

def refusesMissingUniqueSpec : Spec IndexChecker where
  prop := RefusesMissingUnique
  impl := checkIndexes
  satisfies := checkIndexes_refuses_missing_unique
  counter := columnsOnly
  rejects := by
    intro h
    obtain ⟨d, hd, _⟩ := h witness [] witness.indexes.head! (by decide) rfl (by simp)
    simp [columnsOnly] at hd

/-- The converse direction, which `extraUnique` exists for: a physical UNIQUE
index the declaration does not name is fatal too. -/
theorem checkIndexes_refuses_extra_unique (t : Table) (ps : List PhysicalIndex)
    (p : PhysicalIndex) (hp : p ∈ ps) (hu : p.unique = true) (hpk : p.origin ≠ "pk")
    (hn : ∀ ix ∈ t.indexes, ix.name ≠ p.name) :
    ∃ d ∈ checkIndexes t ps, d.isFatal = true := by
  refine ⟨.extraUnique t.name p.name p.columns, ?_, rfl⟩
  unfold checkIndexes
  apply List.mem_append_right
  rw [List.mem_filterMap]
  refine ⟨p, hp, ?_⟩
  simp [hpk, hu]
  exact hn

/-- A declared foreign key that no physical one implements is fatal. -/
theorem checkForeignKeys_refuses_missing (t : Table) (ps : List PhysicalForeignKey)
    (fk : ForeignKey) (hmem : fk ∈ t.foreignKeys) (habsent : ∀ p ∈ ps, p.implements fk = false) :
    ∃ d ∈ checkForeignKeys t ps, d.isFatal = true := by
  refine ⟨.missingForeignKey t.name fk, ?_, rfl⟩
  unfold checkForeignKeys
  apply List.mem_append_left
  rw [List.mem_filterMap]
  refine ⟨fk, hmem, ?_⟩
  have : ps.any (·.implements fk) = false := by
    rw [List.any_eq_false]; intro p hp; simp [habsent p hp]
  simp [this]

/-! ## An undeclared column — the 2026-09-19 rule, as a theorem

`classifyExtra` used to be inline in `checkTable`'s `IO`, covered only by the
`driftwrite` executable. Factored out so the rule is stated where it is
decided, as a theorem. -/

/-- How a column the declaration does not name is classified. -/
abbrev ExtraChecker := String → PhysicalColumn → Drift

/-- **The property**: an undeclared column is fatal exactly when an `INSERT`
that omits it cannot succeed. Both directions: refusing an omittable one would
refuse every database a newer release added a nullable column to — the case a
rollback of a migration produces. -/
def FatalIffUnwritable (c : ExtraChecker) : Prop :=
  ∀ t p, (c t p).isFatal = !p.omittable

theorem classifyExtra_fatal_iff : FatalIffUnwritable classifyExtra := by
  intro t p
  unfold classifyExtra
  cases h : p.omittable <;> rfl

/-- **The plausible wrong checker is the one this rule replaced**: every extra
column informational, "a column the declaration ignores cannot corrupt a
decode" — true of reads, false of writes. -/
def readsOnly : ExtraChecker := fun t p => .extraColumn t p.name

/-- The column of the measured defect: `b NOT NULL`, no DEFAULT. -/
def unwritable : PhysicalColumn :=
  { name := "b", declType := "INTEGER", notNull := true, primaryKey := false, dflt := none }

def extraColumnSpec : Spec ExtraChecker where
  prop := FatalIffUnwritable
  impl := classifyExtra
  satisfies := classifyExtra_fatal_iff
  counter := readsOnly
  rejects := fun h => by
    have := h "t" unwritable
    simp [readsOnly, unwritable, PhysicalColumn.omittable, PhysicalColumn.hasDefault, Drift.isFatal] at this

/-! ## DEFAULT clauses — the 2026-11-10 rule, as a theorem

A table rebuild that forgot its DEFAULTs left a NOT NULL column without the
DEFAULT its `addColumn` gave it, and every `INSERT` omitting the column failed.
The boot gate did not compare DEFAULTs at all, so it passed that database. -/

/-- How a table's declared columns' DEFAULTs are compared with the expected ones. -/
abbrev DefaultChecker := String → ColumnDefaults → List Column → List PhysicalColumn → List Drift

/-- **The property**: a declared column the caller expects to carry a DEFAULT,
which the database has without one, is reported fatally. -/
def RefusesLostDefault (f : DefaultChecker) : Prop :=
  ∀ t ds cs ps (c : Column) (p : PhysicalColumn) (e : String),
    c ∈ cs → ps.find? (·.name == c.name) = some p → ds.lookup c.name = some e → p.dflt = none →
    ∃ d ∈ f t ds cs ps, d.isFatal = true

theorem checkDefaults_refuses_lost : RefusesLostDefault checkDefaults := by
  intro t ds cs ps c p e hc hp he hd
  refine ⟨.missingDefault t c.name e, ?_, rfl⟩
  simp only [checkDefaults, List.mem_filterMap]
  exact ⟨c, hc, by simp [hp, he, hd]⟩

/-- **The plausible wrong checker is the gate before 2026-11-10**: DEFAULTs not
compared — `Drift`'s header listed them among what it does not catch. -/
def ignoresDefaults : DefaultChecker := fun _ _ _ _ => []

/-- The measured shape: `n INTEGER NOT NULL`, its `DEFAULT 0` lost by a rebuild. -/
def lostDefault : PhysicalColumn :=
  { name := "n", declType := "INTEGER", notNull := true, primaryKey := false, dflt := none }

/-- TheoDD-comment-required: regression theorem added — `checkDefaults_refuses_lost`
(this `Spec`, counter: DEFAULTs not compared), and it fails under mutation O1
(`checkDefaults` returning `[]`) (checked). -/
def defaultsSpec : Spec DefaultChecker where
  prop := RefusesLostDefault
  impl := checkDefaults
  satisfies := checkDefaults_refuses_lost
  counter := ignoresDefaults
  rejects := fun h => by
    obtain ⟨d, hd, _⟩ := h "t" [("n", "0")] [{ name := "n", type := .int }] [lostDefault]
      { name := "n", type := .int } lostDefault "0" (by simp) (by simp [lostDefault]) (by simp) rfl
    simp [ignoresDefaults] at hd

end Orm.ConstraintTheory

/-! ## Axiom audit — expected: `propext`, `Quot.sound` at most; never `sorryAx`.

Checked by an axiom audit that reads every body at the private level.
The `#print axioms` lines that stood here were removed when this file became a
`module`: inside a module `#print axioms` rests on Lean's exported
axiom summary for imported declarations, and no verdict may. -/
