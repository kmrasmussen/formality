-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
Orm.Theory — the provable claims.

Kasper's question: "is any property here actually provable?"

WHAT IS PROVABLE (and proved below, no `sorry`):

  1. THE DECODER READS WHAT THE SELECT PROJECTS. This is the package's headline
     claim, and it is now stated about the REAL decoder. `readRowFrom` is proved
     equal to a generic decoder driven by an explicit, pure read plan
     (`readRowFrom_eq_planned`), and that plan is proved to name exactly the
     columns the SELECT projects, in order (`select_names_eq_decoded_columns`).
     They compose into `select_projection_is_what_decoder_reads`.

  2. Every projected column really belongs to the table.

  3. A SELECT binds exactly as many parameters as its SQL has placeholders.

WHAT IS NOT PROVABLE HERE (and why): that SQLite returns values of the declared
types. `readValue` calls `stmt.columnInt64` etc., which are `IO` primitives
implemented in C. Their behaviour is an axiom of the FFI, outside Lean's logic.
SQLite also applies its own type affinity and will happily return a TEXT value
from a column declared INTEGER. So the layer's guarantee is *internal
consistency*, not *soundness against the actual database file*. `Orm.Drift`'s
boot check is what narrows that gap; closer than that, the layer cannot go.

WHAT THIS FILE USED TO CLAIM, because the failure is instructive.

The original `select_names_eq_decoded_columns` compared `Select.projectedNames`
with `Select.decodedNames` — two definitions with BYTE-IDENTICAL bodies
(`s.columns.map (·.name)`). The theorem was therefore `rfl` on `x = x`. Its
docstring argued the `rfl` "is the entire point, not a weakness", which is true
of the SHAPE — both do derive from one column list — but the theorem never
mentioned the decoder at all. `readRowFrom` appeared exactly once in the file,
inside a docstring. A theorem that does not mention the decoder cannot witness
that the decoder follows the projection, so the package's advertised guarantee
rested on a statement that excluded nothing.

The fix is not a better proof of the same statement; it is a different
statement. `decodedNames` is now DEFINED FROM THE DECODER'S OWN RECURSION
(`Orm.readPlan`, which `readRowFrom` is proved equal to), so the two sides are
no longer the same expression and the proof is no longer `rfl`.
`decoder_agreement_spec` bundles the property with a plausible wrong decoder it
provably rejects.
-/
public import Orm.Write
public import Orm.ReadPlan
public import Spec
import Std.Data.DTreeMap.Internal.Operations
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

namespace Orm

open Formality

/-! ## Relating the real decoder to a pure read plan

`readRowFrom` is `IO`-valued, so nothing about the VALUES it produces is
provable — those come from the FFI. What is provable is its ACCESS PATTERN:
which column index it asks for, with which column's reader, in what order.

`Orm.readPlan` is that access pattern as a pure value (`Orm.ReadPlan`). The
load-bearing theorem — the real decoder is not merely *described* by the plan,
it is *equal to* the plan-driven decoder, `readRowFrom_eq_planned` — mentions a
leansqlite `Stmt`, so it is formality-orm-sqlite's (`OrmSqlite.Theory`).
Everything below reasons about the plan; that theorem is what makes it a
statement about `readRowFrom` itself. -/

/-- The columns a read plan names are the columns it was built from. -/
theorem planColumns_readPlan (i : Int32) (cs : List Column) :
    planColumns (readPlan i cs) = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => simp [readPlan, planColumns] at *; exact ih (i+1)

/-! ## The core agreement theorem -/

/-- The column names a SELECT mentions, in the order it mentions them.
This is what `Select.toSql` renders into the SELECT list. -/
def Select.projectedNames {t : Table} (s : Select t) : List String :=
  s.columns.map (·.name)

/--
The column names the DECODER will read, in the order it reads them.

Note what this is NOT: it is not a second copy of `projectedNames`. It is
computed from `Orm.readPlan`, the decoder's OWN recursion — the very thing
`readRowFrom_eq_planned` proves `readRowFrom` equal to. So the two sides of the
agreement theorem below are genuinely different expressions, reached by
different routes, and their equality has content.
-/
def Select.decodedNames {t : Table} (s : Select t) : List String :=
  planNames (readPlan 0 s.columns)

/-- A read plan names exactly the columns it walks, in order. The bridge between
the decoder's recursion and a plain list of names. -/
theorem planNames_readPlan (i : Int32) (cs : List Column) :
    planNames (readPlan i cs) = cs.map (·.name) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
      simp only [readPlan, planNames, List.map_cons, List.cons.injEq, true_and]
      exact ih (i+1)

/--
**The agreement theorem.** What the SELECT names and what the decoder reads are
the same list, in the same order.

Unlike the version this replaces, the proof is NOT `rfl`: the right-hand side
goes through `readPlan`, the decoder's own recursion, and reducing it to the
left-hand side is the inductive content of `planNames_readPlan`.

Combined with `readRowFrom_eq_planned` — which says the real `readRowFrom` IS
that plan — this is the formal content of "the SQL text and the row decoder
cannot disagree".
-/
theorem select_names_eq_decoded_columns {t : Table} (s : Select t) :
    s.projectedNames = s.decodedNames := by
  simp only [Select.projectedNames, Select.decodedNames, planNames_readPlan]

/--
**The headline guarantee, stated in one theorem.**

The names in the generated SELECT list are exactly the names of the columns the
decoder reads, in order — where "the columns the decoder reads" means the plan
that `readRowFrom` is provably equal to, not a restatement of the projection.
-/
theorem select_projection_is_what_decoder_reads {t : Table} (s : Select t) :
    s.columns.map (·.name) = planNames (readPlan 0 s.columns) :=
  (planNames_readPlan 0 s.columns).symm

/--
**VACUOUS — do not cite this as a guarantee.** An instance of `List.length_map`:
it holds for `s.columns.map f` for any `f` whatsoever, so it says nothing about
names, nor about the decoder. `s.columns.map (fun _ => "OOPS")` satisfies it
identically. Kept as a convenience lemma about lengths and nothing more; see the
audit note at the bottom of this file. The real arity fact is
`select_plan_length`, whose right-hand side comes from the decoder's recursion.
-/
theorem select_arity {t : Table} (s : Select t) :
    s.projectedNames.length = s.columns.length := by
  simp [Select.projectedNames]

/-- The decoder's plan has exactly one step per projected column — so there is
no off-by-one between the SELECT list and the read loop. -/
theorem select_plan_length {t : Table} (s : Select t) :
    (readPlan 0 s.columns).length = s.columns.length := by
  suffices h : forall (i : Int32) (cs : List Column),
      (readPlan i cs).length = cs.length from h 0 s.columns
  intro i cs
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
      simp only [readPlan, List.length_cons]
      exact congrArg (·+1) (ih (i+1))

/-! ## The agreement property, with evidence that it has teeth

`select_names_eq_decoded_columns` is now a real theorem rather than `rfl`, but a
true theorem can still constrain nothing. `Formality.Spec` forces the question
by demanding a *rejected* implementation alongside the real one.

The property is phrased over PLANNERS — the thing that decides which columns a
decoder reads and in what order, given the table and the projection — because
that is the implementation choice a refactor actually gets wrong. -/

/-- A planner decides which `(index, column)` pairs a decoder reads, given the
table being queried and the columns the SELECT projects. -/
abbrev Planner := Table -> List Column -> List (Int32 × Column)

/-- The property: a decoder reads exactly the columns the SELECT projects, in
exactly the order the SELECT projects them. -/
def ReadsProjectionInOrder (pl : Planner) : Prop :=
  forall (t : Table) (cs : List Column), planNames (pl t cs) = cs.map (·.name)

/-- The real planner: ignore the table, walk the projection left to right.
This is `Orm.readPlan`, which `readRowFrom_eq_planned` proves the decoder uses. -/
def projectionPlanner : Planner := fun _ cs => readPlan 0 cs

/--
**The plausible wrong planner** — the refactor someone actually makes.

"The row comes back in the table's column order, surely" — so it walks the
TABLE's declared columns, keeping the projected ones. For a projection that
happens to be in declaration order this is indistinguishable from the real
thing, which is exactly why such a bug survives review and ships. Reorder the
SELECT list and every value lands in the wrong field, silently, because the
types still line up whenever two projected columns share a type.
-/
def declarationOrderPlanner : Planner := fun t cs =>
  readPlan 0 (t.columns.filter (fun c => cs.contains c))

theorem projectionPlanner_ok : ReadsProjectionInOrder projectionPlanner := by
  intro _ cs
  exact planNames_readPlan 0 cs

/-! Witnesses for the counterexample: a two-column table, projected in the
REVERSE of declaration order — the case that separates the two planners. -/

private def specColA : Column := Column.mk "a" .int false false
private def specColB : Column := Column.mk "b" .text false false
private def specTable : Table := { name := "t", columns := [specColA, specColB] }

theorem declarationOrderPlanner_rejected :
    ¬ ReadsProjectionInOrder declarationOrderPlanner := by
  intro h
  -- Project [b, a]. The declaration-order planner reads [a, b] instead.
  have := h specTable [specColB, specColA]
  simp [declarationOrderPlanner, planNames, readPlan, specTable,
        specColA, specColB] at this

/--
The agreement property together with evidence that it rules something out.

The `counter` field is the point: `declarationOrderPlanner` is a decoder a
person would really write, and the property provably rejects it. That is what
distinguishes this from the `rfl`-on-`x = x` theorem it replaces, which could
not reject anything at all.
-/
def decoder_agreement_spec : Spec Planner where
  prop := ReadsProjectionInOrder
  impl := projectionPlanner
  satisfies := projectionPlanner_ok
  counter := declarationOrderPlanner
  rejects := declarationOrderPlanner_rejected

/-! ## Every projected column really belongs to the table

A `Select` is built from `ColRef t` values, each carrying a membership proof.
So a SELECT can never mention a column the table does not have — proved here
rather than assumed. -/

/-- Every column a SELECT projects is a column of the table. -/
theorem select_columns_mem_table {t : Table} (s : Select t) :
    ∀ c ∈ s.columns, c ∈ t.columns := by
  intro c hc
  -- `s.columns` is `s.project.map (·.col)`, so `c` is `r.col` for some
  -- `r : ColRef t` in the projection — and `r.mem` is exactly the proof wanted.
  simp only [Select.columns, List.mem_map] at hc
  match hc with
  | ⟨r, _, hr⟩ => exact hr ▸ r.mem

/-- The same for INSERT: you cannot write to a column the table lacks. -/
theorem insert_columns_mem_table {t : Table} (i : Insert t) :
    ∀ c ∈ i.target.map (·.col), c ∈ t.columns := by
  intro c hc
  simp only [List.mem_map] at hc
  match hc with
  | ⟨r, _, hr⟩ => exact hr ▸ r.mem

/-- The decoder only ever reads columns that belong to the table. Composes the
two facts above: the plan reads exactly the projection, and the projection is
drawn from the table's columns. Stated about `planColumns (readPlan ..)` — the
decoder's own access pattern — rather than about the projection again. -/
theorem decoder_reads_only_table_columns {t : Table} (s : Select t) :
    ∀ c ∈ planColumns (readPlan 0 s.columns), c ∈ t.columns := by
  intro c hc
  rw [planColumns_readPlan] at hc
  exact select_columns_mem_table s c hc

/-! ## Parameter/placeholder agreement

A subtler failure the untyped layer allowed: binding a different NUMBER of
parameters than the SQL has `?n` placeholders. Here both come from the same
`Cond`, so they match. We prove it for conditions: the number of parameters a
condition binds equals the number of placeholders it emits.
-/

/-- `Cond.toSqlFrom` advances the placeholder counter by exactly the number of
parameters `Cond.params` produces.

**Scope, precisely.** This constrains the COUNTER (`.2`), never the rendered
text (`.1`). A renderer emitting `?999` for every placeholder while advancing
the counter correctly satisfies it exactly as the real one does — checked by
writing that renderer. So it rules out binding the wrong NUMBER of parameters,
not numbering them wrongly. See the audit note at the bottom of this file. -/
theorem cond_params_eq_placeholders {t : Table} (c : Cond t) (start : Nat) :
    (c.toSqlFrom start).2 = start + c.params.size := by
  induction c generalizing start with
  | eq _ _ => simp [Cond.toSqlFrom, Cond.params]
  | lt _ _ => simp [Cond.toSqlFrom, Cond.params]
  | gt _ _ => simp [Cond.toSqlFrom, Cond.params]
  | and a b iha ihb =>
      simp only [Cond.toSqlFrom, Cond.params, Array.size_append]
      rw [ihb, iha]
      omega
  | or a b iha ihb =>
      simp only [Cond.toSqlFrom, Cond.params, Array.size_append]
      rw [ihb, iha]
      omega

/--
**A SELECT binds exactly as many parameters as its WHERE clause has
placeholders.** Placeholders are numbered from 1, so after rendering, the next
free number is `1 + params.size`.

Inherits the scope limit of `cond_params_eq_placeholders`: this is a fact about
the placeholder COUNTER, so it rules out a count mismatch but not a numbering
mistake in the emitted SQL. See the audit note at the bottom of this file.
-/
theorem select_params_match_placeholders {t : Table} (s : Select t) :
    match s.where? with
    | none => s.params.size = 0
    | some c => (c.toSqlFrom 1).2 = 1 + s.params.size := by
  match h : s.where? with
  | none => simp [Select.params, h]
  | some c => simp only [Select.params, h]; exact cond_params_eq_placeholders c 1


/-! ## Audit: theorems in this file that constrain LESS than they appear to

Written down rather than quietly fixed, because a limitation nobody records is
one the next reader will assume away. Each entry below was established by
exhibiting an implementation the property FAILS to reject — the same test
`Formality.Spec` builds in.

**`select_arity` is vacuous.** It states

    (s.columns.map (·.name)).length = s.columns.length

which is an instance of `List.length_map`: it holds for `map f` for ANY `f`, so
it says nothing about names, about the SELECT, or about the decoder. A
`projectedNames` defined as `s.columns.map (fun _ => "OOPS")` satisfies it
identically (checked). It is retained only as a convenience lemma about lengths,
and must not be cited as evidence that the projection is correct.
`select_plan_length` is the load-bearing arity fact, because its right-hand side
comes from the decoder's own recursion rather than from a `map` over the same
list.

**`cond_params_eq_placeholders` constrains the COUNTER, not the SQL TEXT.** It
relates `(c.toSqlFrom start).2` to `c.params.size` and never mentions `.1`, the
rendered string. A renderer that emits `?999` for every placeholder while
advancing the counter correctly satisfies it exactly as the real one does
(checked, by writing that renderer and reproving the theorem of it verbatim).
So it rules out "bound a different NUMBER of parameters than there are
placeholders" — which is real, and is what its docstring claims — but NOT
"numbered the placeholders wrongly", which is the more likely bug and would
bind every value to the wrong slot.

Closing that second gap needs a statement about the emitted text: that the
multiset of `?n` occurrences in `(c.toSqlFrom start).1` is exactly
`{start, ..., start + c.params.size - 1}`, each once, in left-to-right order.
That is provable in principle — it is a pure string-building function — but
needs a parser for `?n` out of the rendered SQL, which is a `formality-parse`
job rather than an ORM one, and is NOT attempted here. Stated as an obstacle
rather than left as a silent gap.
-/

end Orm
