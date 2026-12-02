-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Statement
public import Orm.Txn
import Std.Data.DTreeMap.Internal.Operations
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.Rows` — a reference semantics for Orm's WRITE statements

`Txn.trace` says WHICH statements a transaction issues. It does not say what
they DO. Every refinement proof above this layer ("the database writes what the
model writes") needs that second half, and until now it was nowhere: an INSERT
statement was a syntactic object whose meaning was "whatever SQLite does".

This module gives the write statements a meaning over a plain row image of the
database — table name ↦ rows, a row being column name ↦ `Param`:

| statement | meaning on `Rows` |
|---|---|
| `insert`, `insertReturning` | append the row the INSERT binds |
| `insertUnlessConflict` | append it unless a row agrees on every column of the UNIQUE index |
| `update` | rewrite the assigned columns of every row the WHERE holds of |
| `delete` | drop every row the WHERE holds of |
| `select` | nothing |

It is a SPECIFICATION, not an emulator. What it does not model, stated so a
proof resting on it says so:

* **Generated columns.** A row holds exactly the columns the INSERT names; an
  omitted `INTEGER PRIMARY KEY` gets a rowid from SQLite and no value here.
* **Constraints.** NOT NULL, UNIQUE and PRIMARY KEY violations make SQLite
  reject a statement; here every write succeeds. A binding whose model admits
  a write SQLite would reject is not caught by a proof over `Rows` — only by
  the differential test running both.
* **Comparison across storage classes and with NULL.** `Param.cmp` compares
  only like with like (Orm's typed `Cond` cannot build anything else) and NULL
  with nothing, so a WHERE over NULL never holds — SQL's three-valued `unknown`.

"SQLite executes a write statement as `Statement.exec` says" is the assumption
a binding's refinement rests on. It is FFI — stated, not provable — and checked
by running both: an authorization layer's differential suite compares SQLite's
tables after each plan with the image this semantics predicts.

## SELECT: soundness of an answer, not the answer

A SELECT gets half a meaning here (`Select.SoundAnswer`, `Rows.AnswersSoundly`):
**every row it returns is the projection of a row of its table that its WHERE
holds of.** That is the half a *confidentiality* property needs — "an inbox
holds only the caller's messages" is a statement about what may come back, and
returning nothing is confidential. It needs no decoding: the returned typed row
is *encoded* (`Select.image`, by `paramsOfRow`, the very function an INSERT of
those values binds through) and compared with the stored one, so no
`Param`-to-`Int64` direction is involved.

What it leaves out, and so what no theorem resting on soundness alone can
claim: completeness (every matching row IS returned). That half is
`Orm.Answers` (`Select.ExactAnswer`, `Rows.AnswersExactly`), stated in the same
encoding direction, so it needs no decode and no range bound; ORDER BY is
modelled by neither.

"SQLite returns only rows its WHERE holds of" is, like the write half, an FFI
assumption — stated as the hypothesis `Rows.AnswersSoundly db ans` of each
theorem that uses it, never as an axiom.
-/

namespace Orm

/-- A row, as the reference semantics sees it: column name ↦ value. -/
abbrev Row := List (String × Param)

/-- A database image: table name ↦ its rows, in insertion order. -/
abbrev Rows := List (String × List Row)

/-- Compare like with like. `none` for NULL and for mixed storage classes. -/
def Param.cmp : Param → Param → Option Ordering
  | .int a, .int b => some (compare a b)
  | .text a, .text b => some (compare a b)
  | .float a, .float b =>
    if a < b then some .lt else if a == b then some .eq else if b < a then some .gt else none
  | _, _ => none

/-- A column's value in a row. -/
def Row.get? (r : Row) (c : String) : Option Param := (r.find? (·.1 == c)).map (·.2)

/-- Set a column's value (a column the row does not hold stays absent). -/
def Row.set (r : Row) (c : String) (p : Param) : Row :=
  r.map fun e => if e.1 == c then (e.1, p) else e

/-- `col ⋈ value` holds of a row: the row holds the column and it compares `o`. -/
def Row.compares (r : Row) (c : String) (p : Param) (o : Ordering) : Bool :=
  (r.get? c).bind (·.cmp p) == some o

/-- Whether a WHERE clause holds of a row. -/
def Cond.holds {t : Table} (r : Row) : Cond t → Bool
  | .eq c v => r.compares c.col.name (Param.ofType c.col.type v) .eq
  | .lt c v => r.compares c.col.name (Param.ofType c.col.type v) .lt
  | .gt c v => r.compares c.col.name (Param.ofType c.col.type v) .gt
  | .and a b => a.holds r && b.holds r
  | .or a b => a.holds r || b.holds r

/-- The row an INSERT binds: its target columns' names, paired with the very
parameters `Insert.params` binds (so the SQL and this row cannot disagree). -/
def Insert.row {t : Table} (i : Insert t) : Row :=
  ((colsOf i.target).map (·.name)).zip i.params.toList

/-- The value an assignment binds — `Update.params`' own function. -/
def Assign.param {t : Table} (a : Assign t) : Param := paramsOfRow.paramOfColumn a.col.col a.value

/-- Apply an UPDATE's assignments to one row. -/
def Update.applyTo {t : Table} (u : Update t) (r : Row) : Row :=
  u.set.foldl (fun r a => r.set a.col.col.name a.param) r

/-- Change table `n`'s rows. A table the image does not hold is ADDED, so a
write to a table nobody mapped is visible, never silently dropped. -/
def Rows.modify (db : Rows) (n : String) (f : List Row → List Row) : Rows :=
  if db.any (·.1 == n) then db.map (fun e => if e.1 == n then (e.1, f e.2) else e)
  else db ++ [(n, f [])]

/-- Does `r` agree with `r'` on every one of `cs`? (UNIQUE conflict.) -/
def Row.agreesOn (r r' : Row) (cs : List String) : Bool :=
  cs.all fun c => match r.get? c, r'.get? c with
    | some p, some q => p.cmp q == some .eq
    | _, _ => false

/-- **What a statement does to the rows.** -/
def Statement.exec (db : Rows) : Statement → Rows
  | .select _ => db
  | .insert (t := t) i => db.modify t.name (· ++ [i.row])
  | .insertReturning (t := t) i _ => db.modify t.name (· ++ [i.row])
  | .insertUnlessConflict (t := t) i u _ => db.modify t.name fun rs =>
      if rs.any (fun r => r.agreesOn i.row u.index.columns) then rs else rs ++ [i.row]
  | .update (t := t) u => db.modify t.name (·.map fun r => if u.where?.all (·.holds r) then u.applyTo r else r)
  | .delete (t := t) d => db.modify t.name (·.filter fun r => !(d.where?.all (·.holds r)))

/-- Run statements in order. -/
def Rows.execAll (db : Rows) (ss : List Statement) : Rows := ss.foldl Statement.exec db

@[simp] theorem Rows.execAll_nil (db : Rows) : db.execAll [] = db := rfl

theorem Rows.execAll_append (db : Rows) (ss ss' : List Statement) :
    db.execAll (ss ++ ss') = (db.execAll ss).execAll ss' := by
  simp [execAll, List.foldl_append]

/-- Reads change nothing. -/
theorem Rows.execAll_reads (db : Rows) (ss : List Statement) (h : ∀ s ∈ ss, s.writes = false) :
    db.execAll ss = db := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih =>
    have hs := h s (List.mem_cons_self ..)
    cases s <;> simp_all [execAll, Statement.writes, Statement.exec]

/-! ## A transaction, on the rows

`Statement.exec` gives each statement a meaning; a transaction body is a
sequence of them whose later statements may depend on earlier results. So the
row semantics of a body needs, besides `exec`, what each statement ANSWERS —
the SELECT's rows, the INSERT's new id. That is a parameter, `ans`, a function
of the rows the statement runs against: this module models what a statement
does to the rows, not what SQLite returns (the module docstring), so a theorem
over `Txn.onRows` holds for every answer function.

`Txn.commitOn` adds the transaction's one structural fact: a body that aborts
leaves the rows as they were (`ROLLBACK`). What it does not model: a statement
SQLite refuses (a constraint), and a failed `COMMIT` — those are `TxnErr.db`,
which this semantics never produces. -/

/-- **A body, run on the rows**: each statement executed by `Statement.exec`
and answered by `ans` from the rows it ran against. An abort keeps what was
executed before it — `commitOn` is what rolls it back. -/
def Txn.onRows {ε α : Type} (ans : Rows → (s : Statement) → s.Result) :
    Txn ε α → Rows → Except ε α × Rows
  | .done a, db => (.ok a, db)
  | .abort e, db => (.error e, db)
  | .step s k, db => Txn.onRows ans (k (ans db s)) (s.exec db)

/-- **A body, as a transaction, on the rows**: its rows if it finished, the
rows it started from if it aborted. -/
def Txn.commitOn {ε α : Type} (ans : Rows → (s : Statement) → s.Result) (t : Txn ε α)
    (db : Rows) : Except (TxnErr ε) α × Rows :=
  match t.onRows ans db with
  | (.ok a, db') => (.ok a, db')
  | (.error e, _) => (.error (.aborted e), db)

/-- Relabelling the abort reason changes neither the statements a body runs
nor the rows it leaves. -/
theorem Txn.onRows_mapError {ε ε' α : Type} (ans : Rows → (s : Statement) → s.Result) (f : ε → ε')
    (t : Txn ε α) (db : Rows) :
    (t.mapError f).onRows ans db = ((t.onRows ans db).1.mapError f, (t.onRows ans db).2) := by
  induction t generalizing db with
  | done a => rfl
  | abort e => rfl
  | step s k ih => exact ih _ _

/-! ## SELECT answers, soundly -/

/-- A table's rows in the image: the entry `Rows.modify` changes (none: no
rows). -/
def Rows.table (db : Rows) (n : String) : List Row :=
  ((db.find? (·.1 == n)).map (·.2)).getD []

/-- **A typed result row, as the reference semantics sees it**: each projected
column's name, paired with the parameter its value binds as — `paramsOfRow`,
the function an INSERT of the same values binds through. -/
def Select.image {t : Table} (s : Select t) (x : s.RowT) : Row :=
  (s.columns.map (·.name)).zip (paramsOfRow s.columns x).toList

/-- `paramsOfRow`, a column at a time — what computing an image needs, since
unfolding the `Array` appends by `rfl` is too slow to rely on. -/
theorem paramsOfRow_toList_single (c : Column) (v : RowType [c]) :
    (paramsOfRow [c] v).toList = [paramsOfRow.paramOfColumn c v] := rfl

theorem paramsOfRow_toList_cons (c c2 : Column) (rest : List Column) (v : RowType (c :: c2 :: rest)) :
    (paramsOfRow (c :: c2 :: rest) v).toList =
      paramsOfRow.paramOfColumn c v.1 :: (paramsOfRow (c2 :: rest) v.2).toList := by
  simp [paramsOfRow]

/-- `r` holds every column of `x`, with `x`'s value: `x` is a projection of
`r`. -/
def Row.Projects (r x : Row) : Prop := ∀ p ∈ x, r.get? p.1 = some p.2

/-- **A sound answer to `s` over `db`**: every row returned is the projection
of a row of `s`'s table that the WHERE holds of. Not that every such row is
returned, nor in which order, nor how many (see the module docstring). -/
def Select.SoundAnswer {t : Table} (db : Rows) (s : Select t) (xs : Array s.RowT) : Prop :=
  ∀ x ∈ xs, ∃ r ∈ db.table t.name, s.where?.all (·.holds r) = true ∧ r.Projects (s.image x)

/-- **A sound answer to `INSERT … ON CONFLICT (u) DO NOTHING RETURNING r`
over `db`**: a returned value means the statement INSERTED — no row of the
table agreed with the bound row on every column of the UNIQUE index `u`.
`RETURNING` returns the rows a statement wrote; a value returned when nothing
was written is a row the database invented. Not the converse (that `none`
means a conflict), and not which value comes back. -/
def Insert.SoundReturn {t : Table} (db : Rows) (i : Insert t) (u : UniqueRef t) {α : Type}
    (x : Option α) : Prop :=
  x.isSome = true → ∀ r ∈ db.table t.name, r.agreesOn i.row u.index.columns = false

/-- **SQLite never invents a row**, over `db`, in what `ans` answers: every
SELECT returns only projections of rows its WHERE holds of (`select`), and an
`INSERT … ON CONFLICT DO NOTHING RETURNING` returns a value only when it
inserted (`returning`). The answer-side assumption about SQLite, as a
hypothesis — never an axiom. -/
structure Rows.AnswersSoundly (db : Rows) (ans : (s : Statement) → s.Result) : Prop where
  /-- Every SELECT is answered soundly. -/
  select : ∀ {t : Table} (s : Select t), s.SoundAnswer db (ans (.select s))
  /-- Every `ON CONFLICT DO NOTHING RETURNING` returns only what it inserted. -/
  returning : ∀ {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t),
    i.SoundReturn db u (ans (.insertUnlessConflict i u r))


/-- An equality test on a `TEXT` column, as the reference semantics decides it,
pins the column's value. -/
theorem Row.compares_eq_text {r : Row} {c v : String} (h : r.compares c (.text v) .eq = true) :
    r.get? c = some (.text v) := by
  unfold Row.compares at h
  cases hg : r.get? c with
  | none => simp [hg] at h
  | some p =>
    rw [hg] at h
    cases p <;> simp [Param.cmp] at h
    rw [h]

/-- …and on an `INTEGER` column. -/
theorem Row.compares_eq_int {r : Row} {c : String} {v : Int64} (h : r.compares c (.int v) .eq = true) :
    r.get? c = some (.int v) := by
  unfold Row.compares at h
  cases hg : r.get? c with
  | none => simp [hg] at h
  | some p =>
    rw [hg] at h
    cases p <;> simp [Param.cmp] at h
    rw [h]

/-! ### A witness answer function, for counterexamples

A `Formality.Spec` over transaction bodies needs, for its `counter`, a database
and an answer function under which the wrong body visibly misbehaves — and that
answer function must answer EVERY statement (`(s : Statement) → s.Result`).
`answering s₀ xs` answers `s₀` with `xs` and every other SELECT with no rows; it
is sound whenever `xs` is (`AnswersSoundly.answering`). Noncomputable: it
decides `s = .select s₀` classically, and it is only ever a proof witness. -/

theorem Column.nonempty (c : Column) : Nonempty c.asType := by
  unfold Column.asType
  split
  · cases c.type <;> exact ⟨default⟩
  · exact ⟨none⟩

/-- An answer to every statement that returns no rows from any SELECT. -/
noncomputable def Statement.noRows : (s : Statement) → s.Result
  | .select _ => #[]
  | .insert _ => ()
  | .insertReturning _ r => Classical.choice (Column.nonempty r.col)
  | .insertUnlessConflict .. => none
  | .update _ => 0
  | .delete _ => 0

/-- Answer `s₀` with `xs`, every other statement as `Statement.noRows`. -/
noncomputable def Rows.answering {t : Table} (s₀ : Select t) (xs : Array s₀.RowT) :
    (s : Statement) → s.Result := fun s =>
  @dite _ (s = .select s₀) (Classical.propDecidable _)
    (fun h => cast (congrArg Statement.Result h.symm) xs) (fun _ => Statement.noRows s)

theorem Rows.answering_self {t : Table} (s₀ : Select t) (xs : Array s₀.RowT) :
    Rows.answering s₀ xs (.select s₀) = xs := by
  unfold Rows.answering
  split
  · rfl
  · contradiction

/-- `answering` is sound when its one non-empty answer is. -/
theorem Rows.AnswersSoundly.answering {db : Rows} {t₀ : Table} {s₀ : Select t₀} {xs : Array s₀.RowT}
    (h : s₀.SoundAnswer db xs) : db.AnswersSoundly (Rows.answering s₀ xs) where
  select := by
    intro t s
    unfold Rows.answering
    split
    · rename_i he
      injection he with ht hs
      subst ht
      cases eq_of_heq hs
      exact h
    · intro x hx
      simp [Statement.noRows] at hx
  returning := by
    intro t i u r hx
    unfold Rows.answering at hx
    split at hx
    · rename_i he; cases he
    · simp [Statement.noRows] at hx

end Orm
