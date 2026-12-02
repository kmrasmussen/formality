-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Reads
public import Orm.TableFootprint
public import Orm.Wire
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.Answers` — what a SELECT answers, exactly

`Orm.Rows` gives a SELECT half a meaning: an answer is SOUND when every row it
returns is the projection of a stored row its WHERE holds of
(`Select.SoundAnswer`). Returning nothing is sound. That is enough for
confidentiality ("an inbox holds only the caller's messages") and not enough
for anything that has to know what the database HOLDS — an authorization
snapshot that must see every live grant, a refinement whose `Faithful` has to
be a property of the database's STATE (formality-authz, G1 (b)). This module is
the other half.

## The statement

* `Select.slice db s` — the rows of `s`'s table its WHERE holds of, in storage
  order. The rows the query DENOTES.
* `Select.cap s n` — how many of `n` matching rows the query returns: all of
  them, or `LIMIT k` of them.
* `Select.CompleteAnswer db s xs` — the answer holds, with multiplicity, a
  returned row for each of `cap` rows of the slice: every row of the slice when
  there is no LIMIT.
* `Select.ExactAnswer db s xs` — the answer IS such a pairing: complete, and
  nothing else returned (`exactAnswer_iff`: exact ↔ complete ∧ no more than
  `cap` rows).

"A returned row answers a stored row" is the relation soundness already uses:
`r.Projects (s.image x)` — the typed row `x`, ENCODED by `paramsOfRow` (the
function an INSERT of the same values binds through), agrees with `r` on every
projected column. No `Param`-to-`Int64` decode is involved, so completeness
needs no range bound: whatever `Nat`-vs-`Int64` question a binding has
surfaces where the binding relates ITS model to the rows (its `image`), not
here.

## Order: a pairing up to permutation

SQLite gives no order without ORDER BY, and ORDER BY on a column with ties
gives none among the tied rows. So the statement is order-insensitive: an
exact answer is a list of (returned, stored) pairs whose first components are a
PERMUTATION of the answer and whose second components are a sub-multiset
(`SubBag`) of the slice, `cap` of them. Why a pairing and not a multiset of
images: the two sides have different types (a typed `s.RowT` and a stored
`Row`), and `Param` holds a `Float`, so it has no lawful decidable equality to
count with — `List.Perm` needs none. ORDER BY is NOT modelled: an ordered
answer is still exact here, and nothing here says which order it is in.

## LIMIT

With `LIMIT k` and no ORDER BY the query denotes no single slice — SQLite may
return any `k` of the matching rows. `cap` says how many (`min k n`), the
`SubBag` says they are matching rows; which ones is left open, and so is a read
over a LIMITed SELECT's answer (`Reads.Determinate` requires no LIMIT).

## Which SELECTs it speaks about: `Select.Fits`

A row the model does not hold a projected column of — an `INTEGER PRIMARY KEY`
SQLite filled in (`Orm.Rows` does not model generated columns), a table name
two `Table` values share with different column lists, a stored value of another
storage class — has no typed row projecting it. A completeness claim about such
a slice is UNSATISFIABLE, and an assumption that cannot hold would make every
theorem resting on it vacuous (a state-wide exactness hypothesis over an image
that wraps `Nat` ids into `Int64` is exactly that trap). So the database-wide
hypotheses (`Rows.AnswersCompletely`, `Rows.AnswersExactly`) speak only of
SELECTs whose slice `Fits`: every matching
row is the projection of some typed row. Over the others they assume nothing.
They are satisfiable on EVERY row image: `Rows.exactAnswers db` answers
exactly (`Rows.exactAnswers_exact`), so "SQLite answers exactly in every state"
is a hypothesis about SQLite, not an invariant an application must maintain.

## Sound and complete is not yet exact

An answer that returns a matching row TWICE is sound (each returned row is a
projection of a matching row) and complete (every matching row is returned).
SQLite does not do that (no SELECT here has a join), and a `Faithful` stated as
"the snapshot's rows ARE the model's" needs it ruled out. So
`Rows.AnswersExactly` is soundness, completeness AND `once` (no more than `cap`
rows), and `AnswersExactly.select` derives the exact pairing from those.

## What a read is, then

`Reads.Determinate db r`: every SELECT `r` can issue has no LIMIT, fits `db`,
and is followed by a continuation that ignores the answer's order. For such a
read, ANY two exact answer functions give the same value
(`Reads.value_eq_of_exact`), so the read has a value at the rows themselves —
`Reads.valueOn db r` — and `Reads.onRows_exact` is `Reads.onRows_toTxn` with
that value in place of "whatever `ans` said". That is the shape
`Database.RefinesLoaded` needs: a property of the database STATE.

## What it does not say

What `Orm.Rows` does not model is not modelled here either: generated columns,
constraints, a statement SQLite refuses, ORDER BY. "SQLite answers exactly" is
an FFI assumption — stated as the hypothesis `Rows.AnswersExactly db ans`,
never as an axiom — and checked by running both (an authorization layer's
differential suite compares SQLite's answers with the model's).
-/

namespace Orm

/-! ## A sub-multiset -/

/-- **`l` is contained in `L` as a multiset**: a permutation of a sublist of
`L`. (Mathlib's `List.Subperm`, which Lean's core does not have.) -/
def SubBag {α : Type} (l L : List α) : Prop := ∃ m, m.Sublist L ∧ l.Perm m

theorem SubBag.of_perm {α : Type} {l L : List α} (h : l.Perm L) : SubBag l L :=
  ⟨L, List.Sublist.refl L, h⟩

theorem SubBag.of_sublist {α : Type} {l L : List α} (h : l.Sublist L) : SubBag l L :=
  ⟨l, h, List.Perm.refl l⟩

theorem SubBag.length_le {α : Type} {l L : List α} : SubBag l L → l.length ≤ L.length
  | ⟨_, hs, hp⟩ => hp.length_eq ▸ hs.length_le

theorem SubBag.mem {α : Type} {l L : List α} : SubBag l L → ∀ {a}, a ∈ l → a ∈ L
  | ⟨_, hs, hp⟩, _, ha => hs.subset (hp.subset ha)

/-- A sub-multiset at least as long as the whole is a permutation of it. -/
theorem SubBag.perm_of_length_le {α : Type} {l L : List α} :
    SubBag l L → L.length ≤ l.length → l.Perm L
  | ⟨m, hs, hp⟩, hl => by
    have : m = L := hs.eq_of_length (Nat.le_antisymm hs.length_le (hp.length_eq ▸ hl))
    exact this ▸ hp

/-- **Pairings with the same second components have the same first ones, up to
order** — when the relation they satisfy determines the first from the second. -/
theorem perm_map_fst_of_perm_map_snd {α β : Type} {R : α → β → Prop}
    (hR : ∀ a a' b, R a b → R a' b → a = a') :
    ∀ (ps qs : List (α × β)), (∀ p ∈ ps, R p.1 p.2) → (∀ q ∈ qs, R q.1 q.2) →
      (ps.map Prod.snd).Perm (qs.map Prod.snd) → (ps.map Prod.fst).Perm (qs.map Prod.fst)
  | [], qs, _, _, h => by
    have : qs.map Prod.snd = [] := List.Perm.nil_eq h |>.symm
    simp_all
  | p :: ps, qs, hps, hqs, h => by
    have hmem : p.2 ∈ qs.map Prod.snd := h.subset (List.mem_cons_self ..)
    obtain ⟨q, hq, hq2⟩ := List.mem_map.mp hmem
    obtain ⟨q1, q2, rfl⟩ := List.append_of_mem hq
    have h' : (ps.map Prod.snd).Perm ((q1 ++ q2).map Prod.snd) := by
      have : (p.2 :: ps.map Prod.snd).Perm (p.2 :: (q1 ++ q2).map Prod.snd) := by
        refine h.trans ?_
        simp only [List.map_append, List.map_cons, hq2]
        exact List.perm_middle
      exact this.cons_inv
    have ih := perm_map_fst_of_perm_map_snd hR ps (q1 ++ q2)
      (fun x hx => hps x (List.mem_cons_of_mem _ hx))
      (fun x hx => hqs x (by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))) h'
    have h1 : q.1 = p.1 :=
      hR _ _ _ (hqs q (List.mem_append_right _ (List.mem_cons_self ..)))
        (hq2 ▸ hps p (List.mem_cons_self ..))
    simp only [List.map_cons, List.map_append] at ih ⊢
    rw [h1]
    exact (ih.cons p.1).trans List.perm_middle.symm

/-! ## The slice a SELECT denotes -/

/-- **The rows a SELECT denotes**: its table's rows its WHERE holds of, in
storage order. -/
def Select.slice {t : Table} (db : Rows) (s : Select t) : List Row :=
  (db.table t.name).filter fun r => s.where?.all (·.holds r)

/-- How many of `n` matching rows the SELECT returns: all, or its LIMIT. -/
def Select.cap {t : Table} (s : Select t) (n : Nat) : Nat :=
  match s.limit? with
  | none => n
  | some k => min k n

theorem Select.cap_le {t : Table} (s : Select t) (n : Nat) : s.cap n ≤ n := by
  unfold Select.cap; split
  · exact Nat.le_refl n
  · exact Nat.min_le_right _ _

theorem Select.cap_none {t : Table} {s : Select t} (h : s.limit? = none) (n : Nat) : s.cap n = n := by
  unfold Select.cap; rw [h]

theorem Select.mem_slice {t : Table} {db : Rows} {s : Select t} {r : Row} :
    r ∈ s.slice db ↔ r ∈ db.table t.name ∧ s.where?.all (·.holds r) = true := by
  simp [Select.slice]

/-- **A slice depends on its table alone.** Every preservation fact below is
this, through `Statement.exec_spares`. -/
theorem Select.slice_congr {t : Table} (s : Select t) {db db' : Rows}
    (h : db.table t.name = db'.table t.name) : s.slice db = s.slice db' := by
  unfold Select.slice; rw [h]

/-! ## Complete and exact answers -/

/-- **Every matching row has a typed row projecting it** — the SELECTs a
completeness claim can be made about (the module docstring). -/
def Select.Fits {t : Table} (db : Rows) (s : Select t) : Prop :=
  ∀ r ∈ s.slice db, ∃ x : s.RowT, r.Projects (s.image x)

/-- **A complete answer to `s` over `db`**: a pairing of returned rows with
`cap` matching rows, each returned row projecting its row, the returned rows a
sub-multiset of the answer. With no LIMIT, every matching row, with
multiplicity. Order-insensitive. -/
def Select.CompleteAnswer {t : Table} (db : Rows) (s : Select t) (xs : Array s.RowT) : Prop :=
  ∃ ps : List (s.RowT × Row),
    SubBag (ps.map Prod.fst) xs.toList ∧
    SubBag (ps.map Prod.snd) (s.slice db) ∧
    ps.length = s.cap (s.slice db).length ∧
    ∀ p ∈ ps, p.2.Projects (s.image p.1)

/-- **An exact answer to `s` over `db`**: a complete one whose pairing uses
every returned row — the answer is, up to order, `cap` matching rows, each
once. -/
def Select.ExactAnswer {t : Table} (db : Rows) (s : Select t) (xs : Array s.RowT) : Prop :=
  ∃ ps : List (s.RowT × Row),
    (ps.map Prod.fst).Perm xs.toList ∧
    SubBag (ps.map Prod.snd) (s.slice db) ∧
    ps.length = s.cap (s.slice db).length ∧
    ∀ p ∈ ps, p.2.Projects (s.image p.1)

theorem Select.ExactAnswer.complete {t : Table} {db : Rows} {s : Select t} {xs : Array s.RowT} :
    s.ExactAnswer db xs → s.CompleteAnswer db xs
  | ⟨ps, h1, h2, h3, h4⟩ => ⟨ps, .of_perm h1, h2, h3, h4⟩

/-- An exact answer returns exactly `cap` rows. -/
theorem Select.ExactAnswer.size {t : Table} {db : Rows} {s : Select t} {xs : Array s.RowT} :
    s.ExactAnswer db xs → xs.size = s.cap (s.slice db).length
  | ⟨ps, h1, _, h3, _⟩ => by
    rw [← Array.length_toList, ← h1.length_eq, List.length_map, h3]

/-- **An exact answer is sound.** -/
theorem Select.ExactAnswer.sound {t : Table} {db : Rows} {s : Select t} {xs : Array s.RowT} :
    s.ExactAnswer db xs → s.SoundAnswer db xs
  | ⟨ps, h1, h2, _, h4⟩ => by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (h1.symm.subset (Array.mem_toList_iff.mpr hx))
    have hr := Select.mem_slice.mp (h2.mem (List.mem_map_of_mem (f := Prod.snd) hp))
    exact ⟨p.2, hr.1, hr.2, h4 p hp⟩

/-- **Exact is complete and no more than `cap` rows.** So "sound and complete"
is not yet exact: a duplicated row is both (the module docstring). -/
theorem Select.exactAnswer_iff {t : Table} {db : Rows} {s : Select t} {xs : Array s.RowT} :
    s.ExactAnswer db xs ↔ s.CompleteAnswer db xs ∧ xs.size ≤ s.cap (s.slice db).length := by
  constructor
  · intro h; exact ⟨h.complete, Nat.le_of_eq h.size⟩
  · rintro ⟨⟨ps, h1, h2, h3, h4⟩, hle⟩
    refine ⟨ps, h1.perm_of_length_le ?_, h2, h3, h4⟩
    rw [Array.length_toList, List.length_map, h3]; exact hle

/-- **The typed row projecting a stored row is unique**: `paramsOfRow` is
injective (`decodeRow_paramsOfRow`), and a row holds one value per column. -/
theorem Select.projects_inj {t : Table} (s : Select t) {r : Row} {x y : s.RowT}
    (hx : r.Projects (s.image x)) (hy : r.Projects (s.image y)) : x = y := by
  have key : ∀ (names : List String) (a b : List Param), a.length = names.length →
      b.length = names.length → (∀ p ∈ names.zip a, r.get? p.1 = some p.2) →
      (∀ p ∈ names.zip b, r.get? p.1 = some p.2) → a = b := by
    intro names
    induction names with
    | nil => intro a b ha hb _ _; simp_all [List.length_eq_zero_iff]
    | cons n ns ih =>
      intro a b ha hb hpa hpb
      match a, b, ha, hb with
      | a0 :: a', b0 :: b', ha, hb =>
        have e0 : a0 = b0 := by
          have h1 := hpa (n, a0) (by simp)
          have h2 := hpb (n, b0) (by simp)
          simp only at h1 h2; rw [h1] at h2; exact Option.some.inj h2
        have e' : a' = b' := ih a' b' (by simpa using ha) (by simpa using hb)
          (fun p hp => hpa p (by simp [hp])) (fun p hp => hpb p (by simp [hp]))
        rw [e0, e']
  have hlen : ∀ (cs : List Column) (v : RowType cs), (paramsOfRow cs v).toList.length = cs.length := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro v
      match rest, v, ih with
      | [], _, _ => rfl
      | c2 :: rest', v, ih => rw [paramsOfRow_toList_cons, List.length_cons, ih v.2]; simp
  have hp : (paramsOfRow s.columns x).toList = (paramsOfRow s.columns y).toList :=
    key (s.columns.map fun c : Column => c.name) _ _ (by rw [hlen, List.length_map]) (by rw [hlen, List.length_map]) hx hy
  have := (decodeRow_paramsOfRow s.columns x).symm.trans (hp ▸ decodeRow_paramsOfRow s.columns y)
  exact Except.ok.inj this

/-- **With no LIMIT, an exact answer is determined up to order**: two exact
answers are permutations of each other. The fact that makes a read's value a
function of the rows (`Reads.value_eq_of_exact`). -/
theorem Select.ExactAnswer.perm {t : Table} {db : Rows} {s : Select t} (hl : s.limit? = none)
    {xs ys : Array s.RowT} : s.ExactAnswer db xs → s.ExactAnswer db ys → xs.toList.Perm ys.toList
  | ⟨ps, h1, h2, h3, h4⟩, ⟨qs, g1, g2, g3, g4⟩ => by
    have hp : (ps.map Prod.snd).Perm (s.slice db) :=
      h2.perm_of_length_le (by rw [List.length_map, h3, Select.cap_none hl]; exact Nat.le_refl _)
    have hq : (qs.map Prod.snd).Perm (s.slice db) :=
      g2.perm_of_length_le (by rw [List.length_map, g3, Select.cap_none hl]; exact Nat.le_refl _)
    have := perm_map_fst_of_perm_map_snd (R := fun x r => r.Projects (s.image x))
      (fun _ _ _ ha hb => s.projects_inj ha hb) ps qs h4 g4 (hp.trans hq.symm)
    exact h1.symm.trans (this.trans g1)

/-- With no LIMIT, a SELECT with an exact answer fits: every matching row is
paired with a returned row that projects it. -/
theorem Select.ExactAnswer.fits {t : Table} {db : Rows} {s : Select t} (hl : s.limit? = none)
    {xs : Array s.RowT} : s.ExactAnswer db xs → s.Fits db
  | ⟨ps, _, h2, h3, h4⟩ => by
    have hp : (ps.map Prod.snd).Perm (s.slice db) :=
      h2.perm_of_length_le (by rw [List.length_map, h3, Select.cap_none hl]; exact Nat.le_refl _)
    intro r hr
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (hp.symm.subset hr)
    exact ⟨p.1, h4 p hp'⟩

/-! ### Over another row image with the same table -/

theorem Select.fits_congr {t : Table} (s : Select t) {db db' : Rows}
    (h : db.table t.name = db'.table t.name) : s.Fits db ↔ s.Fits db' := by
  unfold Select.Fits; rw [s.slice_congr h]

theorem Select.completeAnswer_congr {t : Table} (s : Select t) {db db' : Rows}
    (h : db.table t.name = db'.table t.name) (xs : Array s.RowT) :
    s.CompleteAnswer db xs ↔ s.CompleteAnswer db' xs := by
  unfold Select.CompleteAnswer; rw [s.slice_congr h]

theorem Select.exactAnswer_congr {t : Table} (s : Select t) {db db' : Rows}
    (h : db.table t.name = db'.table t.name) (xs : Array s.RowT) :
    s.ExactAnswer db xs ↔ s.ExactAnswer db' xs := by
  unfold Select.ExactAnswer; rw [s.slice_congr h]

theorem Select.soundAnswer_congr {t : Table} (s : Select t) {db db' : Rows}
    (h : db.table t.name = db'.table t.name) (xs : Array s.RowT) :
    s.SoundAnswer db xs ↔ s.SoundAnswer db' xs := by
  unfold Select.SoundAnswer; rw [h]

/-! ## The database-wide hypotheses -/

/-- **SQLite answers completely**, over `db`, in what `ans` answers: every
SELECT whose slice fits returns a row for each matching row (`cap` of them
under a LIMIT), and an `INSERT … ON CONFLICT DO NOTHING RETURNING` that meets
no conflicting row returns a value — it inserted. The converse halves of
`Rows.AnswersSoundly`, as a hypothesis — never an axiom. -/
structure Rows.AnswersCompletely (db : Rows) (ans : (s : Statement) → s.Result) : Prop where
  /-- Every fitting SELECT is answered completely. -/
  select : ∀ {t : Table} (s : Select t), s.Fits db → s.CompleteAnswer db (ans (.select s))
  /-- No conflicting row means the row was inserted, and its column returned. -/
  returning : ∀ {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t),
    (∀ row ∈ db.table t.name, row.agreesOn i.row u.index.columns = false) →
      (ans (.insertUnlessConflict i u r)).isSome = true

/-- **SQLite answers exactly**, over `db`: soundly, completely, and returning
no matching row twice (`once`). -/
structure Rows.AnswersExactly (db : Rows) (ans : (s : Statement) → s.Result) : Prop where
  sound : db.AnswersSoundly ans
  complete : db.AnswersCompletely ans
  /-- No more rows than the query denotes: no row twice. -/
  once : ∀ {t : Table} (s : Select t), s.Fits db → (ans (.select s)).size ≤ s.cap (s.slice db).length

/-- **Under the hypothesis, every fitting SELECT's answer is exact.** -/
theorem Rows.AnswersExactly.select {db : Rows} {ans : (s : Statement) → s.Result}
    (h : db.AnswersExactly ans) {t : Table} (s : Select t) (hf : s.Fits db) :
    s.ExactAnswer db (ans (.select s)) :=
  Select.exactAnswer_iff.mpr ⟨h.complete.select s hf, h.once s hf⟩

/-- …and an `ON CONFLICT DO NOTHING RETURNING` returns a value exactly when no
row conflicts. -/
theorem Rows.AnswersExactly.returning {db : Rows} {ans : (s : Statement) → s.Result}
    (h : db.AnswersExactly ans) {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t) :
    (ans (.insertUnlessConflict i u r)).isSome = true ↔
      ∀ row ∈ db.table t.name, row.agreesOn i.row u.index.columns = false :=
  ⟨h.sound.returning i u r, h.complete.returning i u r⟩

/-! ## The hypothesis is satisfiable on every row image

An assumption no database can meet makes every theorem over it vacuous. So:
on every `db`, `Rows.exactAnswers db` answers exactly. Noncomputable — it
picks, per matching row, the typed row projecting it — and only ever a proof
witness: the answer a correct SQLite gives, up to order. -/

/-- The answer `exactAnswers` gives a SELECT: the typed rows projecting its
first `cap` matching rows, when they fit; nothing otherwise. -/
noncomputable def Select.exactRows {t : Table} (db : Rows) (s : Select t) : Array s.RowT :=
  @dite _ (s.Fits db) (Classical.propDecidable _)
    (fun h => (((s.slice db).take (s.cap (s.slice db).length)).attach.map
      fun r => Classical.choose (h r.1 (List.mem_of_mem_take r.2))).toArray)
    (fun _ => #[])

/-- **An exact answer function over `db`.** -/
noncomputable def Rows.exactAnswers (db : Rows) : (s : Statement) → s.Result
  | .select s => s.exactRows db
  | .insert _ => ()
  | .insertReturning _ r => Classical.choice (Column.nonempty r.col)
  | .insertUnlessConflict (t := t) i u r =>
    @dite _ (∀ row ∈ db.table t.name, row.agreesOn i.row u.index.columns = false)
      (Classical.propDecidable _) (fun _ => some (Classical.choice (Column.nonempty r.col))) (fun _ => none)
  | .update _ => 0
  | .delete _ => 0

/-- `exactRows`, on a fitting SELECT, as a pairing. -/
theorem Select.exactRows_pairs {t : Table} {db : Rows} (s : Select t) (h : s.Fits db) :
    ∃ ps : List (s.RowT × Row),
      ps.map Prod.fst = (s.exactRows db).toList ∧
      ps.map Prod.snd = (s.slice db).take (s.cap (s.slice db).length) ∧
      ∀ p ∈ ps, p.2.Projects (s.image p.1) := by
  refine ⟨((s.slice db).take (s.cap (s.slice db).length)).attach.map
      (fun r => (Classical.choose (h r.1 (List.mem_of_mem_take r.2)), r.1)), ?_, ?_, ?_⟩
  · simp [Select.exactRows, h, List.map_map, Function.comp_def]
  · simp [List.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    exact Classical.choose_spec (h r.1 (List.mem_of_mem_take r.2))

theorem Select.exactRows_exact {t : Table} {db : Rows} (s : Select t) (h : s.Fits db) :
    s.ExactAnswer db (s.exactRows db) := by
  obtain ⟨ps, h1, h2, h3⟩ := s.exactRows_pairs h
  refine ⟨ps, h1 ▸ List.Perm.refl _, h2 ▸ .of_sublist (List.take_sublist _ _), ?_, h3⟩
  rw [← List.length_map (f := Prod.snd), h2, List.length_take]
  exact Nat.min_eq_left (s.cap_le _)

theorem Select.exactRows_sound {t : Table} (db : Rows) (s : Select t) :
    s.SoundAnswer db (s.exactRows db) := by
  by_cases h : s.Fits db
  · exact (s.exactRows_exact h).sound
  · intro x hx
    simp [Select.exactRows, h] at hx

/-- **`exactAnswers db` answers exactly over `db`** — so `Rows.AnswersExactly`
is satisfiable on every row image, and a theorem resting on "SQLite answers
exactly in every state" is not vacuous. -/
theorem Rows.exactAnswers_exact (db : Rows) : db.AnswersExactly (Rows.exactAnswers db) where
  sound :=
    { select := fun s => s.exactRows_sound db
      returning := by
        intro t i u r hx
        simp only [Rows.exactAnswers] at hx ⊢
        split at hx
        · assumption
        · simp at hx }
  complete :=
    { select := fun s hf => (s.exactRows_exact hf).complete
      returning := by
        intro t i u r h
        simp only [Rows.exactAnswers]
        split
        · rfl
        · contradiction }
  once := fun s hf => Nat.le_of_eq (s.exactRows_exact hf).size

/-! ## Preservation: a write to another table

Every predicate above reads one table of the image (`Select.slice_congr`), so a
statement that spares that table preserves it — with the SAME answer. This is
what lets an exactness hypothesis taken at one point of a transaction speak at
a later one, past writes to other tables. -/

theorem Rows.execAll_spares {n : String} {ss : List Statement} (h : ∀ s ∈ ss, s.Spares n) (db : Rows) :
    (db.execAll ss).table n = db.table n := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih =>
    show (Rows.execAll (s.exec db) ss).table n = _
    rw [ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))]
    exact Statement.exec_spares (h s (List.mem_cons_self ..)) db

/-- **An exact answer survives statements that spare its table.** -/
theorem Select.ExactAnswer.execAll {t : Table} {s : Select t} {db : Rows} {xs : Array s.RowT}
    (h : s.ExactAnswer db xs) {ss : List Statement} (hss : ∀ st ∈ ss, st.Spares t.name) :
    s.ExactAnswer (db.execAll ss) xs :=
  (s.exactAnswer_congr (Rows.execAll_spares hss db) xs).mpr h

/-- …stated by names: statements whose result names no table `t.name` spare it
(`Rows.spares_of_not_mem_names`), so there is nothing to prove per statement. -/
theorem Select.ExactAnswer.execAll_of_not_mem_names {t : Table} {s : Select t} {db : Rows}
    {xs : Array s.RowT} (h : s.ExactAnswer db xs) {ss : List Statement}
    (hn : t.name ∉ (db.execAll ss).names) : s.ExactAnswer (db.execAll ss) xs :=
  h.execAll (Rows.spares_of_not_mem_names hn)

/-- **…and a transaction body that spares the table**, on every path, whatever
the database answers it (`Txn.onRows_table`). -/
theorem Select.ExactAnswer.onRows {ε α : Type} {t : Table} {s : Select t} {db : Rows}
    {xs : Array s.RowT} (h : s.ExactAnswer db xs) (ans : Rows → (st : Statement) → st.Result)
    {b : Txn ε α} (hb : Txn.WritesOnly (Statement.Spares t.name) b) :
    s.ExactAnswer (b.onRows ans db).2 xs :=
  (s.exactAnswer_congr (Txn.onRows_table ans hb db) xs).mpr h

/-- …as a transaction, committed or rolled back (`Txn.commitOn_table`). -/
theorem Select.ExactAnswer.commitOn {ε α : Type} {t : Table} {s : Select t} {db : Rows}
    {xs : Array s.RowT} (h : s.ExactAnswer db xs) (ans : Rows → (st : Statement) → st.Result)
    {b : Txn ε α} (hb : Txn.WritesOnly (Statement.Spares t.name) b) :
    s.ExactAnswer (b.commitOn ans db).2 xs :=
  (s.exactAnswer_congr (Txn.commitOn_table ans hb db) xs).mpr h

/-- **The database-wide hypothesis, past writes to other tables**: an answer
function exact over `db` still answers every fitting SELECT over a table the
statements spare exactly, over the rows they leave. -/
theorem Rows.AnswersExactly.execAll {db : Rows} {ans : (s : Statement) → s.Result}
    (h : db.AnswersExactly ans) {ss : List Statement} {t : Table} (s : Select t)
    (hss : ∀ st ∈ ss, st.Spares t.name) (hf : s.Fits (db.execAll ss)) :
    s.ExactAnswer (db.execAll ss) (ans (.select s)) :=
  (h.select s ((s.fits_congr (Rows.execAll_spares hss db)).mp hf)).execAll hss

/-! ## A read, on exactly-answering rows -/

namespace Reads

/-- **A read whose value is a function of the rows `db`**: every SELECT it can
issue has no LIMIT and fits `db`, and its continuation ignores the order of the
answer. Structural, like `Txn.WritesOnly`: every continuation, for every
answer. -/
inductive Determinate (db : Rows) : {α : Type} → Reads α → Prop where
  | done {α : Type} (a : α) : Determinate db (.done a)
  | fail {α : Type} (w : String) : Determinate db (.fail (α := α) w)
  | select {α : Type} {t : Table} (s : Select t) (k : Array s.RowT → Reads α) :
      s.limit? = none → s.Fits db →
      (∀ xs ys : Array s.RowT, xs.toList.Perm ys.toList → k xs = k ys) →
      (∀ xs, Determinate db (k xs)) → Determinate db (.select s k)

/-- **Two exact answer functions give a determinate read the same value.** -/
theorem value_eq_of_exact {db : Rows} {ans₁ ans₂ : (s : Statement) → s.Result}
    (h₁ : db.AnswersExactly ans₁) (h₂ : db.AnswersExactly ans₂) {α : Type} {r : Reads α}
    (hr : r.Determinate db) : Txn.value ans₁ r.toTxn = Txn.value ans₂ r.toTxn := by
  induction hr with
  | done a => rfl
  | fail w => rfl
  | select s k hl hf hk _ ih =>
    show Txn.value ans₁ (k (ans₁ (.select s))).toTxn = Txn.value ans₂ (k (ans₂ (.select s))).toTxn
    rw [hk _ _ ((h₁.select s hf).perm hl (h₂.select s hf))]
    exact ih _

/-- **What a read's value is, at the rows themselves.** -/
noncomputable def valueOn {α : Type} (db : Rows) (r : Reads α) : Except String α :=
  Txn.value (Rows.exactAnswers db) r.toTxn

theorem value_eq_valueOn {db : Rows} {ans : (s : Statement) → s.Result} (h : db.AnswersExactly ans)
    {α : Type} {r : Reads α} (hr : r.Determinate db) : Txn.value ans r.toTxn = r.valueOn db :=
  value_eq_of_exact h (Rows.exactAnswers_exact db) hr

/-- **`onRows_toTxn` at an exactly-answering database**: the read's result is
its value at the rows, whatever exact answers the database gives. -/
theorem onRows_exact {α : Type} (ans : Rows → (s : Statement) → s.Result) {db : Rows}
    (h : db.AnswersExactly (ans db)) {r : Reads α} (hr : r.Determinate db) :
    r.toTxn.onRows ans db = (r.valueOn db, db) := by
  rw [onRows_toTxn, value_eq_valueOn h hr]

end Reads

/-- **Composition: a body, then a read.** If the body finishes at rows `d` with
`a`, and the database answers exactly there, the read that follows has its
value at `d`. With `onRows_table` (the body spares the read's tables), `d`
agrees with the start on those tables. -/
theorem Txn.onRows_bind_reads {α β : Type} (ans : Rows → (s : Statement) → s.Result)
    (b : Txn String α) (r : α → Reads β) {db d : Rows} {a : α} (hb : b.onRows ans db = (.ok a, d))
    (h : d.AnswersExactly (ans d)) (hr : (r a).Determinate d) :
    (Txn.bind b fun a => (r a).toTxn).onRows ans db = ((r a).valueOn d, d) := by
  rw [Txn.onRows_bind, hb]
  exact Reads.onRows_exact ans h hr

/-! ## Exactness is blind to order

The order-insensitivity above, as a constructor: the answers of an exact answer
function with every SELECT's rows REVERSED are exact too. So a read whose value
depends on the order of an answer — a decode into a `List` compared by
equality, with no ORDER BY and more than one matching row — has no value at the
rows: two exact answer functions give it two values. That is what
`Reads.Determinate` excludes; `Rows.reverseSelects` is the witness a refutation
of an order-sensitive claim uses (formality-authz-sqlite's
`binding_not_snapshotExact`, until v0.6.3, when that snapshot started putting
its decoded answer in canonical order: `canonBy`, below). -/

/-- **`ans`, with every SELECT's answer reversed**; every other statement
answered as `ans` answers it. -/
def Rows.reverseSelects (ans : (s : Statement) → s.Result) : (s : Statement) → s.Result
  | .select s => (ans (.select s)).reverse
  | .insert i => ans (.insert i)
  | .insertReturning i r => ans (.insertReturning i r)
  | .insertUnlessConflict i u r => ans (.insertUnlessConflict i u r)
  | .update u => ans (.update u)
  | .delete d => ans (.delete d)

theorem Rows.reverseSelects_select (ans : (s : Statement) → s.Result) {t : Table} (s : Select t) :
    Rows.reverseSelects ans (.select s) = (ans (.select s)).reverse := rfl

/-- **Reversing every answer keeps an exact answer function exact.** -/
theorem Rows.AnswersExactly.reverseSelects {db : Rows} {ans : (s : Statement) → s.Result}
    (h : db.AnswersExactly ans) : db.AnswersExactly (Rows.reverseSelects ans) where
  sound :=
    { select := fun s x hx => h.sound.select s x (Array.mem_reverse.mp hx)
      returning := fun i u r => h.sound.returning i u r }
  complete :=
    { select := fun s hf => by
        obtain ⟨ps, ⟨m, hm, hp⟩, h2, h3, h4⟩ := h.complete.select s hf
        refine ⟨ps, ⟨m.reverse, ?_, hp.trans (List.reverse_perm m).symm⟩, h2, h3, h4⟩
        rw [Rows.reverseSelects_select, Array.toList_reverse]
        exact List.reverse_sublist.mpr hm
      returning := fun i u r hc => h.complete.returning i u r hc }
  once := fun s hf => by
    rw [Rows.reverseSelects_select, Array.size_reverse]
    exact h.once s hf

/-! ## An exact answer, read through a pairing of the slice — and put in canonical order

The two facts that make an order-blind answer usable by code that compares
LISTS (formality-authz-sqlite's snapshot, v0.6.3):

* `Rows.AnswersExactly.perm_of_pairing` — when the caller can name, for each
  row of the slice, the typed row projecting it (`qs`), the database's answer
  is a permutation of those typed rows. No order is claimed: there is none.
* `canonBy_eq_of_perm` — sorting by an injective key into a lawfully ordered
  type sends permutations to ONE list. So a reader that decodes an answer and
  then sorts it (`canonBy`) gets a value that is a function of the rows, which
  is what `Reads.Determinate` asks of a continuation. -/

/-- **Exact, up to order, against a named pairing of the slice.** -/
theorem Rows.AnswersExactly.perm_of_pairing {db : Rows} {ans : (s : Statement) → s.Result}
    (h : db.AnswersExactly ans) {t : Table} (s : Select t) (hl : s.limit? = none)
    (qs : List (s.RowT × Row)) (hq : qs.map Prod.snd = s.slice db)
    (hproj : ∀ q ∈ qs, q.2.Projects (s.image q.1)) :
    (ans (.select s)).toList.Perm (qs.map Prod.fst) := by
  have hfit : s.Fits db := by
    intro r hr
    rw [← hq] at hr
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
    exact ⟨q.1, hproj q hq'⟩
  obtain ⟨ps, h1, h2, h3, h4⟩ := h.select s hfit
  have hp : (ps.map Prod.snd).Perm (qs.map Prod.snd) := by
    rw [hq]
    exact h2.perm_of_length_le (by rw [List.length_map, h3, Select.cap_none hl]; exact Nat.le_refl _)
  exact h1.symm.trans (perm_map_fst_of_perm_map_snd (R := fun x r => r.Projects (s.image x))
    (fun _ _ _ ha hb => s.projects_inj ha hb) ps qs h4 hproj hp)

/-- **The canonical order of a list**: sorted by `key`, ties kept stable. -/
def canonBy {α β : Type} [Ord β] (key : α → β) (l : List α) : List α :=
  l.mergeSort fun a b => (compare (key a) (key b)).isLE

theorem canonBy_perm {α β : Type} [Ord β] (key : α → β) (l : List α) : (canonBy key l).Perm l :=
  List.mergeSort_perm _ _

theorem canonBy_pairwise {α β : Type} [Ord β] [Std.TransOrd β] (key : α → β) (l : List α) :
    (canonBy key l).Pairwise fun a b => (compare (key a) (key b)).isLE = true :=
  List.pairwise_mergeSort (le := fun a b => (compare (key a) (key b)).isLE)
    (fun _ _ _ hab hbc => Std.TransCmp.isLE_trans hab hbc)
    (fun a b => by
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := key b) (b := key a)]
      cases compare (key a) (key b) <;> rfl) l

/-- **Permutations have one canonical order** — for a key that is injective
into a lawfully ordered type (the order is antisymmetric on whole values). -/
theorem canonBy_eq_of_perm {α β : Type} [Ord β] [Std.TransOrd β] [Std.LawfulEqOrd β] {key : α → β}
    (hk : ∀ a b, key a = key b → a = b) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    canonBy key l₁ = canonBy key l₂ :=
  List.Perm.eq_of_pairwise (le := fun a b => (compare (key a) (key b)).isLE = true)
    (fun a b _ _ hab hba => hk a b (Std.LawfulEqCmp.eq_of_compare (Std.OrientedCmp.isLE_antisymm hab hba)))
    (canonBy_pairwise key l₁) (canonBy_pairwise key l₂)
    ((canonBy_perm key l₁).trans (h.trans (canonBy_perm key l₂).symm))

/-- A list with at most one element is its own canonical order. -/
theorem canonBy_of_length_le_one {α β : Type} [Ord β] (key : α → β) {l : List α} (h : l.length ≤ 1) :
    canonBy key l = l := by
  cases l with
  | nil => simp [canonBy]
  | cons a t =>
    cases t with
    | nil => simp [canonBy]
    | cons b t => simp at h

/-! ## A worked example: two tables, a write to the other one

`notes` holds two rows; `log` none. The SELECT of every note is answered
exactly by both rows in either order (`notesAll_exact`, `notesAll_exact_rev`:
order-insensitive). An INSERT into `log` leaves that answer exact
(`notesAll_exact_after_log`) — by the preservation lemma, with nothing to
compute about the new image. An INSERT into `notes` does not
(`notesAll_not_exact_after_note`): the preservation is about the OTHER table,
and the same old answer is now one row short. -/

namespace AnswersExample

def idCol : Column := Column.mk "id" .int false false
def bodyCol : Column := Column.mk "body" .text false false
def msgCol : Column := Column.mk "msg" .text false false

def notesT : Table := { name := "notes", columns := [idCol, bodyCol] }
def logT : Table := { name := "log", columns := [msgCol] }

/-- `SELECT "id", "body" FROM "notes"`. -/
def notesAll : Select notesT :=
  { project := [⟨idCol, by simp [notesT]⟩, ⟨bodyCol, by simp [notesT]⟩] }

def row1 : Row := [("id", .int 1), ("body", .text "a")]
def row2 : Row := [("id", .int 2), ("body", .text "b")]

/-- The image: two notes, an empty log. -/
def db₀ : Rows := [("notes", [row1, row2]), ("log", [])]

def logInsert : Insert logT := { target := [⟨msgCol, by simp [logT]⟩], values := "hello" }
def noteInsert : Insert notesT :=
  { target := [⟨idCol, by simp [notesT]⟩, ⟨bodyCol, by simp [notesT]⟩], values := ((3 : Int64), "c") }

theorem notesAll_slice : notesAll.slice db₀ = [row1, row2] := by
  simp [Select.slice, notesAll, db₀, notesT, Rows.table_cons]

theorem projects_row1 : row1.Projects (notesAll.image ((1 : Int64), "a")) := by
  intro p hp
  change p ∈ [("id", Param.int _), ("body", Param.text _)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

theorem projects_row2 : row2.Projects (notesAll.image ((2 : Int64), "b")) := by
  intro p hp
  change p ∈ [("id", Param.int _), ("body", Param.text _)] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

/-- **Both notes, in storage order, are the exact answer.** -/
theorem notesAll_exact : notesAll.ExactAnswer db₀ #[((1 : Int64), "a"), ((2 : Int64), "b")] := by
  refine ⟨[(((1 : Int64), "a"), row1), (((2 : Int64), "b"), row2)], List.Perm.refl _, ?_, ?_, ?_⟩
  · rw [notesAll_slice]; exact .of_perm (List.Perm.refl _)
  · rw [notesAll_slice]; rfl
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact projects_row1
    · exact projects_row2

/-- **…and in the other order**: no order is promised without ORDER BY. -/
theorem notesAll_exact_rev : notesAll.ExactAnswer db₀ #[((2 : Int64), "b"), ((1 : Int64), "a")] := by
  obtain ⟨ps, h1, h2, h3, h4⟩ := notesAll_exact
  exact ⟨ps, h1.trans (List.Perm.swap _ _ _), h2, h3, h4⟩

/-- **A write to `log` leaves the answer exact** — `ExactAnswer.execAll`, the
INSERT naming another table. -/
theorem notesAll_exact_after_log :
    notesAll.ExactAnswer ((Statement.insert logInsert).exec db₀)
      #[((1 : Int64), "a"), ((2 : Int64), "b")] :=
  notesAll_exact.execAll (ss := [.insert logInsert]) (by
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact Statement.Spares.insert _ (by decide))

/-- **A write to `notes` does not**: the old answer is a row short. The
preservation lemma's hypothesis is not decoration. -/
theorem notesAll_not_exact_after_note :
    ¬ notesAll.ExactAnswer ((Statement.insert noteInsert).exec db₀)
      #[((1 : Int64), "a"), ((2 : Int64), "b")] := by
  intro h
  have hs := h.size
  have h2 : (#[((1 : Int64), "a"), ((2 : Int64), "b")] : Array notesAll.RowT).size = 2 := rfl
  have : notesAll.slice ((Statement.insert noteInsert).exec db₀) = [row1, row2, noteInsert.row] := by
    unfold Select.slice
    rw [Statement.exec_insert_table]
    simp [notesAll, db₀, notesT, Rows.table_cons]
  rw [this, Select.cap_none rfl] at hs
  simp only [List.length_cons, List.length_nil] at hs
  omega

/-- **Why `once`**: a store that returns `row1` twice. -/
def dupAnswer : Array notesAll.RowT := #[((1 : Int64), "a"), ((1 : Int64), "a"), ((2 : Int64), "b")]

/-- It is sound: every row it returns matches. -/
theorem dupAnswer_sound : notesAll.SoundAnswer db₀ dupAnswer := by
  intro x hx
  rcases hx.val with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · exact ⟨row1, by simp [db₀, notesT, Rows.table_cons, row1], by simp [notesAll], projects_row1⟩
  · exact ⟨row1, by simp [db₀, notesT, Rows.table_cons, row1], by simp [notesAll], projects_row1⟩
  · exact ⟨row2, by simp [db₀, notesT, Rows.table_cons, row2], by simp [notesAll], projects_row2⟩
  · cases h

/-- It is complete: both notes are returned. -/
theorem dupAnswer_complete : notesAll.CompleteAnswer db₀ dupAnswer := by
  obtain ⟨ps, h1, h2, h3, h4⟩ := notesAll_exact
  exact ⟨ps, ⟨(#[((1 : Int64), "a"), ((2 : Int64), "b")] : Array notesAll.RowT).toList,
    List.Sublist.cons _ (List.Sublist.refl _), h1⟩, h2, h3, h4⟩

/-- …and it is not exact: three rows, where the query denotes two. Sound and
complete is not yet exact. -/
theorem dupAnswer_not_exact : ¬ notesAll.ExactAnswer db₀ dupAnswer := by
  intro h
  have hs := h.size
  have h3 : dupAnswer.size = 3 := rfl
  rw [notesAll_slice, Select.cap_none rfl] at hs
  simp only [List.length_cons, List.length_nil] at hs
  omega

/-- The notes SELECT fits `db₀`. -/
theorem notesAll_fits : notesAll.Fits db₀ := notesAll_exact.fits rfl

/-- **The plausible wrong store**: it answers the notes SELECT with its first
row only — a `LIMIT 1` the query did not ask for, a `first?` where `rows` was
meant — and every other SELECT with nothing. -/
noncomputable def firstOnly : (s : Statement) → s.Result :=
  Rows.answering notesAll #[((1 : Int64), "a")]

/-- **It is sound**: every row it returns is a matching row's projection. So
soundness, the half that existed, cannot tell it from a correct store. -/
theorem firstOnly_sound : db₀.AnswersSoundly firstOnly := by
  refine Rows.AnswersSoundly.answering ?_
  intro x hx
  obtain rfl : x = ((1 : Int64), "a") := List.mem_singleton.mp hx.val
  exact ⟨row1, by simp [db₀, notesT, Rows.table_cons, row1], by simp [notesAll], projects_row1⟩

/-- **It is not complete**: `row2` matches and has no returned row. -/
theorem firstOnly_not_complete :
    ¬ notesAll.CompleteAnswer db₀ (firstOnly (.select notesAll)) := by
  rintro ⟨ps, h1, _, h3, _⟩
  have hone : (firstOnly (.select notesAll)).toList.length = 1 := by
    rw [firstOnly, Rows.answering_self]; rfl
  have hle := h1.length_le
  rw [hone, List.length_map, h3, notesAll_slice, Select.cap_none rfl] at hle
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- **"Answers exactly", with teeth.** `impl` is `Rows.exactAnswers db₀`, the
answer a correct SQLite gives; `counter` is `firstOnly`, which is SOUND
(`firstOnly_sound`) and is rejected by completeness alone. -/
noncomputable def answersExactlySpec : Formality.Spec ((s : Statement) → s.Result) where
  prop ans := db₀.AnswersExactly ans
  impl := Rows.exactAnswers db₀
  satisfies := Rows.exactAnswers_exact db₀
  counter := firstOnly
  rejects h := firstOnly_not_complete (h.complete.select notesAll notesAll_fits)

end AnswersExample

end Orm
