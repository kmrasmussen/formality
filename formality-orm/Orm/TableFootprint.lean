-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Rows
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean).
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.TableFootprint` — which tables a transaction writes, and what that leaves alone

`Orm.Rows` gives each write statement a meaning on a row image of the
database. A property about ONE table — "an authorization code is redeemed at
most once" mentions `as_codes` and nothing else — needs the converse fact
too: a statement on another table leaves this one as it was. Until now only
the degenerate case existed (`Rows.execAll_reads`: reads change nothing).
Found by a concurrency proof that needed "the client-authentication
transaction does not write the code table" — an effects layer's
"keeps this table" property.

* **Per statement**: `Statement.table` (the table a statement names);
  `Statement.Spares n` (it writes nothing, or another table) and
  `Statement.Shrinks n` (it spares `n`, or DELETEs from it). Both decidable.
  `exec_spares`: a sparing statement leaves table `n`'s rows exactly as they
  were; `exec_shrinks`: a shrinking one leaves a subset.
* **Per statement list**: `Rows.execAll_untouched` — statements that write
  only the tables in `T` leave every table outside `T` as it was.
* **Per transaction body** — the form a route's transaction is in:
  `Txn.WritesOnly P t`, structural (every statement on every path, for every
  answer, satisfies `P`), like `Txn.ReadOnly`, and for the same reason: a
  statement over `trace` would need an answer function to be inhabited.
  `Txn.onRows_invariant` is its use — any invariant of the rows that every
  `P`-statement preserves is preserved by the body, whatever the database
  answers, and `commitOn_invariant` adds the rollback. `commitOn_table` and
  `commitOn_table_sub` are the two instances a table property needs. The
  tactic `writes_only` discharges `WritesOnly` by the body's shape, as
  `read_only` does `ReadOnly`.
* **A table that also GROWS** (the refresh table loses the
  presented token's row and gains the rotated one's): `Statement.Adds n Q`
  — every row of `n` after the statement was there before or satisfies `Q`;
  `Adds.insert`, `Shrinks.adds`, and `commitOn_table_adds` for a body.
  `onRows_bind_spares` is the step a proof about one table takes through a
  `bind` whose first half spares it.
* **One table as a lens**: `Rows.setTable` replaces a table's rows;
  `table_setTable`/`setTable_table` are the lens laws, so a table is a part
  of the store in an effects layer's sense, built where the
  store is (the framework).

What it does not say, so a proof resting on it does not either: whatever
`Orm.Rows` does not model — constraints, generated columns, a statement SQLite
refuses — and nothing about what a SELECT ANSWERS (`Rows.AnswersSoundly` and
`Orm.Answers` are that half).
-/

namespace Orm

/-! ## Statements -/

/-- The table a statement names. -/
def Statement.table : Statement → String
  | .select (t := t) _ => t.name
  | .insert (t := t) _ => t.name
  | .insertReturning (t := t) _ _ => t.name
  | .insertUnlessConflict (t := t) _ _ _ => t.name
  | .update (t := t) _ => t.name
  | .delete (t := t) _ => t.name

/-- Is this statement a DELETE? -/
def Statement.isDelete : Statement → Bool
  | .delete _ => true
  | _ => false

/-- **A statement spares table `n`**: it writes nothing, or it writes another
table. -/
def Statement.Spares (n : String) (s : Statement) : Prop := s.writes = true → s.table ≠ n

/-- **A statement only removes rows of table `n`**: it spares `n`, or it is a
DELETE (from `n`). -/
def Statement.Shrinks (n : String) (s : Statement) : Prop :=
  s.writes = true → s.table ≠ n ∨ s.isDelete = true

instance (n : String) (s : Statement) : Decidable (s.Spares n) :=
  inferInstanceAs (Decidable (s.writes = true → s.table ≠ n))

instance (n : String) (s : Statement) : Decidable (s.Shrinks n) :=
  inferInstanceAs (Decidable (s.writes = true → s.table ≠ n ∨ s.isDelete = true))

theorem Statement.Spares.shrinks {n : String} {s : Statement} (h : s.Spares n) : s.Shrinks n :=
  fun hw => .inl (h hw)

/-! ### Per constructor

`decide` refuses a goal mentioning a local variable, and a statement in a
transaction body almost always holds one (the code hash it looks up). Which
table a statement names never depends on those values, so these lemmas leave
a CLOSED side goal — `dpopProofsT.name ≠ codesT.name` — which `decide`
settles; `statement_footprint` tries them in turn. -/

theorem Statement.Spares.select {t : Table} (s : Select t) (n : String) : (Statement.select s).Spares n :=
  fun h => by cases h

theorem Statement.Spares.insert {t : Table} (i : Insert t) {n : String} (h : t.name ≠ n) :
    (Statement.insert i).Spares n := fun _ => h

theorem Statement.Spares.insertReturning {t : Table} (i : Insert t) (r : ColRef t) {n : String}
    (h : t.name ≠ n) : (Statement.insertReturning i r).Spares n := fun _ => h

theorem Statement.Spares.insertUnlessConflict {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t)
    {n : String} (h : t.name ≠ n) : (Statement.insertUnlessConflict i u r).Spares n := fun _ => h

theorem Statement.Spares.update {t : Table} (u : Update t) {n : String} (h : t.name ≠ n) :
    (Statement.update u).Spares n := fun _ => h

theorem Statement.Spares.delete {t : Table} (d : Delete t) {n : String} (h : t.name ≠ n) :
    (Statement.delete d).Spares n := fun _ => h

/-- A DELETE only ever shrinks, whichever table it names. -/
theorem Statement.Shrinks.delete {t : Table} (d : Delete t) (n : String) : (Statement.delete d).Shrinks n :=
  fun _ => .inr rfl

/-- **`statement_footprint`**: close `Statement.Spares n s` or
`Statement.Shrinks n s` for a statement `s` written in place, by its
constructor; the table names are compared by `decide`. -/
macro "statement_footprint" : tactic => `(tactic| first
  | exact Orm.Statement.Spares.select _ _
  | exact Orm.Statement.Spares.insert _ (by decide)
  | exact Orm.Statement.Spares.insertReturning _ _ (by decide)
  | exact Orm.Statement.Spares.insertUnlessConflict _ _ _ (by decide)
  | exact Orm.Statement.Spares.update _ (by decide)
  | exact Orm.Statement.Spares.delete _ (by decide)
  | exact Orm.Statement.Shrinks.delete _ _
  | exact Orm.Statement.Spares.shrinks (Orm.Statement.Spares.select _ _)
  | exact Orm.Statement.Spares.shrinks (Orm.Statement.Spares.insert _ (by decide))
  | exact Orm.Statement.Spares.shrinks (Orm.Statement.Spares.insertReturning _ _ (by decide))
  | exact Orm.Statement.Spares.shrinks (Orm.Statement.Spares.insertUnlessConflict _ _ _ (by decide))
  | exact Orm.Statement.Spares.shrinks (Orm.Statement.Spares.update _ (by decide)))

/-! ## A table of the row image -/

theorem Rows.table_nil (n : String) : Rows.table [] n = [] := rfl

theorem Rows.table_cons (m : String) (xs : List Row) (db : Rows) (n : String) :
    Rows.table ((m, xs) :: db) n = if m = n then xs else db.table n := by
  unfold Rows.table
  by_cases h : m = n
  · subst h; simp
  · simp [h]

/-- Rewriting the entries named `m` leaves table `n ≠ m` as it was. -/
theorem Rows.table_map_ne {m n : String} (h : m ≠ n) (f : List Row → List Row) :
    ∀ db : Rows, Rows.table (db.map fun e => if e.1 == m then (e.1, f e.2) else e) n = db.table n
  | [] => rfl
  | (k, xs) :: db => by
    simp only [List.map_cons]
    by_cases hk : k = m
    · subst hk
      have hne : (k == k) = true := by simp
      simp only [hne, ite_true, Rows.table_cons, h, ite_false]
      exact Rows.table_map_ne h f db
    · have hne : (k == m) = false := by simpa using hk
      simp only [hne, Bool.false_eq_true, ite_false, Rows.table_cons]
      rw [Rows.table_map_ne h f db]

theorem Rows.table_append_ne {m n : String} (h : m ≠ n) (xs : List Row) :
    ∀ db : Rows, Rows.table (db ++ [(m, xs)]) n = db.table n
  | [] => by simp [Rows.table_cons, h, Rows.table_nil]
  | (k, ys) :: db => by
    simp only [List.cons_append, Rows.table_cons]
    rw [Rows.table_append_ne h xs db]

/-- **`modify m` leaves every other table as it was.** -/
theorem Rows.table_modify_ne {m n : String} (h : m ≠ n) (db : Rows) (f : List Row → List Row) :
    (db.modify m f).table n = db.table n := by
  unfold Rows.modify
  split
  · exact Rows.table_map_ne h f db
  · exact Rows.table_append_ne h _ db

/-- `modify n f`, read back at `n`: `f` of what was there. -/
theorem Rows.table_modify_same (n : String) (f : List Row → List Row) :
    ∀ db : Rows, (db.modify n f).table n = f (db.table n)
  | [] => by simp [Rows.modify, Rows.table_cons, Rows.table_nil]
  | (k, xs) :: db => by
    by_cases hk : k = n
    · subst hk
      simp [Rows.modify, Rows.table_cons]
    · have ih := Rows.table_modify_same n f db
      have hkn : (k == n) = false := by simpa using hk
      unfold Rows.modify at ih ⊢
      simp only [List.any_cons, hkn, Bool.false_or, List.map_cons, Bool.false_eq_true, ite_false,
        List.cons_append, Rows.table_cons, hk] at ih ⊢
      split <;> simp_all [Rows.table_cons]

/-! ## What one statement does to one table -/

@[simp] theorem Statement.exec_select {t : Table} (s : Select t) (db : Rows) :
    (Statement.select s).exec db = db := rfl

/-- **A statement on another table leaves table `n` as it was.** -/
theorem Statement.exec_table_ne {s : Statement} {n : String} (h : s.table ≠ n) (db : Rows) :
    (s.exec db).table n = db.table n := by
  cases s <;> simp only [Statement.exec] <;> first | rfl | exact Rows.table_modify_ne h db _

/-- **A statement that spares `n` leaves it as it was.** -/
theorem Statement.exec_spares {s : Statement} {n : String} (h : s.Spares n) (db : Rows) :
    (s.exec db).table n = db.table n := by
  cases hw : s.writes
  · cases s with
    | select _ => rfl
    | _ => cases hw
  · exact Statement.exec_table_ne (h hw) db

/-- What a DELETE leaves of its own table: the rows its WHERE does not hold of. -/
theorem Statement.exec_delete_table {t : Table} (d : Delete t) (db : Rows) :
    ((Statement.delete d).exec db).table t.name =
      (db.table t.name).filter fun r => !(d.where?.all (·.holds r)) :=
  Rows.table_modify_same _ _ db

/-- **A statement that shrinks `n` leaves a subset of its rows.** -/
theorem Statement.exec_shrinks {s : Statement} {n : String} (h : s.Shrinks n) (db : Rows) :
    ∀ r ∈ (s.exec db).table n, r ∈ db.table n := by
  cases hw : s.writes
  · intro r hr
    rwa [Statement.exec_spares (fun h' => absurd (hw ▸ h') (by decide)) db] at hr
  · rcases h hw with hne | hdel
    · intro r hr; rwa [Statement.exec_table_ne hne db] at hr
    · cases s with
      | delete d =>
        intro r hr
        by_cases hn : (Statement.delete d).table = n
        · subst hn
          rw [Statement.table, Statement.exec_delete_table] at hr
          exact (List.mem_filter.mp hr).1
        · rwa [Statement.exec_table_ne hn db] at hr
      | _ => cases hdel

/-! ## Statement lists -/

/-- **Statements that write only the tables in `T` leave every other table as
it was** — the table footprint every projection over `Orm.Rows` needs. -/
theorem Rows.execAll_untouched {ss : List Statement} {T : List String} {n : String}
    (hT : ∀ s ∈ ss, s.writes = true → s.table ∈ T) (hn : n ∉ T) (db : Rows) :
    (db.execAll ss).table n = db.table n := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih =>
    show (Rows.execAll (s.exec db) ss).table n = _
    rw [ih (fun s' hs' => hT s' (List.mem_cons_of_mem _ hs')) (s.exec db)]
    exact Statement.exec_spares (fun hw he => hn (by rw [← he]; exact hT s (List.mem_cons_self ..) hw)) db

/-! ## Which tables an image names

`Rows.modify` ADDS a table the image does not hold, and no statement removes
one: the names an image holds only grow, and a write names its table
afterwards — even an UPDATE or DELETE that matched no row. So statements whose
result, run on some image, does not name table `n` wrote nothing to `n`
(`Rows.spares_of_not_mem_names`). That turns a write claim stated on an image
WITHOUT `n` (an application's tables, without the framework's grant table) into
"no write statement targets `n`", with nothing further to prove per statement.

And a table the statements spare can be put in front of the image without
changing what they do to the rest (`Rows.execAll_cons`), which is how a claim
about the application's image becomes one about the whole database. -/

/-- The table names an image holds, in order. -/
def Rows.names (db : Rows) : List String := db.map Prod.fst

theorem Rows.names_modify_sub (db : Rows) (m : String) (f : List Row → List Row) :
    ∀ n ∈ db.names, n ∈ (db.modify m f).names := by
  intro n hn
  unfold Rows.modify Rows.names at *
  split
  · simp only [List.map_map]
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
    exact List.mem_map.mpr ⟨e, he, by by_cases h : e.1 = m <;> simp [h]⟩
  · simp [hn]

theorem Rows.mem_names_modify (db : Rows) (m : String) (f : List Row → List Row) :
    m ∈ (db.modify m f).names := by
  unfold Rows.modify Rows.names
  split
  · rename_i h
    obtain ⟨e, he, hm⟩ := List.any_eq_true.mp h
    have hm' : e.1 = m := by simpa using hm
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, by simp [hm']⟩
  · simp

/-- **No statement removes a table name.** -/
theorem Statement.names_exec_sub (s : Statement) (db : Rows) : ∀ n ∈ db.names, n ∈ (s.exec db).names := by
  cases s <;> simp only [Statement.exec] <;> first | exact fun _ h => h | exact Rows.names_modify_sub _ _ _

/-- **A write names its table afterwards.** -/
theorem Statement.table_mem_names_exec {s : Statement} (h : s.writes = true) (db : Rows) :
    s.table ∈ (s.exec db).names := by
  cases s <;> simp only [Statement.exec, Statement.table] <;>
    first | exact Rows.mem_names_modify _ _ _ | cases h

theorem Rows.names_execAll_sub (ss : List Statement) (db : Rows) :
    ∀ n ∈ db.names, n ∈ (db.execAll ss).names := by
  induction ss generalizing db with
  | nil => exact fun _ h => h
  | cons s ss ih => exact fun n hn => ih (s.exec db) n (Statement.names_exec_sub s db n hn)

/-- **Statements whose result does not name `n` spare `n`.** -/
theorem Rows.spares_of_not_mem_names {ss : List Statement} {db : Rows} {n : String}
    (h : n ∉ (db.execAll ss).names) : ∀ s ∈ ss, s.Spares n := by
  intro s hs hw he
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
  apply h
  rw [Rows.execAll_append]
  show n ∈ (Rows.execAll (s.exec (db.execAll pre)) post).names
  refine Rows.names_execAll_sub post _ n ?_
  rw [← he]
  exact Statement.table_mem_names_exec hw _

/-- `modify m` passes over an entry of another name. -/
theorem Rows.modify_cons_ne {e : String × List Row} {m : String} (h : e.1 ≠ m) (db : Rows)
    (f : List Row → List Row) : Rows.modify (e :: db) m f = e :: db.modify m f := by
  have hb : (e.1 == m) = false := by simpa using h
  unfold Rows.modify
  by_cases hd : db.any (·.1 == m) = true
  · simp [hb, hd, h]
  · simp [hb, hd]

/-- **A statement that spares the first entry's table acts on the rest.** -/
theorem Statement.exec_cons {s : Statement} {e : String × List Row} (h : s.Spares e.1) (db : Rows) :
    s.exec (e :: db) = e :: s.exec db := by
  cases hw : s.writes
  · cases s with
    | select _ => rfl
    | _ => cases hw
  · have hne : e.1 ≠ s.table := fun he => h hw he.symm
    cases s <;> simp only [Statement.exec, Statement.table] at hne ⊢ <;>
      first | exact Rows.modify_cons_ne hne db _ | cases hw

theorem Rows.execAll_cons {ss : List Statement} {e : String × List Row} (h : ∀ s ∈ ss, s.Spares e.1)
    (db : Rows) : Rows.execAll (e :: db) ss = e :: db.execAll ss := by
  induction ss generalizing db with
  | nil => rfl
  | cons s ss ih =>
    show Rows.execAll (s.exec (e :: db)) ss = e :: Rows.execAll (s.exec db) ss
    rw [Statement.exec_cons (h s (List.mem_cons_self ..)), ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))]

/-! ## Transaction bodies -/

namespace Txn

variable {ε α β : Type}

/-- **Every statement this body can issue, on every path, satisfies `P`.**
Structural, as `ReadOnly` is: every continuation, for every result. -/
inductive WritesOnly (P : Statement → Prop) : Txn ε α → Prop where
  | done (a : α) : WritesOnly P (.done a)
  | abort (e : ε) : WritesOnly P (.abort e)
  | step (s : Statement) (k : s.Result → Txn ε α) :
      P s → (∀ r, WritesOnly P (k r)) → WritesOnly P (.step s k)

namespace WritesOnly

variable {P Q : Statement → Prop}

theorem bind {t : Txn ε α} {f : α → Txn ε β} (ht : WritesOnly P t) (hf : ∀ a, WritesOnly P (f a)) :
    WritesOnly P (Txn.bind t f) := by
  induction ht with
  | done a => exact hf a
  | abort e => exact .abort e
  | step s k hs _ ih => exact .step s _ hs fun r => ih r

/-- `bind` as `do`-notation writes it. -/
theorem bindM {t : Txn ε α} {f : α → Txn ε β} (ht : WritesOnly P t) (hf : ∀ a, WritesOnly P (f a)) :
    WritesOnly P (t >>= f) :=
  bind ht hf

theorem mono {t : Txn ε α} (ht : WritesOnly P t) (h : ∀ s, P s → Q s) : WritesOnly Q t := by
  induction ht with
  | done a => exact .done a
  | abort e => exact .abort e
  | step s k hs _ ih => exact .step s k (h s hs) ih

/-- **A read-only body writes only what any `P` allows of a SELECT.** -/
theorem ofReadOnly {t : Txn ε α} (ht : ReadOnly t) (hP : ∀ s, s.writes = false → P s) :
    WritesOnly P t := by
  induction ht with
  | done a => exact .done a
  | abort e => exact .abort e
  | step s k hs _ ih => exact .step s k (hP s hs) ih

/-- The meaning in terms of `trace`, for every answer. -/
theorem trace {t : Txn ε α} (ht : WritesOnly P t) (answer : (s : Statement) → s.Result) :
    ∀ s ∈ Txn.trace answer t, P s := by
  induction ht with
  | done => intro s hs; cases hs
  | abort => intro s hs; cases hs
  | step s k hs _ ih =>
    intro s' hs'
    simp only [Txn.trace, List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · exact hs
    · exact ih _ s' hs'

theorem mapError {ε' : Type} {f : ε → ε'} {t : Txn ε α} (ht : WritesOnly P t) :
    WritesOnly P (Txn.mapError f t) := by
  induction ht with
  | done a => exact .done a
  | abort e => exact .abort _
  | step s k hs _ ih => exact .step s _ hs ih

end WritesOnly

/-- **`writes_only`: discharge `Txn.WritesOnly P` by the body's structure** —
each `bind` into its halves, each `match`/`if` into its branches, each
statement's `P` by `decide` or, for `Spares`/`Shrinks`, by
`statement_footprint`. A statement neither can show satisfies `P`, or a call
it cannot see into, is left as a goal, which names it. -/
macro "writes_only" : tactic => `(tactic| repeat (first
  | exact Txn.WritesOnly.done _
  | exact Txn.WritesOnly.abort _
  | refine Txn.WritesOnly.bindM ?_ ?_
  | refine Txn.WritesOnly.bind ?_ ?_
  | refine Txn.WritesOnly.step _ _ (by first | decide | statement_footprint) ?_
  | intro _
  | split))

/-! ## Running a body on the rows -/

/-- **Sequencing, on the rows**: the first body, then — if it finished — the
second, from the rows the first left. -/
theorem onRows_bind (ans : Rows → (s : Statement) → s.Result) (t : Txn ε α) (f : α → Txn ε β)
    (db : Rows) :
    (Txn.bind t f).onRows ans db =
      (match t.onRows ans db with
        | (.ok a, db') => (f a).onRows ans db'
        | (.error e, db') => (.error e, db')) := by
  induction t generalizing db with
  | done a => rfl
  | abort e => rfl
  | step s k ih => exact ih _ _

/-- **An invariant every `P`-statement keeps is kept by the body**, whatever
the database answers. -/
theorem onRows_invariant {P : Statement → Prop} (I : Rows → Prop)
    (hI : ∀ s db, P s → I db → I (s.exec db)) (ans : Rows → (s : Statement) → s.Result)
    {t : Txn ε α} (ht : WritesOnly P t) : ∀ db, I db → I (t.onRows ans db).2 := by
  induction ht with
  | done a => intro db h; exact h
  | abort e => intro db h; exact h
  | step s k hs _ ih => intro db h; exact ih _ _ (hI s db hs h)

/-- …and as a transaction: on commit by `onRows_invariant`, on rollback
because the rows are the ones it started from. -/
theorem commitOn_invariant {P : Statement → Prop} (I : Rows → Prop)
    (hI : ∀ s db, P s → I db → I (s.exec db)) (ans : Rows → (s : Statement) → s.Result)
    {t : Txn ε α} (ht : WritesOnly P t) (db : Rows) (h : I db) : I (t.commitOn ans db).2 := by
  have := onRows_invariant I hI ans ht db h
  unfold commitOn
  split
  · next heq => rw [heq] at this; exact this
  · exact h

/-- A body is the transaction its `onRows` describes when it finishes: the
rows are its rows. -/
theorem commitOn_ok (ans : Rows → (s : Statement) → s.Result) (t : Txn ε α) (db : Rows) {a : α}
    {db' : Rows} (h : t.onRows ans db = (.ok a, db')) : t.commitOn ans db = (.ok a, db') := by
  unfold commitOn; rw [h]

/-- …on every path, committed or not. -/
theorem onRows_table {n : String} (ans : Rows → (s : Statement) → s.Result) {t : Txn ε α}
    (ht : WritesOnly (Statement.Spares n) t) (db : Rows) :
    (t.onRows ans db).2.table n = db.table n :=
  onRows_invariant (fun db' => db'.table n = db.table n)
    (fun _ db' hs h => (Statement.exec_spares hs db').trans h) ans ht db rfl

/-- **A body whose every statement spares table `n` leaves it as it was.** -/
theorem commitOn_table {n : String} (ans : Rows → (s : Statement) → s.Result) {t : Txn ε α}
    (ht : WritesOnly (Statement.Spares n) t) (db : Rows) :
    (t.commitOn ans db).2.table n = db.table n :=
  commitOn_invariant (fun db' => db'.table n = db.table n)
    (fun _ db' hs h => (Statement.exec_spares hs db').trans h) ans ht db rfl

/-- **A body whose every statement shrinks table `n` leaves a subset of its
rows** — on every path the body can take, as a transaction. -/
theorem onRows_table_sub {n : String} (ans : Rows → (s : Statement) → s.Result) {t : Txn ε α}
    (ht : WritesOnly (Statement.Shrinks n) t) (db : Rows) :
    ∀ r ∈ (t.onRows ans db).2.table n, r ∈ db.table n :=
  onRows_invariant (fun db' => ∀ r ∈ db'.table n, r ∈ db.table n)
    (fun _ db' hs h r hr => h r (Statement.exec_shrinks hs db' r hr)) ans ht db (fun _ h => h)

theorem commitOn_table_sub {n : String} (ans : Rows → (s : Statement) → s.Result) {t : Txn ε α}
    (ht : WritesOnly (Statement.Shrinks n) t) (db : Rows) :
    ∀ r ∈ (t.commitOn ans db).2.table n, r ∈ db.table n :=
  commitOn_invariant (fun db' => ∀ r ∈ db'.table n, r ∈ db.table n)
    (fun _ db' hs h r hr => h r (Statement.exec_shrinks hs db' r hr)) ans ht db (fun _ h => h)

end Txn

/-! ## Bodies that add only rows of one kind

A table that a property mentions is not always only shrunk: the refresh-token
table loses the presented token's row and GAINS the rotated one's.
`Statement.Adds n Q` is the footprint that says so — every row
of `n` after the statement was there before, or is one `Q` holds of — and
`Shrinks` is the case where `Q` holds of nothing. Semantic rather than by
constructor, since what `Q` says of an INSERT's row is the caller's business
(`Insert.row`); `Adds.insert` and `Shrinks.adds` are how it is met. -/

/-- **A statement adds to table `n` only rows `Q` holds of**: on every image of
the rows, each row of `n` after it was there before, or satisfies `Q`. -/
def Statement.Adds (n : String) (Q : Row → Prop) (s : Statement) : Prop :=
  ∀ db, ∀ r ∈ (s.exec db).table n, r ∈ db.table n ∨ Q r

/-- A statement that only shrinks `n` adds nothing to it. -/
theorem Statement.Shrinks.adds {n : String} {s : Statement} (h : s.Shrinks n) (Q : Row → Prop) :
    s.Adds n Q :=
  fun db r hr => .inl (Statement.exec_shrinks h db r hr)

/-- What an INSERT leaves of its own table: its rows, and the inserted row last. -/
theorem Statement.exec_insert_table {t : Table} (i : Insert t) (db : Rows) :
    ((Statement.insert i).exec db).table t.name = db.table t.name ++ [i.row] :=
  Rows.table_modify_same t.name (· ++ [i.row]) db

/-- What `INSERT … ON CONFLICT DO NOTHING` leaves of its own table: its rows,
and the bound row last unless a row agreed with it on the UNIQUE index. -/
theorem Statement.exec_insertUnlessConflict_table {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t)
    (db : Rows) :
    ((Statement.insertUnlessConflict i u r).exec db).table t.name =
      if (db.table t.name).any (fun r => r.agreesOn i.row u.index.columns) then db.table t.name
      else db.table t.name ++ [i.row] :=
  Rows.table_modify_same t.name
    (fun rs => if rs.any (fun r => r.agreesOn i.row u.index.columns) then rs else rs ++ [i.row]) db

/-- **A returned value means the row was appended** — under the answer-side
assumption (`Rows.AnswersSoundly.returning`): the table it leaves is the one
it found, and the bound row last. -/
theorem Rows.AnswersSoundly.inserted {db : Rows} {ans : (s : Statement) → s.Result}
    (hs : db.AnswersSoundly ans) {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t)
    (h : (ans (.insertUnlessConflict i u r)).isSome = true) :
    ((Statement.insertUnlessConflict i u r).exec db).table t.name = db.table t.name ++ [i.row] := by
  rw [Statement.exec_insertUnlessConflict_table]
  have : (db.table t.name).any (fun r => r.agreesOn i.row u.index.columns) = false :=
    List.any_eq_false.mpr fun x hx => by simp [hs.returning i u r h x hx]
  rw [this]; rfl

/-- **An INSERT adds only its own row** — to its table; it spares every other. -/
theorem Statement.Adds.insert {t : Table} (i : Insert t) {n : String} {Q : Row → Prop} (h : Q i.row) :
    (Statement.insert i).Adds n Q := by
  intro db r hr
  by_cases hn : t.name = n
  · subst hn
    rw [Statement.exec_insert_table] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact .inl hr
    · exact .inr (List.mem_singleton.mp hr ▸ h)
  · exact .inl (Statement.exec_table_ne (s := .insert i) hn db ▸ hr)

namespace Txn

variable {ε α : Type}

/-- **A body whose every statement adds to `n` only rows `Q` holds of** leaves
`n` holding its old rows and such rows — on every path, committed or not. -/
theorem onRows_table_adds {n : String} {Q : Row → Prop} (ans : Rows → (s : Statement) → s.Result)
    {t : Txn ε α} (ht : WritesOnly (Statement.Adds n Q) t) (db : Rows) :
    ∀ r ∈ (t.onRows ans db).2.table n, r ∈ db.table n ∨ Q r :=
  onRows_invariant (fun db' => ∀ r ∈ db'.table n, r ∈ db.table n ∨ Q r)
    (fun _ db' hs h r hr => (hs db' r hr).elim (h r) .inr) ans ht db (fun _ h => .inl h)

/-- **A body that spares `n`, then a continuation**: whatever the first body
does — finish or abort — table `n` is as it was when the continuation (or the
abort) takes over. The step a proof about one table takes through a body's
`bind`s without unfolding the part that does not touch it. -/
theorem onRows_bind_spares {β : Type} {n : String} (ans : Rows → (s : Statement) → s.Result)
    {t : Txn ε α} (ht : WritesOnly (Statement.Spares n) t) (f : α → Txn ε β) (db : Rows)
    (P : Except ε β × Rows → Prop)
    (hok : ∀ a d, d.table n = db.table n → P ((f a).onRows ans d))
    (herr : ∀ e d, d.table n = db.table n → P (.error e, d)) :
    P ((Txn.bind t f).onRows ans db) := by
  rw [onRows_bind]
  have hT := onRows_table ans ht db
  revert hT
  cases t.onRows ans db with
  | mk v d =>
    cases v with
    | ok a => exact hok a d
    | error e => exact herr e d

/-- …as a transaction. -/
theorem commitOn_table_adds {n : String} {Q : Row → Prop} (ans : Rows → (s : Statement) → s.Result)
    {t : Txn ε α} (ht : WritesOnly (Statement.Adds n Q) t) (db : Rows) :
    ∀ r ∈ (t.commitOn ans db).2.table n, r ∈ db.table n ∨ Q r :=
  commitOn_invariant (fun db' => ∀ r ∈ db'.table n, r ∈ db.table n ∨ Q r)
    (fun _ db' hs h r hr => (hs db' r hr).elim (h r) .inr) ans ht db (fun _ h => .inl h)

end Txn

/-! ## One table, as a lens -/

/-- **Replace table `n`'s rows** — the first entry named `n`, the one
`Rows.table` reads. A database with no such entry gains one, unless the rows
are none (so writing back what was read changes nothing). -/
def Rows.setTable : Rows → String → List Row → Rows
  | [], n, rs => if rs.isEmpty then [] else [(n, rs)]
  | (m, xs) :: db, n, rs => if m = n then (m, rs) :: db else (m, xs) :: Rows.setTable db n rs

/-- The lens law: what was set is read back. -/
theorem Rows.table_setTable (n : String) (rs : List Row) : ∀ db : Rows, (db.setTable n rs).table n = rs
  | [] => by
    unfold Rows.setTable
    cases rs with
    | nil => rfl
    | cons r rs => simp [Rows.table_cons]
  | (m, xs) :: db => by
    unfold Rows.setTable
    by_cases h : m = n
    · simp [h, Rows.table_cons]
    · simp only [h, ite_false, Rows.table_cons]
      exact Rows.table_setTable n rs db

/-- The lens law: writing back what was read changes nothing. -/
theorem Rows.setTable_table (n : String) : ∀ db : Rows, db.setTable n (db.table n) = db
  | [] => rfl
  | (m, xs) :: db => by
    unfold Rows.setTable
    by_cases h : m = n
    · simp [h, Rows.table_cons]
    · simp only [h, ite_false, Rows.table_cons]
      rw [Rows.setTable_table n db]

/-- Setting table `n` leaves every other table as it was. -/
theorem Rows.table_setTable_ne {m n : String} (h : m ≠ n) (rs : List Row) :
    ∀ db : Rows, (db.setTable m rs).table n = db.table n
  | [] => by
    unfold Rows.setTable
    cases rs with
    | nil => rfl
    | cons r rs => simp [Rows.table_cons, h, Rows.table_nil]
  | (k, xs) :: db => by
    unfold Rows.setTable
    by_cases hk : k = m
    · subst hk; simp [Rows.table_cons, h]
    · simp only [hk, ite_false, Rows.table_cons]
      rw [Rows.table_setTable_ne h rs db]

end Orm
