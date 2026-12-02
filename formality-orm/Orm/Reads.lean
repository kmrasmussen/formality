-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Txn
public import Orm.Rows
public import Orm.Cost
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.Reads` — a body that can only read, by type

A `Txn` can issue any `Statement`. A body that should only read — a page
render, a safe HTTP method's handler (RFC 9110 §9.2.1), an authorization
snapshot — written as a `Txn` is read-only by the care of whoever wrote it, and
`Statement.writes` is a `Bool` someone can get wrong. A `Reads` has no
constructor that writes: its one effectful constructor holds a `Select t`.
So "this body writes nothing" is not a proof obligation, and not a review
finding; there is nothing to write with.

## Where it came from

It was an authorization layer's binding type (`Authz.Sql.Reads`), the type of a
snapshot an authorization decision is taken over, until 2026-11-10. It moved
down here because it is the lowest layer that knows what a `Select` is, and
because a second client arrived: the web framework's effect signature, where a
safe route's database operations are a `Reads`, and the effects layer's
handling design put the type here rather than there.

## The classification is `writes`, not `mutation`

`trace_reads` says every statement a `Reads` issues has `Statement.writes =
false`. NOT `Statement.mutation = 0` (`Orm.Cost`): that weight is 0 for an
INSERT, because it measures *append-only*, so a "mutation-free" body may still
insert. RFC 9110 §9.2.1's line is "changes no state", which an INSERT crosses;
the predicate that draws it is `writes`.

## Running one

* `Conn.reads` (`Orm.Run`) runs a `Reads` as one transaction under
  `BEGIN DEFERRED` — a read transaction takes no write lock, so it does not
  queue behind writers or block them — on a connection of EITHER mode. On a
  `Conn .readOnly` (`Conn.openReadOnly`, `SQLITE_OPEN_READONLY`) SQLite itself
  would refuse a write, so the type's guarantee has a runtime twin.
* `Reads.commitOn` runs it on the row model (`Orm.Rows`), where
  `commitOn_rows` proves it changes nothing — the model-level fact an effects
  layer's "observe" classification of reads rests on.
-/

namespace Orm

/-- **A read**: SELECTs and decoding, nothing else. -/
inductive Reads (α : Type) : Type where
  /-- Finished, with a value. -/
  | done (a : α)
  /-- A row did not decode: the database is not what the reader expects. -/
  | fail (why : String)
  /-- Run one SELECT, and continue with its rows. -/
  | select {t : Table} (s : Select t) (k : Array s.RowT → Reads α)

/-- Why a read did not produce its value: the database failed
(`TxnErr.db`), or the read itself refused a row (`TxnErr.aborted`, with
`Reads.fail`'s reason). A read is run as a transaction (`Reads.toTxn`), so its
failure is a transaction's. -/
abbrev ReadErr := TxnErr String

namespace Reads

def bind {α β : Type} : Reads α → (α → Reads β) → Reads β
  | .done a, f => f a
  | .fail w, _ => .fail w
  | .select s k, f => .select s (fun rs => (k rs).bind f)

instance : Monad Reads where
  pure := .done
  bind := Reads.bind

/-- Run one SELECT. -/
def rows {t : Table} (s : Select t) : Reads (Array s.RowT) := .select s .done

/-- The first row of a SELECT, or `none`. -/
def first? {t : Table} (s : Select t) : Reads (Option s.RowT) :=
  .select s (fun rs => .done rs[0]?)

/-- A decode, as a read step. -/
def ofExcept {α : Type} : Except String α → Reads α
  | .ok a => .done a
  | .error w => .fail w

/-- As a transaction body. -/
def toTxn {α : Type} : Reads α → Txn String α
  | .done a => .done a
  | .fail w => .abort w
  | .select s k => .step (.select s) (fun rs => (k rs).toTxn)

/-- **A read issues only SELECTs**, whatever the database answers. -/
theorem trace_reads {α : Type} (ans : (st : Statement) → st.Result) (r : Reads α) :
    ∀ st ∈ Txn.trace ans r.toTxn, st.writes = false := by
  induction r with
  | done a => intro st h; cases h
  | fail w => intro st h; cases h
  | select s k ih =>
    intro st h
    simp only [toTxn, Txn.trace, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih _ st h

/-- **A read is a read-only body** (`Txn.ReadOnly`): the proof `Conn.read`
demands, for every `Reads` at once — so `Conn.reads` needs no proof from its
caller. By induction: the only effectful constructor holds a `Select`. -/
theorem toTxn_readOnly {α : Type} (r : Reads α) : r.toTxn.ReadOnly := by
  induction r with
  | done a => exact .done a
  | fail w => exact .abort w
  | select s k ih => exact .step _ _ rfl ih

theorem toTxn_bind {α β : Type} (r : Reads α) (f : α → Reads β) :
    (r.bind f).toTxn = Txn.bind r.toTxn (fun a => (f a).toTxn) := by
  induction r with
  | done a => rfl
  | fail w => rfl
  | select s k ih => simp only [bind, toTxn, Txn.bind, ih]

/-- A read is append-only in `Orm.Cost`'s sense too (`Statement.mutation`
weight 0 on every path) — the weaker fact, kept for a caller that composes a
snapshot with an append-only commit. It is NOT the §9.2.1 predicate;
`trace_reads` is. -/
theorem toTxn_appendOnly {α : Type} (r : Reads α) :
    Txn.Bounded Statement.mutation 0 r.toTxn := by
  induction r with
  | done a => exact .done _ _
  | fail w => exact .abort _ _
  | select s k ih => exact .step _ _ _ (Nat.le_refl _) ih

/-! ## On the row model -/

/-- **A read changes no row**, whatever the answers: the body's rows are the
rows it started from. -/
theorem onRows_rows {α : Type} (ans : Rows → (s : Statement) → s.Result) (r : Reads α)
    (db : Rows) : (r.toTxn.onRows ans db).2 = db := by
  induction r with
  | done a => rfl
  | fail w => rfl
  | select s k ih => exact ih _

/-- **A read, on the rows, is its `value` under the answers at the rows it
started from.** The connecting lemma between the two ways this package runs a
body: `Txn.trace`/`Txn.value` take ONE answer function, as a refinement
hypothesis is stated (`FaithfulAt ans …`); `Txn.onRows`/`commitOn` answer each
statement from the rows it runs against, as a database does. For a read they
agree, because no statement of a read moves the rows: every SELECT is answered
at `db`. -/
theorem onRows_toTxn {α : Type} (ans : Rows → (s : Statement) → s.Result) (r : Reads α)
    (db : Rows) : r.toTxn.onRows ans db = (Txn.value (ans db) r.toTxn, db) := by
  induction r with
  | done a => rfl
  | fail w => rfl
  | select s k ih => exact ih _

/-- A read, run as a transaction on the row model. -/
def commitOn {α : Type} (ans : Rows → (s : Statement) → s.Result) (r : Reads α) (db : Rows) :
    Except ReadErr α × Rows :=
  r.toTxn.commitOn ans db

/-- **A read transaction leaves the rows as they were** — on the success path
by `onRows_rows`, on the abort path by the rollback. -/
theorem commitOn_rows {α : Type} (ans : Rows → (s : Statement) → s.Result) (r : Reads α)
    (db : Rows) : (r.commitOn ans db).2 = db := by
  unfold commitOn Txn.commitOn
  have h := onRows_rows ans r db
  split <;> simp_all

end Reads

end Orm
