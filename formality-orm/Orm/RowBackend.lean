-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Rows
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Orm.RowBackend` — what a store must do, so that a transaction means `Txn.commitOn`

`Orm.transact` is written ONCE over an abstract `Backend`: SQLite's
(`sqliteBackend`, `Conn.transaction`) and a Durable
Object's, whose every method is an operation a Worker module asks its host for.
`Orm.Rows` gives a transaction body its meaning on the row
model (`Txn.commitOn`), and the web framework's effect model runs a program's
`read` and `write` by exactly that. This module is the bridge:

* **`rowBackend ans`** — the `Backend` of the row model, in the state monad over
  `TxState` (the rows, and the rows a `BEGIN` saved): `begin` saves, `exec`
  runs `Statement.exec` and answers by `ans`, `commit` forgets the saved rows,
  `rollback` restores them. A *specification* of a store, at statement grain —
  the grain at which a store's behaviour can be tested (an authorization
  layer's differential suite compares SQLite's tables with `Statement.exec`
  after every statement).
* **`transact_rowBackend`** — the model semantics of a database transaction:
  `transact` at `rowBackend` IS `Txn.commitOn` — the body's rows if it
  finished, the rows it began from if it aborted, and nothing saved after. And
  `transactRetrying_rowBackend`: a store that is never busy is never retried.
* **`Backend.map`, `transact_map`** — `transact` commutes with any monad
  morphism. So when a host's backend, pushed through the host's interpretation
  (`Effects.Program.interp` at the platform's answers, for a Worker), IS
  `rowBackend` — a per-statement fact, the host's stated assumption — then the
  host's transaction is `commitOn`: a theorem, not a second assumption.

Atomicity is not in this module: a `TxState` belongs to one transaction at a
time only if nothing else touches the store between `begin` and the
commit or rollback. That is each host's obligation — the connection lock
natively (`Conn.locked`), the synchronous `transactionSync` bracket on a
Durable Object — stated and proved where the host is.
-/

namespace Orm

/-- **A store, in the model**: its rows, and the rows a `BEGIN` saved (what a
`ROLLBACK` returns to). -/
structure TxState where
  rows : Rows
  saved : Option Rows := none

/-- **The row model's backend.** -/
def rowBackend (ans : Rows → (s : Statement) → s.Result) : Backend (StateM TxState) where
  begin := modifyGet fun st => (.ok (), { rows := st.rows, saved := some st.rows })
  exec s := modifyGet fun st => (.ok (ans st.rows s), { st with rows := s.exec st.rows })
  commit := modifyGet fun st => (.ok (), { st with saved := none })
  rollback := modify fun st => { rows := st.saved.getD st.rows, saved := none }

variable {ε α : Type}

/-- A body against the row model: `Txn.onRows`, its abort reported as
`aborted`, the saved rows untouched. -/
theorem interp_rowBackend (ans : Rows → (s : Statement) → s.Result) (t : Txn ε α) (st : TxState) :
    (t.interp (rowBackend ans)).run st
      = ((t.onRows ans st.rows).1.mapError TxnErr.aborted, { st with rows := (t.onRows ans st.rows).2 }) := by
  induction t generalizing st with
  | done a => rfl
  | abort e => rfl
  | step s k ih =>
    simp only [Txn.interp, rowBackend, Txn.onRows]
    show (Txn.interp (rowBackend ans) (k (ans st.rows s))).run { st with rows := s.exec st.rows } = _
    rw [ih]

/-- **The model semantics of a database transaction**: `transact` at the row
model is `Txn.commitOn`, from any state, and leaves nothing saved. -/
theorem transact_rowBackend (ans : Rows → (s : Statement) → s.Result) (t : Txn ε α) (st : TxState) :
    (transact (rowBackend ans) t).run st
      = ((t.commitOn ans st.rows).1, { rows := (t.commitOn ans st.rows).2, saved := none }) := by
  simp only [transact, StateT.run_bind]
  have hb : ((rowBackend ans).begin).run st = (.ok (), { rows := st.rows, saved := some st.rows }) := rfl
  rw [hb]
  show StateT.run (do
            let __do_lift ← Txn.interp (rowBackend ans) t
            match __do_lift with
              | Except.error e => do
                (rowBackend ans).rollback
                pure (Except.error e)
              | Except.ok a => do
                let __do_lift ← (rowBackend ans).commit
                match __do_lift with
                  | Except.ok PUnit.unit => pure (Except.ok a)
                  | Except.error e => do
                    (rowBackend ans).rollback
                    pure (Except.error (TxnErr.db e)))
          { rows := st.rows, saved := some st.rows } = _
  rw [StateT.run_bind, interp_rowBackend]
  unfold Txn.commitOn
  cases h : t.onRows ans st.rows with
  | mk r db' =>
    cases r <;> rfl

/-- **A store that is never busy is never retried**: `transactRetrying` at the
row model is `transact`, whatever the retry budget. -/
theorem transactRetrying_rowBackend (ans : Rows → (s : Statement) → s.Result) (n : Nat) (t : Txn ε α)
    (st : TxState) :
    (transactRetrying (rowBackend ans) n t).run st = (transact (rowBackend ans) t).run st := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [transactRetrying]
    rw [StateT.run_bind, transact_rowBackend]
    unfold Txn.commitOn
    cases h : t.onRows ans st.rows with
    | mk r db' =>
      cases r with
      | ok a => rfl
      | error e => simp only [TxnErr.retryable]; rfl


/-! ## A host's backend that simulates the row model

The per-statement assumption a host states about its store — "SQLite runs the
SQL Orm renders as `Statement.exec` says, and answers as `ans` does" — is,
in the state monad over the host's world `W` and through the projection `π`
onto the store, exactly: each method of the host's backend SIMULATES the
row model's (`Backend.Simulates`). What follows from it, for every body, is a
theorem (`transactRetrying_model`): the host's transaction, retried or not, is
`Txn.commitOn` on the projected rows — the database operation's model
semantics, at that host. The Workers host proves `Simulates` for the Worker's
store backend from the platform's per-operation answers, and states it as the
native SQLite assumption for `sqliteBackend` under the connection lock. -/

section Simulation

variable {W S : Type} (π : W → S)

/-- **`x` simulates `y` through `π`**: from every world, the same result, and
the projection of `x`'s next world is `y`'s next state. -/
def Sim {β : Type} (x : StateM W β) (y : StateM S β) : Prop :=
  ∀ w, (x.run w).1 = (y.run (π w)).1 ∧ π (x.run w).2 = (y.run (π w)).2

variable {π}

theorem Sim.pure {β : Type} (a : β) : Sim π (pure a : StateM W β) (pure a) := fun _ => ⟨rfl, rfl⟩

theorem Sim.bind {β γ : Type} {x : StateM W β} {y : StateM S β} {f : β → StateM W γ}
    {g : β → StateM S γ} (hx : Sim π x y) (hf : ∀ a, Sim π (f a) (g a)) :
    Sim π (x >>= f) (y >>= g) := by
  intro w
  obtain ⟨h1, h2⟩ := hx w
  simp only [StateT.run_bind]
  show ((f (x.run w).1).run (x.run w).2).1 = ((g (y.run (π w)).1).run (y.run (π w)).2).1 ∧
    π ((f (x.run w).1).run (x.run w).2).2 = ((g (y.run (π w)).1).run (y.run (π w)).2).2
  rw [← h1, ← h2]
  exact hf _ _

end Simulation

/-- **A host's backend simulates the row model**, method by method, through
the projection `π` of its world onto the store — on the statements `P`
admits (every statement, natively; on a Durable Object, those whose values the
platform represents exactly). -/
structure Backend.Simulates {W : Type} (b : Backend (StateM W)) (π : W → TxState)
    (ans : Rows → (s : Statement) → s.Result) (P : Statement → Prop := fun _ => True) : Prop where
  begin : Sim π b.begin (rowBackend ans).begin
  exec : ∀ s, P s → Sim π (b.exec s) ((rowBackend ans).exec s)
  commit : Sim π b.commit (rowBackend ans).commit
  rollback : Sim π b.rollback (rowBackend ans).rollback

/-- **Every statement a body can issue, on every path, satisfies `P`** —
structural, like `Txn.ReadOnly`, so it cannot hold vacuously. -/
inductive Txn.Within (P : Statement → Prop) : Txn ε α → Prop where
  | done (a : α) : Txn.Within P (.done a)
  | abort (e : ε) : Txn.Within P (.abort e)
  | step (s : Statement) (k : s.Result → Txn ε α) : P s → (∀ r, Txn.Within P (k r)) →
      Txn.Within P (.step s k)

/-- Every body is within the trivial predicate. -/
theorem Txn.within_true (t : Txn ε α) : t.Within (fun _ => True) := by
  induction t with
  | done a => exact .done a
  | abort e => exact .abort e
  | step s k ih => exact .step s k trivial ih

section

variable {W : Type} {b : Backend (StateM W)} {π : W → TxState} {ans : Rows → (s : Statement) → s.Result}
  {P : Statement → Prop}

theorem Txn.interp_sim (h : b.Simulates π ans P) {t : Txn ε α} (ht : t.Within P) :
    Sim π (t.interp b) (t.interp (rowBackend ans)) := by
  induction ht with
  | done a => exact Sim.pure _
  | abort e => exact Sim.pure _
  | step s k hs _ ih =>
    simp only [Txn.interp]
    refine Sim.bind (h.exec s hs) fun r => ?_
    cases r with
    | error e => exact Sim.pure _
    | ok r => exact ih r

theorem transact_sim (h : b.Simulates π ans P) {t : Txn ε α} (ht : t.Within P) :
    Sim π (transact b t) (transact (rowBackend ans) t) := by
  simp only [transact]
  refine Sim.bind h.begin fun r => ?_
  cases r with
  | error e => exact Sim.pure _
  | ok u =>
    refine Sim.bind (Txn.interp_sim h ht) fun x => ?_
    cases x with
    | error e => exact Sim.bind h.rollback fun _ => Sim.pure _
    | ok a =>
      refine Sim.bind h.commit fun c => ?_
      cases c with
      | ok _ => exact Sim.pure _
      | error e => exact Sim.bind h.rollback fun _ => Sim.pure _

theorem transactRetrying_sim (h : b.Simulates π ans P) (n : Nat) {t : Txn ε α} (ht : t.Within P) :
    Sim π (transactRetrying b n t) (transactRetrying (rowBackend ans) n t) := by
  induction n with
  | zero => exact transact_sim h ht
  | succ n ih =>
    simp only [transactRetrying]
    refine Sim.bind (transact_sim h ht) fun r => ?_
    cases r with
    | ok a => exact Sim.pure _
    | error e =>
      show Sim π (if e.retryable then _ else _) (if e.retryable then _ else _)
      split
      · exact ih
      · exact Sim.pure _

/-- **The database operation's model semantics, at any host whose backend
simulates the row model**: its transaction — `transactRetrying`, as
`Conn.transaction` runs it, at any retry budget — answers what `Txn.commitOn`
answers on the projected rows, leaves the projected rows as `commitOn` leaves
them, and holds no saved rows after. -/
theorem transactRetrying_model (h : b.Simulates π ans P) (n : Nat) {t : Txn ε α} (ht : t.Within P)
    (w : W) :
    ((transactRetrying b n t).run w).1 = (t.commitOn ans (π w).rows).1 ∧
      π ((transactRetrying b n t).run w).2 = { rows := (t.commitOn ans (π w).rows).2, saved := none } := by
  obtain ⟨h1, h2⟩ := transactRetrying_sim h n ht w
  rw [h1, h2, transactRetrying_rowBackend, transact_rowBackend]
  exact ⟨rfl, rfl⟩

end

/-! ## Transactions commute with monad morphisms -/

/-- A backend, pushed through `φ`. -/
def Backend.map {m n : Type → Type} (φ : {β : Type} → m β → n β) (b : Backend m) : Backend n where
  begin := φ b.begin
  exec s := φ (b.exec s)
  commit := φ b.commit
  rollback := φ b.rollback

section Morphism

variable {m n : Type → Type} [Monad m] [Monad n] (φ : {β : Type} → m β → n β)
  (hpure : ∀ {β : Type} (a : β), φ (pure a) = pure a)
  (hbind : ∀ {β γ : Type} (x : m β) (f : β → m γ), φ (x >>= f) = φ x >>= fun a => φ (f a))

include hpure hbind

/-- A body, pushed through a monad morphism, is the body against the pushed
backend. -/
theorem Txn.interp_map (b : Backend m) (t : Txn ε α) : φ (t.interp b) = t.interp (b.map φ) := by
  induction t with
  | done a => exact hpure _
  | abort e => exact hpure _
  | step s k ih =>
    simp only [Txn.interp]
    rw [hbind]
    show φ (b.exec s) >>= _ = φ (b.exec s) >>= _
    congr 1
    funext r
    cases r with
    | error e => exact hpure _
    | ok r => exact ih r

/-- **`transact` commutes with every monad morphism.** -/
theorem transact_map (b : Backend m) (t : Txn ε α) : φ (transact b t) = transact (b.map φ) t := by
  simp only [transact]
  rw [hbind]
  show φ b.begin >>= _ = φ b.begin >>= _
  congr 1
  funext r
  cases r with
  | error e => exact hpure _
  | ok u =>
    simp only
    rw [hbind, Txn.interp_map φ hpure hbind]
    congr 1
    funext x
    cases x with
    | error e =>
      simp only
      rw [hbind, hpure]; rfl
    | ok a =>
      simp only
      rw [hbind]
      show φ b.commit >>= _ = φ b.commit >>= _
      congr 1
      funext c
      cases c with
      | ok _ => exact hpure _
      | error e => rw [hbind, hpure]; rfl

end Morphism

end Orm
