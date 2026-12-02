-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Orm.Txn
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Run-time Lean-free: the compiler's own rule, checked on this module's
-- environment (formality-core/LeanFree.lean). `Orm.All` pins the package's
-- whole run-time closure, which sees private imports this cannot.
#lean_free_at_runtime

public section
@[expose] section

/-!
# Orm.Cost — what a transaction body can cost, for EVERY database

A `Txn` is data (`Orm/Txn.lean`), so how many statements it issues is a
property of the value, not of a run. `Txn.trace ans body` is the statements it
issues when the database answers `ans`; this module bounds that list **for
every** `ans` — every row count, every table size, every state the data could
be in. That is what "issues at most k queries, independent of data size" means
as a theorem, and it is the first performance claim in this tree that the
kernel checks.

## The bound, as a structural predicate

`Bounded w n body`: along every path through `body`, the statements' weights
under `w` sum to at most `n`. Inductive rather than "∀ ans, (trace ans
body).map w |>.sum ≤ n" so that it COMPOSES: `Bounded.bind` adds the bounds of
two halves, and a body's bound is assembled the way the body is (`select`, then
a pure decision, then an `insert`). `Bounded.sound` is the bridge to the trace.

Two weights matter in practice:

* `Statement.one` — every statement costs 1: a bound on round trips. The
  N+1 query is exactly a body with no such bound (`perItem_unbounded`).
* `Statement.fullScan` — a SELECT with no `WHERE` and no `LIMIT` costs 1: a
  bound on how many times a body reads a WHOLE table. A body can be bounded in
  statements and still read every row of a growing table on every request;
  this weight is the one that says so.

## From the trace to the database: what is proved and what is measured

`Orm.TxnTheory.interp_trace` proves the backend's `exec` is called with exactly
`Txn.trace` of the answers it gave. So a `Bounded one n` body makes at most `n`
`exec` calls per attempt, against ANY backend — and `Conn.metered` counts
`exec` calls at the backend the connection runs (`Orm/Run.lean`). The chain
from theorem to counter is therefore: this bound (proved) → `interp_trace`
(proved) → the meter counts `exec` (code shape, one definition) → the perf
harness compares the count against the bound per request (the differential
check). An attempt retried on `busy` multiplies the count by the
attempts; the meter reports transactions separately so that is visible.

What is NOT bounded here: the work in the pure continuations (decoding,
validating, building a DAG of every row). That is CPU, not statements, and a
`fullScan` bound is how this module points at it.
-/

namespace Orm

/-- Every statement costs one: a round-trip count. -/
def Statement.one : Statement → Nat := fun _ => 1

/-- A SELECT reading a whole table (no `WHERE`, no `LIMIT`) costs one;
everything else costs nothing. -/
def Statement.fullScan : Statement → Nat
  | .select s => if s.where?.isNone && s.limit?.isNone then 1 else 0
  | _ => 0

/-- **Along every path, the weights sum to at most `n`.** -/
inductive Txn.Bounded {ε α : Type} (w : Statement → Nat) : Nat → Txn ε α → Prop where
  | done (n : Nat) (a : α) : Txn.Bounded w n (.done a)
  | abort (n : Nat) (e : ε) : Txn.Bounded w n (.abort e)
  | step (n : Nat) (s : Statement) (k : s.Result → Txn ε α) :
      w s ≤ n → (∀ r, Txn.Bounded w (n - w s) (k r)) → Txn.Bounded w n (.step s k)

namespace Txn

variable {ε α β : Type} {w : Statement → Nat}

/-- The weight of what a body issues under the answers `ans`. -/
def cost (w : Statement → Nat) (ans : (s : Statement) → s.Result) (t : Txn ε α) : Nat :=
  ((trace ans t).map w).sum

/-- **Soundness**: a bounded body costs at most its bound, for every answer
function — every state the database could be in. -/
theorem Bounded.sound {n : Nat} {t : Txn ε α} (h : Bounded w n t)
    (ans : (s : Statement) → s.Result) : cost w ans t ≤ n := by
  induction h with
  | done => simp [cost, trace]
  | abort => simp [cost, trace]
  | step n s k hs _ ih =>
    have := ih (ans s)
    simp only [cost, trace, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem Bounded.mono {n m : Nat} {t : Txn ε α} (h : Bounded w n t) (hle : n ≤ m) :
    Bounded w m t := by
  induction h generalizing m with
  | done => exact .done _ _
  | abort => exact .abort _ _
  | step n s k hs _ ih =>
    exact .step _ _ _ (by omega) (fun r => ih r (by omega))

theorem Bounded.pure (n : Nat) (a : α) : Bounded (ε := ε) w n (Pure.pure a) := .done n a

theorem Bounded.fail (n : Nat) (e : ε) : Bounded (α := α) w n (Txn.fail e) := .abort n e

/-- **Bounds add along `>>=`.** -/
theorem Bounded.bind {n₁ n₂ : Nat} {m : Txn ε α} {f : α → Txn ε β}
    (hm : Bounded w n₁ m) (hf : ∀ a, Bounded w n₂ (f a)) :
    Bounded w (n₁ + n₂) (m >>= f) := by
  induction hm with
  | done n a => exact (hf a).mono (by omega)
  | abort n e => exact .abort _ _
  | step n s k hs _ ih =>
    refine .step _ _ _ (by omega) (fun r => ?_)
    exact (ih r).mono (by omega)

/-- `bind` with the arithmetic left as a goal — the form a proof assembles a
body's bound with, one statement at a time. -/
theorem Bounded.bind_le {n n₁ n₂ : Nat} {m : Txn ε α} {f : α → Txn ε β}
    (hm : Bounded w n₁ m) (hf : ∀ a, Bounded w n₂ (f a)) (h : n₁ + n₂ ≤ n) :
    Bounded w n (m >>= f) :=
  (Bounded.bind hm hf).mono h

/-- A SELECT, then the rest: the step a proof takes for each statement. -/
theorem Bounded.selectThen {n : Nat} {t : Table} (s : Select t) {f : Array s.RowT → Txn ε β}
    (h : w (.select s) ≤ n) (hf : ∀ rows, Bounded w (n - w (.select s)) (f rows)) :
    Bounded w n (Txn.select s >>= f) :=
  .step _ _ _ h hf

/-- `selectThen` with the statement's weight named: `hc` is usually `rfl`
(the weight of a concrete SELECT computes), which keeps the remaining budget a
numeral rather than a subtraction of `if`s. -/
theorem Bounded.selectThen' {n c : Nat} {t : Table} (s : Select t) {f : Array s.RowT → Txn ε β}
    (hc : w (.select s) = c) (h : c ≤ n) (hf : ∀ rows, Bounded w (n - c) (f rows)) :
    Bounded w n (Txn.select s >>= f) :=
  .step _ _ _ (hc ▸ h) (hc ▸ hf)

/-- Work that issues nothing, then the rest. -/
theorem Bounded.zeroThen {n : Nat} {m : Txn ε α} {f : α → Txn ε β}
    (hm : Bounded w 0 m) (hf : ∀ a, Bounded w n (f a)) : Bounded w n (m >>= f) :=
  Bounded.bind_le hm hf (by omega)

/-- Aborting, then anything: nothing more is issued. -/
theorem Bounded.failThen {n : Nat} (e : ε) {f : α → Txn ε β} :
    Bounded w n (Txn.fail e >>= f) := .abort _ _

/-- One statement, then its result: weight `w s`. -/
theorem Bounded.stmt (s : Statement) : Bounded (ε := ε) w (w s) (.step s .done) :=
  .step _ _ _ (Nat.le_refl _) (fun r => .done _ r)

theorem Bounded.select {t : Table} (s : Select t) :
    Bounded (ε := ε) w (w (.select s)) (Txn.select s) := Bounded.stmt _

theorem Bounded.insert {t : Table} (i : Insert t) :
    Bounded (ε := ε) w (w (.insert i)) (Txn.insert i) := Bounded.stmt _

theorem Bounded.insertReturning {t : Table} (i : Insert t) (r : ColRef t) :
    Bounded (ε := ε) w (w (.insertReturning i r)) (Txn.insertReturning i r) := Bounded.stmt _

theorem Bounded.insertUnlessConflict {t : Table} (i : Insert t) (u : UniqueRef t) (r : ColRef t) :
    Bounded (ε := ε) w (w (.insertUnlessConflict i u r)) (Txn.insertUnlessConflict i u r) :=
  Bounded.stmt _

theorem Bounded.update {t : Table} (u : Update t) :
    Bounded (ε := ε) w (w (.update u)) (Txn.update u) := Bounded.stmt _

/-- `selectFirst` is one SELECT. -/
theorem Bounded.selectFirst {t : Table} (s : Select t) :
    Bounded (ε := ε) w (w (.select s)) (Txn.selectFirst s) := by
  have := Bounded.bind (ε := ε) (w := w) (n₂ := 0) (Bounded.select s)
    (fun rows => Bounded.pure (α := Option s.RowT) 0 rows[0]?)
  simpa [Txn.selectFirst] using this

/-- **A pure loop issues nothing.** A `for` over a list whose body issues no
statement (it decides, accumulates or aborts) is bounded by 0 — the shape of
"read the rows, then validate each in Lean". -/
theorem Bounded.forIn_list {σ γ : Type} (xs : List γ) (init : σ)
    (f : γ → σ → Txn ε (ForInStep σ)) (hf : ∀ x b, Bounded w 0 (f x b)) :
    Bounded w 0 (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact .done _ _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact Bounded.bind (n₁ := 0) (n₂ := 0) (hf x init) (fun st => by
      cases st with
      | done b => exact .done _ _
      | yield b => exact ih b)

/-- The same for an array. -/
theorem Bounded.forIn_array {σ γ : Type} (xs : Array γ) (init : σ)
    (f : γ → σ → Txn ε (ForInStep σ)) (hf : ∀ x b, Bounded w 0 (f x b)) :
    Bounded w 0 (forIn xs init f) := by
  rw [← Array.forIn_toList]
  exact Bounded.forIn_list _ _ _ hf

/-- **Mapping the error changes nothing issued**: a body's bound survives
`mapError` (the error type is not a statement). -/
theorem Bounded.mapError {ε' : Type} {n : Nat} {t : Txn ε α} (f : ε → ε') (h : Bounded w n t) :
    Bounded w n (t.mapError f) := by
  induction h with
  | done => exact .done _ _
  | abort => exact .abort _ _
  | step n s k hs _ ih => exact .step _ _ _ hs ih

/-! ## Append-only: the weight of a statement that changes or removes a row

`Statement.mutation` is 1 for an UPDATE or a DELETE and 0 for everything else
(SELECT and every INSERT form). `Bounded mutation 0 body` is therefore "along
every path, for every answer the database could give, `body` issues no UPDATE
and no DELETE" — the statement an append-only store makes about each of its
operations. It lived in a relay service until a second service needed the same
weight (2026-11-07); a second copy would be
two definitions of "append-only" that could drift, so it is here, once. -/

/-- 1 if the statement changes or removes a row, else 0. -/
def _root_.Orm.Statement.mutation : Statement → Nat
  | .update _ => 1
  | .delete _ => 1
  | _ => 0

/-- **A mutation-free body's trace holds no UPDATE and no DELETE**, for every
answer function. -/
theorem Bounded.trace_noMutation {t : Txn ε α} (h : Bounded Statement.mutation 0 t)
    (ans : (s : Statement) → s.Result) : ∀ s ∈ trace ans t, Statement.mutation s = 0 := by
  have hc := h.sound ans
  intro s hs
  have hle : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a l ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have := ih hx; simp; omega
  have := hle _ _ (List.mem_map_of_mem (f := Statement.mutation) hs)
  simp only [cost] at hc
  omega

/-! ## The N+1 shape has no bound -/

/-- A body that issues one statement per element of a list: the N+1 query's
loop. -/
def perItem (s : γ → Statement) : List γ → Txn ε Unit
  | [] => .done ()
  | x :: xs => .step (s x) (fun _ => perItem s xs)

theorem trace_perItem {γ : Type} (s : γ → Statement) (ans : (s : Statement) → s.Result) :
    ∀ xs : List γ, trace ans (perItem (ε := ε) s xs) = xs.map s
  | [] => rfl
  | x :: xs => by simp [perItem, trace, trace_perItem s ans xs]

/-- **No constant bounds the per-item loop over its input**: for every `n`
there is an input making it issue `n + 1` statements, whatever the database
answers. The property a `Bounded one k` theorem rules out, shown to have teeth.
(`r` is any answer the per-item statement can get — `#[]` for a SELECT; it
exists so the loop can be followed past its first statement.) -/
theorem perItem_unbounded {γ : Type} (s : γ → Statement) (x : γ) (r : (s x).Result) :
    ∀ n, ¬ Bounded (ε := ε) Statement.one n (perItem s (List.replicate (n + 1) x))
  | 0, h => by
    cases h with
    | step _ _ _ hs _ => simp [Statement.one] at hs
  | n + 1, h => by
    cases h with
    | step _ _ _ hs hk =>
      exact perItem_unbounded s x r n (by simpa [Statement.one] using hk r)

end Txn

end Orm
