-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.EffectLocus
public import Effects.Serializable
public import Orm.TableFootprint
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section
@[expose] section

/-!
# `Ndugueo.EffectHost` — the framework's signature, as the serializable-writes
theorem sees it

formality-effects' `Effects.Serializable` (the serializable-writes theorem) proves that requests
performing at most one store operation each have every interleaving equal to
a sequential run — over a `Host`, whose type carries which operations touch
the shared store. This module is that vocabulary for Ndugueo's signature
(`Ndugueo.Effect.sig`), so the theorem applies to every program the
framework interprets.

* **The classifier** is `Ndugueo.EffectLocus`'s (`locus`, `rowsPart`,
  `located`); `cls` reads it on operations, and **`locusSpec`**
  is its teeth (the table "everything is environment" is refused, because a
  write changes the rows).
* **`host O`** — the native host: the store is the database's rows
  (`Orm.Rows`), and the environment supplies, at each step, the clocks, the
  CSPRNG's bytes, the peers' state (an `Effects.Outside`), HOW SQLite answers
  each statement (`Input.ans`, any function of the rows it runs against, so
  long as it never invents a row — `Input.Sound`), and whether the
  transaction failed in the database (`Input.fault`: busy past its retries,
  a constraint, a failed COMMIT — rolled back). A transaction is one atomic
  step: `Orm.Txn.commitOn`. `host_txn_model` ties it to `Effect.step`, the
  model the dispatcher's interpreter is proved against (`exec_model`).
* **`tablePart n`** — one table of the rows, as a part of the store
  (`Effects.Part`): what a property about one table projects onto
  (`Effects.Serial.serializable_projected`).

What the host IS — that SQLite performs each transaction under `BEGIN
IMMEDIATE`/`BEGIN DEFERRED` and the connection lock as one indivisible step,
executes each write as `Orm.Statement.exec` says and answers each SELECT
soundly — is not provable here; it is `Ndugueo.EffectDb.sqliteSerializableWrites`,
the one axiom a theorem over a real route's concurrent requests rests on.
-/

namespace Ndugueo.Effect

open Effects

/-! ## The classifier -/

/-- The classification, on operations. -/
abbrev cls : sig.Op → Locus := Locus.ofKind sig locus

/-- A one-row table, for `locusSpec`'s refutation. -/
def specTable : Orm.Table := { name := "t", columns := [] }

/-- **The classification has teeth.** "Every `env` kind leaves the rows as
they were", over kind tables: the real table satisfies it; "a handler's
database work is its own business, so everything is environment" does not —
a DELETE changes the rows. (Calling everything `store` is sound, and only
makes the at-most-one discipline harder to meet.) -/
noncomputable def locusSpec : Formality.Spec (Kind → Locus) where
  prop loc := ∀ (ans : Answers) (O : Outside), Located loc (model ans O) (rowsPart O.Ω)
  impl := locus
  satisfies := located
  counter := fun _ => .env
  rejects h := by
    have := (located_iff _ _ _).mp (h (fun _ s => Orm.Statement.noRows s) Outside.still)
      (.write (Orm.Txn.step (.delete ({} : Orm.Delete specTable)) (fun _ => (.done () : Orm.Txn Unit Unit))))
      rfl ⟨[("t", [[]])], 0, 0, 0, fun _ => 0, (), [], fun _ => .empty⟩
    exact absurd (congrArg List.length (congrArg (fun rs => Orm.Rows.table rs "t") this)) (by decide)

/-! ## The native host -/

/-- **What the environment supplies at one step of one request** on the
native host. Chosen, in every theorem, by an adversary. -/
structure Input (Ω : Type) where
  /-- The wall clock's reading (`now`). -/
  clock : Nat
  /-- The millisecond within that second (`nowMs` answers their composition,
  so its second is `now`'s: one reading). -/
  clockSub : Fin 1000 := 0
  /-- The application's clock (`appNow`). -/
  appClock : Nat
  /-- The CSPRNG's bytes (`random n`). -/
  draw : ByteArray
  /-- How SQLite answers each statement, from the rows it runs against. -/
  ans : Answers
  /-- A database failure at this transaction: busy past its retries, a
  constraint, a failed COMMIT. Rolled back; the body's own abort is
  `commitOn`'s. -/
  fault : Option Orm.OrmErr
  /-- The peers' state, for a registered operation. -/
  outside : Ω
  /-- **The crypto host's answers**: any — the
  serializable-writes theorem quantifies over them, as over the clocks. A crypto
  operation is `env`: it touches no row. (A verification's answer is a
  `Verdict`, so even an adversarial environment answers it correctly.) -/
  crypto : (o : Crypto.Prim.Op) → o.Ret

/-- **SQLite never invents a row** (`Orm.Rows.AnswersSoundly`): every SELECT,
against every image of the rows, returns only projections of rows its WHERE
holds of — not that it returns all of them — and every `INSERT … ON CONFLICT
DO NOTHING RETURNING` returns a row only when it inserted one. -/
def Input.Sound {Ω : Type} (i : Input Ω) : Prop := ∀ db, Orm.Rows.AnswersSoundly db (i.ans db)

/-- A transaction on the native host: rolled back with the fault, or run as
one transaction on the rows. -/
def Input.commit {Ω ε α : Type} (i : Input Ω) (t : Orm.Txn ε α) (rows : Orm.Rows) :
    Except (Orm.TxnErr ε) α × Orm.Rows :=
  match i.fault with
  | some f => (.error (.db f), rows)
  | none => t.commitOn i.ans rows

/-- **The native host**: the rows are the store; every transaction is one
atomic step on them; everything else is answered by the environment. -/
abbrev host (O : Outside) : Host.{1, 0} sig cls where
  S := Orm.Rows
  E := { i : Input O.Ω // i.Sound }
  answer
    | .read _, h, _ => absurd h.symm Locus.env_ne_store
    | .write _, h, _ => absurd h.symm Locus.env_ne_store
    | .now, _, e => e.1.clock
    | .nowMs, _, e => unixMs e.1.clock e.1.clockSub
    | .appNow, _, e => e.1.appClock
    | .random _, _, e => e.1.draw
    | .registered P _ o, _, e => (O.answer P o e.1.outside).1
    | .cachedRead _ _, h, _ => absurd h.symm Locus.env_ne_store
    | .emit _, _, _ => ()
    | .declared d o, _, e => (O.answer d.P o e.1.outside).1
    | .crypto o, _, e => e.1.crypto o
  txn
    | .read r, _, e, rows => e.1.commit r.toTxn rows
    | .write t, _, e, rows => e.1.commit t rows
    | .now, h, _, _ => absurd h Locus.env_ne_store
    | .nowMs, h, _, _ => absurd h Locus.env_ne_store
    | .appNow, h, _, _ => absurd h Locus.env_ne_store
    | .random _, h, _, _ => absurd h Locus.env_ne_store
    | .registered _ _ _, h, _, _ => absurd h Locus.env_ne_store
    | .cachedRead c rest, _, e, rows => e.1.commit (c.readsWith rest).toTxn rows
    | .emit _, h, _, _ => absurd h Locus.env_ne_store
    | .declared _ _, h, _, _ => absurd h Locus.env_ne_store
    | .crypto _, h, _, _ => absurd h (by cases ‹Crypto.Prim.Op› <;> exact Locus.env_ne_store)

@[simp] theorem host_write (O : Outside) {e α : Type} (t : Orm.Txn e α) (x : (host O).E) (rows : Orm.Rows) :
    (host O).step (.write t) x rows = x.1.commit t rows :=
  (host O).step_store (o := .write t) rfl x rows

@[simp] theorem host_read (O : Outside) {α : Type} (r : Orm.Reads α) (x : (host O).E) (rows : Orm.Rows) :
    (host O).step (.read r) x rows = x.1.commit r.toTxn rows :=
  (host O).step_store (o := .read r) rfl x rows

/-- **A read leaves the rows as they were**, faulted or not. -/
theorem host_read_rows (O : Outside) {α : Type} (r : Orm.Reads α) (x : (host O).E) (rows : Orm.Rows) :
    ((host O).step (.read r) x rows).2 = rows := by
  rw [host_read]; unfold Input.commit
  split
  · rfl
  · exact Orm.Reads.commitOn_rows _ r rows

/-- **Without a fault, a store operation of the native host is the model's
step on the rows** (`Effect.step`, against which the dispatcher's
interpreter is proved, `exec_model`), at the input's answer function. -/
theorem host_txn_model (O : Outside) {o : sig.Op} (h : cls o = .store) (x : (host O).E)
    (hf : x.1.fault = none) (w : World O.Ω) :
    (host O).txn o h x w.rows = ((step x.1.ans O o w).1, (step x.1.ans O o w).2.rows) := by
  cases o with
  | read r => simp only [host, Input.commit, hf]; rfl
  | write t => simp only [host, Input.commit, hf]; rfl
  | now => exact absurd h Locus.env_ne_store
  | nowMs => exact absurd h Locus.env_ne_store
  | appNow => exact absurd h Locus.env_ne_store
  | random n => exact absurd h Locus.env_ne_store
  | registered P r o => exact absurd h Locus.env_ne_store
  | cachedRead c rest => simp only [host, Input.commit, hf]; rfl
  | emit e => exact absurd h Locus.env_ne_store
  | declared d o => exact absurd h Locus.env_ne_store
  | crypto o => exact absurd h (by cases o <;> exact Locus.env_ne_store)

/-- **A cached read on the native host is its read** (the cached-read rule): the serializable-writes
theorem's store step for `cachedRead c` is the one for `read c.reads`, faulted
or not — the host's memory is no part of the store, and nothing a schedule can
do to a cached read differs from what it can do to the read. -/
@[simp] theorem host_cachedRead (O : Outside) {α ρ : Type} (c : Cached α) (rest : c.recipe.Key → Orm.Reads ρ)
    (x : (host O).E) (rows : Orm.Rows) :
    (host O).step (.cachedRead c rest) x rows = (host O).step (.read (c.readsWith rest)) x rows := by
  rw [(host O).step_store (o := .cachedRead c rest) rfl x rows, host_read]

/-- **A transaction body that spares table `n` leaves it as it was**, on the
native host, faulted or not. -/
theorem Input.commit_table {Ω ε α : Type} (i : Input Ω) {t : Orm.Txn ε α} {n : String}
    (ht : Orm.Txn.WritesOnly (Orm.Statement.Spares n) t) (rows : Orm.Rows) :
    (i.commit t rows).2.table n = rows.table n := by
  unfold Input.commit
  split
  · rfl
  · exact Orm.Txn.commitOn_table _ ht rows

/-- …and one that only shrinks it leaves a subset of its rows. -/
theorem Input.commit_table_sub {Ω ε α : Type} (i : Input Ω) {t : Orm.Txn ε α} {n : String}
    (ht : Orm.Txn.WritesOnly (Orm.Statement.Shrinks n) t) (rows : Orm.Rows) :
    ∀ r ∈ (i.commit t rows).2.table n, r ∈ rows.table n := by
  unfold Input.commit
  split
  · exact fun _ h => h
  · exact Orm.Txn.commitOn_table_sub _ ht rows

/-! ## One table, as a part of the store -/

/-- **Table `n` of the rows**, as a part of the native host's store — what a
property about one table projects onto. A lawful lens (`Orm.Rows.setTable`). -/
abbrev tablePart (n : String) : Part Orm.Rows (List Orm.Row) where
  get rows := rows.table n
  set rows rs := rows.setTable n rs
  get_set rows rs := Orm.Rows.table_setTable n rs rows
  set_get rows := Orm.Rows.setTable_table n rows

end Ndugueo.Effect
