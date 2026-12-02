-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Effect
public import Effects.Locus
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time: `Ndugueo.All` walks the
-- closure (`#forbid_runtime_imports … : Lean`); this is the compiler's rule.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Ndugueo.EffectLocus` — which of a handler's operations touch the one store

formality-effects' serializable-writes theorem (`Effects.Serializable`) is
stated over a classification of operations into `store` — the one
store all requests share, touched as ONE atomic step — and `env` — answered by
the environment, never changing the store (`Effects.Locus`). Ndugueo's table,
and the one check it owes: the
database operation is THE store transaction, on both hosts — natively one
`BEGIN IMMEDIATE`/`DEFERRED` transaction under the connection lock, on a
Worker one `transactionSync` bracket (the Worker host's obligation 9).

* **`locus`** — `dbRead` and `dbWrite` are `store`, a cached read
  (`Op.cachedRead`, the cached-read rule) included: it is `dbRead`, so the discipline counts it
  whatever memory the host answers it from. A read is a transaction too: the
  at-most-one discipline is "at most one of {read, write}", because a read
  then a write is check-then-act. The clocks, entropy, the log (`emit` never
  touches the rows) and every registered or declared primitive (a peer: a
  SECOND store no theorem here composes) are `env`.
* **`located`** — the classification's obligation, `Effects.Located`, on
  Ndugueo's own model (`Effect.model ans O`, for EVERY answer function and
  every lawful outside): an `env` operation leaves the rows as they were. With
  it `Effects.model_serializable` applies to every route program on the model.

What it does not do: decide which routes satisfy the discipline
(`Effects.AtMostOne`), per route, which is the census's next column; nor make
the discipline a type (the three-phase route, a design decision).
-/

namespace Ndugueo.Effect

/-- **Where each kind acts**: the database is the store. -/
def locus : Kind → Effects.Locus
  | .dbRead => .store
  | .dbWrite => .store
  | .clock => .env
  | .entropy => .env
  | .registered _ => .env
  | .log => .env
  | .compute => .env

theorem locus_store_iff (k : Kind) : locus k = .store ↔ k = .dbRead ∨ k = .dbWrite := by
  cases k <;> simp [locus]

/-- **The rows**, as the part of the model's world the store is. -/
def rowsPart (Ω : Type) : Effects.Part (World Ω) Orm.Rows where
  get w := w.rows
  set w r := { w with rows := r }
  get_set _ _ := rfl
  set_get _ := rfl

/-- **The classification's obligation, discharged**: every operation `locus`
calls `env` leaves the rows as they were — for every answer function and
every lawful outside. -/
theorem located (ans : Answers) (O : Effects.Outside) :
    Effects.Located (σ := sig) locus (model ans O) (rowsPart O.Ω) := by
  refine (Effects.located_iff (σ := sig) locus (model ans O) (rowsPart O.Ω)).mpr ?_
  intro o hl w
  cases o with
  | read r => simp [locus] at hl
  | write t => simp [locus] at hl
  | now => rfl
  | nowMs => rfl
  | appNow => rfl
  | random n => rfl
  | registered P r o => rfl
  | cachedRead c rest => simp [locus] at hl
  | emit e => rfl
  | declared d o => rfl
  | crypto o => cases o <;> rfl

/-- The footprint of a route that reads the clock and draws, and touches no
store — decidable where the route is written. -/
example : Effects.NoStore locus [Kind.clock, .entropy] := by decide

end Ndugueo.Effect
