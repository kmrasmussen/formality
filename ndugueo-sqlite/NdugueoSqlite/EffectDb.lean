-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Effect
public import Ndugueo.EffectHost
public import OrmSqlite.Run
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time: `Ndugueo.All` walks the
-- closure (`#forbid_runtime_imports … : Lean`); this is the compiler's rule.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Ndugueo.EffectDb` — an app's capabilities, from formality-orm connections

Outside the core on purpose: it imports `Orm.Run`, and so SQLite, and
`Ndugueo.lean` imports nothing that does (its docstring). An app on
formality-orm imports this module and sets

    effects := fun e => Ndugueo.EffectDb.caps e.reader e.conn

where `e.reader` was opened with `Orm.Conn.openReadOnly`. The TYPE is what
makes the reader honest: `Reader.ofConn` takes a `Conn .readOnly` and nothing
else, so the capability a safe route's interpreter holds
(`Effect.Caps.readHandlers`) is a connection SQLite itself refuses writes on —
the runtime twin of `Route.safeOk`, not a second claim of it.
-/

namespace Ndugueo.EffectDb

/-- **The read capability, from a read-only connection**: each `Reads` as one
`BEGIN DEFERRED` transaction (`Orm.Conn.reads`). -/
def reader (c : Orm.Conn .readOnly) : Effect.Reader := ⟨fun r => c.reads r⟩

/-- The write capability: each body as one `BEGIN IMMEDIATE` transaction,
retried on `busy` (`Orm.Conn.transaction`). -/
def writer (c : Orm.Conn) : Effect.Writer := ⟨fun t => c.transaction t⟩

/-- **An app's capabilities**: reads on the read-only connection, writes on
the read-write one, the wall clock. -/
def caps (ro : Orm.Conn .readOnly) (rw : Orm.Conn) : Effect.Caps :=
  { reader := reader ro, writer := writer rw }

/-! ## The one assumption about SQLite under concurrent requests

`Ndugueo.Effect.host` is the native host as `Effects.Serializable` sees it.
What the running server does is not a Lean term — threads, the connection
lock, SQLite's pager — so a theorem about a route's concurrent requests
cannot be proved of it, only relative to a statement of what it does. That
statement is the axiom below, and it is the only one: every theorem that
uses it says so in `#print axioms`, as `Tls.opensslVerifiesPeer` does for
TLS.

It says three things at once, and each has its own evidence:

* **serial transactions** (`SqliteSerializableWrites`, the authorization layer
  a stated design decision) — a body run by `Orm.Conn.transaction` (`BEGIN IMMEDIATE`,
  under the connection lock, retried whole on `busy`) or `Orm.Conn.reads`
  (`BEGIN DEFERRED`: a snapshot is a prefix of the writers' order) is one
  indivisible step against the one database, and nothing else changes it.
  Measured: `asrace` (8 concurrent redemptions of one code → exactly 1),
  `authzrace`, and the transaction probe's measurements.
* **writes as `Orm.Statement.exec` says**, on the row image `Orm.Rows`
  models (its module docstring lists what that image leaves out). Checked
  by the authorization layer's `authzdiff`.
* **sound answers** (`Ndugueo.Effect.Input.Sound`, `Orm.Rows.AnswersSoundly`):
  SQLite never invents a row — a SELECT returns only rows its WHERE holds
  of, and an `INSERT … ON CONFLICT DO NOTHING RETURNING`
  returns a row only when it inserted one. Not completeness, and not that
  `none` means a conflict. Measured: the authorization server's `asrace`, eight
  concurrent claims of one refresh digest → exactly one answered with a row.

A failed transaction — busy past its retries, a constraint, a failed COMMIT
— is in the host (`Input.fault`), so the axiom does not claim SQLite never
fails, only that a failure rolls back. -/

/-- **What the server can reach**, serving the requests of `w` — each
request's step machine interpreted with an app's capabilities (`caps`,
`Effect.Caps.handlers`), all against one SQLite database — observed at a
moment no transaction is open: the database's rows and where each request
is. No definition: what the running server does is not a Lean term. -/
opaque Reaches {n : Nat} {α : Type} (O : Effects.Outside) :
    Effects.World (Effect.host O) n α → Effects.World (Effect.host O) n α → Prop

/-- **The native server is the native host, run on some schedule**: whatever
it reaches is `Effects.Serial.run` of some interleaving of its requests' steps
on `Effect.host` — the three facts above. FFI, threads and SQLite: stated,
not provable. -/
axiom sqliteSerializableWrites {n : Nat} {α : Type} {O : Effects.Outside}
    {w w' : Effects.World (Effect.host O) n α} (h : Reaches O w w') :
    ∃ sch, w' = Effects.Serial.run sch w

end Ndugueo.EffectDb
