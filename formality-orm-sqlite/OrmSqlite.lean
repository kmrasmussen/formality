-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

/-
OrmSqlite — formality-orm on SQLite: the native backend.

formality-orm is C-free: a table's declaration, `Statement`/`Row`/`Txn`, the
backend interface (`Orm.Backend`, `Orm.Statement.toWire`) and every theorem are
its. What needs leansqlite — reading a row through a `Stmt`, executing a
statement, a connection that serialises its own use, the boot-time drift check
against a real file — is this package, and it requires the core, never the other
way round (the same split as formality-authz-sqlite's).

The modules are `OrmSqlite.*`, a root of their own: Lean resolves a module's
root component to ONE `LEAN_PATH` entry, so two packages cannot share `Orm`.
The namespaces did not change — `Orm.Conn`, `Orm.sqliteBackend`, `Orm.readRow`
are still in `namespace Orm`, declared by `OrmSqlite.Run` and `OrmSqlite.Decode`.
So an app moves with one import line per module, and no identifier changes.

A second backend sits beside this one, not under it: a backend for a Cloudflare
Worker runs the SAME `Orm.transact` over a Durable Object's SQLite through a JS
driver, and needs only the core. This backend is the reference such a crossing is
compared against, statement by statement.
-/
public import Orm
public import OrmSqlite.Decode
public import OrmSqlite.Run
public import OrmSqlite.Async
public import OrmSqlite.Drift
public import OrmSqlite.Theory
