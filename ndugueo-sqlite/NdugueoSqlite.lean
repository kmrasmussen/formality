-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoSqlite.Db
public import NdugueoSqlite.EffectDb

/-!
# `NdugueoSqlite` — Ndugueo on SQLite

The database half of Ndugueo, split out so the framework core links no C.
`ndugueo` requires neither
`leansqlite` nor `formality-orm-sqlite`: building the core, or a Worker host
beside it, never compiles `sqlite3.c`. What needs a database is here:

* `NdugueoSqlite.Db` (namespace `Ndugueo`) — the hand-written `Ndugueo.Db`
  connection wrapper over leansqlite, in `ContextAsync`.
* `NdugueoSqlite.EffectDb` (namespace `Ndugueo.EffectDb`) — an app's
  capabilities from formality-orm connections (`caps`, `reader`, `writer`),
  and the one stated axiom, `sqliteSerializableWrites`, with the opaque
  `Reaches` it is stated over.

Module names carry the package's root (`NdugueoSqlite.*`) because Lean resolves
a module's first component to ONE `LEAN_PATH` entry, so two packages cannot
share `Ndugueo`; namespaces did not change (the `formality-orm-sqlite`
precedent), so no theorem name moved.
-/
