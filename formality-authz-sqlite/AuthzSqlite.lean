-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import AuthzSqlite.SqlBinding
public import AuthzSqlite.FamilySql
public import AuthzSqlite.Sql
public import AuthzSqlite.SqlDiff
public import AuthzSqlite.Database
public import AuthzSqlite.SqlSnapshot

public section
@[expose] section

/-!
# formality-authz-sqlite — the PEP on SQLite

The SQL half of [`formality-authz`](../formality-authz), split out so the
authorization model itself links no database (decided 2026-11-22: the protocol packages run on Workers, so the
protocol release links no C).

| module | what |
|---|---|
| `AuthzSqlite.SqlBinding` | the generic runner: what an application supplies (`Authz.Sql.SqlBinding`), the transaction the PEP runs in, and the refinement theorems relative to `Faithful` |
| `AuthzSqlite.Database` | SQLite as an `Authz.DelegatedWrite.Database` (`SqlBinding.toDatabase`) and the delegated-write sentence of it (`toDatabase_sound`), relative to SQLite answering exactly and two per-binding decode obligations |
| `AuthzSqlite.SqlSnapshot` | the contact-landlord binding's `SnapshotExact`, PROVED (`binding_snapshotExact`): a canonical order on both sides of an order-blind answer, unique keys (`KeysUnique`), bounded model numbers. Refuted until v0.6.3 |
| `AuthzSqlite.FamilySql` | family revocation on SQLite (token exchange's rows, `revokeFamiliesTxn`) |
| `AuthzSqlite.Sql` | the contact-landlord example's binding — the instance, and its end-to-end theorems |
| `AuthzSqlite.SqlDiff` | the differential oracle: the model PEP and a real SQLite file on the same plans |

The module root is `AuthzSqlite`; the namespaces stay `Authz.Sql` (the
`Jose`/`JoseOpenssl` precedent: two packages cannot share a module root, and
the names are the model's), so every theorem keeps the name it had and only
its module moved. Executables: `authzrace` (the budget and revocation under
concurrency, on a SQLite file in /tmp), `authzdiff` (the differential oracle)
and `authzsqlitetest` (the SQL column codecs).
-/
