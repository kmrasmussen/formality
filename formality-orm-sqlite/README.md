# formality-orm-sqlite

[`formality-orm`](../formality-orm) on SQLite: the native backend over
[leansqlite](https://github.com/leanprover/leansqlite) — the row decoder that reads a
`Stmt`, `Conn` (one lock, `BEGIN IMMEDIATE`, bounded retry on `busy`, the meter,
read-only connections), its `ContextAsync` twin, and the boot-time drift check
against a real file — with the race test and the compile-error assertions that
need a connection. The demos and the drift check's driver are the `examples`
package's since 2026-11-22.

## Why a package of its own

`formality-orm` is C-free: a table declaration, `Statement`/`Row`/`Txn`, the backend
interface and every theorem name no database. A Cloudflare Worker runs the same
`Orm.transact` over a Durable Object's SQLite through a JS driver
(`NdugueoWorkers.Db.storeBackend`), so it needs the core and never this package.
This package requires the core, never the other way round.

| module | what |
|---|---|
| `OrmSqlite.Decode` | `readRow`/`readRowFrom`: the row decoder at a leansqlite `Stmt`, and `decodeByPlan` |
| `OrmSqlite.Run` | `Conn`, `ConnConfig`, `sqliteBackend`, transactions, the meter, read-only access |
| `OrmSqlite.Async` | the same capability record in `ContextAsync`, off the event loop |
| `OrmSqlite.Drift` | the boot-time schema check, at leansqlite (`Orm.Drift.Portable` at a real file) |
| `OrmSqlite.Theory` | `readRowFrom_eq_planned`: the real decoder IS the plan-driven decoder |
| `OrmSqlite.All` | the run-time import closure, pinned: no module of it imports `Lean` |
| `OrmSqliteExample/` | `Notes`, `Feed`, `Demo` and the `Negative*` `#guard_msgs` blocks |

The module root is `OrmSqlite`; the namespaces stay `Orm`, so `Orm.Conn` is still
`Orm.Conn` and every theorem keeps the name it had.

## Building and using

Through the build service (`fbz-service build --targets "//formality-orm-sqlite/..."`)
or, in the dev shell, `lake build`. Executables: `txnrace` (two races against a
real file, before and after — the gate suite) and `txnprobe` (the SQLite
measurements behind `Orm.Txn` and `Orm.Constraint`, printing its numbers; run it
by hand). The demos (`ormsqlite-demo`, `ormsqlite-async`, `driftwrite`) are
`examples`' now. `tool/mutations.sh` holds the native half of the mutation table.

## Depending on it

`formality-orm-sqlite` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-orm-sqlite"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-orm-sqlite"
```

or in a `lakefile.lean`:

```lean
require «formality-orm-sqlite» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-orm-sqlite"
```

It requires `formality-core`, `formality-orm`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
