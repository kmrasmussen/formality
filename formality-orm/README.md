# formality-orm

Compile-time-typed SQL for Lean 4, with no C: the package links no database. A table's column list is a Lean value, and the `CREATE TABLE` text, the `SELECT` text, the row's Lean type and the row decoder are all computed from that one value, so the SQL and the decoder cannot disagree. A typo'd column, a value of the wrong type, the wrong number of INSERT values or a row structure whose fields are out of order is a compile error rather than a runtime `badRow`.

## Status

Working: the SQL layer of this project's stack — this is its pure core; the SQLite backend is [`formality-orm-sqlite`](../formality-orm-sqlite) (split out 2026-11-22), and a Cloudflare Worker's storage backend plugs in beside it (it runs `Orm.transact` over a Durable Object's SQLite and needs only this package), used by the applications it serves for their tables, their transactions and their authorization decisions. Since it began it has gained row structures (`derive_row%`), transactions and constraints (`Orm.Txn`, `Orm.Constraint`), read-only connections and bodies (`Conn .readOnly`, `Orm.Reads`, `Conn.read`), statements as data with a row-model semantics (`Orm.Statement`, `Orm.Rows`), and table footprints (`Orm.TableFootprint`).

Proved, in `Orm.Theory`: the columns a generated SELECT names are exactly the columns the row decoder reads, in order (`select_projection_is_what_decoder_reads`), where "the decoder reads" means the read plan (`Orm.ReadPlan`) the real decoder is proved equal to (`readRowFrom_eq_planned`, in formality-orm-sqlite — it mentions a leansqlite `Stmt`); every projected column belongs to the table (`select_columns_mem_table`, `decoder_reads_only_table_columns`); a SELECT binds exactly as many parameters as its WHERE clause has placeholders (`select_params_match_placeholders`). `decoder_agreement_spec` states the same agreement as a `Formality.Spec`, whose counter is the declaration-order decoder a refactor actually produces.

`Orm.TxnTheory` proves what the transaction combinator does with whatever the database answers: a failed body is never committed (`transact_never_commits_failure`), every attempt closes its transaction (`transact_always_closes`), a retry happens only on `busy` (`transactRetrying_only_busy`), and only `busy` (`transactRetrying_bounded`). `Orm.RowBackend` proves that `transact` at the row model *is* `Txn.commitOn` (`transact_rowBackend`), so the model semantics is the code's, not a description beside it. `Orm.ConstraintTheory` proves an undeclared column is fatal exactly when an `INSERT` that omits it cannot succeed (`classifyExtra_fatal_iff`). `Orm.Key` proves the text key decodes to the tuple it encodes (`decode_encode`) and is injective (`encode_injective`).

The honest wall: the layer proves the SQL text and the decoder agree with *each other*, not with the database file. `readValue` (formality-orm-sqlite) bottoms out in leansqlite's `columnInt64` and its siblings — `IO` primitives implemented in C, whose behaviour is an axiom of the FFI — and SQLite applies its own type affinity, so a TEXT value in a column declared INTEGER comes back without an error. `OrmSqlite.Drift`'s boot check (`verifySchema`; its portable half is `Orm.Drift.Portable`) narrows that gap by comparing the declaration with `PRAGMA table_info` at start-up; it is a check, not a guarantee, and it reads the schema, never the rows.

## What is here

| module | what it owns |
|---|---|
| `Orm.Schema` | `SqlType`, `Column`, `Param`, `OrmErr` — the values everything else is computed from |
| `Orm.Table` | `Table`: a name, its columns, and the checks a declaration must pass |
| `Orm.Table.Analysis` | the pure analysis of a declaration the elaborators and the drift check share |
| `Orm.Constraint` | indexes, UNIQUE constraints and foreign keys, as values |
| `Orm.Query` | `ColRef`, `col%`, `Select`, `Cond`: a query is a value whose row type is computed |
| `Orm.Write` | `Insert`, `Update`, `Delete`, and the DDL they and a table render |
| `Orm.ReadPlan` | the decoder's access pattern as a pure value (`readPlan`); the decoder itself is `OrmSqlite.Decode` |
| `Orm.Row` | `derive_row%`: a structure whose field types are checked against the schema |
| `Orm.Statement` | a statement as data, and `exec`'s answer type per statement |
| `Orm.Wire` | a statement as plain data, for a store reached from another language |
| `Orm.Rows` | the row model: what a statement means on rows, and the assumptions it rests on |
| `Orm.Txn` | `Txn ε α`: a transaction body that can only talk to the database |
| `Orm.RowBackend` | the `Backend` of the row model, and what a host must prove to be one |
| `Orm.Reads` | a body that can only read, by type |
| `Orm.Drift.Portable` | the same check over any store that runs a statement as data |
| `Orm.Theory` | the decoder/projection agreement, and its `Formality.Spec` |
| `Orm.TxnTheory` | what `transact` does, over every answer a database could give |
| `Orm.ConstraintTheory` | the drift rules, as theorems |
| `Orm.Cost` | a statement's cost, and metering a connection |
| `Orm.TableFootprint` | which tables a transaction writes, and what that leaves alone |
| `Orm.Key` | a tuple of strings as one text primary key, proved injective |
| `Orm.All` | the run-time import closure, pinned: no module of it imports `Lean` |

`OrmExample/Txn` is the pure worked example: two races a marketplace app found, as tables and transaction bodies. The rest of the worked example — `Notes`, `Feed`, `Demo` and the `Negative*` `#guard_msgs` blocks that assert the exact compiler error for each mistake the layer exists to refuse — runs against a connection and lives in `formality-orm-sqlite/OrmSqliteExample/`.

## Why a core and a backend

The package requires `formality-core` and nothing else, and `Orm.All` pins its import closure clear of `SQLite` and `OrmSqlite`. The native half — the `Stmt` decoder, `Conn` with its lock, retries and meter, the async bridge, the drift check against a file, the demos and the race test — is [`formality-orm-sqlite`](../formality-orm-sqlite), which requires this package and never the other way round. The module root there is `OrmSqlite`; the namespaces stayed `Orm`, so an application moves with one import line per module (`import Orm.Run` → `import OrmSqlite.Run`) and no identifier changes.

## Building and using

Through the build service (`fbz-service build --targets "//formality-orm/..."`) or, in the dev shell, `lake build` (`Orm`, `OrmExample`). The executables (`ormsqlite-demo`, `driftwrite`, `txnrace`) are formality-orm-sqlite's.

`OrmExample` is a default target on purpose: it is the pure example the native package's negative tests build on.

It depends on [formality-core](../formality-core) (`Formality.Spec` and the suite harness) and on nothing else; leansqlite is formality-orm-sqlite's. Migrations are not this package's: `Orm.Drift.Portable` checks a schema, and a migration tool decides how a database reaches it.

## A mistake is a compile error, not a runtime `badRow`

The seven bug classes the package began with are asserted by `#guard_msgs` in `formality-orm-sqlite/OrmSqliteExample/Negative*.lean`, each beside its positive control: a typo'd column name, a column of the wrong type, a row structure with the wrong arity, a field order that swaps two same-typed columns, an INSERT whose value count differs from its target, an UPDATE that omits a NOT NULL column's value, and a nullable column declared non-`Option`. The assertion is exact compiler output, so the build fails if any of them starts compiling.

`derive_row%` is the half that closes the tuple: `Post.ofRow` takes exactly the row type of `Post.rowColumns`, so a row from a different projection is a different type and does not compile.

## Depending on it

`formality-orm` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-orm"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-orm"
```

or in a `lakefile.lean`:

```lean
require «formality-orm» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-orm"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
