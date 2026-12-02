# formality-authz-sqlite

The PEP of [`formality-authz`](../formality-authz) on SQLite: the generic SQL
binding every application supplies once, family revocation for token exchange's
rows, the contact-landlord example's binding, and the differential oracle that runs the model PEP
and a real SQLite file on the same plans.

## Why a package of its own

[`formality-authz`](../formality-authz) is C-free and holds no SQL: its PEP, its
grants, its delegation and its introspection certificate name neither a database
nor an OpenSSL host, so a protocol server runs on a Worker. This package requires
it, never the other way round.

| module | what |
|---|---|
| `AuthzSqlite.SqlBinding` | `Authz.Sql.SqlBinding`: what an application supplies; the runner (`txnUnder`, `txnLoaded`, `txnIntrospected`); `txnLoaded_trace`/`_rows` and their introspection twins, relative to `Faithful` |
| `AuthzSqlite.FamilySql` | `revokeFamiliesTxn`, `exchange_insert`, the slice read: token exchange as rows on SQLite |
| `AuthzSqlite.Sql` | the contact-landlord example's binding (`Authz.Sql.binding`), `sendTxn_trace`, `sendEndpoint_inserts` |
| `AuthzSqlite.SqlDiff` | the differential oracle (`Authz.Sql.Diff`) |

The module root is `AuthzSqlite`; the namespaces stay `Authz.Sql`, so every
theorem keeps the name it had.

## Building and using

Through the build service (`fbz-service build --targets "//formality-authz-sqlite/..."`)
or, in the tree's dev shell, `lake build`. Executables: `authzsqlitetest` (the grant
row's columns), `authzdiff` (the model PEP and SQLite on the same plans), `authzrace`
(the budget and revocation under concurrency, on a SQLite file in /tmp).
`tool/mutations.sh` holds the SQL half of the mutation table.

## Depending on it

`formality-authz-sqlite` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-authz-sqlite"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-authz-sqlite"
```

or in a `lakefile.lean`:

```lean
require «formality-authz-sqlite» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-authz-sqlite"
```

It requires `formality-core`, `formality-authz`, `formality-oauth`, `formality-jose`, `formality-orm`, `formality-orm-sqlite`, `formality-oauth-openssl`, `formality-jose-openssl`, `formality-crypto-openssl`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
