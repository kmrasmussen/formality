# ndugueo-sqlite

[Ndugueo](../ndugueo) on SQLite: the database half of the framework, split out so
the framework core links no C.

| module | what |
|---|---|
| `NdugueoSqlite.Db` | `Ndugueo.Db`: the connection wrapper over leansqlite, in `ContextAsync` |
| `NdugueoSqlite.EffectDb` | `Ndugueo.EffectDb.caps`/`reader`/`writer`: an app's effect capabilities from formality-orm connections, and the one stated axiom `sqliteSerializableWrites` |
| `NotesApp.Notes` | the notes app's handlers, as a library: `examples`' `notes` executable serves them, and the TypeScript client's generator uses them as its app fixture |
| `test/DbTest.lean` | `dbtest`: `Ndugueo.Db` against a real SQLite |

An app that needs a database requires this package (`[[require]] name =
"ndugueo-sqlite"`) and imports `NdugueoSqlite`. `ndugueo` itself requires neither
`leansqlite` nor `formality-orm-sqlite`.

## Depending on it

`ndugueo-sqlite` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "ndugueo-sqlite"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "ndugueo-sqlite"
```

or in a `lakefile.lean`:

```lean
require «ndugueo-sqlite» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "ndugueo-sqlite"
```

It requires `ndugueo`, `formality-core`, `formality-effects`, `formality-orm`, `formality-orm-sqlite`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
