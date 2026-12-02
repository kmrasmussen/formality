-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import NdugueoSqlite
import ImportGuard

/-!
# `NdugueoSqlite.All` — the package's audits, and the gate's census root

Plain on purpose: `#forbid_runtime_imports` refuses inside a `module`.

The database bridge is outside the framework core and must stay a layer over
it: it adds SQLite to the core's run-time closure and nothing else. The core's
own pins (`Ndugueo.All`) hold for the core; these hold for what this package
adds — no `Std.Http` server (serving is a host's) and no `Lean*` module.
-/

/-- info: run-time import closure of NdugueoSqlite clear of [Std.Http.Server, Std.Http.Protocol, Std.Http.Transport] -/
#guard_msgs in
#forbid_runtime_imports from NdugueoSqlite : Std.Http.Server Std.Http.Protocol Std.Http.Transport

/-- info: run-time import closure of NdugueoSqlite.EffectDb clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from NdugueoSqlite.EffectDb : Lean

/-- info: run-time import closure of NdugueoSqlite.EffectDb clear of [NdugueoTesting] -/
#guard_msgs in
#forbid_runtime_imports from NdugueoSqlite.EffectDb : NdugueoTesting

/-! **`NdugueoSqlite.Db` is not in the `Lean` pin, and that is a finding, not a
choice.** The whole package's run-time closure reaches `Lean` through the
binding itself — `NdugueoSqlite.Db → SQLite → SQLite.QueryParam →
Lean.Elab.Command` (leansqlite imports `Lean` at run time) — which the pin on
the old `Ndugueo.EffectDb` never saw, because the bridge reaches SQLite through
`OrmSqlite.Run`, whose closure `OrmSqlite.All` pins clear of `Lean`. So
`Ndugueo.Db` and the `notes`/`dbtest` executables link libLean; the capability
bridge does not. -/
