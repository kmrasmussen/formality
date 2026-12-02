-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import OrmSqlite
import ImportGuard

/-!
# `OrmSqlite.All` — the package's audits, and the gate's census root

Plain on purpose: `#forbid_runtime_imports` refuses inside a `module`, whose
environment is built at the exported level and so does not hold a module's
private imports (the shape `lake shake --fix` adds: `import Lean.Exception`).

The run-time closure of the native backend — leansqlite included — holds no
`Lean`: the ORM's metaprograms (`col%`, `derive_row%`, `read_only`) are
compile-time only, and an executable using the ORM does not link libLean.
(Moved with `OrmSqlite.Decode`, `Run`, `Async`, `Drift` from `Orm.All`'s walk,
which can no longer see them: the core reaches no leansqlite.)
-/

/-- info: run-time import closure of OrmSqlite clear of [Lean, Lake] -/
#guard_msgs in
#forbid_runtime_imports from OrmSqlite : Lean Lake
