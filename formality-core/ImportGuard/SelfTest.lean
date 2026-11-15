-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import ImportGuard
import Spec
import ModuleView.Fixture.Mint
import ImportGuard.Fixture.Planted
import ImportGuard.Fixture.MetaOnly
import ImportGuard.Fixture.Via

/-! # `#forbid_imports`, seen failing and seen passing

A check never seen to fail is not yet a check. This file imports `Spec` (and,
through `ImportGuard`, `Lean`), so forbidding either must fail and name the
module; forbidding a root nothing here imports must pass. -/

/--
error: layering violation: this module's import closure contains [Spec], under forbidden root(s) [Spec]
-/
#guard_msgs in
#forbid_imports Spec

/-- info: import closure clear of [Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oidc Auth

-- Component-wise prefixes: `Spe` is not a prefix of `Spec`, `Oauth` is not
-- one of `OauthAs.Db`, and `Lean` IS one of `Lean.Elab`. `#guard`, not
-- `decide`: `Name` equality is `@[extern]` and does not reduce in the kernel.
#guard ImportGuard.offenders #[`Spec, `Lean.Elab] #[`Spe] == #[]
#guard ImportGuard.offenders #[`OauthAs.Db, `Oauth.State] #[`Oauth] == #[`Oauth.State]
#guard ImportGuard.offenders #[`Spec, `Lean.Elab] #[`Lean] == #[`Lean.Elab]

/-! ## Inside a `module`, `#forbid_imports` refuses (FP-196)

`ModuleView.Fixture.Mint` imports `ModuleView.Fixture.Dep` without `public`.
At the private level — this file — the closure contains `Dep`, so forbidding
it fails, as it must. At the exported level, where a `module` importing `Mint`
is elaborated, `Dep` is not loaded: the same command would say "clear". So
there it must refuse. Run by its own elaborator (`elabForbidImports`) in an
environment Lean assembled at that level. The root is built with `mkIdent`,
not quoted: a quoted identifier carries macro scopes, a root with macro
scopes is a prefix of nothing, and the planted run below first passed for
that reason alone (seen while writing this). Deleting the `refuseInModule` line
turns the refusal below into `import closure clear of
[ModuleView.Fixture.Dep]` — done once; `studies/module-system/NOTES.md` §13. -/

/--
error: layering violation: this module's import closure contains [ModuleView.Fixture.Dep], under forbidden root(s) [ModuleView.Fixture.Dep]
-/
#guard_msgs in
#forbid_imports ModuleView.Fixture.Dep

/--
error: #forbid_imports refuses to run inside a `module`. Here the environment is built at the exported level, so a module's non-`public` imports are not loaded, so they are not in `moduleNames` and a forbidden module reached through one would pass; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #forbid_imports module-aware first and lift this refusal in the same change (FP-196).
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  let stx ← `(command| #forbid_imports $(Lean.mkIdent `ModuleView.Fixture.Dep))
  Formality.ModuleView.withEnvironment env (ImportGuard.elabForbidImports stx)

/-! ## `#forbid_runtime_imports`: the run-time closure, seen failing and passing

`Planted` imports `Std.Http.Server`; `MetaOnly` `meta import`s it; `Via`
reaches it only through a private import of `Planted`. All three are loaded
here, so `#forbid_imports Std.Http.Server` fails for this file whatever the
fixture — the reason the run-time command exists. -/

/--
error: layering violation: this module's import closure contains [Std.Http.Server.Config,
 Std.Http.Server.Handler,
 Std.Http.Server.Connection,
 Std.Http.Server], under forbidden root(s) [Std.Http.Server]
-/
#guard_msgs in
#forbid_imports Std.Http.Server

-- The planted run-time import is refused, with the path it is reached by.
/--
error: layering violation: the run-time import closure of ImportGuard.Fixture.Planted contains [Std.Http.Server,
 Std.Http.Server.Config,
 Std.Http.Server.Handler,
 Std.Http.Server.Connection], under forbidden root(s) [Std.Http.Server]; the first is reached as ImportGuard.Fixture.Planted → Std.Http.Server
-/
#guard_msgs in
#forbid_runtime_imports from ImportGuard.Fixture.Planted : Std.Http.Server

-- Through a private import, too: the walk reads headers, not `moduleNames`.
/--
error: layering violation: the run-time import closure of ImportGuard.Fixture.Via contains [Std.Http.Server,
 Std.Http.Server.Config,
 Std.Http.Server.Handler,
 Std.Http.Server.Connection], under forbidden root(s) [Std.Http.Server]; the first is reached as ImportGuard.Fixture.Via → ImportGuard.Fixture.Planted → Std.Http.Server
-/
#guard_msgs in
#forbid_runtime_imports from ImportGuard.Fixture.Via : Std.Http.Server

-- A `meta import` is compile-time: not followed.
/-- info: run-time import closure of ImportGuard.Fixture.MetaOnly clear of [Std.Http.Server] -/
#guard_msgs in
#forbid_runtime_imports from ImportGuard.Fixture.MetaOnly : Std.Http.Server

-- A root this file does not import cannot be walked: refused, not "clear".
/--
error: #forbid_runtime_imports: ModuleView.Fixture.Nowhere is not imported here, so its closure cannot be walked; import it
-/
#guard_msgs in
#forbid_runtime_imports from ModuleView.Fixture.Nowhere : Std.Http.Server

/-! The walk on its own: an edge map with a meta edge, a private chain and a
header that is missing. -/

open Lean in
def walkFixture (m : Name) : Option (Array Import) :=
  if m == `A then some #[{ module := `B, isExported := false }, { module := `M, isMeta := true }]
  else if m == `B then some #[{ module := `C }]
  else if m == `C then some #[]
  else none

#guard (ImportGuard.runtimeClosure walkFixture `A 10).reached.map (·.1) == #[`A, `B, `C]
#guard (ImportGuard.runtimeClosure walkFixture `A 10).path `C == [`A, `B, `C]
#guard (ImportGuard.runtimeClosure walkFixture `A 10).unseen.isEmpty
-- A reached module with no header is reported, never a leaf.
#guard (ImportGuard.runtimeClosure (fun m => if m == `A then some #[{ module := `X }] else none) `A 10).unseen == #[`X]
-- Too little fuel is recorded, not returned as a smaller closure.
#guard (ImportGuard.runtimeClosure walkFixture `A 1).exhausted

/--
error: #forbid_runtime_imports refuses to run inside a `module`. Here the environment is built at the exported level, so a module's non-`public` imports are not loaded, so their headers are not here to walk and the closure could not be followed through them; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #forbid_runtime_imports module-aware first and lift this refusal in the same change (FP-196).
-/
#guard_msgs in
run_cmd do
  let env ← Formality.ModuleView.importAsModule #[`ModuleView.Fixture.Mint]
  let stx ← `(command| #forbid_runtime_imports from $(Lean.mkIdent `ModuleView.Fixture.Mint) : $(Lean.mkIdent `ModuleView.Fixture.Dep))
  Formality.ModuleView.withEnvironment env (ImportGuard.elabForbidRuntimeImports stx)
