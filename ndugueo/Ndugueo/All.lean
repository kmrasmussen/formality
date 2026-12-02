-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo
-- The surface gate's commands import the suite harness, so `Ndugueo` does not
-- import them; rooted here so the package builds and audits them.
import Ndugueo.Api.Gate.Run
import Ndugueo.ObservablePlain
import Ndugueo.KernelChecked
import NdugueoTesting
import ApiCompat
import ImportGuard
import Mints

/-!
# `Ndugueo.All`: the audit root

Plain: the package root plus the theorems that cannot live in a
`module` (`Ndugueo.ObservablePlain`), and the layering checks that refuse
inside one (`#forbid_runtime_imports`). The axiom census is rooted
here; the trust root stays `Ndugueo`.
-/

/-! ## The package does not contain a server

Serving is a host's, and each host is its own package depending on this one:
`ndugueo-native` (`Std.Http`'s server) and a Worker host on Cloudflare.
Since 2026-11-11
the native server is not here at all — a package boundary, which is stronger
than any check: `ndugueo` cannot import `ndugueo-native`. What the
checks below add is the run-time closure: nothing this package builds needs,
at run time, `Std.Http`'s server (`Std.Http.Server.*`), its HTTP/1.1 protocol
machine (`Std.Http.Protocol.*`) or its transport (`Std.Http.Transport`) — the
fourteen modules the native host adds. Pinned for the package root (`Ndugueo`,
every module an app imports), for `Ndugueo.Dispatch` (what a second host imports) and for
`Ndugueo.PipelineTheory` (the second host's theory).

What this does NOT pin, because it is not true: libuv. `Std.Async`
(`Std.Internal.UV` included) is in every closure here — the witness below,
and `Ndugueo.Dispatch`'s header for the three routes. -/

/-- info: run-time import closure of Ndugueo clear of [Std.Http.Server, Std.Http.Protocol, Std.Http.Transport] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo : Std.Http.Server Std.Http.Protocol Std.Http.Transport

/-- info: run-time import closure of Ndugueo.Dispatch clear of [Std.Http.Server, Std.Http.Protocol, Std.Http.Transport] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Dispatch : Std.Http.Server Std.Http.Protocol Std.Http.Transport

/-- info: run-time import closure of Ndugueo.PipelineTheory clear of [Std.Http.Server, Std.Http.Protocol, Std.Http.Transport] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.PipelineTheory : Std.Http.Server Std.Http.Protocol Std.Http.Transport

/-- info: run-time import closure of Ndugueo.RequestLine clear of [Std.Http.Server, Std.Http.Protocol, Std.Http.Transport] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.RequestLine : Std.Http.Server Std.Http.Protocol Std.Http.Transport

/-! ## The API-compatibility model does not depend on the framework

`ApiCompat` (formality-api-compat) is the model this framework's API gate is
proved against, split out of it so that a library needing the model — a tool
protocol's core, another framework's gate — needs no web framework. Ndugueo
depends on it, never the reverse. Three statements of that: the model's lakefile
has no `require` of this package, its `gate.json` refuses `ndugueo` in its
manifest closure, and this walk of its run-time import closure.

The walk lives here, in the package that depends on the model, because only here
is the framework's name a module a reader can follow. It lived in the model's own
`Workspace/Neutrality.lean` until 2026-12-02, built by a lakefile glob
(`Workspace.+`) the release left behind — and Lake stops on a glob whose
directory is missing, so the v0.6.0 clean clone could not build the model at
all (`Release.LakeGlob`). -/

/-- info: run-time import closure of ApiCompat clear of [Ndugueo] -/
#guard_msgs in
#forbid_runtime_imports from ApiCompat : Ndugueo

/-! ## The package links no C

The database half is a package of its own (`NdugueoSqlite.*`, split out on
2026-11-22): `Ndugueo.Db`, `Ndugueo.EffectDb`, the notes demo
and `dbtest` moved there, with the one axiom `sqliteSerializableWrites`. This
package requires no SQLite binding and no native storage backend, and this
file's whole import closure — every module any target of the package imports,
`meta` imports included — is under neither the SQLite binding (`SQLite`), the
ORM's native backend (`OrmSqlite`) nor `NdugueoSqlite`. A package boundary is
the stronger check (the lakefile has no require to import from); this is the
one that fails if a module, or a dependency's change, reintroduces the path
(seen to fail by pinning a root that IS in the closure). The ORM's
PURE modules (`Orm.Reads`, `Orm.Txn`, `Orm.Rows`) stay: the effect signature
names them. -/

/-- info: import closure clear of [SQLite, OrmSqlite, NdugueoSqlite] -/
#guard_msgs in
#forbid_imports SQLite OrmSqlite NdugueoSqlite

/-! ## No `Lean*` module at run time

The goal, "runtime JSON without `import Lean`", for the framework:
the run-time import closure of the package root, the dispatcher (what a second
host imports), the route type holds no `Lean*`
module. JSON is the stack's own — formality-rfc8259's value, parser and printer,
formality-json's codecs, formality-json-schema's validator — and every
deriving handler's `Lean.Elab` import is `meta`. Until 2026-11-12 each of these
closures held nineteen `Lean.Data.*` modules (all of them through
`Lean.Data.Json`: `ApiType`, a JSON-Schema deriving fork, every
refusal body), and an app's executable carried all of `Lean`.

Each module also carries `#lean_free_at_runtime`, the compiler's own rule; this
is the walk that names the path when it fails (seen failing on 2026-11-12, at
`Ndugueo → Ndugueo.Theory → Lean.Data.Json.Basic`, a leftover `import all`). -/

/-- info: run-time import closure of Ndugueo clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo : Lean

/-- info: run-time import closure of Ndugueo.Dispatch clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Dispatch : Lean

/-- info: run-time import closure of Ndugueo.Route clear of [Lean] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Route : Lean

/-! **The guard sees libuv**, and so this is the wall, stated as the check that
fails: the value's closure holds `Std.Internal.UV`. A check never seen to fail
is not yet a check; until 2026-11-11 the failing witness was `Ndugueo.Server`'s
closure holding `Std.Http.Transport`, which is `ndugueo-native`'s now
(`NdugueoNative.All`). -/

/--
error: layering violation: the run-time import closure of Ndugueo.Dispatch contains [Std.Internal.UV,
 Std.Internal.UV.Loop,
 Std.Internal.UV.Timer,
 Std.Internal.UV.TCP,
 Std.Internal.UV.UDP,
 Std.Internal.UV.System,
 Std.Internal.UV.DNS,
 Std.Internal.UV.Signal], under forbidden root(s) [Std.Internal.UV]; the first is reached as Ndugueo.Dispatch → Ndugueo.Observable → Std.Async.ContextAsync → Std.Internal.UV
-/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Dispatch : Std.Internal.UV

/-! **`Std.Time` whole, including the time-zone database readers**
(`Std.Time.Zoned.Database.TZdb`, `.TzIf`, `.PosixTz`, `.Windows`) is in every
closure here, and it is not ours to remove. The Worker host
measured it at ~4 % of its module and attributed it to
`Ndugueo.Effect`'s `import Std.Time`, which used only `Std.Time.Timestamp`.
That import is now `Std.Time.DateTime.Timestamp` — and the closure did not
change, because upstream `Std.Async.Timer` (Lean v4.35.0) publicly imports
`Std.Time` whole for its durations, and `Std.Async.ContextAsync` imports
`Std.Async.Timer`. The narrower closure is therefore not statable as a passing
check; this is the wall, stated as the check that fails. The path is the
teeth: it is the SHORTEST one, so an `import Std.Time` put back into
`Ndugueo.Effect` shortens it to `Ndugueo.Effect → Std.Time → Std.Time.Zoned`
and this message no longer matches (seen failing, 2026-11-12). It turns into a
passing check when `Std.Async.Timer` narrows its import upstream. -/

/--
error: layering violation: the run-time import closure of Ndugueo.Effect contains [Std.Time.Zoned,
 Std.Time.Zoned.Database,
 Std.Time.Zoned.ZoneRules,
 Std.Time.Zoned.Database.Basic,
 Std.Time.Zoned.Database.TZdb,
 Std.Time.Zoned.Database.Windows,
 Std.Time.Zoned.TimeZone,
 Std.Time.Zoned.RecurringRule,
 Std.Time.Zoned.Database.TzIf,
 Std.Time.Zoned.Database.PosixTz], under forbidden root(s) [Std.Time.Zoned]; the first is reached as Ndugueo.Effect → Std.Async.ContextAsync → Std.Async.Timer → Std.Time → Std.Time.Zoned
-/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Effect : Std.Time.Zoned

/-! ## Who mints a `RequestTime` (2026-11-14)

The request's time is the dispatcher's reading: the
constructor is private and there is no default, so a guard that wants "now"
has only the request's reading to take, and a context nobody stamped is
refused. The mint set is therefore the whole guarantee, and it is pinned here
rather than promised:

* `Ndugueo.RequestTime.readMs` — the live reader (`read` until 2026-11-29, when
  the world's clock became one millisecond reading), private; a host's dispatcher
  reaches it through `import all` (`Ndugueo.Effect.Caps.readTime` natively,
  the Worker host's `readClock`).
* `Ndugueo.Testing.requestTime` — the declared test mint, in its own library
  `NdugueoTesting` (2026-11-14), so an in-process test can build a
  request a guard ACCEPTS. Cross-module by design: it is the mint the module
  system cannot hide, so it is the one listed.

A third mint in this package — a convenience `RequestTime.ofNat`, a model
mint like the `World.requestTime` the audit refused on 2026-11-10 — changes
this listing and stops the build. -/

/--
info: mints of Ndugueo.RequestTime (constructor private to Ndugueo.RequestTime):
  Ndugueo.Testing.requestTime  -- CROSS-MODULE, from NdugueoTesting
  Ndugueo.RequestTime.readMs (private)
-/
#guard_msgs in
#mints Ndugueo.RequestTime

/-! **Nothing the framework serves imports the test mint.** The package root
(every module an app imports), the dispatcher a host imports each have a run-time closure clear of `NdugueoTesting`. Every
application that imports it in a test pins the same for its served root, in
its own audit root. -/

/-- info: run-time import closure of Ndugueo clear of [NdugueoTesting] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo : NdugueoTesting

/-- info: run-time import closure of Ndugueo.Dispatch clear of [NdugueoTesting] -/
#guard_msgs in
#forbid_runtime_imports from Ndugueo.Dispatch : NdugueoTesting

