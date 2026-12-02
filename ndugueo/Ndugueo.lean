-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Core
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
public import Ndugueo.Schema
public import Ndugueo.JsonText
public import Ndugueo.OpenApi
public import Ndugueo.Route
public import Ndugueo.Outcome
public import Ndugueo.Status
public import Ndugueo.Page
public import Ndugueo.Site
public import Ndugueo.Query
public import Ndugueo.Theory
public import Ndugueo.SecurityHeaders
public import Ndugueo.SecurityTheory
public import Ndugueo.CspTheory
public import Ndugueo.Deriving
public import Ndugueo.Ready
public import Ndugueo.ReadyTheory
public import Ndugueo.Config
public import Ndugueo.ConfigTheory
public import Ndugueo.Settings
public import Ndugueo.SettingsTheory
public import Ndugueo.Dispatch
public import Ndugueo.PagesTheory
public import Ndugueo.Spa
public import Ndugueo.Probe
public import Ndugueo.PagesTs
public import Ndugueo.RequestLine
public import Ndugueo.Effect
public import Ndugueo.EffectLocus
public import Ndugueo.EffectHost
public import Ndugueo.EffectCache
public import Ndugueo.Emission
public import Ndugueo.SafeMethods
public import Ndugueo.Origin
public import Ndugueo.Deployment
public import Ndugueo.OriginTheory
public import Ndugueo.Async
public import Ndugueo.Error
public import Ndugueo.Diagnostics
public import Ndugueo.Link
public import Ndugueo.Form
public import Ndugueo.Authorize
-- The API-compatibility model (`Shape`, the checker, adapters, publication)
-- is formality-api-compat's now; re-exported so an app that
-- imports `Ndugueo` has it, as before. What is Ndugueo's is the surface OF A
-- ROUTE TABLE and its gate, below.
public import ApiCompat
public import Ndugueo.Api.Surface
public import Ndugueo.Api.Canonical
public import Ndugueo.Api.Diff
public import Ndugueo.Api.Theory
public import Ndugueo.Api.Gate
public import Ndugueo.Api.Skew
public import Ndugueo.Observable
public import Ndugueo.Stream
public import Ndugueo.StreamTheory
public import Ndugueo.EventsThen
public import Ndugueo.EventsThenTheory
public import Ndugueo.CookieTheory
public import Ndugueo.ResponseFields
public import Ndugueo.WireFields
public import Ndugueo.WireFieldsTheory
public import Ndugueo.ResponseTheory
public import Ndugueo.Credential
public import Ndugueo.CredentialTheory
public import Ndugueo.ResponseDate
public import Ndugueo.DateTheory
public import Ndugueo.TimeTheory
public import Ndugueo.PipelineTheory
public import Ndugueo.RefusalDocTheory
public import Ndugueo.RequestTime
public import Ndugueo.CrossSite

-- (goal, "runtime JSON without `import Lean`"): an
-- app's run-time closure through this root reaches no `Lean*` module, so its
-- executable calls `lean_initialize_runtime_module()`, never
-- `lean_initialize()`. The compiler's own rule, checked here; the closure walk
-- is `Ndugueo.All`'s `#forbid_runtime_imports … : Lean`.
#lean_free_at_runtime

public section
@[expose] section

/-!
  `Ndugueo` is the API core: routes, schemas, the dispatcher as a value
  (`Ndugueo.Dispatch`), OpenAPI — the app layer.

  It does NOT include a server. Serving is a host's job, and each host is its
  own package depending on this one (2026-11-11):
  `ndugueo-native` serves over Lean's `Std.Http` (`import NdugueoNative`, then
  `Ndugueo.runReady`), a Worker host on Cloudflare Workers. So this
  package's run-time closure holds none of `Std.Http`'s server, protocol
  machine or transport (`#forbid_runtime_imports` in `Ndugueo.All`).

  It links no C. The database half — `Ndugueo.Db`, `Ndugueo.EffectDb`, the notes
  demo — is a package of its own (`import NdugueoSqlite`; split out on
  2026-11-22), and this package requires no SQLite binding and no native
  storage backend. An API-only consumer (a mock, a
  pure-compute service, a Worker host) therefore neither elaborates nor LINKS
  SQLite: until 2026-11-22 the decoupling stopped at the link step, because
  lake links a package's `extern_lib` into every executable it builds,
  whatever the imports; with no require there is nothing to link. `Ndugueo.All`
  pins the closure (`#forbid_imports SQLite OrmSqlite NdugueoSqlite`).

  Need the database? Require the SQLite package and `import NdugueoSqlite`.
-/
