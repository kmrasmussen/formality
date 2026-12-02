# ndugueo

The application layer of the Formality Project's web framework. A route is a value — `Route Deps In Out Err` — and the JSON codecs, the JSON Schema and the OpenAPI entry it publishes are derived from the one type that describes it, so the route's schema, its handler and its documentation are one fact rather than three that agree by convention. The dispatcher is a value (`Ndugueo.Dispatch`): a route table and a request go in, a plan comes out, and a host package answers it.

## Status

Working, and the base of every application this project serves. Since 2026-11-11 this package serves nothing itself. Serving a dispatcher is a host package's job — over Lean's `Std.Http`, or on Cloudflare Workers — and each host depends on this one. The boundary is a package, not a convention: this package cannot import its host, and `Ndugueo.All` pins with `#forbid_runtime_imports` that the core's run-time closure holds none of `Std.Http`'s server, HTTP/1.1 protocol machine or transport.

## What is proved

A representative slice; every module's docstring names the theorems it rests on, and `Ndugueo.All` is the audit root the axiom census is taken at.

* **A refused request never reaches the handler**: `run_refuses_before_handler`; a missing `required` read never reaches the provider or the decoder (`run_refuses_required_absent`), and a missing credential is refused with the challenge the route declared (`run_refuses_missing_credential`, `missing_credential_wire`).
* **Nothing a route did not declare can change its answer**: `run_congr_undeclared` (two requests that agree on every read the route declared are indistinguishable), `run_ignores_reserved`, `run_ignores_undeclared_cookies`.
* **The refusal rules have teeth**: `run_satisfies_refusalValue` states that the dispatcher refuses exactly as RFC 9110 §15 says, and `broken_violates` proves a plausible dispatcher — one that normalises every error to `400` — violates it. That pair is a `Formality.Spec`, so the property cannot be stated without a counterexample it rejects.
* **Paths**: `dispatchPath_congr` (two spellings with one normal form dispatch alike) and `dispatchPath_idem`.
* **Routes are distinct**: `App.routesDistinct` is a `decide`d field of every app — two routes sharing a method and a path up to normalisation do not compile.
* **Responses**: every response the dispatcher plans carries the `Date` it was stamped with (`routedResponse_date`), the security headers its policy names (`model_secured`), and a streamed response's events precede its answer (`run_events_then_answer`).
* **A redirect is `303`** with `Location` first on the wire (`redirect_is_see_other`, `redirect_location_header`).
* **Address parsing is the grammar**: `parseIPv4_isSome_iff` states that `parseIPv4` accepts exactly RFC 3986's `IPv4address`.
* **Configuration has no default constructor**: `SettingsTheory.snapshotSpec` (the snapshot is the declared setting set, with a counter that misses one), `SettingsTheory.required_reports_declaration`.
* **A server starts only when its preconditions held**: `ReadyTheory.gateSpec`, `gate_agrees_on_success`.
* **The API surface is a value**: a route table's surface, its canonical form and the compatibility verdict between two releases (`Ndugueo.Api.Surface`, `Ndugueo.Api.Theory`), checked by the gate that a project can run in its own build.

## The honest wall

* **libuv is in every closure.** `Std.Async.ContextAsync` publicly imports `Std.Internal.UV`, so the run-time import closure of every module here reaches the libuv bindings (measured 2026-11-11; four import edges in three upstream files). Nothing in this package can remove that; the theorems above are about the dispatcher's plan, not about the process it runs in.
* **A function call cannot be proved.** `WireResponse.send` folds the planned fields and writes them, in `ContextAsync`; the theorems pin the list, and that the fold is one function is what a term cannot state.
* **Query parameters are typed but not yet published.** A bodyless route's input is decoded from the query string through its `ApiType`, but the query type is not yet projected into the OpenAPI document as `in: query` parameters, and `RequestContext.query` is still a raw list beside the typed decoder.
* **Response headers are only half typed.** `Location`, `Cache-Control`, `Allow`, `Set-Cookie` and the security headers each have one typed source; a header with no typed channel yet is refused by a deny-list (`fieldsRefused`) rather than by its type, and `Envelope.headers` is a list of string pairs.
* **No SQLite, at any stage.** The database wrapper, the effect capabilities built from a database connection, and the notes demo are a separate package that requires this one; this package requires no SQLite binding, so nothing it builds elaborates or links C. `Ndugueo.Effect` still names the database *operations* (`Orm.Reads`, `Orm.Txn`), and those are a pure interface — its interpretation with a real connection is the database package's.
* **Serving is not here.** A host's socket loop, its `Std.Http` handling and its wire behaviour are that host's to prove; this package's `test/` gates pin the framework's own compile-time refusals.

## What is here

| module | what it owns |
|---|---|
| `Ndugueo` | the app layer's root: routes, schemas, the dispatcher, OpenAPI, errors |
| `Ndugueo.Route` | `Route`, `AnyRoute`, `ApiType`, the declared reads, the screen and the guard, `run` |
| `Ndugueo.Dispatch` | the dispatcher as a value: `Plan`, `Host`, `respond`, the per-request environment |
| `Ndugueo.Reads` | declared header and cookie reads, and a context that cannot read an undeclared one |
| `Ndugueo.Schema`, `Ndugueo.Deriving`, `Ndugueo.JsonText` | `deriving ApiType`, the schema bridge, JSON text |
| `Ndugueo.OpenApi` | the document, generated from the route list |
| `Ndugueo.Outcome`, `Ndugueo.Status`, `Ndugueo.Error` | the typed error channel and RFC 9110 status codes |
| `Ndugueo.ResponseFields`, `Ndugueo.WireFields`, `Ndugueo.SecurityHeaders` | one typed source per framework field, and the refusal of the rest |
| `Ndugueo.PathNorm`, `Ndugueo.Query`, `Ndugueo.RequestLine` | dispatch-path normalisation, query input, the request head |
| `Ndugueo.Page`, `Ndugueo.Site`, `Ndugueo.Spa`, `Ndugueo.Pages` | pages, a site's look and assets, a single-page app's shell |
| `Ndugueo.Config`, `Ndugueo.Settings`, `Ndugueo.Ready` | configuration without defaults, the declared setting set, a server that refuses to start |
| `Ndugueo.Effect`, `Ndugueo.EffectCache`, `Ndugueo.EffectHost`, `Ndugueo.EffectLocus` | handlers as programs: the operations, the cache, the host's interpretations, and which operations touch the one store |
| `Ndugueo.Api` | the API-compatibility model's route-table surface and its gate |
| `Ndugueo.Stream`, `Ndugueo.EventsThen`, `Ndugueo.Event` | streamed responses, events before an answer, the operator's event types |
| `Ndugueo.Theory`, `*Theory`, `Ndugueo.KernelChecked` | the theorems, one module per subject |
| `Ndugueo.All` | the audit root: the plain modules and the layering checks |

## Building and using

```sh
lake build         # the library, and the compile-time gates below
lake exe apitest   # the compatibility model against the real decoders
lake exe stringly  # the stringly-typed gate over the framework's own routes
```

Several gates are default targets, so building the package runs them: `DeadLink` (a link to a route that does not exist), `UndeclaredRead` (reading a header or cookie a route did not declare), `UndeclaredSetting`, `SafeMethod` (a mutating program on `GET`/`HEAD`/`OPTIONS`), `ConfigNegative`, `SiteGate` and `PagesGate`. Each refusal is pinned with `#guard_msgs`, so a build that stops refusing fails here.

An application requires this package by path and keeps its routes in modules importing `Ndugueo` (or `Ndugueo.Dispatch`), then requires a host package for its `main` and, if it needs a database, the SQLite package beside it. Nothing here compiles SQLite: no module imports the binding, and no `require` of this package pulls it in.

## Licence

Apache-2.0. The files state it in their SPDX headers; `LICENSE` at the package root holds the text, and `NOTICE` the attribution. The reasons a released file names only what the release ships, and what is left out of a package, are the same for every package here: a reader of one package has that package.

## Depending on it

`ndugueo` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "ndugueo"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "ndugueo"
```

or in a `lakefile.lean`:

```lean
require «ndugueo» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "ndugueo"
```

It requires `formality-rfc9110`, `formality-rfc6265`, `formality-auth-headers`, `formality-url`, `formality-event-stream`, `formality-rfc8259`, `formality-json`, `formality-json-schema`, `formality-api-compat`, `formality-core`, `formality-html`, `formality-effects`, `formality-effects-doc`, `formality-crypto`, `formality-orm`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
