-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.JsonText
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

public section
@[expose] section

/-!
# `Ndugueo.Emission` — what a route program may say to the operator's log

A route program is data (`Ndugueo.Effect`): it cannot call `IO.println`, so
before `Effect.emit` it could not log at all — a client-skew report and its
edit line were `IO` calls in legacy handlers, one of the reasons their routes
could not become programs. An `Emission` is what `Effect.emit` carries: a
**structured event**, written once by the program and rendered once, here.

* **Structured, not a string.** Each constructor is a fact with typed fields;
  the JSON object it renders to (`toJson`) is fixed by its constructor. A
  consumer reads `"event"`, not a regular expression over prose.
* **One renderer, both hosts.** The native host hands the event to the app's
  sink (`Ndugueo.Event.emitted`); the Worker host sends the SAME rendered line
  across its boundary for the driver to put on `console`
  (the Worker host's `Sig`, `emit`). So an operator reading either host's log
  reads the same bytes for the same event.
* **Write-only.** Nothing a program performs can read an emission back, so no
  result depends on it: the kind is `sink` (`Ndugueo.Effect.safety`), which a
  safe method's program may perform, and the model records it in a part of
  the world no theorem's visible state contains (`World.emitted`).

## What it may carry, and what it must not

The redaction discipline of `Ndugueo.Event` applies, and it is a rule here,
not a type: an emission's strings are written by the application. `apiSkew`
keeps only a hex prefix of the client's declared identity
(`Ndugueo.Api.hashPrefix`, by construction in `Ndugueo.Api.judgeClient`).
`note`'s fields are the application's to choose — a validated identifier
(a card key) is fine, a cookie, a token or a raw query is not. Unlike
`RequestEvent`, nothing in the TYPE stops a field from holding one: that is the
honest wall of a structured log an application writes, stated here and in
`Ndugueo.Event`.
-/

open Rfc8259 (JsonValue jsonText)

namespace Ndugueo

/-- A client's API surface, judged against the server's (`Ndugueo.Api.Gate`). -/
inductive Skew where
  /-- The request declared no client hash. -/
  | undeclared
  /-- A released surface today's server is compatible with. -/
  | compatible (client released : String)
  /-- A released surface today's server breaks. -/
  | breaking (client released : String) (findings : List String)
  /-- Not a released surface. -/
  | unreleased (client server : String)
  /-- No released snapshot was read at boot, so no verdict. -/
  | unjudged (client server : String)
  deriving DecidableEq, Repr

def Skew.toJson : Skew → JsonValue
  | .undeclared => strObj [("verdict", "undeclared")]
  | .compatible c r => strObj [("verdict", "compatible"), ("client", c), ("released", r)]
  | .breaking c r fs => .obj [("verdict", .str "breaking"), ("client", .str c), ("released", .str r),
      ("findings", .arr (fs.map .str))]
  | .unreleased c s => strObj [("verdict", "unreleased"), ("client", c), ("server", s)]
  | .unjudged c s => strObj [("verdict", "unjudged"), ("client", c), ("server", s)]

/-- **An event a route program emits** (`Effect.emit`). -/
inductive Emission where
  /-- A client built against another API surface (`Skew`, judged by
  `Ndugueo.Api.judgeClient`). `route` is the declared path of the route that
  noticed, as the application names it — a constant of its source, not the
  request's target. -/
  | apiSkew (route : String) (skew : Skew)
  /-- **An application fact**: the application's name, what happened, and its
  fields, in order. The rendering keeps the order; field names are the
  application's constants. -/
  | note (app what : String) (fields : List (String × String))
  deriving DecidableEq, Repr

/-- The event's JSON object. `apiSkew` renders exactly as the framework's
`api-skew` event did before it became an emission ('s consumers read
the same object). -/
def Emission.toJson : Emission → JsonValue
  | .apiSkew r s => .obj [("event", .str "api-skew"), ("route", .str r), ("skew", s.toJson)]
  | .note a w fs => .obj [("event", .str "note"), ("app", .str a), ("what", .str w),
      ("fields", strObj fs)]

/-- **The one rendering**: one JSON text, no newline. What the native sink
prints and what the Worker host hands its driver. -/
def Emission.render (e : Emission) : String := jsonText e.toJson

end Ndugueo
