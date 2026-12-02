-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Program.Route

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Unauthenticated` — the MCP endpoint as a program route with no door

`McpHttp.app` takes a `Server IO`, so the smallest server — one that
authenticates nobody and reads a clock — was pushed to `IO` for want of a route
that takes a program (found building the smallest MCP server, 2026-11-28; a gap of the effect-typed-tools
design). This is that route: `Server (Effect.Program ε)`, the
endpoint of `McpProgram.respond`, the Origin screen first, **no admission**.

**It returns a route, not a served app.** The served half is
`McpHttp.Local.app` (`McpNdugueo.Http.Local`, native), which returns a
`Ndugueo.Doorless`: an app with no door, which `NdugueoNative` serves at
loopback only. This module names no host, so a Worker may link it.

There is no certificate, so there is no principal: the server is not bound to
one (`Server.boundTo` is the guarded route's MRTR rule 5, which needs a caller
to bind to). A server whose tools need a caller is a guarded route, not this.
-/

open Ndugueo Mcp Mcp.Http
open McpHttp (reads originScreen originDeclared originScreenRefusals originScreen_declared)

namespace McpProgram

/-- **The unauthenticated MCP endpoint, as a program route.** `POST path`, the
four MCP headers, the Origin screen, then `respond` — no admission stage, no
credential read. Its footprint `ε` is the server's tools' and the endpoint's one
`clock`. -/
def unauthenticatedRoute {Env : Type} {ε : Effect.Footprint}
    (s : Server (Effect.Program ε)) (hs : s.stateSeal = none)
    (policy : OriginPolicy) (path : String) (hc : Effect.Kind.clock ∈ ε) : AnyRoute Env :=
  anyRouteGuarded
    ({ method := .post, path
       summary := some "MCP endpoint (Streamable HTTP, 2026-07-28), unauthenticated, as a program"
       reads := reads, readsOk := by decide, bodyFormat := .raw
       screen := originScreen policy (originDeclared []), screenRefusals := originScreenRefusals
       screenDeclared := originScreen_declared policy (originDeclared [])
       footprint := ε
       safeOk := fun h => absurd h (by decide)
       handler := Route.noAmbient
       program := some fun _ _ ctx =>
         (.ok ·) <$> (McpHttp.ofResponse <$> respond s hs policy (requestOf [] ctx) hc) }
      : Route Unit NoBody McpHttp.Reply Empty)
    (fun _ _ => .ok ()) McpHttp.Reply.envelope

/-- **A refused `Origin` is `403`** — before the program, for every server,
path and request: the screen refuses (`AnyRoute.prepare_screened`), so the
endpoint is not consulted. The door-less route's own DNS-rebinding defence, and
the only one it has. -/
theorem unauthenticatedRoute_origin_refused {Env : Type} {ε : Effect.Footprint}
    (s : Server (Effect.Program ε)) (hs : s.stateSeal = none)
    (policy : OriginPolicy) (path : String) (hc : Effect.Kind.clock ∈ ε) (env : Env)
    (req : RawRequest)
    (h : policy.admits (McpHttp.requestOrigin reads (originDeclared []) req) = false) :
    (unauthenticatedRoute s hs policy path hc).prepare env req = .error McpHttp.originRefused := by
  unfold unauthenticatedRoute
  refine McpHttp.prepare_originScreen _ policy (originDeclared []) ?_ _ env req ?_
  · rfl
  · exact h

/-- **The route reads no credential**: its declared reads are the four MCP
headers and nothing else. A route that declared one would have a door to
declare; `Ndugueo.Guarded` is what names it. -/
theorem unauthenticatedRoute_reads {Env : Type} {ε : Effect.Footprint}
    (s : Server (Effect.Program ε)) (hs : s.stateSeal = none)
    (policy : OriginPolicy) (path : String) (hc : Effect.Kind.clock ∈ ε) :
    (unauthenticatedRoute (Env := Env) s hs policy path hc).reads = reads := rfl

end McpProgram
