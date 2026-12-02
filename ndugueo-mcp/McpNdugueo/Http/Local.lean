-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Program.Unauthenticated
public import NdugueoNative.Listen

public section
@[expose] section

/-!
# `McpNdugueo.Http.Local` — the unauthenticated MCP server, served at loopback only

`McpHttp.app` takes a `Server IO` and returns an `App`, which `Ndugueo.run` will
bind to any host, door or none. This takes a `Server (Effect.Program ε)` — the
smallest server, whose tools declare what they touch — and returns a
`Ndugueo.Doorless`: served by `Doorless.serve` with a `LoopbackBind` and by
nothing else (`Ndugueo.Doorless.bindOf_addr`, the F2 regression theorem;
`Ndugueo.bindsLoopbackSpec`, whose counter binds `0.0.0.0`).

`McpHttp.app` stays for `Server IO`: an app that must perform arbitrary `IO`
says so at the route it mounts and is counted by the effect census (E-4).
-/

open Ndugueo Mcp Mcp.Http

namespace McpHttp.Local

/-- **The unauthenticated MCP server as an app**: one program route
(`McpProgram.unauthenticatedRoute`), the caller's `Deployment` (the caller's to
state, as `McpHttp.app`'s), no static files. Door-less by declaration, so it can
be served at loopback and nowhere else. -/
def app {ε : Effect.Footprint} (s : Server (Effect.Program ε)) (hs : s.stateSeal = none)
    (policy : OriginPolicy) (path : String) (deployment : Ndugueo.Deployment)
    (hc : Effect.Kind.clock ∈ ε := by decide) : Doorless Unit :=
  Doorless.declare
    { info := { title := s.info.name, version := s.info.version }
      env := ()
      routes := [McpProgram.unauthenticatedRoute s hs policy path hc]
      routesDistinct := by simp
      staticDir := none
      deployment }

end McpHttp.Local
