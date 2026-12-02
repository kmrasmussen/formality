-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import OauthRsNdugueo.Guard
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Http.Metadata` — the RFC 9728 document as a PROGRAM route

`GET /.well-known/oauth-protected-resource<path>` answering the resource's
RFC 9728 document, read from the environment: the route an MCP client follows
from a `401`'s `resource_metadata` to find the authorization server. As a
program with an EMPTY footprint (`pure` of the document), so every host
serves it: the native dispatcher interprets it as it does every program
route, and a Cloudflare Worker can run it (`NdugueoWorkers.Portable`), which
an ambient handler would not be: a Worker would answer `404` where its own
`401` pointed. An app mounting it now serves the
program; its API-surface identity does not change (the surface does not
include a footprint), and only an OpenAPI document gains
`x-formality-effects: {"footprint": []}` for this operation. That the native
route stays mounted where the challenge points is
`McpHttp.metadataRouteAt_mounted`.

This module reaches Ndugueo's route types and the resource-server role's
FFI-free `Oauth.ResourceServer.Bearer` (the document type), nothing native:
pinned in `McpNdugueoGuards`, as `McpHttp.Reply` is.

-/

open Ndugueo

namespace McpHttp

/-- **`GET /.well-known/oauth-protected-resource<path>`** (RFC 9728), its
document read from the environment, at `Oauth.wellKnownPath` — the
construction the endpoint's challenge and the package's own drives use
(`metadataRouteAt_mounted`). A program with the empty footprint. -/
def metadataRouteAt {Env : Type} (path : String) (md : Env → Oauth.ResourceMetadata) : AnyRoute Env :=
  anyRoute id
    ({ method := .get, path := Oauth.wellKnownPath "oauth-protected-resource" path
       summary := some "OAuth 2.0 Protected Resource Metadata (RFC 9728)"
       footprint := []
       handler := Route.noAmbient
       program := some fun env (_ : NoBody) _ => pure (.ok ⟨md env⟩) } :
      Route Env NoBody Oauth.ResourceServer.MetadataDocument Empty)

/-- It is a program, so any host that interprets programs serves it. -/
theorem metadataRouteAt_isProgram {Env : Type} (path : String) (md : Env → Oauth.ResourceMetadata) :
    (metadataRouteAt path md).isProgram = true := rfl

/-- It performs nothing: the empty footprint. -/
theorem metadataRouteAt_footprint {Env : Type} (path : String) (md : Env → Oauth.ResourceMetadata) :
    (metadataRouteAt path md).footprint = [] := rfl

/-- Its dispatch key: `GET` at the well-known path. -/
theorem metadataRouteAt_key {Env : Type} (path : String) (md : Env → Oauth.ResourceMetadata) :
    (metadataRouteAt path md).key = (.get, Oauth.wellKnownPath "oauth-protected-resource" path) := rfl

end McpHttp
