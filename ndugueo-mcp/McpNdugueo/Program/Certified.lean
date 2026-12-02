-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs.Certified
public import Mcp.Principal

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Certified` — the admitted caller, as MCP binds state to it

The evidence a guarded MCP route admits is the resource-server role's
`Oauth.ResourceServer.Certified t` — a `VerifiedAccess` or an `IntrospectedAccess`
minted under the trust `t` the deployment configures, and nothing else (that
module says why no program can build one from bytes). The native admission hands
over the same type: `Oauth.ResourceServer.Admitted adm` **is**
`Certified adm.trust`, so neither route needs a copy or a map between them.

What stays here is MCP's: **`principal`** — who is calling, for MRTR rule 5
(binding `requestState` to the caller), the certificate's identity framed
injectively. One definition for both routes: `McpHttp.admittedPrincipal` is
this function.
-/

open Oauth Oauth.Introspection
open Oauth.ResourceServer (Certified Trust)

namespace McpProgram

/-- **Who is calling**, for MRTR rule 5: the issuer, subject, client and
grant of the certificate, framed injectively (`Mcp.frameAll_injective`), so
two callers differing in any of them are two principals. -/
def principal {D : Type} {dec : DetailsDecoder D} {t : Trust dec} (c : Certified t) : String :=
  String.ofList (Mcp.frameAll [c.principal.issuer.toString, c.principal.subject.wire, c.clientId.wire,
    toString c.grantId])

end McpProgram
