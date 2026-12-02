-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Protected
public import McpNdugueo.Authz.Program
public import McpNdugueo.Program.Route

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Protected` — the protected MCP endpoint as a program

The program half of `McpNdugueo.Protected`: a Worker links it (no SQLite, no
OpenSSL, no introspection client — the native half's imports; the worker
package's audit root pins the Worker's closure). `McpProgram.protectedRoute`
takes the app's `McpAuthz.ProtectedServer` and SQL binding, never a `Server`,
and serves the declaration under the PEP program the caller's certificate
mints (`programExecCertified`), lifted to the route's footprint
(`McpAuthz.liftExec`), at the scopes the admission saw, with no seal.
`McpProgram.guardedRoute` (any `Server`) is the hand-written route.
-/

open Ndugueo Mcp Oauth Oauth.Introspection
open McpAuthz (ProtectedServer)

namespace McpAuthz

/-- **The PEP program for a certified caller of the request at `now`, at an
app whose RAR entry type is the trust's by `hD`** (`programExecCertifiedFor`:
a certificate checked before the request is refused). -/
def programExecCertifiedAt {A : Authz.App} {D : Type} (hD : A.Detail = D) (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List D)} {t : Oauth.ResourceServer.Trust dec} (now : Nat)
    (c : Oauth.ResourceServer.Certified t) : ExecProgram A := by
  subst hD; exact programExecCertifiedFor B now c

theorem programExecCertifiedAt_rfl {A : Authz.App} (B : Authz.Sql.SqlBinding A)
    {dec : DetailsDecoder (List A.Detail)} {t : Oauth.ResourceServer.Trust dec} (now : Nat)
    (c : Oauth.ResourceServer.Certified t)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Authz.Body A ε α) :
    programExecCertifiedAt rfl B now c body = programExecCertifiedFor B now c body := rfl

/-- **A PEP over `pepFootprint`, at a wider footprint** — the route's, which
also holds the admission's and the endpoint's operations. Weakening adds no
operation to a program (`Effects.Program.weaken`): the program is the PEP's. -/
def liftExec {A : Authz.App} {ε : Effect.Footprint} (hs : Effects.Footprint.Subsumes pepFootprint ε)
    (exec : ExecProgram A) : Exec A (Effect.Program ε) :=
  fun body => (exec body).weaken hs

end McpAuthz

namespace McpProgram

/-- **The server the protected program endpoint hands a certified caller of
the request at `now`**: the declaration under the PEP program the certificate
mints for that request (refusing a certificate checked before it), lifted to the
route's footprint, at the scopes the admission saw, with NO seal (a Worker
holds no AEAD key; `protectedServer_unsealed`). -/
def protectedServer {Env D : Type} {dec : DetailsDecoder (List D)} {ε : Effect.Footprint} {rs : Reads}
    (adm : McpProgram.Admission Env rs ε dec) (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
    (srv : (env : Env) → Oauth.ResourceServer.Certified (adm.trust env) → ProtectedServer (A env))
    (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (hs : Effects.Footprint.Subsumes McpAuthz.pepFootprint ε)
    (env : Env) (now : Nat) (c : Oauth.ResourceServer.Certified (adm.trust env)) : Server (Effect.Program ε) :=
  (srv env c).serverWith (McpAuthz.liftExec hs (McpAuthz.programExecCertifiedAt (hD env) (B env) now c))
    c.scope none

theorem protectedServer_unsealed {Env D : Type} {dec : DetailsDecoder (List D)} {ε : Effect.Footprint}
    {rs : Reads} (adm : McpProgram.Admission Env rs ε dec) (A : Env → Authz.App)
    (hD : ∀ env, (A env).Detail = D)
    (srv : (env : Env) → Oauth.ResourceServer.Certified (adm.trust env) → ProtectedServer (A env))
    (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (hs : Effects.Footprint.Subsumes McpAuthz.pepFootprint ε)
    (env : Env) (now : Nat) (c : Oauth.ResourceServer.Certified (adm.trust env)) :
    (protectedServer adm A hD srv B hs env now c).stateSeal = none := rfl

/-- **The protected MCP endpoint, as a program route**: `guardedRoute` (the
Origin screen, the admission, the program) serving `protectedServer`. -/
def protectedRoute {Env D : Type} {dec : DetailsDecoder (List D)} {ε : Effect.Footprint} (extra : Reads)
    (readsOk : Reads.wellFormed (McpHttp.reads ++ extra) = true)
    (adm : McpProgram.Admission Env (McpHttp.reads ++ extra) ε dec)
    (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
    (srv : (env : Env) → Oauth.ResourceServer.Certified (adm.trust env) → ProtectedServer (A env))
    (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (hs : Effects.Footprint.Subsumes McpAuthz.pepFootprint ε)
    (policy : Mcp.Http.OriginPolicy) (path : String)
    (toReply : Env → Mcp.Http.HttpResponse → McpHttp.Reply) (hc : Effect.Kind.clock ∈ ε) : AnyRoute Env :=
  guardedRouteFor extra readsOk adm (protectedServer adm A hD srv B hs) (protectedServer_unsealed adm A hD srv B hs)
    policy path toReply hc

section
variable {Env D : Type} {dec : DetailsDecoder (List D)} {ε : Effect.Footprint} (extra : Reads)
  (readsOk : Reads.wellFormed (McpHttp.reads ++ extra) = true)
  (adm : McpProgram.Admission Env (McpHttp.reads ++ extra) ε dec)
  (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
  (srv : (env : Env) → Oauth.ResourceServer.Certified (adm.trust env) → ProtectedServer (A env))
  (B : (env : Env) → Authz.Sql.SqlBinding (A env))
  (hs : Effects.Footprint.Subsumes McpAuthz.pepFootprint ε)

theorem protectedRoute_eq (policy : Mcp.Http.OriginPolicy) (path : String)
    (toReply : Env → Mcp.Http.HttpResponse → McpHttp.Reply) (hc : Effect.Kind.clock ∈ ε) :
    protectedRoute extra readsOk adm A hD srv B hs policy path toReply hc =
      guardedRouteFor extra readsOk adm (protectedServer adm A hD srv B hs)
        (protectedServer_unsealed adm A hD srv B hs) policy path toReply hc := rfl

/-- **Every tool of the server the program endpoint hands any caller acts only
through that caller's PEP program**, and it has no resource, prompt or
completion handler. -/
theorem protectedServer_tools (env : Env) (now : Nat) (c : Oauth.ResourceServer.Certified (adm.trust env)) :
    ∀ ts ∈ (protectedServer adm A hD srv B hs env now c).tools, ∀ tool ∈ ts.tools,
      McpAuthz.ActsOnlyThroughPep (McpAuthz.liftExec hs (McpAuthz.programExecCertifiedAt (hD env) (B env) now c))
        tool := by
  intro ts hts tool htool
  cases hts
  obtain ⟨t, -, rfl⟩ := ((srv env c).mem_toolSet _ _ tool).mp htool
  exact McpAuthz.compile_actsOnlyThroughPep _ t

end

end McpProgram
