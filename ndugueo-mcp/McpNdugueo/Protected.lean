-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Protected
public import McpNdugueo.Authz
public import McpNdugueo.Http.Introspection
public import McpNdugueo.Program.Protected

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Protected` — the protected MCP routes serve a `ProtectedServer`, under the PEP they mint

The Ndugueo side of `McpAuthz.Protected` (the delegated-write chain's first
step).

**Not expert-reviewed.**

A protected route takes the application's DECLARATION
(`McpAuthz.ProtectedServer A`: authorized tools, no handler of any kind) and
its SQL binding, never a `Server`. The route builds the server itself, for
each admitted caller: `ProtectedServer.serverWith` at the PEP the framework
mints from the caller's certificate over the binding, and at the scopes the
admission saw. So the app chooses neither the tools' effects (it has no
handler to write) nor the PEP (it never names one) nor the scopes the
dispatcher's pre-check reads.

| route | PEP | for |
|---|---|---|
| `McpHttp.protectedRoute` | `bindingExecFor B t v conn` (local verification) | one verified caller |
| `McpHttp.protectedRouteAt` | `bindingExecAdmittedFor (B env) t (conn env) a` | configuration read from the environment |
| `McpHttp.protectedAdmittedRoute(s)` | `bindingExecAdmittedFor B t conn a` | the admission as a value (an app that holds one) |
| `McpProgram.protectedRoute` (`McpNdugueo.Program.Protected`, which a Worker links without this module's SQLite and OpenSSL) | `programExecCertified (B env) c`, lifted to the route's footprint | the endpoint as a program (a Worker) |

**The hand-written routes are there too, named for what they are.**
`McpHttp.handWrittenRoute`, `handWrittenRouteAt`, `handWrittenAdmittedRoute(s)`,
`handWrittenProgramRouteAt`, and the generic `McpHttp.guardedRoute` /
`McpProgram.guardedRoute` take any `Server`: an app whose tools act on their
own says so at the route it mounts, and no delegation theorem covers it.

**An app whose `App` depends on its environment** (an app indexed by whose
workspace it serves) passes the family `A : Env → App` and the proof
that every member's RAR entry type is the admission's (`hD`), `fun _ => rfl`
for every app here. The PEP is minted through `bindingExecAdmittedAt` (here) /
`programExecCertifiedAt` (`McpNdugueo.Program.Protected`), which transport the certificate along `hD` and are
`bindingExecAdmittedFor` / `programExecCertifiedFor` when `hD` is `rfl` (`…At_rfl`); `t` is the request's reading.
-/

open Ndugueo Mcp Oauth Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Admission Admitted)
open McpAuthz (ProtectedServer)

namespace McpAuthz

/-- **The native PEP for a caller admitted either way, at an app whose RAR
entry type is the admission's by `hD`.** -/
def bindingExecAdmittedAt {A : Authz.App} {D : Type} (hD : A.Detail = D) (B : Authz.Sql.SqlBinding A)
    {x : Expected} {dec : DetailsDecoder (List D)} {adm : Admission dec x}
    (t : RequestTime) (conn : Orm.Conn) (a : Admitted adm) : Exec A IO := by
  subst hD; exact bindingExecAdmittedFor B t conn a

theorem bindingExecAdmittedAt_rfl {A : Authz.App} (B : Authz.Sql.SqlBinding A) {x : Expected}
    {dec : DetailsDecoder (List A.Detail)} {adm : Admission dec x} (t : RequestTime) (conn : Orm.Conn)
    (a : Admitted adm) {ε : Effects.Footprint A.Kind} {α : Type} (body : Authz.Body A ε α) :
    bindingExecAdmittedAt rfl B t conn a body = bindingExecAdmittedFor B t conn a body := rfl

end McpAuthz

namespace McpHttp

/-- **The protected MCP endpoint, one verified caller** (local verification,
`Oauth.ResourceServer.verified`): the declaration `srv v` served under the native PEP
over `B` and `conn`, at the token's scopes. -/
def protectedRoute {Env : Type} {A : Authz.App} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (srv : VerifiedAccess k.keys x → ProtectedServer A) (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn)
    (sealer : Option StateSeal) (policy : Http.OriginPolicy) (budget : StreamBudget) : AnyRoute Env :=
  handWrittenRouteFor e
    (fun v t => (srv v).serverWith (McpAuthz.bindingExecFor B t v conn) v.claims.scope sealer)
    policy budget

/-- **What `protectedRoute` serves a verified caller is the declaration under
the framework's PEP** — the equation the delegated-write lift starts from. -/
theorem protectedRoute_eq {Env : Type} {A : Authz.App} {x : Expected} {k : AsKeys x.issuer}
    (e : Oauth.ResourceServer.Endpoint) (srv : VerifiedAccess k.keys x → ProtectedServer A)
    (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn) (sealer : Option StateSeal) (policy : Http.OriginPolicy)
    (budget : StreamBudget) :
    protectedRoute (Env := Env) e srv B conn sealer policy budget =
      handWrittenRouteFor e
        (fun v t => (srv v).serverWith (McpAuthz.bindingExecFor B t v conn) v.claims.scope sealer)
        policy budget := rfl

theorem protectedRoute_origin_refused {Env : Type} {A : Authz.App} {x : Expected} {k : AsKeys x.issuer}
    (e : Oauth.ResourceServer.Endpoint) (srv : VerifiedAccess k.keys x → ProtectedServer A)
    (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn) (sealer : Option StateSeal) (policy : Http.OriginPolicy)
    (budget : StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (protectedRoute (Env := Env) e srv B conn sealer policy budget).prepare env req = .error originRefused :=
  handWrittenRouteFor_origin_refused _ _ _ _ env req h

/-- The metadata document and the protected endpoint. -/
def protectedRoutes {Env : Type} {A : Authz.App} {x : Expected} {k : AsKeys x.issuer} (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (srv : VerifiedAccess k.keys x → ProtectedServer A) (B : Authz.Sql.SqlBinding A)
    (conn : Orm.Conn) (sealer : Option StateSeal) (policy : Http.OriginPolicy) (budget : StreamBudget) :
    List (AnyRoute Env) :=
  [Oauth.ResourceServer.metadataRoute e md, protectedRoute e srv B conn sealer policy budget]

/-- The keys the two routes occupy — functions of the endpoint's path alone. -/
theorem protectedRoutes_keys {Env : Type} {A : Authz.App} {x : Expected} {k : AsKeys x.issuer}
    (e : Oauth.ResourceServer.Endpoint) (md : ResourceMetadata) (srv : VerifiedAccess k.keys x → ProtectedServer A)
    (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn) (sealer : Option StateSeal) (policy : Http.OriginPolicy)
    (budget : StreamBudget) :
    (protectedRoutes (Env := Env) e md srv B conn sealer policy budget).map AnyRoute.key =
      [(.get, e.metadataPath), (.post, e.mountPath)] := rfl

/-- **The server a protected endpoint hands an admitted caller**: the
declaration, compiled against the native PEP the caller's certificate mints
over the app's binding, at the scopes the admission saw. -/
def protectedServerAt {Env D : Type} {dec : DetailsDecoder (List D)} (prot : Env → Protection dec)
    (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
    (srv : (env : Env) → Admitted (prot env).admission → ProtectedServer (A env))
    (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (conn : Env → Orm.Conn)
    (sealer : Env → Option StateSeal) (env : Env) (a : Admitted (prot env).admission) (t : RequestTime) :
    Server IO :=
  (srv env a).serverWith (McpAuthz.bindingExecAdmittedAt (hD env) (B env) t (conn env) a)
    (McpAuthz.admittedScopes a) (sealer env)

/-- **The protected endpoint at a fixed path, its protection read from the
environment.** The same reads, screen, guard and refusals as
`handWrittenRouteAt` (it IS that route, `protectedRouteAt_eq`); its server is
`protectedServerAt`. -/
def protectedRouteAt {Env D : Type} {dec : DetailsDecoder (List D)} (path : String)
    (prot : Env → Protection dec) (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
    (srv : (env : Env) → Admitted (prot env).admission → ProtectedServer (A env))
    (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (conn : Env → Orm.Conn)
    (sealer : Env → Option StateSeal) (policy : Http.OriginPolicy) (budget : Env → StreamBudget) :
    AnyRoute Env :=
  handWrittenRouteAtFor path prot (protectedServerAt prot A hD srv B conn sealer) policy budget

section At
variable {Env D : Type} {dec : DetailsDecoder (List D)} (path : String) (prot : Env → Protection dec)
  (A : Env → Authz.App) (hD : ∀ env, (A env).Detail = D)
  (srv : (env : Env) → Admitted (prot env).admission → ProtectedServer (A env))
  (B : (env : Env) → Authz.Sql.SqlBinding (A env)) (conn : Env → Orm.Conn)
  (sealer : Env → Option StateSeal) (policy : Http.OriginPolicy) (budget : Env → StreamBudget)

theorem protectedRouteAt_eq :
    protectedRouteAt path prot A hD srv B conn sealer policy budget =
      handWrittenRouteAtFor path prot (protectedServerAt prot A hD srv B conn sealer) policy budget := rfl

/-- **`protectedRouteAt` answers a refused `Origin` with `403`** before its
guard and before introspection, in every environment. -/
theorem protectedRouteAt_origin_refused (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (protectedRouteAt path prot A hD srv B conn sealer policy budget).prepare env req = .error originRefused :=
  handWrittenRouteAtFor_origin_refused _ _ _ _ _ env req h

/-- **Every tool of the server a protected endpoint hands any caller acts
only through the PEP minted for that caller**, and the server has no
resource, prompt or completion handler (`McpAuthz.serverWith_pepOnly`, at
the route's own server). -/
theorem protectedServerAt_tools (env : Env) (a : Admitted (prot env).admission) (t : RequestTime) :
    ∀ ts ∈ (protectedServerAt prot A hD srv B conn sealer env a t).tools, ∀ tool ∈ ts.tools,
      McpAuthz.ActsOnlyThroughPep (McpAuthz.bindingExecAdmittedAt (hD env) (B env) t (conn env) a) tool := by
  intro ts hts tool htool
  cases hts
  obtain ⟨t, -, rfl⟩ := ((srv env a).mem_toolSet _ _ tool).mp htool
  exact McpAuthz.compile_actsOnlyThroughPep _ t

theorem protectedServerAt_noHandlers (env : Env) (a : Admitted (prot env).admission) (t : RequestTime) :
    (protectedServerAt prot A hD srv B conn sealer env a t).resources = none ∧
      (protectedServerAt prot A hD srv B conn sealer env a t).prompts = none ∧
      (protectedServerAt prot A hD srv B conn sealer env a t).completions = none :=
  ProtectedServer.serverWith_noHandlers _ _ _ _

end At

section Admitted
variable {Env : Type} {A : Authz.App} {x : Expected} {dec : DetailsDecoder (List A.Detail)}
  (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint) (srv : Admitted adm → ProtectedServer A)
  (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn) (sealer : Option StateSeal)
  (policy : Http.OriginPolicy) (budget : StreamBudget)

/-- **The protected endpoint, under the deployment's admission as a value.** -/
def protectedAdmittedRoute : AnyRoute Env :=
  handWrittenAdmittedRouteFor adm e
    (fun a t => (srv a).serverWith (McpAuthz.bindingExecAdmittedFor B t conn a) (McpAuthz.admittedScopes a) sealer)
    policy budget

theorem protectedAdmittedRoute_origin_refused (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (protectedAdmittedRoute (Env := Env) adm e srv B conn sealer policy budget).prepare env req =
      .error originRefused :=
  handWrittenAdmittedRouteFor_origin_refused _ _ _ _ _ env req h

end Admitted

/-- The metadata document and the protected endpoint, under the admission. -/
def protectedAdmittedRoutes {Env : Type} {A : Authz.App} {x : Expected} {dec : DetailsDecoder (List A.Detail)}
    (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint) (md : ResourceMetadata)
    (srv : Admitted adm → ProtectedServer A) (B : Authz.Sql.SqlBinding A) (conn : Orm.Conn)
    (sealer : Option StateSeal) (policy : Http.OriginPolicy) (budget : StreamBudget) : List (AnyRoute Env) :=
  [Oauth.ResourceServer.metadataRoute e md, protectedAdmittedRoute adm e srv B conn sealer policy budget]

/-- The keys are the same whatever the admission — an app proves its routes
distinct once. -/
theorem protectedAdmittedRoutes_keys {Env : Type} {A : Authz.App} {x : Expected}
    {dec : DetailsDecoder (List A.Detail)} (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (srv : Admitted adm → ProtectedServer A) (B : Authz.Sql.SqlBinding A)
    (conn : Orm.Conn) (sealer : Option StateSeal) (policy : Http.OriginPolicy) (budget : StreamBudget) :
    (protectedAdmittedRoutes (Env := Env) adm e md srv B conn sealer policy budget).map AnyRoute.key =
      [(.get, e.metadataPath), (.post, e.mountPath)] := rfl


end McpHttp

