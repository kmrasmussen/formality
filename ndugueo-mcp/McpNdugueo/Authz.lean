-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpAuthz.Core
public import McpNdugueo.Authz.Program
public import AuthzSqlite.Sql -- the reference binding (`Authz.Sql.binding`), which applications reach here
public import McpAuthz.Surface
-- The binding is Ndugueo's: an app that serves MCP through it derives `Ndugueo.ApiType` for
-- its tools' types, and the protocol core names no such handler.
public import Ndugueo.Deriving -- shake: keep (`deriving Ndugueo.ApiType` runs its handler)
public import OrmSqlite.Run
public import OauthRsNdugueo.Introspection
-- The production seal (`aeadSeal`), for the applications whose MCP servers
-- import only this library; the dispatcher itself reaches no OpenSSL.
public import Mcp.State.Openssl

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpNdugueo.Authz` — the PEP's native host

`McpAuthz.Core` is the tools and the PEP as programs (Worker-linkable). This
module is the native host: the PEP
program interpreted over an `Orm.Conn` and the request's one clock reading
(`connOpsAt`, `interpConnAt`), minted only for a request
(`bindingExecFor`, `bindingExecAdmittedFor`: a certificate checked before the
request does not act, `requestBoundSpec`), `admittedScopes`
and, for the applications whose servers import only this library, the
production seal (`aeadSeal`). Its closure reaches SQLite, the introspection
client (TLS) and OpenSSL; a Worker links `McpAuthz.Core` instead.
-/

open Mcp

namespace McpAuthz

open Authz (App Body)

variable {A : App}

/-- **The native answers to a PEP program's operations, for the request at
`t`**: the connection's transaction, and every clock operation answered from
the request's one reading (`pure t.now`, `pure t.nowMs`, `pure t.appNow`) —
never a second reading. A PEP that binds the caller's certificate to the
request (`programExecCertifiedFor`) must see the instant the certificate was
checked for, or it refuses a fresh caller (a second boundary crossed) and,
worse, judges an introspection answer's window at an instant of its own.
Every other operation is outside `pepFootprint`, so it is answered by
`absurd` — this interpreter holds no other capability: no read-only
connection, no CSPRNG, no egress.

Until 2026-11-29 the native interpreter was `connOps`, which read the wall
clock at each operation, and the native PEPs (`bindingExec`,
`bindingExecIntrospected`, `bindingExecAdmitted`, `sqlExec*`) minted a PEP
from a certificate alone. Both are gone: the only native PEPs are the
request-bound `bindingExecFor` / `bindingExecAdmittedFor`, so a PEP minted
from a certificate kept from an earlier request has no constructor here. -/
def connOpsAt (t : Ndugueo.RequestTime) (conn : Orm.Conn) :
    (o : Ndugueo.Effect.Op) → Ndugueo.Effect.sig.kind o ∈ pepFootprint → IO o.Ret
  | .write tx, _ => conn.transaction tx
  | .now, _ => pure t.now
  | .nowMs, _ => pure t.nowMs
  | .appNow, _ => pure t.appNow
  | .read _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  | .random _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  | .registered _ _ _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  -- Written out: left to the match compiler, these three were
  -- discharged by a generated matcher that split `cachedRead`'s `Cached` down
  -- to `CacheMemory`'s private constructor and `Std.Mutex`'s — what fl-audit
  -- reports as a private bypass, seen when this module first entered a census.
  | .cachedRead _ _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  | .emit _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  | .declared _ _, h => absurd h (by simp [pepFootprint, Ndugueo.Effect.Op.kind])
  | .crypto o, h => absurd h (by
      cases o <;> simp [pepFootprint, Ndugueo.Effect.Op.kind, Ndugueo.Effect.cryptoKind,
        Crypto.Prim.Op.draws])

/-- The request's clock: `now` is the reading's. -/
theorem connOpsAt_now (t : Ndugueo.RequestTime) (conn : Orm.Conn) (h) :
    connOpsAt t conn .now h = pure t.now := rfl

/-- …and `nowMs` is the same reading's millisecond (`RequestTime.nowMs_div`). -/
theorem connOpsAt_nowMs (t : Ndugueo.RequestTime) (conn : Orm.Conn) (h) :
    connOpsAt t conn .nowMs h = pure t.nowMs := rfl

/-- **A PEP program, run natively over `conn` for the request at `t`.** -/
def interpConnAt {A : App} (e : ExecProgram A) (t : Ndugueo.RequestTime) (conn : Orm.Conn) : Exec A IO :=
  fun body => (e body).interpIn (connOpsAt t conn)

open Oauth.AccessToken Oauth.Introspection in
/-- **The native PEP for a caller admitted either way, for the request at
`t`**: `programExecCertifiedFor` at the request's instant — a certificate
checked before the request is refused before any operation — interpreted with
the request's clock (`connOpsAt`). What a protected native route mints. -/
def bindingExecAdmittedFor {A : App} (B : Authz.Sql.SqlBinding A) {x : Expected}
    {dec : DetailsDecoder (List A.Detail)} {adm : Oauth.ResourceServer.Admission dec x}
    (t : Ndugueo.RequestTime) (conn : Orm.Conn) (a : Oauth.ResourceServer.Admitted adm) : Exec A IO :=
  interpConnAt (programExecCertifiedFor B t.now a) t conn

open Oauth.AccessToken Oauth.Introspection in
/-- **The native PEP a protected route mints is `requestBoundSpec`'s
implementation at the request's instant, run on the request's clock** — so
every property of `programExecCertifiedFor` (a certificate checked before the
request does not act) is a property of what the route runs. A mint of the
certificate alone (`programExecCertified`, `requestBoundSpec`'s counter), or
an interpreter reading its own clock, is a different term. -/
theorem bindingExecAdmittedFor_eq {A : App} (B : Authz.Sql.SqlBinding A) {x : Expected}
    {dec : DetailsDecoder (List A.Detail)} {adm : Oauth.ResourceServer.Admission dec x}
    (t : Ndugueo.RequestTime) (conn : Orm.Conn) (a : Oauth.ResourceServer.Admitted adm)
    {ε : Effects.Footprint A.Kind} {α : Type} (body : Body A ε α) :
    bindingExecAdmittedFor B t conn a body =
      (programExecCertifiedFor B t.now a body).interpIn (connOpsAt t conn) := rfl

open Oauth.AccessToken in
/-- **The native PEP for a locally verified caller, for the request at `t`**:
`bindingExecAdmittedFor`'s rule at the verified certificate. The details
decoder a `Certified` is indexed by plays no part in a verified token's PEP
(`programExecCertified_verified` holds at every decoder), so the scope-only
one names it. -/
def bindingExecFor {A : App} (B : Authz.Sql.SqlBinding A) {jwks : Jose.JwkSet} {x : Expected}
    (t : Ndugueo.RequestTime) (v : VerifiedAccess jwks x) (conn : Orm.Conn) : Exec A IO :=
  interpConnAt
    (programExecCertifiedFor (dec := fun _ => .ok []) B t.now (Oauth.ResourceServer.Certified.verified v)) t conn

/-- The scopes the caller's grant holds, as its admission saw them
(`Oauth.ResourceServer.Certified.scope`): the
verified token's `scope` claim (the PEP re-reads the row and refuses a
widened claim, `Authz.loadGrant_refuses_widened`), or the AS's signed answer.
Used ONLY for the dispatcher's pre-call refusal (`toolSetFor`); every call
that passes it is still decided by the PEP, on the grant row. -/
def admittedScopes {x : Oauth.AccessToken.Expected} {D : Type} {dec : Oauth.Introspection.DetailsDecoder D}
    {adm : Oauth.ResourceServer.Admission dec x} (a : Oauth.ResourceServer.Admitted adm) : Oauth.ScopeSet :=
  a.scope

end McpAuthz
