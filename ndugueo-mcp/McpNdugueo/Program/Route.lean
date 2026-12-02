-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Program
public import McpNdugueo.Program.Certified
public import McpNdugueo.Http.Origin

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Route` — the guarded MCP endpoint as a Ndugueo program route

`McpProgram.respond` is the endpoint as a program; this module mounts it as a
**route** whose handler is that program (`Route.program`), so the one value
runs on both of Ndugueo's hosts — natively through `Effect.Caps`, on a
Cloudflare Worker through the worker package's driver — behind an admission.
It is `McpHttp.Introspection.guardedRouteIO` with the `IO` taken out:

| | native route (`guardedRouteIO`) | program route (`guardedRoute`) |
|---|---|---|
| screen | `McpHttp.originScreen` | the same |
| pure guard | `provide` | the same (`Admission.provide`) |
| effectful stage | `establish : Q → IO (Except McpHttp.Reply P)` | `Admission.establish : … → Program ε (Except McpHttp.Reply (Certified (trust env)))` |
| evidence | any `P` | **a minted certificate**, `Certified (trust env)` |
| server | `P → Server IO`, live delivery | `Certified … → Server (Program ε)`, no seal, JSON delivery |

**Only a minted certificate admits.** The admission's success is a
`Oauth.ResourceServer.Certified (adm.trust env)` — a `VerifiedAccess` or an
`IntrospectedAccess`, each witnessed by a `Jose.VerifiedJwt`, whose one mint
is `Jose.verifyBy` — and the server is a function of one. So a route whose
tools run without a certificate does not elaborate; nothing here checks it.

**The admission is a parameter.** Who mints is the host's business:

* natively (`McpHttp.Program.nativeAdmission`): the role's pure
  bearer guard, then local verification or introspection over TLS — the
  latter one registered operation, its live interpreter `Pending.establish`;
* on a Worker, the RS256 verdict operation (through `Jose.verifyBy`) and
  signed introspection over `fetch`.
  If guards become programs, `provide` and `establish` become one
  guard program and move out of the handler; the route's type is the same.

**What the route adds to the endpoint**, proved below: the Origin screen
before anything (`guardedRoute_origin_refused`); a refused admission is
answered with the admission's reply and the server is never consulted
(`answer_refused`: the trace is the admission's own); an admitted request is
`McpProgram.respond` of the server built from the certificate and bound to
its principal (`answer_admitted`), so every theorem of `McpProgram` and
`Mcp.Theory` about the endpoint applies.

Its run-time closure reaches no OpenSSL AEAD, HMAC, signing, TLS, SQLite or
resource-server module — pinned in `McpNdugueoGuards`, with the one remaining reach
(`Crypto.Rsa`/`Crypto.Es256`, through the certificates' key *types*) pinned as the
refusal it is.
-/

open Ndugueo Mcp Mcp.Http
open Oauth.Introspection (DetailsDecoder)
open Oauth.ResourceServer (Certified Trust)
open McpHttp (reads originScreen originDeclared originScreenRefusals originScreen_declared
  declaresSingletonHeader_append originHeader protocolVersionHeader methodHeader nameHeader field)

namespace McpProgram

universe u

/-- **How a guarded program route admits a caller**: the deployment's trust,
and two stages, as Ndugueo runs them — `provide` pure, before the body
is read and after the Origin screen; `establish` a program, in the handler.
Its success is a minted certificate under the trust the environment
configures, and nothing else. -/
structure Admission (Env : Type) (rs : Reads) (ε : Effect.Footprint) {D : Type}
    (dec : DetailsDecoder D) where
  /-- What each environment trusts. -/
  trust : Env → Trust dec
  /-- What the pure stage hands the program stage. -/
  Pending : Env → Type
  /-- **The pure stage.** A refusal is Ndugueo's, answered before the body. -/
  provide : (env : Env) → RequestContext rs → Except Refusal (Pending env)
  /-- **The program stage.** A refusal is the endpoint's reply (a challenge);
  an admission is a certificate under `trust env`. -/
  establish : (env : Env) → Pending env → Effect.Program ε (Except McpHttp.Reply (Certified (trust env)))

/-- **The bearer credential a token-guarded route declares**: `Authorization`,
Bearer scheme, optional (a missing one is the guard's `401` with a
challenge, not Ndugueo's `400`). Ndugueo's `Read`, so a Worker route can
declare it without the native half; `McpHttp.bearerExtra_eq` proves it is the
native route's `protectedExtra`. -/
def bearerExtra : Reads := [Read.auth [.bearer] .optional]

theorem bearerReads_ok : Reads.wellFormed (reads ++ bearerExtra) = true := by decide

/-- A server bound to a principal still has no seal. -/
theorem boundTo_unsealed {m : Type → Type u} {s : Server m} (p : String) (h : s.stateSeal = none) :
    (s.boundTo p).stateSeal = none := by
  simp [Server.boundTo, h]

/-- The four MCP headers and the body, as the route's context reads them. -/
def requestOf (extra : Reads) (ctx : RequestContext (reads ++ extra)) : Http.HttpRequest :=
  { origin := field (ctx.header originHeader (originDeclared extra))
    protocolVersion := field (ctx.header protocolVersionHeader
      (declaresSingletonHeader_append extra protocolVersionHeader (by decide)))
    mcpMethod := field (ctx.header methodHeader
      (declaresSingletonHeader_append extra methodHeader (by decide)))
    mcpName := field (ctx.header nameHeader
      (declaresSingletonHeader_append extra nameHeader (by decide)))
    body := ctx.rawBody }

section
variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} {rs : Reads}

/-- **One admitted request, answered**: establish the certificate; on a
refusal, that reply and nothing else; on an admission, the endpoint
(`McpProgram.respond`) of the server built from the certificate and the
request's instant `now` (the dispatcher's reading, `RequestTime.now`: what
a protected server's PEP binds the certificate to), bound to its principal
(MRTR rule 5), its HTTP response rendered by `toReply`. -/
def answer (adm : Admission Env rs ε dec)
    (server : (env : Env) → Nat → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env now c, (server env now c).stateSeal = none)
    (policy : OriginPolicy) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε) (now : Nat) (env : Env) (p : adm.Pending env) (req : HttpRequest) :
    Effect.Program ε McpHttp.Reply := do
  match ← adm.establish env p with
  | .error r => pure r
  | .ok c =>
    toReply env <$>
      respond ((server env now c).boundTo (principal c)) (boundTo_unsealed _ (unsealed env now c)) policy req hc

end

/-- **The guarded endpoint's declaration, under a given screen.** One
builder, so `guardedRoute` and `programOriginFirstSpec`'s counter differ in
the screen alone. -/
def guardedEndpoint {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (screen : RequestContext (reads ++ extra) → Option Refusal)
    (screenRefusals : List RefusalShape)
    (screenDeclared : ∀ ctx f, screen ctx = some f → f.shape ∈ screenRefusals)
    (adm : Admission Env (reads ++ extra) ε dec)
    (server : (env : Env) → Nat → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env now c, (server env now c).stateSeal = none)
    (policy : OriginPolicy) (path : String) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε) : Route ((env : Env) × adm.Pending env) NoBody McpHttp.Reply Empty :=
  { method := .post, path, summary := some "MCP endpoint (Streamable HTTP, 2026-07-28), guarded, as a program"
    reads := reads ++ extra, readsOk := readsOk, bodyFormat := .raw
    screen, screenRefusals, screenDeclared
    footprint := ε
    safeOk := fun h => absurd h (by decide)
    handler := Route.noAmbient
    program := some fun ⟨env, p⟩ _ ctx =>
      match ctx.time? with
      | some t => (.ok ·) <$> answer adm server unsealed policy toReply hc t.now env p (requestOf extra ctx)
      -- Unreachable from the dispatcher, which stamps every request; a
      -- request built by hand has no instant to bind a certificate to.
      | none => pure (.ok (toReply env (Mcp.Http.errorResponse 500 none (.internal "the request carries no time reading")))) }

/-- **The guarded program endpoint, its server a function of the request's
instant too** (`now`, the dispatcher's reading for the request): what a
protected route mounts, so the PEP it mints can bind the caller's certificate
to the request it was checked for (`McpAuthz.programExecCertifiedFor`).
`guardedRoute` is this, for a server that does not look at the instant. -/
def guardedRouteFor {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (adm : Admission Env (reads ++ extra) ε dec)
    (server : (env : Env) → Nat → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env now c, (server env now c).stateSeal = none)
    (policy : OriginPolicy) (path : String) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε) : AnyRoute Env :=
  anyRouteGuarded
    (guardedEndpoint extra readsOk (originScreen policy (originDeclared extra)) originScreenRefusals
      (originScreen_declared policy (originDeclared extra)) adm server unsealed policy path toReply hc)
    (fun env ctx => (adm.provide env ctx).map (⟨env, ·⟩)) McpHttp.Reply.envelope

/-- **Hand-written: no delegation theorem covers it**: `server`
is any `Server`. A server whose tools act only through the PEP is mounted with
`McpProgram.protectedRoute` (`McpNdugueo.Protected`).

**The guarded MCP endpoint, as a program route.** `POST path`, reading
the four MCP headers and `extra` (the admission's credential), the Origin
screen first, then `adm.provide`, then the program: `answer`. Its footprint
`ε` is the admission's, the server's tools' and the endpoint's one `clock`. -/
def guardedRoute {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (adm : Admission Env (reads ++ extra) ε dec)
    (server : (env : Env) → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env c, (server env c).stateSeal = none)
    (policy : OriginPolicy) (path : String) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε) : AnyRoute Env :=
  guardedRouteFor extra readsOk adm (fun env _ => server env) (fun env _ => unsealed env) policy path toReply hc

section
variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (adm : Admission Env (reads ++ extra) ε dec)
    (server : (env : Env) → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env c, (server env c).stateSeal = none)
    (policy : OriginPolicy) (path : String) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε)

/-- **A refused `Origin` is `403` before the admission** — for every
admission, server, environment and request: the screen refuses, so neither
`provide` nor the program (where `establish` runs) is reached
(`AnyRoute.prepare_screened`). -/
theorem guardedRoute_origin_refused (env : Env) (req : RawRequest)
    (h : policy.admits (McpHttp.requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRoute extra readsOk adm server unsealed policy path toReply hc).prepare env req
      = .error McpHttp.originRefused := by
  unfold guardedRoute guardedRouteFor
  refine McpHttp.prepare_originScreen _ policy (originDeclared extra) ?_ _ env req ?_
  · rfl
  · exact h

end

/-! ### The order has teeth

`programOriginFirstSpec` states "a refused `Origin` is `403` before the
admission" over route BUILDERS — an admission and a policy in, a route out —
so it is a property of what the dispatcher sends. Its counter is the plausible
wrong order (`McpHttp.originFirstSpec`'s too): the same endpoint with no screen,
the Origin
read only by `Http.admit` inside the program. An admission that refuses
every request (no token) separates them: the counter answers with the
admission's refusal, and on a Worker that refusal may already have cost a
signature check or an introspection round trip. -/

/-- A guarded program-route builder: the extra reads, their well-formedness,
the admission and the policy (the server, path and rendering fixed). -/
abbrev ProgramBuilder (Env D : Type) (dec : DetailsDecoder D) (ε : Effect.Footprint) : Type 1 :=
  (extra : Reads) → Reads.wellFormed (reads ++ extra) = true →
    Admission Env (reads ++ extra) ε dec → OriginPolicy → AnyRoute Env

/-- What a builder must do with a refused `Origin`: answer it `originRefused`,
for every credential read, admission, policy, environment and request. -/
def OriginFirst {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (build : ProgramBuilder Env D dec ε) : Prop :=
  ∀ extra readsOk adm policy env req,
    policy.admits (McpHttp.requestOrigin (reads ++ extra) (originDeclared extra) req) = false →
      (build extra readsOk adm policy).prepare env req = .error McpHttp.originRefused

/-- An admission that refuses every request in its pure stage — what a bearer
guard does with a request that carries no token. Its trust is
`Oauth.ResourceServer.Trust.refusing`, under which no certificate exists
(`Oauth.ResourceServer.Certified.not_refusing`); the alternative,
`.verifying (.ofRemote "" "")`, would pass an empty string off as an
identifier. -/
def refuseAll {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} {rs : Reads} :
    Admission Env rs ε dec where
  trust _ := .refusing
  Pending _ := Unit
  provide _ _ := .error McpHttp.noTokenRefusal
  establish _ _ := pure (.error .accepted)

/-- **Origin before the admission, with the screenless route as its counter**,
for every seal-less server, path and rendering the routes are built with. -/
def programOriginFirstSpec {Env D : Type} [Inhabited Env] {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (srv : Server (Effect.Program ε)) (hs : srv.stateSeal = none) (path : String)
    (toReply : Env → HttpResponse → McpHttp.Reply) (hc : Effect.Kind.clock ∈ ε) :
    Formality.Spec (ProgramBuilder Env D dec ε) where
  prop := OriginFirst
  impl := fun extra readsOk adm policy =>
    guardedRoute extra readsOk adm (fun _ _ => srv) (fun _ _ => hs) policy path toReply hc
  satisfies := fun extra readsOk adm policy env req h =>
    guardedRoute_origin_refused extra readsOk adm _ _ policy path toReply hc env req h
  counter := fun extra readsOk adm policy =>
    anyRouteGuarded
      (guardedEndpoint extra readsOk (fun _ => none) [] (fun _ _ h => by cases h) adm (fun _ _ _ => srv)
        (fun _ _ _ => hs) policy path toReply hc)
      (fun env ctx => (adm.provide env ctx).map (⟨env, ·⟩)) McpHttp.Reply.envelope
  rejects := fun hspec => by
    have h := hspec [] (by decide) refuseAll (.exact []) default
      (McpHttp.withOrigin "http://evil.example") (by rw [McpHttp.requestOrigin_withOrigin]; rfl)
    rw [AnyRoute.prepare_eq] at h
    simp only [guardedEndpoint, anyRouteGuarded, AnyRoute.reads, AnyRoute.screen] at h
    rw [McpHttp.missingRequired_reads] at h
    injection h with h
    have := congrArg HttpErrorResponse.status h
    revert this
    simp [McpHttp.noTokenRefusal, Refusal.uniform, Refusal.pick, McpHttp.originRefused,
      HttpErrorResponse.unauthorized]

/-! ## What the program does, operation by operation

`Effects.Program.trace` is the observable: the operations a program performs,
given how each is answered. `value` is what it ends with. -/

section Semantics
variable {σ : Effects.Sig} {ε : Effects.Footprint σ.Kind}

/-- **The value a program ends with**, every operation answered by `ans`. -/
def value (ans : (o : σ.Op) → σ.Ret o) {α : Type} : Effects.Program σ ε α → α
  | .done a => a
  | .op o _ k => value ans (k (ans o))

theorem trace_bind (ans : (o : σ.Op) → σ.Ret o) {α β : Type} (p : Effects.Program σ ε α)
    (f : α → Effects.Program σ ε β) :
    (p >>= f).trace ans = p.trace ans ++ (f (value ans p)).trace ans := by
  simp only [Effects.Program.bind_eq]
  induction p with
  | done a => rfl
  | op o h k ih =>
    simp only [Effects.Program.bind, Effects.Program.trace, value, ih, List.cons_append]

theorem value_bind (ans : (o : σ.Op) → σ.Ret o) {α β : Type} (p : Effects.Program σ ε α)
    (f : α → Effects.Program σ ε β) :
    value ans (p >>= f) = value ans (f (value ans p)) := by
  simp only [Effects.Program.bind_eq]
  induction p with
  | done a => rfl
  | op o h k ih => simp only [Effects.Program.bind, value, ih]

theorem trace_map (ans : (o : σ.Op) → σ.Ret o) {α β : Type} (p : Effects.Program σ ε α) (f : α → β) :
    (f <$> p).trace ans = p.trace ans := by
  show (p >>= fun a => pure (f a)).trace ans = _
  rw [trace_bind]; simp [Effects.Program.trace]

theorem value_map (ans : (o : σ.Op) → σ.Ret o) {α β : Type} (p : Effects.Program σ ε α) (f : α → β) :
    value ans (f <$> p) = f (value ans p) := by
  show value ans (p >>= fun a => pure (f a)) = _
  rw [value_bind]; rfl

end Semantics

section
variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint} {rs : Reads}
    (adm : Admission Env rs ε dec)
    (server : (env : Env) → Nat → Certified (adm.trust env) → Server (Effect.Program ε))
    (unsealed : ∀ env now c, (server env now c).stateSeal = none)
    (policy : OriginPolicy) (toReply : Env → HttpResponse → McpHttp.Reply)
    (hc : Effect.Kind.clock ∈ ε) (now : Nat) (env : Env) (p : adm.Pending env) (req : HttpRequest)
    (ans : (o : Effect.Op) → o.Ret)

/-- **A refused admission is its reply, and the server is never consulted**:
whatever the store, the clock and the authorization server answer, if the
admission ends in a refusal `r`, the route answers `r` and performs exactly
the admission's operations — no clock reading of the endpoint's, no tool,
nothing the server would do. -/
theorem answer_refused (r : McpHttp.Reply) (hr : value ans (adm.establish env p) = .error r) :
    value ans (answer adm server unsealed policy toReply hc now env p req) = r ∧
      (answer adm server unsealed policy toReply hc now env p req).trace ans
        = (adm.establish env p).trace ans := by
  unfold answer
  refine ⟨?_, ?_⟩
  · rw [value_bind, hr]; rfl
  · rw [trace_bind, hr]; simp [Effects.Program.trace]

/-- **An admitted request is the endpoint of the server its certificate
built**: the admission's operations, then exactly `McpProgram.respond`'s, and
the reply is `toReply` of the endpoint's response — so `respond_answer`,
`respond_dispatch` and through them every endpoint theorem of `Mcp.Theory`
describe what an admitted caller receives. -/
theorem answer_admitted (c : Certified (adm.trust env)) (hr : value ans (adm.establish env p) = .ok c) :
    value ans (answer adm server unsealed policy toReply hc now env p req)
        = toReply env (value ans (respond ((server env now c).boundTo (principal c))
            (boundTo_unsealed _ (unsealed env now c)) policy req hc)) ∧
      (answer adm server unsealed policy toReply hc now env p req).trace ans
        = (adm.establish env p).trace ans
          ++ (respond ((server env now c).boundTo (principal c))
            (boundTo_unsealed _ (unsealed env now c)) policy req hc).trace ans := by
  unfold answer
  refine ⟨?_, ?_⟩
  · rw [value_bind, hr]; exact value_map (σ := Effect.sig) ans _ _
  · rw [trace_bind, hr]; exact congrArg _ (trace_map (σ := Effect.sig) ans _ _)

end

end McpProgram
