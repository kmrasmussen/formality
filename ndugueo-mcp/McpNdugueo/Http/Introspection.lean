-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Http
public import McpNdugueo.Program.Certified
public import OauthRsNdugueo.Introspection
public import Ndugueo.Diagnostics

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `McpNdugueo.Http.Introspection` — the MCP endpoint under a deployment's `Admission`

The admission itself — `Oauth.ResourceServer.Admission` (`localGrant` | `introspection`),
the RFC 7662/9701 introspection client, `Admitted`, and the two-stage guard
(`Admission.guard`, pure; `Pending.establish`, in `IO`) — is the
resource-server role's: any Ndugueo route can sit behind it. What stays here is the MCP plumbing: the endpoint whose server is built
from `Admitted adm` and bound to the caller's principal, and its refusals as
`Reply.refused`.
-/

open Ndugueo Mcp Oauth Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Admission Admitted Pending challengeResponse)

namespace McpHttp

/-- **Who is calling**, for MRTR rule 5, whichever way the caller was admitted:
`McpProgram.principal` of the certificate (`Admitted adm` is
`Oauth.ResourceServer.Certified adm.trust`), so the native route and the program
route bind state to one string. -/
abbrev admittedPrincipal {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    (a : Admitted adm) : String :=
  McpProgram.principal a

/-- Local verification gives the principal `handWrittenRoute` binds. -/
theorem admittedPrincipal_verified {D : Type} {dec : DetailsDecoder D} {x : Expected}
    {k : AsKeys x.issuer} (v : VerifiedAccess k.keys x) :
    admittedPrincipal (adm := .localGrant (dec := dec) k) (.verified v) = principalOf v.claims := rfl

/-- The MCP endpoint whose evidence is established in two steps: `provide`
(pure, before the body is parsed) and `establish` (in `IO`, e.g. asking the
AS) — `guardedRoute` with an IO step that may refuse. A refusal is a `Reply`
(the challenge), never a thrown error.

The `Origin` is read before either (`originScreen`, the route's screen, as in
`guardedRoute`):
`establish` runs in the handler, so a request with a refused Origin never
reaches it — the authorization server is not asked about a cross-origin
request's token (`guardedRouteIO_origin_refused`). -/
def guardedRouteIOFor {Env Q P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal Q)
    (establish : Q → IO (Except Reply P))
    (server : P → RequestTime → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : P → Http.HttpResponse → Reply := fun _ => ofResponse) :
    AnyRoute Env :=
  anyRouteGuarded
    (Route.answering finalText
    ({ method := .post, path, summary := some "MCP endpoint (Streamable HTTP, 2026-07-28), guarded"
       reads := reads ++ extra, readsOk := readsOk, bodyFormat := .raw
       screen := originScreen policy (originDeclared extra)
       screenRefusals := originScreenRefusals
       screenDeclared := originScreen_declared policy (originDeclared extra)
       handler := fun _ (_ : NoBody) => pure (.ok (.now .accepted))
       handlerWithCtx := some fun p _ ctx => do
         match ← establish p with
         | .error r => pure (.ok (.now r))
         | .ok ev =>
         match ctx.time? with
         -- Unreachable from the dispatcher, which stamps every request; the
         -- server is built for a request's instant, and this one has none.
         | none => pure (.ok (.now (toReply ev (Http.errorResponse 500 none
             (.internal "the request carries no time reading")))))
         | some t =>
           let s := server ev t
           let req : Http.HttpRequest :=
             { origin := field (ctx.header originHeader
                 (declaresSingletonHeader_append extra originHeader (by decide)))
               protocolVersion := field (ctx.header protocolVersionHeader
                 (declaresSingletonHeader_append extra protocolVersionHeader (by decide)))
               mcpMethod := field (ctx.header methodHeader
                 (declaresSingletonHeader_append extra methodHeader (by decide)))
               mcpName := field (ctx.header nameHeader
                 (declaresSingletonHeader_append extra nameHeader (by decide)))
               body := ctx.rawBody }
           pure (.ok (← endpoint s (budget ev) policy (some t) req (toReply ev))) } : Route Q NoBody (EventsThen Rfc8259.JsonValue Reply) Empty))
    provide (Answered.envelope Reply.envelope)

/-- `guardedRouteIOFor` for a server that does not look at the request's
instant: the endpoint an app mounts with a hand-written server. -/
def guardedRouteIO {Env Q P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal Q)
    (establish : Q → IO (Except Reply P))
    (server : P → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : P → Http.HttpResponse → Reply := fun _ => ofResponse) :
    AnyRoute Env :=
  guardedRouteIOFor extra readsOk provide establish (fun p _ => server p) policy path budget toReply

/-- `guardedRouteIOFor` answers a refused `Origin` with `403` before introspection. -/
theorem guardedRouteIOFor_origin_refused {Env Q P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal Q)
    (establish : Q → IO (Except Reply P))
    (server : P → RequestTime → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : P → Http.HttpResponse → Reply) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRouteIOFor extra readsOk provide establish server policy path budget toReply).prepare env req
      = .error originRefused := by
  unfold guardedRouteIOFor
  refine prepare_originScreen _ policy (originDeclared extra) ?_ _ env req ?_
  · rfl
  · exact h

/-- **A refused `Origin` is `403` before introspection** — for every guard,
establishment, environment and request: `prepare` refuses with
`originRefused`, so the handler, where `establish` (the AS round trip) runs,
is never invoked (`AnyRoute.runVia_refused`). -/
theorem guardedRouteIO_origin_refused {Env Q P : Type} (extra : Reads)
    (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal Q)
    (establish : Q → IO (Except Reply P))
    (server : P → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : P → Http.HttpResponse → Reply) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRouteIO extra readsOk provide establish server policy path budget toReply).prepare env req
      = .error originRefused :=
  guardedRouteIOFor_origin_refused extra readsOk provide establish (fun p _ => server p) policy path budget
    toReply env req h

/-- **…and at every host, no handler runs**: the dispatcher's run is the
refusal, with nothing invoked (`AnyRoute.runVia_refused`, which the native
server and `Ndugueo.PipelineTheory`'s model host are both instances of). -/
theorem guardedRouteIO_origin_no_handler {Env Q P : Type} {m : Type → Type} [Monad m]
    (extra : Reads) (readsOk : Reads.wellFormed (reads ++ extra) = true)
    (provide : Env → RequestContext (reads ++ extra) → Except Refusal Q)
    (establish : Q → IO (Except Reply P))
    (server : P → Server IO) (policy : Http.OriginPolicy) (path : String)
    (budget : P → StreamBudget) (toReply : P → Http.HttpResponse → Reply)
    (probe : Phase → m Unit)
    (invoke : _) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ extra) (originDeclared extra) req) = false) :
    (guardedRouteIO extra readsOk provide establish server policy path budget toReply).runVia
        probe invoke env req = (do probe .prepare; pure (.error originRefused)) :=
  AnyRoute.runVia_refused probe _ invoke env req originRefused
    (guardedRouteIO_origin_refused extra readsOk provide establish server policy path budget toReply env req h)

/-- **Hand-written: no delegation theorem covers it**. `server` is
any `Server`, so its tools may act on their own; the protected route, whose
tools act only through the PEP, is `McpHttp.protectedAdmittedRoute` (`McpNdugueo.Protected`).

**The protected endpoint, under the deployment's admission.** The pure
stage (`Admission.provide`) runs before the body is parsed; the effectful one
(`Pending.establish`) asks the AS under introspection and is the identity
under local verification. A refusal from either is the challenge, and no
server is built. -/
def handWrittenAdmittedRoute {Env D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint)
    (server : Admitted adm → Server IO) (policy : Http.OriginPolicy)
    (budget : StreamBudget) : AnyRoute Env :=
  guardedRouteIO protectedExtra protectedReads_ok
    (adm.provide e (by decide))
    (fun p => do return (← p.establish e).mapError challengeReply)
    (fun a => (server a).boundTo (admittedPrincipal a))
    policy e.mountPath (fun a => streamsFor budget (Oauth.ResourceServer.Certified.remaining a)) (fun _ => replyAt e)

/-- **`handWrittenAdmittedRoute`, its server built for the request's instant
too** — what `McpHttp.protectedAdmittedRoute` mounts. -/
def handWrittenAdmittedRouteFor {Env D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x)
    (e : Oauth.ResourceServer.Endpoint)
    (server : Admitted adm → RequestTime → Server IO) (policy : Http.OriginPolicy)
    (budget : StreamBudget) : AnyRoute Env :=
  guardedRouteIOFor protectedExtra protectedReads_ok
    (adm.provide e (by decide))
    (fun p => do return (← p.establish e).mapError challengeReply)
    (fun a t => (server a t).boundTo (admittedPrincipal a))
    policy e.mountPath (fun a => streamsFor budget (Oauth.ResourceServer.Certified.remaining a)) (fun _ => replyAt e)

/-- **`handWrittenAdmittedRoute` answers a refused `Origin` with `403`** before its guard
and before introspection — the corollary the apps that mount it inherit. -/
theorem handWrittenAdmittedRoute_origin_refused {Env D : Type} {dec : DetailsDecoder D} {x : Expected}
    (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint) (server : Admitted adm → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenAdmittedRoute (Env := Env) adm e server policy budget).prepare env req = .error originRefused :=
  guardedRouteIO_origin_refused _ _ _ _ _ _ _ _ _ env req h

theorem handWrittenAdmittedRouteFor_origin_refused {Env D : Type} {dec : DetailsDecoder D} {x : Expected}
    (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint) (server : Admitted adm → RequestTime → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenAdmittedRouteFor (Env := Env) adm e server policy budget).prepare env req = .error originRefused :=
  guardedRouteIOFor_origin_refused _ _ _ _ _ _ _ _ _ env req h

/-- The metadata document and the endpoint, under the deployment's admission. -/
def handWrittenAdmittedRoutes {Env D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (server : Admitted adm → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) : List (AnyRoute Env) :=
  [Oauth.ResourceServer.metadataRoute e md, handWrittenAdmittedRoute adm e server policy budget]

/-- The keys are the same whatever the admission — an app proves its routes
distinct once. -/
theorem handWrittenAdmittedRoutes_keys {Env D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) (e : Oauth.ResourceServer.Endpoint)
    (md : ResourceMetadata) (server : Admitted adm → Server IO)
    (policy : Http.OriginPolicy) (budget : StreamBudget) :
    (handWrittenAdmittedRoutes (Env := Env) adm e md server policy budget).map AnyRoute.key =
      [(.get, e.metadataPath), (.post, e.mountPath)] := rfl

/-! ## Protection as runtime configuration, on a static route list

`handWrittenAdmittedRoutes` takes the admission and the endpoint as VALUES, so the route
list is built per environment — which is what an authorization server's demo
does. An app whose route list is static (its OpenAPI document and API-surface
hash are computed from the list at build time) cannot do that: its resource
identifier, its authorization server's keys and its introspection client are
runtime configuration. These two routes read them from the environment and
fix only the PATHS, which the app must check at boot against the endpoint it
configured (`Protection.mountedAt`). -/

/-- **How a deployment protects its MCP endpoint**: the resource identity
tokens must name, the admission (local grant or introspection — no default),
and the endpoint split from the resource identifier. -/
structure Protection {D : Type} (dec : DetailsDecoder D) where
  expected : Expected
  admission : Admission dec expected
  endpoint : Oauth.ResourceServer.Endpoint

/-- The endpoint is mounted at `path` (checked at boot, so the static route's
path and the configured resource cannot disagree). -/
def Protection.mountedAt {D : Type} {dec : DetailsDecoder D} (p : Protection dec) (path : String) : Bool :=
  p.endpoint.mountPath == path && p.endpoint.uri == p.expected.resource.toString

/-- **Hand-written: no delegation theorem covers it**. `server` is
any `Server`, so its tools may act on their own; the protected route, whose
tools act only through the PEP, is `McpHttp.protectedRouteAt` (`McpNdugueo.Protected`).

**The protected endpoint at a fixed path, its protection read from the
environment.** The same two stages and refusals as `handWrittenAdmittedRoute`. -/
def handWrittenRouteAt {Env D : Type} {dec : DetailsDecoder D} (path : String)
    (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → Server IO) (policy : Http.OriginPolicy)
    (budget : Env → StreamBudget) : AnyRoute Env :=
  guardedRouteIO (Q := Σ env : Env, Pending (prot env).admission)
    (P := Σ env : Env, Admitted (prot env).admission) protectedExtra protectedReads_ok
    (fun env ctx => ((prot env).admission.provide (prot env).endpoint (by decide) env ctx).map (⟨env, ·⟩))
    (fun ⟨env, p⟩ => do return ((← p.establish (prot env).endpoint).mapError challengeReply).map (⟨env, ·⟩))
    (fun ⟨env, a⟩ => (server env a).boundTo (admittedPrincipal a))
    policy path (fun ⟨env, a⟩ => streamsFor (budget env) (Oauth.ResourceServer.Certified.remaining a)) (fun ⟨env, _⟩ => replyAt (prot env).endpoint)

/-- **`handWrittenRouteAt`, its server built for the request's instant too** —
what `McpHttp.protectedRouteAt` mounts. -/
def handWrittenRouteAtFor {Env D : Type} {dec : DetailsDecoder D} (path : String)
    (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → RequestTime → Server IO) (policy : Http.OriginPolicy)
    (budget : Env → StreamBudget) : AnyRoute Env :=
  guardedRouteIOFor (Q := Σ env : Env, Pending (prot env).admission)
    (P := Σ env : Env, Admitted (prot env).admission) protectedExtra protectedReads_ok
    (fun env ctx => ((prot env).admission.provide (prot env).endpoint (by decide) env ctx).map (⟨env, ·⟩))
    (fun ⟨env, p⟩ => do return ((← p.establish (prot env).endpoint).mapError challengeReply).map (⟨env, ·⟩))
    (fun ⟨env, a⟩ t => (server env a t).boundTo (admittedPrincipal a))
    policy path (fun ⟨env, a⟩ => streamsFor (budget env) (Oauth.ResourceServer.Certified.remaining a)) (fun ⟨env, _⟩ => replyAt (prot env).endpoint)

theorem handWrittenRouteAtFor_origin_refused {Env D : Type} {dec : DetailsDecoder D} (path : String)
    (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → RequestTime → Server IO) (policy : Http.OriginPolicy)
    (budget : Env → StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenRouteAtFor path prot server policy budget).prepare env req = .error originRefused :=
  guardedRouteIOFor_origin_refused _ _ _ _ _ _ _ _ _ env req h

/-- **`handWrittenRouteAt` answers a refused `Origin` with `403`** before its
guard and before introspection, in every environment — the route an app with a
static route list mounts for its MCP POST. -/
theorem handWrittenRouteAt_origin_refused {Env D : Type} {dec : DetailsDecoder D} (path : String)
    (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → Server IO) (policy : Http.OriginPolicy)
    (budget : Env → StreamBudget) (env : Env) (req : RawRequest)
    (h : policy.admits (requestOrigin (reads ++ protectedExtra) (originDeclared protectedExtra) req)
      = false) :
    (handWrittenRouteAt path prot server policy budget).prepare env req = .error originRefused :=
  guardedRouteIO_origin_refused _ _ _ _ _ _ _ _ _ env req h

/-- What a resource server needs to say to protect its endpoint by
introspection: its resource identifier, its authorization server (issuer, and
the URL it is reached at from here), and its client registration there. -/
structure IntrospectionSetup where
  /-- The resource identifier tokens must name (RFC 8707), e.g. `https://desk.example/mcp`. -/
  resource : String
  /-- The scopes a `401` advertises and the metadata publishes (MCP's minimal set). -/
  scopes : Oauth.ScopeSet
  /-- RFC 9728 §2 `resource_name` (RECOMMENDED): the MCP server's
  `Implementation.title`, so the client's display name and the metadata's are
  one value. -/
  resourceName : Option String
  /-- The AS's issuer identifier, as tokens carry it. -/
  issuer : String
  /-- Where this server reaches the AS: `https://…` (verified TLS), or
  `http://` to loopback (`http://127.0.0.1:<port>` or `http://localhost:<port>`,
  every address it resolves to loopback) — anything else refuses the boot
  (`Tls.Peer.parse`, `Tls.Peer.vet`). -/
  backchannel : String
  clientId : String
  clientSecret : String
  /-- The AS's signed introspection path (RFC 9701). -/
  introspectionPath : String := "/introspect/jwt"
  window : Oauth.Introspection.AnswerWindow := ⟨5, by decide⟩

/-- The RFC 9728 document an introspecting resource server publishes: its
one authorization server — the issuer `Protection.introspecting` read once
from the setup and checks tokens against (`Oauth.Issuer`, so the document
cannot name a string that is not an issuer) — no RAR type, and the scopes its
`401` advertises. "No RAR type" is the setup's, whatever decoder
`Protection.introspecting` is handed: a resource server that enforces a type
by introspection would need a field here to advertise it (none does). -/
def IntrospectionSetup.metadata (s : IntrospectionSetup) (e : Oauth.ResourceServer.Endpoint)
    (issuer : Oauth.Issuer) : ResourceMetadata :=
  e.metadata s.resourceName (.singleton issuer) [] e.advertisedScopes.strings

/-- **What an introspecting resource server publishes, as a client reads it**
(RFC 9728 §2, §3.2): `authorization_servers` is exactly its issuer, there is
no `authorization_details_types_supported` member at all — not even an empty
array — and `resource_name` is the setup's. -/
theorem IntrospectionSetup.metadata_published (s : IntrospectionSetup) (e : Oauth.ResourceServer.Endpoint)
    (issuer : Oauth.Issuer) :
    let j := (s.metadata e issuer).toJson
    j.lookup "authorization_servers" = some (Metadata.strArray [issuer.toString])
      ∧ j.lookup "authorization_details_types_supported" = none
      ∧ j.lookup "resource_name" = s.resourceName.map Jose.JsonValue.str := by
  obtain ⟨_, hn, _, hs, ht, _⟩ :=
    Oauth.ResourceServer.Endpoint.metadata_published e s.resourceName (.singleton issuer) [] e.advertisedScopes.strings
  exact ⟨hs, ht.trans rfl, hn⟩

/-- **Build the protection for an endpoint mounted at `path`, by
introspection**: fetch the AS's key set, check the resource is mounted at
`path`, and publish the RFC 9728 document. Every failure is a reason, and the
caller refuses to start. Built for one application's boot; an app that also
offers a local grant adds that option beside it. -/
def Protection.introspecting {D : Type} (dec : DetailsDecoder D) (s : IntrospectionSetup) (path : String) :
    IO (Except String (Protection dec × ResourceMetadata)) := do
  let endpoint ← match Oauth.ResourceServer.Endpoint.ofResource s.scopes s.resource with
    | .ok e => pure e
    | .error w => return .error w
  -- The back channel carries a caller's token and this RS's client secret:
  -- verifying TLS, or plaintext only to loopback — written as loopback, and
  -- every resolved address loopback (`Tls.Peer`).
  -- A non-loopback `http://` URL refuses the boot: an `http://` prefix does
  -- not choose plaintext whatever the host, here.
  let (peer, jwksPath) ← match Tls.Peer.parse (s.backchannel ++ "/jwks") with
    | .ok r => pure r
    | .error e => return .error s!"the authorization server's back channel {s.backchannel}: {e}"
  if let .error e ← peer.vet then
    return .error s!"the authorization server's back channel {s.backchannel}: {e}"
  let jwks ← match ← peer.get jwksPath with
    | .error e => return .error s!"{s.backchannel}/jwks: {repr e}"
    | .ok r =>
      if r.status != 200 then return .error s!"{s.backchannel}/jwks answered {r.status}"
      match Jose.parseJwks r.body with
      | .ok k =>
        -- Refused keys are dropped, not hidden.
        for refused in k.refused do
          Ndugueo.logLine s!"{s.backchannel}/jwks: refused {refused}"
        pure k
      | .error e => return .error s!"{s.backchannel}/jwks: not a key set: {e}"
  -- The issuer, read once as an identifier (RFC 8414 §2); the
  -- resource is the endpoint's, already one (`Endpoint.ofResource`).
  let issuer ← match Oauth.Issuer.parse s.issuer with
    | .ok i => pure i
    | .error e => return .error s!"the authorization server's issuer {s.issuer}: {e.describe}"
  let expected : Oauth.AccessToken.Expected := .ofRemote issuer endpoint.resource
  let admission : Oauth.ResourceServer.Admission dec expected :=
    .introspection
      { identity := { expected, client := .ofWire s.clientId, skew := ⟨5, by decide⟩ }, secret := s.clientSecret, jwks
      , peer, path := s.introspectionPath, window := s.window } rfl
  let p : Protection dec := { expected, admission, endpoint }
  unless p.mountedAt path do
    return .error s!"{s.resource} is not mounted at {path}: the resource must be an origin followed by {path}"
  return .ok (p, s.metadata endpoint issuer)

/-- **A static metadata route serves the document where the endpoint's
challenge points**, once the boot check `mountedAt` has passed: its path is
the endpoint's `metadataPath`, the root resource (`mountPath` `/`) included.
Appending `path` to `"/.well-known/oauth-protected-resource"` is wrong for a
root resource (`…/oauth-protected-resource/`, not the path the challenge
names); `Oauth.wellKnownPath` drops the terminating slash. -/
theorem metadataRouteAt_mounted {Env D : Type} {dec : DetailsDecoder D} {p : Protection dec} {path : String}
    (h : p.mountedAt path = true) (md : Env → ResourceMetadata) :
    (metadataRouteAt path md).key = (.get, p.endpoint.metadataPath) := by
  simp only [Protection.mountedAt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hm, -⟩ := h
  subst hm
  show (Method.get, Oauth.wellKnownPath "oauth-protected-resource" p.endpoint.mountPath) = _
  simp only [Oauth.ResourceServer.Endpoint.mountPath, Oauth.ResourceServer.Endpoint.metadataPath]
  split
  · rename_i he
    have : p.endpoint.path = "" := by simpa using he
    rw [this]
    simp [Oauth.wellKnownPath, Oauth.dropTerminatingSlash]
  · rfl

end McpHttp
