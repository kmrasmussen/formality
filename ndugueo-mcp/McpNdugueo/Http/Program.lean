-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Http.Introspection
public import McpNdugueo.Program.Route
public import McpNdugueo.Program.Worker
public import McpNdugueo.Program.Introspecting

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Http.Program` — the guarded program route under the native admission

`McpProgram.guardedRoute` takes its admission as a parameter.
This module is the native argument: the resource-server role's
`Oauth.ResourceServer.Admission` — the deployment's choice of local
verification or introspection — as a `McpProgram.Admission`, and the route it gives, `handWrittenProgramRouteAt`,
the program twin of `handWrittenRouteAt`.

* **The pure stage is the same function** (`Admission.provide`, the bearer
  guard at the dispatcher's reading): `handWrittenProgramRouteAt_prepare` says
  the two routes' `prepare` — screen, required reads, guard, decoder — are
  equal on every environment and request, so every refusal the native route
  sends before its handler, the program route sends byte for byte.
* **The effectful stage is `Pending.establish`**: under local
  verification, no operation (the guard already verified, `establishProgram_done`);
  under introspection, ONE operation of a registered primitive
  (`establishPrimitive`), whose live interpreter is `Pending.establish` itself
  (`establishRegistration`, the one `Effects.Registration.register` of this
  package, pinned by `#uses` in `McpNdugueoGuards`). A refusal is the same
  `challengeReply`; an admission is the same `Admitted` — which is the
  certificate (`Oauth.ResourceServer.Certified`) — bound to the same principal
  (`admittedPrincipal` is `McpProgram.principal`).
* **After admission**, the reply is `replyAt e` of the endpoint's response
  (`McpProgram.answer_admitted`) — the function the native route applies to
  its JSON path's response (`respondLive`'s `toReply (era.respond s.info
  reply)`). That the live path's JSON reply IS that response is `IO` with
  tasks and channels, not statable here: it is checked by the drive
  (`test/McpProgramDrive.lean`, both routes served side by side, the bytes
  compared).

The registered operation is native only: a Worker refuses a registered
primitive (a registered primitive throws on that host), so this
module is never linked into one. On a Worker the admission is the RS256
verdict operation and signed introspection over `fetch` — and once those
exist natively too, this registration retires and one admission program runs
on both hosts.
-/

open Ndugueo Mcp Oauth Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Admission Admitted Pending)

namespace McpHttp

/-! ## The native evidence is the certificate

`Oauth.ResourceServer.Admitted adm` **is** `Oauth.ResourceServer.Certified adm.trust`:
the evidence the native
admission hands over is, by definition, what the program route admits. Mapping
it onto a copy (`trustOf`, `certifiedOf`) would be a second statement of the
identity, scopes and principal, with a theorem needed to keep the two equal;
there is nothing to map. -/

/-! ## Today's effectful stage, as one registered operation -/

/-- **The kind of the native establishing operation**: network, and
`mutate` — conservative. RFC 7662 §2.1 introspection is a `POST` that asks a
question, but nothing in it promises the authorization server records no
state, and `Effects.Primitive.inert` is the domain's own statement or
nothing (`Effects.Registry`): so it is not claimed. The route is a `POST`
whatever its footprint. -/
def establishKind : Effects.Primitive.Kind := ⟨.net, .mutate⟩

/-- A refusal with no parameters: what `Primitive.nonempty` needs to exist,
never sent. -/
def noChallenge : BearerChallenge :=
  { resourceMetadata := none, scope := [], error := none, errorDescription := none }

/-- **The native establishing operation, as a primitive**: one operation per
pending caller, answered with the challenge or the admitted caller. -/
def establishPrimitive {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x) :
    Effects.Primitive where
  Op := Pending adm
  Ret _ := Except BearerChallenge (Admitted adm)
  kind _ := establishKind
  inert _ := False
  admissible := fun _ h => absurd rfl h
  nonempty _ := ⟨.error noChallenge⟩

/-- **Its live interpreter is `Pending.establish`**, at the endpoint
`e` — the introspection client's round trip, over TLS (or plaintext to
loopback, `Tls.Peer`). The one call of `Effects.Registration.register` in
ndugueo-mcp, pinned in `McpNdugueoGuards`. -/
def establishRegistration {D : Type} {dec : DetailsDecoder D} {x : Expected} (adm : Admission dec x)
    (e : Oauth.ResourceServer.Endpoint) : Effects.Registration (establishPrimitive adm) :=
  Effects.Registration.register (establishPrimitive adm) fun p => p.establish e

/-- **The effectful stage, as a program**: an admitted caller is handed over
with no operation (local verification decided in the pure guard), a token
still to be asked about is the one registered operation. -/
def establishProgram {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    {ε : Effect.Footprint} (e : Oauth.ResourceServer.Endpoint) (hk : Effect.Kind.registered establishKind ∈ ε) :
    Pending adm → Effect.Program ε (Except BearerChallenge (Admitted adm))
  | .done a => pure (.ok a)
  | .ask (c := c) (hx := hx) t => Effect.call (establishRegistration (.introspection c hx) e) (Pending.ask t) hk

/-- **Regression pin: under local verification the stage performs nothing**,
as `Pending.establish (.done a)` is `pure (.ok a)`. -/
theorem establishProgram_done {D : Type} {dec : DetailsDecoder D} {x : Expected} {adm : Admission dec x}
    {ε : Effect.Footprint} (e : Oauth.ResourceServer.Endpoint) (hk : Effect.Kind.registered establishKind ∈ ε)
    (a : Admitted adm) : establishProgram e hk (.done a) = pure (.ok a) := rfl

/-- **Regression pin: under introspection it is exactly one operation**, the
registered `establish` of that pending caller, and its answer is the
stage's result. -/
theorem establishProgram_ask {D : Type} {dec : DetailsDecoder D} {x : Expected}
    {c : Oauth.ResourceServer.IntrospectionClient dec} {hx : c.identity.expected = x}
    {ε : Effect.Footprint} (e : Oauth.ResourceServer.Endpoint) (hk : Effect.Kind.registered establishKind ∈ ε)
    (t : String) :
    establishProgram e hk (Pending.ask (c := c) (hx := hx) t)
      = .op (.registered (establishPrimitive (.introspection c hx))
          (establishRegistration (.introspection c hx) e) (.ask t)) hk .done := rfl

/-- The program route's bearer read is the native route's. -/
theorem bearerExtra_eq : McpProgram.bearerExtra = protectedExtra := rfl

/-! ## The admission and the route -/

/-- The footprint the native admission and the endpoint need: the clock
(`McpProgram.respond`'s one reading) and the establishing operation. A
server's tools add their own kinds to it. -/
def nativeFootprint : Effect.Footprint := [.clock, .registered establishKind]

/-- **Today's native admission, as a `McpProgram.Admission`**: the pure
guard of `handWrittenRouteAt`, unchanged, and its effectful stage as
`establishProgram`; a refusal is `challengeReply`, an admission its
certificate. -/
def nativeAdmission {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (prot : Env → Protection dec) (hk : Effect.Kind.registered establishKind ∈ ε) :
    McpProgram.Admission Env (reads ++ protectedExtra) ε dec where
  trust env := (prot env).admission.trust
  Pending env := Pending (prot env).admission
  provide env ctx := (prot env).admission.provide (prot env).endpoint (by decide) env ctx
  establish env p := (·.mapError challengeReply) <$> establishProgram (prot env).endpoint hk p

/-- **Hand-written: no delegation theorem covers it**. `server` is
any `Server`, so its tools may act on their own; the protected route, whose
tools act only through the PEP, is `McpProgram.protectedRoute` (`McpNdugueo.Protected`).

**The protected MCP endpoint at a fixed path, as a program**: the
program twin of `handWrittenRouteAt` — same reads, screen, guard and refusals;
its server a function of the caller's certificate. -/
def handWrittenProgramRouteAt {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (path : String) (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → Server (Effect.Program ε))
    (unsealed : ∀ env c, (server env c).stateSeal = none) (policy : Http.OriginPolicy)
    (hk : Effect.Kind.registered establishKind ∈ ε) (hc : Effect.Kind.clock ∈ ε) : AnyRoute Env :=
  McpProgram.guardedRoute protectedExtra protectedReads_ok (nativeAdmission prot hk) server unsealed
    policy path (fun env => replyAt (prot env).endpoint) hc

/-! ## Byte for byte, before the handler -/

/-- **Regression theorem: every answer the native route gives before its
handler, the program route gives**, on every environment and request: the
same screen, the same required reads, the same guard at the same reading,
the same decoder — `prepare` is one function of the two. So a refused
`Origin`, a missing or malformed token, an expired or wrongly-audienced one
under local verification, and an unstamped request all leave both routes as
the same response. The servers are not in the statement: nothing before the
handler consults them. -/
theorem handWrittenProgramRouteAt_prepare {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (path : String) (prot : Env → Protection dec)
    (server : (env : Env) → Admitted (prot env).admission → Server (Effect.Program ε))
    (unsealed : ∀ env c, (server env c).stateSeal = none) (policy : Http.OriginPolicy)
    (hk : Effect.Kind.registered establishKind ∈ ε) (hc : Effect.Kind.clock ∈ ε)
    (serverIO : (env : Env) → Admitted (prot env).admission → Server IO) (budget : Env → StreamBudget)
    (env : Env) (req : RawRequest) :
    (handWrittenProgramRouteAt path prot server unsealed policy hk hc).prepare env req
      = (handWrittenRouteAt path prot serverIO policy budget).prepare env req := by
  unfold handWrittenProgramRouteAt McpProgram.guardedRoute McpProgram.guardedRouteFor handWrittenRouteAt guardedRouteIO guardedRouteIOFor anyRouteGuarded
  erw [AnyRoute.prepare_mk, AnyRoute.prepare_mk]
  rfl

/-- **…and the effectful stage refuses with the native route's reply**: a
challenge `c` from `Pending.establish` is `challengeReply c` on both. -/
theorem nativeAdmission_refused {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (prot : Env → Protection dec) (hk : Effect.Kind.registered establishKind ∈ ε) (env : Env)
    (p : Pending (prot env).admission) (ans : (o : Effect.Op) → o.Ret) (c : BearerChallenge)
    (h : McpProgram.value ans (establishProgram (prot env).endpoint hk p) = .error c) :
    McpProgram.value ans ((nativeAdmission prot hk).establish env p) = .error (challengeReply c) := by
  simp only [nativeAdmission]
  rw [McpProgram.value_map (σ := Effect.sig), h]; rfl

/-- **…and admits with the native route's evidence**: the same `Admitted a`,
which is the certificate the program route builds its server from. -/
theorem nativeAdmission_admitted {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
    (prot : Env → Protection dec) (hk : Effect.Kind.registered establishKind ∈ ε) (env : Env)
    (p : Pending (prot env).admission) (ans : (o : Effect.Op) → o.Ret) (a : Admitted (prot env).admission)
    (h : McpProgram.value ans (establishProgram (prot env).endpoint hk p) = .ok a) :
    McpProgram.value ans ((nativeAdmission prot hk).establish env p) = .ok a := by
  simp only [nativeAdmission]
  rw [McpProgram.value_map (σ := Effect.sig), h]; rfl

/-! ## The Worker's admission, against the native one

`McpProgram.verifyingAdmission` is the admission a host with no OpenSSL
passes: the signature evaluated by verdict-typed crypto operations
(`Jose.verifyByPrim`), the policy `Oauth.ResourceServer.judgeBearer`. These are its
statements relative to the native local grant; they live here because they
name the native check. -/

section WorkerVsNative
variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
  (x : Env → Expected) (k : (env : Env) → AsKeys (x env).issuer) (e : Env → Oauth.ResourceServer.Endpoint)
  (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret) (hc : Effect.Kind.clock ∈ ε)

open McpProgram in
/-- **The Worker trusts what the native local grant trusts**: the same trust,
so `Certified` of one is `Certified` of the other — `Oauth.ResourceServer.Admitted
(.localGrant (k env))` — and a server function written for the native route
is the Worker route's, unchanged. -/
theorem verifyingAdmission_trust (env : Env) :
    (McpProgram.verifyingAdmission (dec := dec) x k e ask hc).trust env
      = (Oauth.ResourceServer.Admission.localGrant (dec := dec) (k env)).trust := rfl

open McpProgram in
/-- **What the Worker admits, the native check admits** — soundness against
the native route, for every host answer: if the program stage admits a
certificate, that certificate is `judgeBearer` of a verified JWT, and the
native bearer check on that JWT's own token admits the same certificate
(`Oauth.ResourceServer.verifyPublishedBearer_judge`, `Jose.VerifiedJwt.verify_token`).
The verdict-typed operations are what make this hold for EVERY `ans`: an
answer is a proof about the specification, never a host's say-so. -/
theorem verifyingAdmission_sound (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (v : VerifiedAccess (k env).keys (x env))
    (h : value ans ((McpProgram.verifyingAdmission (dec := dec) x k e ask hc).establish env tok) = .ok (.verified v)) :
    ∃ vj : Jose.VerifiedJwt (k env).keys,
      VerifiedAccess.verifyPublishedBearer (x env) (k env) vj.token (value ans (Effect.now hc)) = .ok v := by
  simp only [McpProgram.verifyingAdmission] at h
  rw [McpProgram.value_bind] at h
  generalize value ans (Jose.verifyByPrim ask (k env).keys tok) = r at h
  rw [McpProgram.value_bind] at h
  generalize hn : value ans (Effect.now hc) = now at h ⊢
  change Except.map _ (McpProgram.verdict (x env) (k env).keys (e env) r now) = _ at h
  cases hj : Oauth.ResourceServer.judgeBearer (x env) r now with
  | error err => simp [McpProgram.verdict, hj, Except.mapError, Except.map] at h
  | ok v' =>
    simp only [McpProgram.verdict, hj, Except.mapError, Except.map, Except.ok.injEq] at h
    cases h
    cases r with
    | error _ => simp [Oauth.ResourceServer.judgeBearer] at hj
    | ok vj =>
      refine ⟨vj, ?_⟩
      rw [Oauth.ResourceServer.verifyPublishedBearer_judge, Jose.VerifiedJwt.verify_token]
      exact hj

open McpProgram in
/-- **The Worker's program stage IS the native check, judged**:
under every answer to every operation, it ends with `verdictReply` of
`Jose.verify` on the presented token — formality-jose's `verifyByPrim_eq_bind`
at `Jose.verify_verdict`: the mint returns the outcome in every monad, and
the verification operations' answers are verdicts carrying their law, so no
hypothesis on the host is needed (`Crypto.Prim.Answers.verdict`: every answer
to a verification is `Answers standard`, by type). The host chooses only the
clock reading, which the native route reads too. -/
theorem verifyingAdmission_establish (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret) :
    value ans ((McpProgram.verifyingAdmission (dec := dec) x k e ask hc).establish env tok)
      = verdictReply (x env) (k env) (e env) (Jose.verify (k env).keys tok) (value ans (Effect.now hc)) := by
  simp only [McpProgram.verifyingAdmission]
  rw [McpProgram.value_bind, Jose.verifyByPrim_eq_bind ask (Jose.verify_verdict _ tok),
    McpProgram.value_bind, McpProgram.value_bind]
  rfl

open McpProgram in
/-- **The Worker admits exactly what the native check admits, and refuses
with its words** — soundness (`verifyingAdmission_sound`) and completeness in
one equation: the program stage's result is the native bearer check
(`VerifiedAccess.verifyPublishedBearer`, the native `localGrant`'s) on the
same token at the same instant, a refusal rendered as `admit`'s challenge
reply. For every host answer. -/
theorem verifyingAdmission_exact (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret) :
    value ans ((McpProgram.verifyingAdmission (dec := dec) x k e ask hc).establish env tok)
      = (((VerifiedAccess.verifyPublishedBearer (x env) (k env) tok (value ans (Effect.now hc))).mapError
          fun err => McpHttp.challengeReply ((e env).judgedChallenge err)).map .verified) := by
  rw [verifyingAdmission_establish, Oauth.ResourceServer.verifyPublishedBearer_judge]
  rfl

open McpProgram in
/-- **Completeness: what the native check admits, the Worker admits** — the
same certificate, for every host answer. Killed when the Worker ignores the
verification's result (`tool/mutations-program.sh` W7) — a mutant whose
every admission is still sound, so `verifyingAdmission_sound`'s statement
holds of it: refusing everything is sound. -/
theorem verifyingAdmission_complete (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (v : VerifiedAccess (k env).keys (x env))
    (h : VerifiedAccess.verifyPublishedBearer (x env) (k env) tok (value ans (Effect.now hc)) = .ok v) :
    value ans ((McpProgram.verifyingAdmission (dec := dec) x k e ask hc).establish env tok) = .ok (.verified v) := by
  rw [verifyingAdmission_exact, h]
  rfl

end WorkerVsNative

/-! ## The Worker's introspecting admission, against the native door

`McpProgram.introspectingAdmission` asks the AS through the declared
`http.fetch` and verifies through the crypto effect. Its native counterpart is
`Oauth.ResourceServer.Admission.introspection` of the client below — built from the
SAME configuration, so the differential (`McpIntrospectDrive`) and these
theorems compare like with like. -/

/-- **The native introspection client a configuration describes**: the same
identity, secret, pinned keys and window; dialled at the endpoint's peer and
target over formality-tls. -/
def _root_.McpProgram.IntrospectionConfig.native {D : Type} (cfg : McpProgram.IntrospectionConfig)
    (dec : DetailsDecoder D) : Oauth.ResourceServer.IntrospectionClient dec :=
  { identity := cfg.identity, secret := cfg.secret, jwks := cfg.keys.keys, peer := cfg.endpoint.peer
    path := cfg.endpoint.target.value, window := cfg.window }

/-- The native admission a configuration describes. -/
def _root_.McpProgram.IntrospectionConfig.nativeAdmission {D : Type} (cfg : McpProgram.IntrospectionConfig)
    (dec : DetailsDecoder D) : Oauth.ResourceServer.Admission dec cfg.expected :=
  .introspection (cfg.native dec) rfl

section IntrospectingVsNative
variable {Env D : Type} {dec : DetailsDecoder D} {ε : Effect.Footprint}
  (cfg : Env → McpProgram.IntrospectionConfig) (e : Env → Oauth.ResourceServer.Endpoint)
  (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
  (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε)

open McpProgram in
/-- **The Worker trusts what the native introspection door trusts** — the same
identity at the same AS, the same answer-signing keys, the same window — so
`Certified` of one is `Certified` of the other and one server function serves
both. -/
theorem introspectingAdmission_trust (env : Env) :
    (introspectingAdmission (dec := dec) cfg e ask hk hc).trust env
      = ((cfg env).nativeAdmission dec).trust := rfl

open McpProgram in
/-- **What the Worker admits by introspection, the native door admits** —
soundness against the native route, for every host answer (every `http.fetch`
answer, every verdict, every clock): an admitted certificate is
`.introspected i` for an answer some `Jose.VerifiedJwt` under the pinned keys
certifies, and the native client's own check and judge, given that signed
body as the AS's answer at the same instant (`IntrospectedAccess.ofResponse`,
then `judgeIntrospected` — what `Oauth.ResourceServer.Pending.establish` computes from
the body it receives), admit the same certificate. The transport is not in
the statement: whatever bytes the host's fetch reported, only a body whose
signature verified under the AS's keys admits. -/
theorem introspectingAdmission_sound (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (c : Oauth.ResourceServer.Certified ((cfg env).trust dec))
    (h : value ans ((introspectingAdmission (dec := dec) cfg e ask hk hc).establish env tok) = .ok c) :
    ∃ vj : Jose.VerifiedJwt ((cfg env).native dec).jwks,
      Oauth.ResourceServer.judgeIntrospected (window := ((cfg env).native dec).window) (e env)
        (IntrospectedAccess.ofResponse ((cfg env).native dec).jwks ((cfg env).native dec).identity dec vj.token
          (value ans (Effect.now hc))) = .ok c := by
  obtain ⟨i, hi, hn, rfl⟩ := introspectingAdmission_establish_ok cfg e ask hk hc env tok ans c h
  obtain ⟨vj, hv⟩ := introspect_ok (cfg env) dec ask hk hc tok ans i hi
  refine ⟨vj, ?_⟩
  show Oauth.ResourceServer.judgeIntrospected (e env)
    (IntrospectedAccess.ofResponse (cfg env).keys.keys (cfg env).identity dec vj.token (value ans (Effect.now hc))) = _
  rw [IntrospectedAccess.ofResponse_eq_ofJwtResult, Jose.VerifiedJwt.verify_token]
  simp only [IntrospectedAccess.ofVerified] at hv
  simp only [IntrospectedAccess.ofJwtResult, IntrospectedAccessOf.ofJwtResult, hv, Oauth.ResourceServer.judgeIntrospected, hn]
  rfl

open McpProgram in
/-- **The Worker's introspection IS the native client's check, on the body
the fetch reported** (this module's lemmas): for every answer to
every operation, once the call is prepared, `introspect` ends with
`IntrospectedAccess.ofResponse` — the native client's mint, `Jose.verify`
then `checkVerified` — of the body `answerBody` reads from the `http.fetch`
answer, at the clock read first. The host chooses the fetch's answer and the
clock; it chooses nothing about the verdict on them. -/
theorem introspect_exact (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (c : HttpClient.Call .any) (hcall : (cfg env).call tok = .ok c) :
    value ans (introspect (cfg env) dec ask hk hc tok)
      = match answerBody c.wire (value ans (fetch hk c)) with
        | .error err => .error err
        | .ok body => IntrospectedAccess.ofResponse (cfg env).keys.keys (cfg env).identity dec body
            (value ans (Effect.now hc)) := by
  unfold introspect
  rw [value_bind]
  generalize value ans (Effect.now hc) = now
  try dsimp only
  rw [hcall]
  try dsimp only
  rw [value_bind]
  generalize value ans (fetch hk c) = a
  try dsimp only
  cases answerBody c.wire a with
  | error err => rfl
  | ok body =>
    try dsimp only
    rw [value_bind, Jose.verifyByPrim_eq_bind ask (Jose.verify_verdict _ body), value_bind]
    exact (IntrospectedAccess.ofResponse_eq_ofJwtResult body now).symm

open McpProgram in
/-- **The admission, exactly**: the program stage's result is the native
door's judge (`judgeIntrospected`, what `Pending.establish` applies) on the
native client's check of the same body at the same instant, its refusal the
same challenge reply. Soundness and completeness in one equation, relative to
the fetch's answer. -/
theorem introspectingAdmission_exact (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (c : HttpClient.Call .any) (hcall : (cfg env).call tok = .ok c) :
    value ans ((introspectingAdmission (dec := dec) cfg e ask hk hc).establish env tok)
      = (Oauth.ResourceServer.judgeIntrospected (window := (cfg env).window) (e env)
          (match answerBody c.wire (value ans (fetch hk c)) with
           | .error err => .error err
           | .ok body => IntrospectedAccess.ofResponse (cfg env).keys.keys (cfg env).identity dec body
               (value ans (Effect.now hc)))).mapError McpHttp.challengeReply := by
  simp only [introspectingAdmission]
  rw [value_bind, introspect_exact cfg ask hk hc env tok ans c hcall]
  rfl

open McpProgram in
/-- **Completeness**: whatever the native client's check and judge admit on
the body the fetch reported, the Worker admits — the same certificate. Killed
by a program that refuses more than the native door (a wrong secret, a
dropped answer), which `introspectingAdmission_sound` cannot see. -/
theorem introspectingAdmission_complete (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (c : HttpClient.Call .any) (hcall : (cfg env).call tok = .ok c) (body : String)
    (hb : answerBody c.wire (value ans (fetch hk c)) = .ok body)
    (cert : Oauth.ResourceServer.Certified ((cfg env).trust dec))
    (h : Oauth.ResourceServer.judgeIntrospected (window := (cfg env).window) (e env)
      (IntrospectedAccess.ofResponse (cfg env).keys.keys (cfg env).identity dec body (value ans (Effect.now hc)))
        = .ok cert) :
    value ans ((introspectingAdmission (dec := dec) cfg e ask hk hc).establish env tok) = .ok cert := by
  rw [introspectingAdmission_exact cfg e ask hk hc env tok ans c hcall, hb]
  simp only [h]
  rfl

end IntrospectingVsNative

end McpHttp
