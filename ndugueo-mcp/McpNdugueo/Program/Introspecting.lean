-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpNdugueo.Program.Worker
public import OauthRs.Introspected
public import HttpClient.Declared

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program.Introspecting` — the admission a Worker runs: signed introspection, as a program

`McpProgram.verifyingAdmission` checks the bearer JWT locally: a revocation at
the authorization server reaches the resource server only when the token
expires. This module is the other admission: **ask the authorization server,
act only on its signed answer** (RFC 7662, RFC 9701), so a revocation at the AS's `/grants`
is refused by the next request. It is `Oauth.ResourceServer.Admission.introspection`
— the native door, over formality-tls in `IO` — with the `IO` taken out:

| | native (`Pending.establish`) | program (`introspectingAdmission`) |
|---|---|---|
| request | `Oauth.Introspection.requestBody`, `clientSecretBasic`, `Accept: …+jwt` | the same three |
| transport | `Tls.Peer.post` | `Effect.perform` of the declared `http.fetch` (`HttpClient.Declared`) |
| signature | `Jose.verify` (OpenSSL) | `Jose.verifyByPrim` over the crypto effect (WebCrypto on a Worker, OpenSSL natively) |
| the answer's check, the mint | `IntrospectedAccess.ofResponse` = `ofJwtResult (Jose.verify …)` | `IntrospectedAccess.ofJwtResult` |
| the judge | `Oauth.ResourceServer.judgeIntrospected` | the same function |

So the two differ in the transport and in who evaluates RS256, and in nothing
the resource server decides. The soundness theorem (`McpHttp.introspectingAdmission_sound`)
says it in the kernel for every host answer: whatever this program admits,
the native check on the same signed body admits — the signature check is
verdict-typed, and the transport is not trusted at all (RFC 9701's point: the
answer is signed, so the channel is not the evidence).

**Configuration** is `IntrospectionConfig`: the issuer and resource
(`Expected`), the AS's metadata and JWKS **pinned** (`AsKeys`, from the
deployment's configuration — never fetched by the Worker), the introspection
endpoint as a typed `HttpClient.Endpoint` located in that metadata
(`SignedAt`), the resource server's client id and secret at the AS, the
answer's clock skew, and the window an answer may be acted on.

**Its run-time closure reaches `Tls`** through `HttpClient.Declared` →
`HttpClient.Endpoint` → `Peer`/`Http` → `Transport` → `Plain` → `Tls`: the
pure halves of `formality-tls` (the request builder, `LoopbackName`) sit in
modules beside its `@[extern]`s. Pinned in `McpNdugueoGuards` as the reach it is,
every other native module forbidden; the cure belongs to that host, not to
this module.
-/

open Ndugueo Oauth Oauth.AccessToken Oauth.Introspection
open Oauth.ResourceServer (Certified Trust)
open McpHttp (reads)

namespace McpProgram

/-! ## The configuration -/

/-- **Which form of RFC 9701 the authorization server speaks**, i.e. where
its signed answers are asked for. -/
inductive SignedForm where
  /-- RFC 9701 §4: the published `introspection_endpoint` itself, the signed
  form chosen by `Accept: application/token-introspection+jwt`. -/
  | accept
  /-- **A path-suffixed form**, for a server that publishes it: the signed form
  at `<introspection_endpoint>/jwt`, because Ndugueo reserves `Accept` and a
  route cannot branch on it (a stated framework gap). `Accept` is sent all the
  same. -/
  | jwtPath
  deriving DecidableEq, Repr

/-- The URL a form asks at, given the published endpoint. -/
def SignedForm.url (f : SignedForm) (published : String) : String :=
  match f with
  | .accept => published
  | .jwtPath => published ++ "/jwt"

/-- **The introspection endpoint is the one the pinned metadata publishes**
(RFC 8414 §2 `introspection_endpoint`), in the form the AS speaks: the
endpoint is what `Endpoint.parse` makes of that URL. So a configuration
cannot send the resource server's secret to a host its AS's metadata does
not name (the RFC 9700 §4.9 shape of mistake: a secret's destination typed
apart from the document that vouches for it). -/
def SignedAt (md : AsMetadata) (e : HttpClient.Endpoint .operator) : Prop :=
  ∃ f : SignedForm, ∃ u, md.introspectionEndpoint = some u ∧ HttpClient.Endpoint.parse .operator (f.url u.toString) = .ok e

/-- **What a resource server needs to introspect, as a program.** -/
structure IntrospectionConfig where
  /-- The issuer this resource server trusts and its own resource identifier
  (RFC 8707), with its leeway for the token's own times. -/
  expected : Expected
  /-- **The AS's RFC 8414 metadata and its JWK Set, pinned in the
  deployment's configuration** — the set the answers are signed with (RFC
  9701 §5), bound to the issuer by type. Not fetched by the Worker. -/
  keys : AsKeys expected.issuer
  /-- The introspection endpoint, typed, located in the metadata. -/
  endpoint : HttpClient.Endpoint .operator
  located : SignedAt keys.metadata endpoint
  /-- This resource server's client id at the AS (RFC 9701 `aud`). -/
  client : ClientId
  /-- Its client secret (`client_secret_basic`). A secret: never logged. -/
  secret : String
  /-- How far the AS's `iat` may lag the request (≤ 60 s by type). -/
  skew : Jose.Leeway
  /-- How long an answer may be acted on (≤ 60 s by type). -/
  window : AnswerWindow

namespace IntrospectionConfig

variable (cfg : IntrospectionConfig)

/-- Who this resource server is, to its authorization server. -/
def identity : RsIdentity := ⟨cfg.expected, cfg.client, cfg.skew⟩

/-- **What a configuration trusts**: the AS it asks, as which client, with
which answer-signing keys and window. -/
def trust {D : Type} (dec : DetailsDecoder D) : Trust dec :=
  .introspecting cfg.identity cfg.keys.keys cfg.window

/-- Why a configuration could not be assembled. -/
inductive Error where
  | keys (e : AsKeysError)
  | noIntrospectionEndpoint
  | endpoint (e : HttpClient.Endpoint.Error)

def Error.describe : Error → String
  | .keys _ => "the AS's metadata or JWK Set did not assemble (AsKeys.ofDocuments)"
  | .noIntrospectionEndpoint => "the AS's metadata publishes no introspection_endpoint (RFC 8414 §2)"
  | .endpoint e => s!"the introspection endpoint is not an operator endpoint: {e.toString}"

/-- **The configuration from its documents**: the AS's metadata and JWK Set as
pinned (`AsKeys.ofDocuments`), the endpoint located in that metadata in the
AS's form — the one constructor a deployment's boot needs. -/
def ofDocuments (expected : Expected) (metadataBody jwksBody : String) (form : SignedForm)
    (client : ClientId) (secret : String) (skew : Jose.Leeway) (window : AnswerWindow) :
    Except Error IntrospectionConfig :=
  match AsKeys.ofDocuments expected metadataBody jwksBody with
  | .error e => .error (.keys e)
  | .ok keys =>
    match hu : keys.metadata.introspectionEndpoint with
    | none => .error .noIntrospectionEndpoint
    | some u =>
      match hp : HttpClient.Endpoint.parse .operator (form.url u.toString) with
      | .error e => .error (.endpoint e)
      | .ok endpoint =>
        .ok { expected, keys, endpoint, located := ⟨form, u, hu, hp⟩, client, secret, skew, window }

/-! ## The request (RFC 7662 §2.1, RFC 9701 §4) -/

/-- The resource server's credential, for the endpoint's origin only. -/
def credential? : Option HttpClient.Credential :=
  (HttpClient.Material.basic? (Oauth.Introspection.requestCredentials cfg.identity cfg.secret)).map
    (HttpClient.Credential.forEndpoint cfg.endpoint)

/-- **The introspection request for `token`**: `POST`, the form body
(`requestBody`), `Accept: application/token-introspection+jwt`, the client's
`Basic` credential bound to the endpoint's origin — the native client's
request, field for field (`Oauth.ResourceServer.IntrospectionClient.ask`). -/
def call (token : String) : Except String (HttpClient.Call .any) := do
  let some cred := cfg.credential? | throw "the client credential is not a field value"
  let r ← (HttpClient.Request.ofStrings .post
      [("accept", jwtMediaType), ("content-type", requestContentType)]
      (some (requestBody token).toUTF8) HttpClient.Limits.metadata).mapError toString
  (HttpClient.Call.prepareAny cfg.endpoint r (some cred)).mapError toString

end IntrospectionConfig

/-! ## The answer -/

/-- **The signed answer's body, from what the host's fetch reported**:
`Answer.reply` (the one classifier, either host), then `200` and UTF-8, as the
native client reads it (`IntrospectionClient.ask`: a non-200 answer is
`malformed "introspection endpoint answered <status>"`, the body trimmed). -/
def answerBody (w : HttpClient.Wire) (a : HttpClient.Declared.Answer) : Except IntrospectionError String :=
  match a.reply w with
  | .error (.host cls d) => .error (.malformed s!"introspection request failed: {cls.name}: {d}")
  | .error (.tooLarge n) => .error (.malformed s!"introspection answer exceeds {n} bytes")
  | .ok (.redirect st _) => .error (.malformed s!"introspection endpoint answered {st}")
  | .ok (.response r) =>
    if r.status != 200 then .error (.malformed s!"introspection endpoint answered {r.status}")
    else match String.fromUTF8? r.body with
      | none => .error (.malformed "introspection answer is not UTF-8")
      | some b => .ok b.trimAscii.toString

variable {ε : Effect.Footprint}

/-- **The one outbound request**: the declared `http.fetch` of a prepared call,
its answer what the host's fetch reported (`HttpClient.Declared.Answer`). -/
def fetch (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (c : HttpClient.Call .any) :
    Effect.Program ε HttpClient.Declared.Answer :=
  Effect.perform (d := HttpClient.Declared.declaration) c.op hk

/-- **Ask the authorization server, as a program**: read the clock BEFORE the
request is sent (`askedAt`, the causality `Authz.AsTruthful` uses), perform
the declared `http.fetch`, verify the answer's signature through `ask` against
the pinned keys, and mint through `IntrospectedAccess.ofJwtResult` — the one
mint, which the native client's `ofResponse` is too. `hk`: the footprint may
send a `POST` (`net-mutate`, `HttpClient.egressAny`: RFC 7662 mandates `POST`
for what is a read). -/
def introspect {D : Type} (cfg : IntrospectionConfig) (dec : DetailsDecoder D)
    (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
    (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε) (token : String) :
    Effect.Program ε (Except IntrospectionError (IntrospectedAccess cfg.keys.keys cfg.identity dec)) := do
  let askedAt ← Effect.now hc
  match cfg.call token with
  | .error why => pure (.error (.malformed s!"introspection request refused before sending: {why}"))
  | .ok c =>
    let a ← fetch hk c
    match answerBody c.wire a with
    | .error err => pure (.error err)
    | .ok body =>
      let v ← Jose.verifyByPrim ask cfg.keys.keys body
      pure (IntrospectedAccess.ofJwtResult cfg.identity dec v askedAt)

/-- **What `introspect` admits is the one mint's verdict on a verified
answer, at the instant read before asking** — for every answer to every
operation. -/
theorem introspect_ok {D : Type} (cfg : IntrospectionConfig) (dec : DetailsDecoder D)
    (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
    (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε) (token : String)
    (ans : (o : Effect.Op) → o.Ret) (i : IntrospectedAccess cfg.keys.keys cfg.identity dec)
    (h : value ans (introspect cfg dec ask hk hc token) = .ok i) :
    ∃ vj : Jose.VerifiedJwt cfg.keys.keys,
      IntrospectedAccess.ofVerified cfg.identity dec vj (value ans (Effect.now hc)) = .ok i := by
  unfold introspect at h
  rw [value_bind] at h
  generalize value ans (Effect.now hc) = now at h ⊢
  try dsimp only at h
  split at h
  · cases h
  · rw [value_bind] at h
    try dsimp only at h
    split at h
    · cases h
    · rw [value_bind] at h
      generalize value ans (Jose.verifyByPrim ask cfg.keys.keys _) = v at h
      obtain ⟨vj, -, hv⟩ := IntrospectedAccess.ofJwtResult_ok h
      exact ⟨vj, hv⟩

/-- **The request goes to the configured endpoint, and nowhere else**: a
call `IntrospectionConfig.call` prepares is addressed to `cfg.endpoint` —
the one the pinned metadata locates (`SignedAt`) — whatever the token. So
the bearer token and the resource server's secret reach exactly the AS's
introspection endpoint (RFC 7662 §2.1: the issuer reading its own token, not
token passthrough). -/
theorem call_endpoint (cfg : IntrospectionConfig) {token : String} {c : HttpClient.Call .any}
    (h : cfg.call token = .ok c) :
    (⟨c.wire.draft.provenance, c.wire.draft.endpoint⟩ : (p : HttpClient.Provenance) × HttpClient.Endpoint p)
      = ⟨.operator, cfg.endpoint⟩ := by
  unfold IntrospectionConfig.call at h
  cases hc : cfg.credential? with
  | none => simp [hc] at h
  | some cred =>
    simp only [hc] at h
    generalize HttpClient.Request.ofStrings _ _ _ _ = q at h
    cases q with
    | error e => simp [Except.mapError, bind, Except.bind] at h
    | ok r =>
      simp only [Except.mapError, bind, Except.bind, HttpClient.Call.prepareAny] at h
      cases hw : HttpClient.prepare cfg.endpoint r (some cred) with
      | error e => simp [hw, Except.map] at h
      | ok w =>
        simp only [hw, Except.map, Except.ok.injEq] at h
        subst h
        have hd := HttpClient.prepare_draft hw
        simp only [HttpClient.attach] at hd
        split at hd
        · simp only [Except.ok.injEq] at hd; rw [← hd]
        · cases hd

/-- **What `introspect` does, in order** — for every answer: it reads the
clock FIRST (so the answer was computed after `askedAt`, the causality
`Authz.AsTruthful` uses), then performs exactly the declared `http.fetch` of
the prepared call. -/
theorem introspect_trace {D : Type} (cfg : IntrospectionConfig) (dec : DetailsDecoder D)
    (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
    (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε) (token : String)
    (ans : (o : Effect.Op) → o.Ret) (c : HttpClient.Call .any) (hcall : cfg.call token = .ok c) :
    ∃ rest, (introspect cfg dec ask hk hc token).trace ans
      = .now :: .declared HttpClient.Declared.declaration c.op :: rest := by
  unfold introspect
  rw [trace_bind]
  dsimp only
  rw [hcall]
  dsimp only
  rw [trace_bind]
  exact ⟨_, rfl⟩

/-! ## The admission -/

variable {Env D : Type} {dec : DetailsDecoder D}

/-- **Signed introspection as an admission** — the one a Worker's guarded
MCP route takes when revocation must reach it at once. `cfg`, `e`: each
environment's configuration and endpoint; `ask` answers verification
operations, verdict-typed (`hostAsk`); `hk`, `hc`: the footprint may `POST`
and read the clock. -/
def introspectingAdmission (cfg : Env → IntrospectionConfig) (e : Env → Oauth.ResourceServer.Endpoint)
    (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
    (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε) :
    Admission Env (reads ++ bearerExtra) ε dec where
  trust env := (cfg env).trust dec
  Pending _ := String
  provide env ctx :=
    (Oauth.ResourceServer.admitAt (fun t _ => .ok t) (e env) ctx.time? (ctx.authorization bearerReads_authorization)).mapError
      Oauth.ResourceServer.challengeRefusal
  establish env tok := do
    let r ← introspect (cfg env) dec ask hk hc tok
    pure ((Oauth.ResourceServer.judgeIntrospected (e env) r).mapError McpHttp.challengeReply)

section
variable (cfg : Env → IntrospectionConfig) (e : Env → Oauth.ResourceServer.Endpoint)
  (ask : (o : Crypto.Prim.Op) → o.IsVerify → Effect.Program ε o.Ret)
  (hk : Effect.Kind.registered HttpClient.egressAny ∈ ε) (hc : Effect.Kind.clock ∈ ε)

/-- **The pure stage is the local admission's, and so the native guard's**:
`admitAt` at the request's reading — one well-formed bearer credential, or the
native guard's refusal, the same function of the same field. -/
theorem introspectingAdmission_provide (env : Env) (ctx : RequestContext (reads ++ bearerExtra)) :
    (introspectingAdmission (dec := dec) cfg e ask hk hc).provide env ctx
      = (Oauth.ResourceServer.admitAt (fun t _ => .ok t) (e env) ctx.time?
          (ctx.authorization bearerReads_authorization)).mapError Oauth.ResourceServer.challengeRefusal := rfl

/-- **…and the Worker's two admissions share it**: refusals before the program
stage do not depend on which one a deployment configured. -/
theorem introspectingAdmission_provide_eq_verifying (x : Env → Expected) (k : (env : Env) → AsKeys (x env).issuer)
    (hc' : Effect.Kind.clock ∈ ε) (env : Env) (ctx : RequestContext (reads ++ bearerExtra)) :
    (introspectingAdmission (dec := dec) cfg e ask hk hc).provide env ctx
      = (verifyingAdmission (dec := dec) x k e ask hc').provide env ctx := rfl

/-- **What the program stage admits, `introspect` produced, unbound, at the
clock it read first** — the statement the soundness theorem rests on. -/
theorem introspectingAdmission_establish_ok (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (c : Certified ((cfg env).trust dec))
    (h : value ans ((introspectingAdmission (dec := dec) cfg e ask hk hc).establish env tok) = .ok c) :
    ∃ i, value ans (introspect (cfg env) dec ask hk hc tok) = .ok i ∧ i.claims.cnf = none ∧
      c = .introspected i := by
  simp only [introspectingAdmission] at h
  rw [value_bind] at h
  generalize value ans (introspect (cfg env) dec ask hk hc tok) = r at h ⊢
  change Except.mapError _ (Oauth.ResourceServer.judgeIntrospected (e env) r) = _ at h
  cases hj : Oauth.ResourceServer.judgeIntrospected (window := (cfg env).window) (e env) r with
  | error ch => rw [hj] at h; cases h
  | ok c' =>
    rw [hj] at h
    cases h
    exact Oauth.ResourceServer.judgeIntrospected_ok hj

/-- **The inactive answer is refused with the endpoint's `401`**: whenever
the program's check says `inactive` (the AS's `{"active": false}`, RFC 7662
§2.2), the admission answers the challenge `invalid_token`, "token is not
active", and admits nothing. -/
theorem introspectingAdmission_inactive (env : Env) (tok : String) (ans : (o : Effect.Op) → o.Ret)
    (h : value ans (introspect (cfg env) dec ask hk hc tok) = .error .inactive) :
    value ans ((introspectingAdmission (dec := dec) cfg e ask hk hc).establish env tok)
      = .error (McpHttp.challengeReply ((e env).challenge (some .invalidToken) (some "token is not active"))) := by
  simp only [introspectingAdmission]
  rw [value_bind, h]
  rfl

end

end McpProgram
