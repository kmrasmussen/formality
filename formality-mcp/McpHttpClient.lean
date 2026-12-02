-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpHttpClient.Url
public import McpHttpClient.Auth
public import McpHttpClient.AuthMachine
public import McpHttpClient.Response
public import Mcp.Client
public import Mcp.Http
public import KernelDecide
public meta import KernelDecide

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient` — the client over Streamable HTTP

A `Channel` (see `Mcp.Client`) that POSTs each request to the MCP endpoint
through `formality-tls` — verifying TLS, or plaintext to loopback only, chosen
by the URL's scheme and never defaulted (`Tls.Confidential`) — and reads back either one JSON message or a
`text/event-stream` of notifications followed by the response.

The headers the binding requires are computed from the request itself, in one
place, so they cannot disagree with the body they mirror:

* `MCP-Protocol-Version` from `_meta`'s `io.modelcontextprotocol/protocolVersion`;
* `Mcp-Method` from `method`;
* `Mcp-Name` from `params.name` / `params.uri` (via `Http.mirroredName`, the
  same function the server validates with), Base64-sentinel-encoded when not
  plain (`Http.encodeValue`).

## Known limits

* ~~`Http.postVia` cannot replace `Accept`~~ — closed 2026-10-20:
  `formality-tls` adds its default `Accept: */*` only when the caller sends
  none, so the request carries exactly ours
  (`application/json, text/event-stream`, which the binding requires).
* One connection per request (`Connection: close`), as `formality-tls` does.
* **No cancellation.** On Streamable HTTP a client cancels a request by
  closing its response stream; `formality-tls`'s exchange owns its connection
  from dial to EOF, with nothing another thread may close (an abortable
  exchange belongs in formality-tls).
* Authorization: `connect … (auth := some cfg)` runs MCP's flow on a `401`
  and steps up on a `403 insufficient_scope` (`McpHttpClient.Auth`, since
  2026-10-15), every decision taken by the pure `McpHttpClient.AuthMachine`
  (since 2026-10-20); `static` is the operator's credential, which names the
  one resource it is for (`Auth.StaticCredential`).
* Refresh (since 2026-11-12): with `Auth.Config.offline`, the
  client asks for offline access where the authorization server offers it,
  keeps the refresh token in the machine's custody, and renews the access
  token when its own clock says it expired (`AuthMachine.onExpiry`) or the
  server answers `401` (`AuthMachine.refreshFor`) — falling back to the full
  flow on `invalid_grant`. In memory only: a new process authorizes again.
* Refusals: every response is read once, by `classify`
  (`McpHttpClient.Response`), on both paths. A `401`/`403` is a refusal,
  never parsed as JSON-RPC (`classify_refuses`); one the client cannot act
  on — it holds a static credential, or the machine gave up — reaches the
  caller as `ClientError.refused`, carrying the status and the RFC 6750
  challenge typed (since 2026-11-11).
-/

open Mcp
open Rfc8259 (JsonValue)

namespace McpHttpClient

/-- The string member `k` of `v`, if it is one. -/
def strMember? (v : JsonValue) (k : String) : Option String :=
  match v.lookup k with
  | some (.str s) => some s
  | _ => none

/-- `ms` with the member `k`'s value replaced by `v`, in place. -/
def setMember (ms : List (String × JsonValue)) (k : String) (v : JsonValue) :
    List (String × JsonValue) :=
  ms.map fun (k', w) => if k' == k then (k', v) else (k', w)

/-- The binding's request headers, from the request. -/
def headersFor (req : JsonValue) : Array (String × String) :=
  let method := (strMember? req "method").getD ""
  let params := req.lookup "params"
  let version := (params.bind fun p => (p.lookup MetaKey.field).bind fun m =>
    strMember? m MetaKey.protocolVersion).getD ""
  #[("MCP-Protocol-Version", version), ("Mcp-Method", method),
    ("Accept", "application/json, text/event-stream")]
  ++ (match Http.mirroredName method params with
      | some n => #[("Mcp-Name", Http.encodeValue n)]
      | none => #[])

/-- Mirrored parameters per tool, learned from `tools/list`. -/
abbrev HeaderTable := IO.Ref (List (String × List Http.HeaderParam))

/-- Drop the tools whose `x-mcp-header` annotations are invalid from a
`tools/list` result, record the rest's mirrored parameters, and say what was
dropped (the spec: "Clients SHOULD log a warning … including the tool name and
the reason"). -/
def filterTools (table : HeaderTable) (msg : JsonValue) : IO JsonValue := do
  let some (.arr tools) := (msg.lookup "result").bind (·.lookup "tools") | return msg
  let mut kept := #[]
  for t in tools do
    let name := (strMember? t "name").getD ""
    match Http.headerParams ((t.lookup "inputSchema").getD .null) with
    | .ok ps =>
      kept := kept.push t
      table.modify fun tb => (name, ps) :: tb.filter (·.1 != name)
    | .error why => (← IO.getStderr).putStrLn s!"mcp: excluding tool '{name}': {why}"
  let .obj m := msg | return msg
  let some (.obj r) := msg.lookup "result" | return msg
  return .obj (setMember m "result" (.obj (setMember r "tools" (.arr kept.toList))))

/-- A client's authorization state for one endpoint: how to run the flow, the
grant it last obtained, and the `AuthMachine` that decides what to do after a
refusal — and holds the refresh token (`AuthMachine.Custody`). Neither token
is reachable as a value through this structure: the access token is a
`ClientAccessToken`, the refresh token a `ClientRefreshToken`, each with one
eliminator whose callers `test/McpGuards.lean` pins. -/
structure AuthState where
  cfg : Auth.Config
  /-- The endpoint URL — the request URL RFC 9728 §3.3 binds the metadata to,
  and the resource half of every `AuthMachine.OpKey`. -/
  endpoint : String
  grant : IO.Ref (Option Auth.Grant)
  machine : IO.Ref AuthMachine.State

def AuthState.new (cfg : Auth.Config) (endpoint : String) : IO AuthState :=
  return { cfg, endpoint, grant := ← IO.mkRef none
           machine := ← IO.mkRef (AuthMachine.init cfg.maxAuthorizations (cfg.scopes.getD [])) }

/-- **Why the channel stopped on a refusal**, for the caller: the refusal as
the server stated it (`HttpRefusal`, typed), and this client's reason for not
trying again. A refusal without a challenge (the Origin screen's `403`) has
no `error_description`; the body's first 120 characters stand in for it. -/
def refusalWhy (resp : _root_.Http.Response) (r : HttpRefusal) : String :=
  if r.challenge.isNone && !resp.body.isEmpty then (resp.body.take 120).toString else ""

/-- …when the step-up machine gave up. -/
def giveUpWhy : AuthMachine.GiveUp → String
  | .exhausted n => s!"after {n} authorizations for this operation (the retry limit)"
  | .rejectedFresh => "after authorizing: the server refuses the token its authorization server just issued"
  | .notScope _ => "naming only scopes this token already holds — no step-up can help"

/-- **Run a refresh the machine decided**, and report its outcome back to the
machine: the renewed grant and the rotated token (`onRefreshed`), or the
token retired (`onRefreshFailed`) — after `invalid_grant` the caller sends
again, and the machine's next decision is the full authorization; any other
failure reaches the caller, typed. -/
def runRefresh (a : AuthState) (g : Auth.Grant) (ask : AuthMachine.RefreshAsk) : IO (Option ClientError) := do
  match ← Auth.refresh a.cfg g ask with
  | .renewed o =>
    a.grant.set (some o.grant)
    a.machine.modify (AuthMachine.onRefreshed · o.grant.scopes o.refresh)
    return none
  | .reauthorize d =>
    a.cfg.log s!"refresh: invalid_grant{(d.map (" — " ++ ·)).getD ""}; authorizing again"
    a.machine.modify AuthMachine.onRefreshFailed
    return none
  | .failed f =>
    a.machine.modify AuthMachine.onRefreshFailed
    return some (.authorization f)

/-! ## The request a token is presented with is built without it (RFC 9700 §4.3.2)

RFC 9700 §4.3.2: "Clients MUST NOT pass access tokens in a URI query
parameter in the way described in Section 2.3 of [RFC6750]." The presenter is
formality-tls's `Http.Bearer.send`, whose `presenterSpec` refutes the
presenter that also writes `?access_token=`. What that theorem could not
reach is the *caller*: a caller could build the `BearerRequest` from the
token. The channel's request is now `exchangeRequest`, whose signature has
**no token argument** — so its target cannot depend on one, by type — and
`exchange_target` says what the target is: the endpoint's own path and
query, for every token and for none. -/

/-- **The channel's request, built without the token**: `POST` to the
endpoint's request target, with the binding's headers and the message. -/
def exchangeRequest (e : Endpoint) (headers : List (String × String)) (body : ByteArray) :
    Except _root_.Http.Refusal _root_.Http.BearerRequest :=
  _root_.Http.BearerRequest.ofStrings .post e.path (("content-type", "application/json") :: headers)
    (some body)

/-- The request's target is the endpoint's (`Endpoint.parseWith_path_as_written`:
the URL's own path and query). -/
theorem exchangeRequest_target {e : Endpoint} {hs : List (String × String)} {b : ByteArray}
    {r : _root_.Http.BearerRequest} (h : exchangeRequest e hs b = .ok r) : r.target.value = e.path := by
  unfold exchangeRequest _root_.Http.BearerRequest.ofStrings _root_.Http.Request.ofStrings at h
  cases ht : _root_.Http.targetOf e.path with
  | error x => simp [ht] at h; cases h
  | ok t' =>
    have htv : t'.value = e.path := by
      unfold _root_.Http.targetOf at ht
      cases hs : Rfc9112.RequestTarget.ofString? e.path with
      | none => rw [hs] at ht; cases ht
      | some u =>
        rw [hs] at ht; cases ht
        unfold Rfc9112.RequestTarget.ofString? at hs
        split at hs
        · cases hs; rfl
        · cases hs
    simp only [ht] at h
    cases hh : _root_.Http.distinctHeadersOf (("content-type", "application/json") :: hs) with
    | error x => simp [hh] at h; cases h
    | ok hs' =>
      simp only [hh] at h
      split at h
      · simp only [bind, Except.bind, pure, Except.pure] at h
        split at h
        · -- `BearerRequest.noProof` (2026-11-29): a `DPoP` field is refused too.
          split at h
          · cases h; exact htv
          · cases h
        · cases h
      · cases h

/-- **RFC 9700 §4.3.2 for the MCP client**: whatever token the channel
presents — any, or none — the request line names the endpoint's own path and
query. The token reaches the request only as its `Authorization` field
(`Http.BearerRequest.withToken_credentials`); the query carries nothing of it. -/
theorem exchange_target {e : Endpoint} {hs : List (String × String)} {b : ByteArray}
    {r : _root_.Http.BearerRequest} (h : exchangeRequest e hs b = .ok r)
    (t : Option AuthHeaders.Authorization.BearerToken) : (r.present t).target.value = e.path := by
  cases t <;> exact exchangeRequest_target h

/-- **The token the channel sends is its `Authorization` field and nothing
else** (OAuth 2.1 §5.1.1, MCP §token-requirements "MCP client MUST use the
Authorization request header field"; RFC 6750 §2's one method): the request
`exchangeRequest` built — which holds no credential of its own
(`BearerRequest.noCredential`) — with the token presented, carries exactly one
`authorization` field, whose value is `Bearer <token>`; with no token it
carries none. -/
theorem attempt_credentials {e : Endpoint} {hs : List (String × String)} {b : ByteArray}
    {r : _root_.Http.BearerRequest} (_h : exchangeRequest e hs b = .ok r)
    (t : Option AuthHeaders.Authorization.BearerToken) :
    ((r.present t).headers.filter (·.name.value == "authorization")).map (·.value.value)
      = match t with
        | some t => [AuthHeaders.Authorization.render (.bearer t)]
        | none => [] := by
  cases t with
  | none =>
    simp [_root_.Http.BearerRequest.present, _root_.Http.BearerRequest.withoutToken_credentials r]
  | some t =>
    simp [_root_.Http.BearerRequest.present,
      _root_.Http.BearerRequest.withToken_credentials r t, Http.authorizationField]

/-- **On the wire: the channel's request, a POST to the endpoint, with the
token in one `Authorization` field.** Whatever bytes `send` writes for the
request `exchangeRequest` built and presented with `t` read back — under the
RFC 9112 parser this tree's servers use — as a request whose target is the
endpoint's own path and query, and whose one `authorization` field carries
`Bearer <token>`. The wire half is formality-http-client's
`Http.BearerRequest.withToken_wire`; what this adds is that the request it is
stated about is the channel's (`exchangeRequest`), built without the token. -/
theorem attempt_wire {e : Endpoint} {hs : List (String × String)} {b : ByteArray}
    {r : _root_.Http.BearerRequest} (h : exchangeRequest e hs b = .ok r)
    (a : Std.Http.Header.Value) (t : AuthHeaders.Authorization.BearerToken) (out : ByteArray)
    (hout : (r.withToken t).render a = .ok out) :
    ∃ w : Rfc9112.Request,
      out = w.render ∧ Rfc9112.parseRequestHead out = .ok w.expectedHead ∧
      w.target.value = e.path ∧
      (w.fields.filter (·.name.value == "authorization")).map (·.value.value)
        = [AuthHeaders.Authorization.render (.bearer t)] := by
  obtain ⟨w, hout', hp, _, ht, _, hf⟩ := _root_.Http.BearerRequest.withToken_wire a r t out hout
  refine ⟨w, hout', hp, ?_, hf⟩
  rw [ht]
  exact exchangeRequest_target h

/-- **Where a request builder that is handed the token puts the request
line**: an endpoint and a token in, the target string out — the string
`Http.BearerRequest.ofStrings` is given (`exchangeRequest_target`: the request
line is exactly that string). -/
abbrev TargetChooser := Endpoint → AuthHeaders.Authorization.BearerToken → String

/-- **The property**: the request line is the endpoint's, whatever the token. -/
def TargetIsEndpoint (choose : TargetChooser) : Prop :=
  ∀ e t, choose e t = e.path

/-- The channel's choice: `exchangeRequest`'s target (`exchangeRequest_target`),
which is not handed the token at all. -/
def exchangeTarget : TargetChooser := fun e _ => e.path

/-- …and it is the request line of every request the channel sends, with any
token or none. -/
theorem exchangeTarget_sent {e : Endpoint} {hs : List (String × String)} {b : ByteArray}
    {r : _root_.Http.BearerRequest} (h : exchangeRequest e hs b = .ok r)
    (t : AuthHeaders.Authorization.BearerToken) (sent : Option AuthHeaders.Authorization.BearerToken) :
    (r.present sent).target.value = exchangeTarget e t :=
  exchange_target h sent

/-- **The plausible wrong choice**: the binding's SSE stream is read by
browsers with `EventSource`, which cannot set a header, so "put the token in
the query for streams" is the shortcut a client author takes — RFC 6750 §2.3's
method, which RFC 9700 §4.3.2 forbids. -/
def queryTokenTarget : TargetChooser := fun e t => e.path ++ "?access_token=" ++ t.value

/-- **RFC 9700 §4.3.2, with teeth**: the channel's choice satisfies it; the
`?access_token=` choice does not, on any endpoint and token. -/
def noTokenInQuerySpec : Formality.Spec TargetChooser where
  prop := TargetIsEndpoint
  impl := exchangeTarget
  satisfies := fun _ _ => rfl
  counter := queryTokenTarget
  rejects := by
    intro h
    have := congrArg String.length (h ⟨.verifiedTls, "mcp.example", 443, "/mcp"⟩ ⟨"t", by decide⟩)
    simp only [queryTokenTarget, String.length_append] at this
    revert this; decide

/-- **The channel.** Every authorization decision is `AuthMachine.onRefusal`'s,
taken atomically on the connection's machine (`IO.Ref.modifyGet`); this shell
sends, runs the flow the decision asks for with the `Ask` it carries, and
reports the outcome back (`onToken`, `onRefreshed`, `onRefreshFailed`,
`onSuccess`). Before sending, the client's own clock is consulted
(`Auth.Grant.expired`, `AuthMachine.onExpiry`). The loop's fuel,
`maxAuthorizations + 2`, is what the machine's bounds need
(`authorizations_bounded`: each authorization raises the operation's count
toward the limit, and at the limit a refusal gives up; `refreshFor_once`: one
refresh per operation between its successes); it is a belt for exchanges
racing on one connection, where another exchange's success can reset the
count.

`resource` is the resource this endpoint is (RFC 8707 §2), or `none` when the
URL is not a resource identifier; a static credential is presented only for
the resource it names (`Auth.presentedToken`, `Auth.StaticCredential.tokenIf`). -/
def channelWith (e : Endpoint) (table : HeaderTable)
    (resource : Option Oauth.ResourceIndicator)
    (static : Option Auth.StaticCredential := none)
    (auth : Option AuthState := none) : Channel where
  exchange req := do
    let some m := (message? req).toOption
      | return .error (.transport "request too deep to frame")
    let body := frame m
    let method := (strMember? req "method").getD ""
    let params := req.lookup "params"
    let custom ← if method == Method.toolsCall.wire then do
        let name := (params.bind fun p => strMember? p "name").getD ""
        let args := (params.bind (·.lookup "arguments")).getD (.obj [])
        let ps := ((← table.get).find? (·.1 == name)).map (·.2) |>.getD []
        match Http.paramHeaders args ps with
        | .ok hs => pure hs.toArray
        | .error why => return .error (.unsendable why)
      else pure #[]
    -- The operation this request is, on this resource: what attempts are counted by.
    let opKey (a : AuthState) : AuthMachine.OpKey :=
      { resource := a.endpoint, method, name := Http.mirroredName method params }
    let succeeded : IO Unit := match auth with
      | some a => a.machine.modify (AuthMachine.onSuccess · (opKey a))
      | none => pure ()
    for _ in [0:(auth.map (·.cfg.maxAuthorizations)).getD 0 + 2] do
      -- The client's own clock first: an expired token is refreshed before it
      -- is sent, when the machine holds a refresh token (`onExpiry`).
      if let some a := auth then
        if let some g ← a.grant.get then
          if g.expired (← IO.monoMsNow) a.cfg.refreshMargin then
            if let some (.refresh ask) ← a.machine.modifyGet (AuthMachine.onExpiry · (opKey a)) then
              if let some err ← runRefresh a g ask then return .error err
      -- The token: the grant's, or the operator's static credential's for THIS
      -- resource, else none — one function (`Auth.presentedToken`), so the
      -- channel has no second way to choose one.
      let held ← match auth with
        | some a => a.grant.get
        | none => pure none
      let token := Auth.presentedToken static resource held
      -- The request is built without the token (RFC 6750 §2: the token goes in
      -- the `Authorization` field and nowhere else, `Http.BearerRequest`), and
      -- presented by the one function that sends one, over the endpoint's
      -- confidential transport (§5.3). A token is a secret: never logged.
      let r ← match exchangeRequest e (headersFor req ++ custom).toList body.toUTF8 with
        | .error err => return .error (.transport s!"request refused: {err}")
        | .ok r => pure r
      let resp ← match ← _root_.Http.Bearer.send e.transport e.host e.port r token with
        | .error err => return .error (.transport s!"{_root_.Http.HttpError.toString err}")
        | .ok r => pure r
      -- The one reading of the response (`classify`), whether or not this
      -- channel can authorize: a refusal is never read as JSON-RPC
      -- (`classify_refuses`), and what the machine acts on is derived from it.
      match classify resp with
      | .refused hr =>
        match auth, AuthMachine.Refusal.ofHttp? hr with
        | some a, some r =>
          match ← a.machine.modifyGet (AuthMachine.onRefusal · (opKey a) r) with
          | .giveUp why => return .error (.refused hr (giveUpWhy why))
          | .authorize ch ask =>
            match ← Auth.authorize a.cfg a.endpoint ch ask with
            | .ok o =>
              a.grant.set (some o.grant)
              a.machine.modify (AuthMachine.onToken · o.grant.requested o.grant.scopes o.refresh)
            | .error err => return .error (.authorization (.flow err.describe))
          | .refresh ask =>
            -- The machine holds a refresh token only after a flow left a grant.
            match ← a.grant.get with
            | none =>
              a.machine.modify AuthMachine.onRefreshFailed
              return .error (.authorization (.refreshUnanswered "no grant to refresh"))
            | some g => if let some err ← runRefresh a g ask then return .error err
        -- No way to authorize (a static credential, or none), or nothing an
        -- authorization could change: the caller is told, typed.
        | _, _ => return .error (.refused hr (refusalWhy resp hr))
      -- Not refused: the operation's attempt count starts over.
      | .accepted => succeeded; return .ok []
      | .malformed st t =>
        succeeded; return .error (.protocol s!"HTTP {st}: body is not JSON-RPC ({t})")
      | .messages ms =>
        succeeded
        if method == Method.toolsList.wire then return .ok (← ms.mapM (filterTools table))
        else return .ok ms
    return .error (.protocol "authorization did not converge")
  close := pure 0

/-- Connect to an endpoint URL and probe with `server/discover`. With `auth`,
a `401` runs MCP's authorization flow and a `403 insufficient_scope` steps up
(`AuthState`); with `static`, the operator's credential for this endpoint is
presented instead (MCP "Token Handling": a static credential names the resource
it is for, and one naming another is refused here, before the first request). -/
def connect (url : String) (rm : RequestMeta)
    (static : Option Auth.StaticCredential := none)
    (auth : Option Auth.Config := none) : IO (Except ClientError (Connection × JsonValue)) := do
  let some e := Endpoint.parse url | return .error (.transport s!"not an http(s) URL: {url}")
  -- The resource this endpoint is (RFC 8707 §2), for a static credential's
  -- binding. A URL that is not a resource identifier has none; a static
  -- credential cannot name it, so it may not be presented there.
  let resource ← match Oauth.HttpsIdentifier.parse url with
    | .ok r => pure (some r)
    | .error err =>
      match static with
      | some _ => return .error (.authorization (.flow
          s!"{url} is not a resource identifier ({err.describe}): a static credential is for one"))
      | none => pure none
  if let some c := static then
    if resource ≠ some c.resource then
      return .error (.authorization (.flow
        s!"the static credential is for {c.resource}, not for {url}"))
  let st ← match auth with
    | some cfg => pure (some (← AuthState.new cfg url))
    | none => pure none
  let c ← Connection.new (channelWith e (← IO.mkRef []) resource static st) rm
  match ← c.discover with
  | .ok r => return .ok (c, r)
  | .error err => return .error err

end McpHttpClient
