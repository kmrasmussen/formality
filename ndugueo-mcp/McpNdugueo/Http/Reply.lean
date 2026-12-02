-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Http
public import Ndugueo.Route
public import Ndugueo.Stream
public import OauthRsNdugueo.Guard
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Http.Reply` — what the MCP endpoint answers, and the headers it reads

The output type every MCP route of this package has (`Reply`), the envelope
Ndugueo sends it with (`Reply.envelope`), and the four MCP headers a route
declares (`reads`). Separate from `McpHttp` for the reason the AEAD and the
JWS verification core are separate from their modules: `McpHttp`'s
run-time closure reaches the resource-server role's `Oauth.ResourceServer` — the
bearer guard, the token verifier, HMAC — and the program route a Worker serves
(`McpProgram.Route`) needs the reply type and nothing else of it.
The names are `McpHttp.Reply`, `McpHttp.reads`, …; `McpHttp` imports this.

What this module reaches, pinned in `McpNdugueoGuards`: Ndugueo's route and stream
types, the resource-server role's `Oauth.ResourceServer.Bearer` (the challenge a
refusal carries, and `challengeStatus`, its status), and `Mcp.Http` — no
OpenSSL, no TLS, no SQLite, no native verifier or introspection client.
-/

open Ndugueo Std.Http Mcp
open Rfc8259 (JsonValue)
open Oauth

namespace McpHttp

/-! ## The headers, each named once -/

def originHeader : Header.Name := ⟨"origin", by decide, by decide⟩
def protocolVersionHeader : Header.Name := ⟨"mcp-protocol-version", by decide, by decide⟩
def methodHeader : Header.Name := ⟨"mcp-method", by decide, by decide⟩
def nameHeader : Header.Name := ⟨"mcp-name", by decide, by decide⟩

def reads : Reads :=
  [ .plainHeader originHeader (description := some "Validated against the server's origin policy (DNS-rebinding defence).")
  , .plainHeader protocolVersionHeader (description := some "MUST equal _meta's io.modelcontextprotocol/protocolVersion.")
  , .plainHeader methodHeader (description := some "MUST equal the JSON-RPC method.")
  , .plainHeader nameHeader (description := some "tools/call, prompts/get: params.name; resources/read: params.uri. Plain ASCII or =?base64?…?=.") ]

def field : Single String → Http.Field
  | .absent => .absent
  | .one v => .value v
  | .repeated _ => .invalid
  | .malformed => .invalid

/-! ## The response -/

/-- One event of a GET stream (`McpHttp.Push`): a JSON-RPC message, and the
cursor after it as the event's SSE id. Declared here because `Reply` carries
a stream of them. -/
structure Push.Pushed where
  id : Whatwg.EventStream.EventId
  message : JsonValue

/-- An event's data is its JSON-RPC message (`EventStream.toResponse` writes it). -/
instance : Json.Encode Push.Pushed := ⟨(·.message)⟩

/-- What the endpoint produced, as the route's `Out`. -/
inductive Reply where
  | message (status : Nat) (j : Mcp.Message)
  /-- A complete, finite event stream (the buffered endpoint's `.sse`). A
  LIVE one — notifications sent as they happen — is not a `Reply`: it is
  Ndugueo's (`Ndugueo.EventsThen`, `McpHttp.respondLive`). -/
  | stream (status : Nat) (events : List Mcp.Message)
  /-- A LIVE stream whose events carry ids: the handshake era's GET stream
  (`McpHttp.Push`), resumable from `Last-Event-ID`. -/
  | pushes (s : EventStream McpHttp.Push.Pushed)
  /-- `405`: this resource has no handler for the request's method in the
  request's era, with `Allow` naming the methods it has (RFC 9110 §15.5.6:
  "The origin server MUST generate an Allow header field in a 405 response
  containing a list of the target resource's currently supported methods"). -/
  | notAllowed (allow : List Ndugueo.Method) (j : Mcp.Message)
  | accepted
  /-- An authorization refusal (401/403) with its RFC 6750 challenge, typed,
  and the reply it refuses with (a JSON-RPC error, or an event stream when the
  refused call had sent notifications first). A challenge rendered as a
  `String` in `Envelope.headers` is lost for an event stream (`replyAt` matches
  `.json` only), so that 401 would go out with no `WWW-Authenticate`; the typed
  field cannot lose it. -/
  | refused (body : Http.HttpBody) (challenge : BearerChallenge)

/-- `Reply`'s JSON-RPC value: the message, or the stream's messages as an
array (a live stream has none to give). -/
def Reply.value : Reply → JsonValue
  | .message _ j => j.val
  | .stream _ es => .arr (es.map (·.val))
  | .pushes _ => .null
  | .notAllowed _ j => j.val
  | .accepted => .null
  | .refused (.json j) _ => j.val
  | .refused (.sse es) _ => .arr (es.map (·.val))
  | .refused .empty _ => .null

/-- `Reply` as a route's output: its JSON-RPC value. A JSON-RPC message is
"any JSON" as far as a schema can say, so `{}`. -/
instance : Ndugueo.ApiType Reply where
  encode := Reply.value
  decode v := match Mcp.message? v with
    | .ok m => .ok (.message 200 m)
    | .error e => .error (.here (.other e))
  schema := Json.Schema.any

/-- `{}` admits every value. -/
instance : Json.Schema.Conforms Reply := ⟨fun _ => Json.Schema.validateJson_any none _⟩

def statusOf : Nat → Status
  | 200 => .ok
  | 202 => .accepted
  | 400 => .badRequest
  | 401 => .unauthorized
  | 403 => .forbidden
  | 404 => .notFound
  | 503 => .serviceUnavailable
  | _ => .internalServerError

/-- **The status of a reply that carries no challenge.** `statusOf`, except
that a `401` is not one of them: RFC 9110 §11.6.1 — "A server generating a 401
(Unauthorized) response MUST send a WWW-Authenticate header field containing
at least one challenge" — and a `message` or `stream` reply has none. A 401
reaches one only when the endpoint has no authorization to challenge with (the
unprotected route, whose tools cannot meaningfully refuse a grant): a server
defect, sent as `500`, the way `Ndugueo.Envelope.wireStatus` treats a status
that cannot end an exchange. -/
def unchallengedStatus (n : Nat) : Status :=
  if n = 401 then .internalServerError else statusOf n

theorem unchallengedStatus_ne (n : Nat) : unchallengedStatus n ≠ .unauthorized := by
  unfold unchallengedStatus
  split
  · intro h; cases h
  · rename_i hn
    unfold statusOf
    split <;> first | exact absurd rfl hn | (intro h; cases h; done)

/-- A reply's content, as the envelope sends it. A JSON body and every event
of a stream are the same function of their message, `Mcp.frame`: the
message's line, or the internal error answering it with its id — so the two
deliveries cannot disagree about a message that does not frame
(`Mcp.Http.renderSse_response`). -/
def bodyContent : Http.HttpBody → Content
  | .json j => .bytes .json (Mcp.frame j)
  | .sse es => .bytes .eventStream (Http.renderSse es)
  | .empty => .bytes .plain ""

/-- **The JSON body and the event stream send one line for a reply's
response**: the body `McpHttp.bodyContent` writes for it, and the last
event a client reads from the stream of the same reply. -/
theorem response_json_stream_agree (info : Mcp.Implementation) (r : Mcp.Reply) :
    ∃ l, bodyContent (.json (encodeBody info r.id r.body)) = .bytes .json l ∧
      (Mcp.Http.parseSse (Mcp.Http.renderSse (encodeReply info r))).getLast? = some l :=
  ⟨_, rfl, Mcp.Http.renderSse_response info r⟩

def Reply.envelope : Reply → Envelope
  | .message s j => { status := some (unchallengedStatus s), body := some (bodyContent (.json j))
                      challenged := fun h => absurd (Option.some.inj h) (unchallengedStatus_ne s) }
  | .stream s es => { status := some (unchallengedStatus s), body := some (bodyContent (.sse es))
                      challenged := fun h => absurd (Option.some.inj h) (unchallengedStatus_ne s) }
  | .pushes st => st.envelope
  -- `Allow` through the envelope's typed field (RFC 9110 §15.5.6: a `405`
  -- MUST carry it), not the untyped header list, so Ndugueo can reserve the
  -- name for this one use.
  | .notAllowed ms j => { status := some .methodNotAllowed, body := some (bodyContent (.json j))
                          allow := some ms }
  | .accepted => { status := some .accepted, body := some (.bytes .plain "") }
  | .refused b c => { status := some (Oauth.ResourceServer.challengeStatus c.status), body := some (bodyContent b)
                      challenges := [c.toChallenge], challenged := fun _ => rfl }

/-- **A `405` names the methods the endpoint allows, in the typed `Allow`**
(RFC 9110 §15.5.6: "The origin server MUST generate an Allow header field in
a 405 response"), and writes nothing through the untyped header list — so the
field is Ndugueo's to render and, later, to reserve. The pair
`("allow", allowValue ms)` in `Envelope.headers` is what this field replaces. -/
theorem notAllowed_allow (ms : List Ndugueo.Method) (j : Mcp.Message) :
    (Reply.notAllowed ms j).envelope.allow = some ms
      ∧ (Reply.notAllowed ms j).envelope.headers = []
      ∧ (Reply.notAllowed ms j).envelope.status = some .methodNotAllowed :=
  ⟨rfl, rfl, rfl⟩

def ofResponse (r : Http.HttpResponse) : Reply :=
  match r.body with
  | .empty => .accepted
  | .json j => .message r.status j
  | .sse es => .stream r.status es


/-- A challenge decided after the pure guard, as the endpoint's reply — the
same RFC 6750 body and challenge `Oauth.ResourceServer.challengeResponse` renders.
Here (not in the endpoint's module) so the Worker's admission refuses with it too. -/
def challengeReply (c : Oauth.BearerChallenge) : Reply :=
  .refused (.json ⟨(Oauth.ResourceServer.challengeResponse c).body,
    Nat.le_trans (Oauth.ResourceServer.challengeResponse_body_depth c) (by decide)⟩) c


/-! ## A tool's refusal, as the endpoint's challenge

A Worker's guarded route renders a tool's authorization refusal with the same
challenge (`replyAt`), and `Oauth.ResourceServer.Endpoint` lives in the
resource-server role's FFI-free half. -/

/-- The challenge for a refusal a TOOL decided (`ToolReply.refused`). -/
def refusalChallenge (e : Oauth.ResourceServer.Endpoint) : AuthzRefusal → BearerChallenge
  | .insufficient why sc =>
    { e.challenge (some .insufficientScope) (some why) with scope := sc.strings }
  | .invalidGrant why => e.challenge (some .invalidToken) (some why)
  | .userAuthentication why av ma =>
    { e.challenge (some .insufficientUserAuthentication) (some why) with acrValues := av, maxAge := ma }

/-- **The step-up challenge names what the tool requires** (RFC 9470 §3):
its `acr_values` and `max_age`, under `insufficient_user_authentication`. -/
theorem refusalChallenge_userAuthentication (e : Oauth.ResourceServer.Endpoint) (why : String) (av : List String)
    (ma : Option Nat) :
    (refusalChallenge e (.userAuthentication why av ma)).error = some .insufficientUserAuthentication ∧
      (refusalChallenge e (.userAuthentication why av ma)).acrValues = av ∧
      (refusalChallenge e (.userAuthentication why av ma)).maxAge = ma := ⟨rfl, rfl, rfl⟩

/-- The `insufficient_scope` challenge names the scopes the refusal carries. -/
theorem refusalChallenge_scope (e : Oauth.ResourceServer.Endpoint) (why : String) (sc : Oauth.ScopeSet) :
    (refusalChallenge e (.insufficient why sc)).scope = sc.strings := rfl

/-- A transport response at this endpoint: a refusal gets its challenge. -/
def replyAt (e : Oauth.ResourceServer.Endpoint) (r : Http.HttpResponse) : Reply :=
  match r.refusal, r.body with
  | some ref, b => .refused b (refusalChallenge e ref)
  | none, _ => ofResponse r

/-- **A tool's `insufficient` refusal leaves as `403` with `error="insufficient_scope"`
and the metadata pointer** — MCP's "Runtime Insufficient Scope Errors" — and an
`invalidGrant` one as `401 invalid_token`. Stated on the endpoint's output for
every response the dispatcher marks as refused. -/
theorem replyAt_refused (e : Oauth.ResourceServer.Endpoint) (r : Http.HttpResponse) (ref : AuthzRefusal)
    (hr : r.refusal = some ref) :
    replyAt e r = .refused r.body (refusalChallenge e ref) ∧
      (refusalChallenge e ref).resourceMetadata = some e.metadataUrl ∧
      (refusalChallenge e ref).status =
        (match ref with | .insufficient _ _ => 403 | .invalidGrant _ => 401 | .userAuthentication _ _ _ => 401) := by
  refine ⟨by simp [replyAt, hr], by cases ref <;> rfl, by cases ref <;> rfl⟩

end McpHttp
