-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import McpHttpClient.AuthMachine
public import Mcp.Client
public import Mcp.Http
public import HttpClient.Live.Http1
public import Spec
public import Rfc9110.MediaType

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient.Response` — what a response says, read once

The channel (`McpHttpClient.channelWith`) reads every HTTP response through
ONE function, `classify`, before it does anything else with it: a refusal is
a refusal whether or not the client can authorize, and only a response that is
not a refusal has its body read as JSON-RPC.

## The defect this replaces

TheoDD-comment-required: regression theorem added — `classify_bearer` /
`classify_refuses_not_messages` and `refusalSpec` (counter: `bodyOf`, the old
static-bearer path), and mutations R1–R3 of `tool/mutations-auth.sh` break
them (checked).

Until 2026-11-11 the channel asked "is this a refusal?" (`refusedOf`) only
when it held an authorization configuration. A client with a STATIC bearer
token skipped the question and parsed the body of a resource server's
`401 invalid_token` as JSON-RPC: an object with an `error` member and no `id`,
which `Mcp.Core` reports as `protocol violation by server: uncorrelated error
"invalid_token"` — no status, and the server doing its job called a violation
(P3 of a deployment's delegated-MCP drive). The same path misreported the
Origin screen's `403` as well, and, on the AUTHORIZING path, a `403` whose
challenge was not `insufficient_scope`: neither was a refusal the step-up
machine acts on, so both fell through to the body — and reset the operation's
attempt count as a success.

## The rule, and what it is

* **`401` and `403` are refusals**, always, with the `Bearer` challenge when
  the server sent one readable one (`classify_refuses`). RFC 9110 §15.5.2 /
  §15.5.4: the status IS the answer; whatever the body holds is not a
  JSON-RPC response to this request. A `400` is a refusal when it carries a
  `Bearer` challenge (RFC 6750 §3.1 `invalid_request`), and otherwise is the
  MCP binding's own `400` (`-32020`), whose JSON-RPC error body the caller
  needs (`classify_other`).
* **What the step-up machine can act on is derived from the refusal**, never
  from the response a second time (`AuthMachine.Refusal.ofHttp?`): a `401`
  (RFC 9470's `insufficient_user_authentication` a step-up), and a `403`
  naming `insufficient_scope`. Anything else stops the channel with the typed
  refusal — `ClientError.refused` carrying the status, the RFC 6750 §3.1 code
  and the scope the server named.

Correctness, not a strengthening: RFC 6750 §3 defines the challenge as the
refusal's statement; reading the body instead is the defect.

## What is proved, and what is by reading

`classify` is pure and total, and the theorems are over every response.
That the channel calls it — once, on every response, before any branch on
whether it can authorize — is by reading of `channelWith`'s loop (a function
being called is not statable: a property of a result cannot distinguish it).
What makes that reading one line is that there is nothing else to call:
`refusedOf` is gone, and `bodyOf` is reached only through `classify`.
-/

open Mcp
open Rfc8259 (JsonValue)

namespace McpHttpClient

/-- **What a response says.** -/
inductive Reply where
  /-- The server refused the request (`HttpRefusal`). -/
  | refused (r : HttpRefusal)
  /-- `202 Accepted`: the message was a notification or a response; nothing
  comes back. -/
  | accepted
  /-- The messages the body carries: one JSON message, or an event stream's. -/
  | messages (ms : List JsonValue)
  /-- A body that is not JSON: the status, and the text's first 120 characters. -/
  | malformed (status : Nat) (excerpt : String)

def Reply.isRefused : Reply → Bool
  | .refused _ => true
  | _ => false

/-- The `Bearer` challenge of a response's `WWW-Authenticate` field, through
formality-oauth's RFC 6750 reader (`Oauth.BearerChallenge.read`, whose round
trip with the resource server's renderer is `Oauth.read_render`). `none` when
the field is absent, unreadable, or holds no single `Bearer` challenge. -/
def challengeOf (resp : _root_.Http.Response) : Option Oauth.BearerChallenge :=
  (resp.header? "www-authenticate").bind Oauth.BearerChallenge.read

/-- **Is this response a refusal?** `401` and `403` always; a `400` only with
a `Bearer` challenge (RFC 6750 §3.1 `invalid_request`). -/
def refusalOf? (resp : _root_.Http.Response) : Option HttpRefusal :=
  if resp.status = 401 ∨ resp.status = 403 then some ⟨resp.status, challengeOf resp⟩
  else if resp.status = 400 ∧ (challengeOf resp).isSome then some ⟨resp.status, challengeOf resp⟩
  else none

/-- **Is this response an event stream?** Its `Content-Type`, read as RFC 9110
§8.3.1's `media-type` (`Rfc9110.MediaType.isNamedBy`), names
`text/event-stream` — the type and subtype compared case-insensitively, the
parameters set aside. Until 2026-11-15 this was
`ct.startsWith "text/event-stream"`, wrong both ways: `text/event-streamx`
read as a stream (`eventStream_x_not`), `Text/Event-Stream` as JSON
(`eventStream_case`). An absent or unreadable field names nothing, and the
body is read as one JSON message.

The header name is still a string: `Http.Response.header?` takes one, as in
`challengeOf` above (formality-tls's response has no typed field names). -/
def isEventStream (resp : _root_.Http.Response) : Bool :=
  (resp.header? "content-type").any Rfc9110.MediaType.eventStream.isNamedBy

/-- The texts a response's body is read as: the event stream's data fields, or the
body whole. What `bodyOf` parses as JSON. -/
def bodyTexts (resp : _root_.Http.Response) : List String :=
  if isEventStream resp then Http.parseSse resp.body else [resp.body]

/-- **The body, read as JSON-RPC** — what the channel did with every response
a static-bearer client received until 2026-11-11, and still does with every
response that is not a refusal. -/
def bodyOf (resp : _root_.Http.Response) : Reply :=
  if resp.status = 202 then .accepted
  else
    let texts := bodyTexts resp
    match texts.mapM (fun t => (JsonValue.parse t).toOption) with
    | some ms => .messages ms
    | none =>
      let bad := (texts.find? fun t => (JsonValue.parse t).toOption.isNone).getD ""
      .malformed resp.status (bad.take 120).toString

/-- **The one classification of a response**: a refusal, or its body. -/
def classify (resp : _root_.Http.Response) : Reply :=
  match refusalOf? resp with
  | some r => .refused r
  | none => bodyOf resp

/-! ## The theorems -/

/-- **Every `401` and every `403` is a refusal**, carrying its status and the
challenge as read — whatever the body says. -/
theorem classify_refuses (resp : _root_.Http.Response) (h : resp.status = 401 ∨ resp.status = 403) :
    classify resp = .refused ⟨resp.status, challengeOf resp⟩ := by
  simp [classify, refusalOf?, h]

/-- **The issue's statement**: a `401` or `403` carrying `WWW-Authenticate:
Bearer …` is classified as a refusal carrying that challenge — its RFC 6750
§3.1 `error` and, for `insufficient_scope`, its `scope`. -/
theorem classify_bearer (resp : _root_.Http.Response) (c : Oauth.BearerChallenge)
    (h : resp.status = 401 ∨ resp.status = 403) (hc : challengeOf resp = some c) :
    classify resp = .refused ⟨resp.status, some c⟩ := by
  rw [classify_refuses resp h, hc]

/-- **…and its body is never parsed as JSON-RPC**: no `401`/`403` is
classified as messages, nor as a malformed body, nor as accepted. -/
theorem classify_refuses_not_messages (resp : _root_.Http.Response)
    (h : resp.status = 401 ∨ resp.status = 403) :
    (∀ ms, classify resp ≠ .messages ms) ∧ (∀ s e, classify resp ≠ .malformed s e) ∧
    classify resp ≠ .accepted := by
  rw [classify_refuses resp h]
  exact ⟨fun _ h => Reply.noConfusion h, fun _ _ h => Reply.noConfusion h, fun h => Reply.noConfusion h⟩

/-- RFC 6750 §3.1 `invalid_request`: a `400` carrying a `Bearer` challenge is
a refusal too. -/
theorem classify_bearer_400 (resp : _root_.Http.Response) (c : Oauth.BearerChallenge)
    (h : resp.status = 400) (hc : challengeOf resp = some c) :
    classify resp = .refused ⟨400, some c⟩ := by
  simp [classify, refusalOf?, h, hc]

/-- **Any other response is read exactly as before**: its body. The MCP
binding's own `400` (`-32020`, no challenge) still reaches the caller as the
peer's JSON-RPC error. -/
theorem classify_other (resp : _root_.Http.Response) (h : refusalOf? resp = none) :
    classify resp = bodyOf resp := by
  simp [classify, h]

/-- A refusal carries the status of the response it was read from. -/
theorem refusalOf?_status {resp : _root_.Http.Response} {r : HttpRefusal}
    (h : refusalOf? resp = some r) : r.status = resp.status ∧ r.challenge = challengeOf resp := by
  unfold refusalOf? at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-! ## With teeth: the classifier that parsed a refusal as JSON-RPC

`refusalSpec`'s property is the issue's: every `401`/`403` carrying a
`Bearer` challenge is classified as that refusal. Its counter is `bodyOf` —
the static-bearer channel's reading until 2026-11-11, which parsed a resource
server's `401 invalid_token` and reported an uncorrelated error. The witness is
that response: a `401` whose `WWW-Authenticate` is the challenge a resource
server renders (`Oauth.read_render` reads it back), and whose body is the JSON
object such a server sends. -/

/-- **The property**: a `401`/`403` with a `Bearer` challenge is that refusal. -/
def ReadsRefusals (f : _root_.Http.Response → Reply) : Prop :=
  ∀ resp c, (resp.status = 401 ∨ resp.status = 403) → challengeOf resp = some c →
    f resp = .refused ⟨resp.status, some c⟩

/-- A resource server's refusal of a token it does not accept (RFC 6750 §3.1). -/
def invalidTokenChallenge : Oauth.BearerChallenge :=
  { resourceMetadata := none, scope := [], error := some .invalidToken, errorDescription := none }

/-- The response the delegated-MCP drive got. -/
def invalidTokenResponse : _root_.Http.Response :=
  { status := 401, headers := #[("www-authenticate", invalidTokenChallenge.render)]
    body := "{\"error\":\"invalid_token\"}" }

theorem invalidTokenChallenge_clean : invalidTokenChallenge.Clean := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u h; cases h
  · intro s h; cases h
  · intro d h; cases h
  · intro e h; cases h; exact ⟨by decide, by decide⟩
  · intro s h; cases h

theorem invalidTokenResponse_challenge :
    challengeOf invalidTokenResponse = some invalidTokenChallenge := by
  simp only [challengeOf, invalidTokenResponse, _root_.Http.Response.header?]
  rw [show (#[("www-authenticate", invalidTokenChallenge.render)].find?
      fun (x : String × String) => x.1.toLower == "www-authenticate".toLower)
        = some ("www-authenticate", invalidTokenChallenge.render) by
    simp [Array.find?]]
  exact Oauth.read_render _ invalidTokenChallenge_clean

/-- **The counter never refuses**: `bodyOf` has no refusal in its range. -/
theorem bodyOf_not_refused (resp : _root_.Http.Response) : (bodyOf resp).isRefused = false := by
  unfold bodyOf
  split
  · rfl
  · simp only
    split <;> rfl

/-- **A `401`/`403` is a refusal, with teeth**: `classify` satisfies it; the
body reader the static-bearer channel used does not — on that server's own
`401 invalid_token`. -/
def refusalSpec : Formality.Spec (_root_.Http.Response → Reply) where
  prop := ReadsRefusals
  impl := classify
  satisfies := fun resp c h hc => classify_bearer resp c h hc
  counter := bodyOf
  rejects := by
    intro h
    have := h invalidTokenResponse invalidTokenChallenge (.inl rfl) invalidTokenResponse_challenge
    have hr := congrArg Reply.isRefused this
    rw [bodyOf_not_refused] at hr
    cases hr

/-! ## An event stream is a media type, not a prefix

The client's classifier is formality-rfc9110's `isNamedBy .eventStream` on the
field — the function `Rfc9110.MediaType.eventStreamSpec` holds to
`Rfc9110.MediaType.ClassifiesEventStream` (decides on the media type a field names, ignores
case) and refutes the prefix check on (`text/event-streamx`). The two
witnesses below are that `Formality.Spec`'s, at this call site: a mutation restoring
`String.startsWith` breaks both (mutation R5, `tool/mutations-auth.sh`). -/

/-- The client classifies with exactly the function `Rfc9110.MediaType.eventStreamSpec` is
about, applied to the field. -/
theorem isEventStream_spec (resp : _root_.Http.Response) :
    isEventStream resp =
      (resp.header? "content-type").any Rfc9110.MediaType.eventStreamSpec.impl := by
  rw [Rfc9110.MediaType.eventStreamSpec_impl]; rfl

/-- A `200` with this `Content-Type`, as the channel receives it. -/
def withContentType (ct body : String) : _root_.Http.Response :=
  { status := 200, headers := #[("content-type", ct)], body }

/-- The client reads the field it was sent: `isEventStream` of a response is
`Rfc9110.MediaType.isNamedBy` of its `Content-Type`. -/
theorem isEventStream_withContentType (ct body : String) :
    isEventStream (withContentType ct body) = Rfc9110.MediaType.eventStream.isNamedBy ct := by
  simp only [isEventStream, withContentType, _root_.Http.Response.header?]
  rw [show (#[("content-type", ct)].find?
      fun (x : String × String) => x.1.toLower == "content-type".toLower)
        = some ("content-type", ct) by simp [Array.find?]]
  rfl

/- `eventStream_case` and `eventStream_x_not` — the two witnesses at this call
site — run formality-rfc9110's media-type reader on literal fields, whose body
that package does not export; they live in the plain `McpKernelChecked`. -/

/-! ## What the step-up machine acts on, derived from the refusal -/

/-- **The refusals the authorizing client acts on**, from the one
classification: a `401` (a step-up when RFC 9470's
`insufficient_user_authentication`, otherwise an unauthorized request), and a
`403` naming `insufficient_scope`. Every other refusal — a `403` without a
challenge (the Origin screen), with another code, or a `400
invalid_request` — has nothing an authorization could change, and stops the
channel as `ClientError.refused`. -/
def AuthMachine.Refusal.ofHttp? (r : HttpRefusal) : Option AuthMachine.Refusal :=
  if r.status = 401 then
    match r.challenge with
    | some c => if c.error = some .insufficientUserAuthentication then some (.userAuthentication c)
                else some (.unauthorized r.challenge)
    | none => some (.unauthorized none)
  else if r.status = 403 then
    match r.challenge with
    | some c => if c.error = some .insufficientScope then some (.insufficientScope c) else none
    | none => none
  else none

/-- A `401` is always something the authorizing client acts on. -/
theorem ofHttp?_401 (c : Option Oauth.BearerChallenge) :
    (AuthMachine.Refusal.ofHttp? ⟨401, c⟩).isSome := by
  unfold AuthMachine.Refusal.ofHttp?
  cases c with
  | none => rfl
  | some c => simp only [ite_true]; split <;> rfl

/-- RFC 9470 §3: a `401` naming `insufficient_user_authentication` is a
step-up, carrying the challenge (its `acr_values` and `max_age`). -/
theorem ofHttp?_userAuthentication (c : Oauth.BearerChallenge)
    (h : c.error = some .insufficientUserAuthentication) :
    AuthMachine.Refusal.ofHttp? ⟨401, some c⟩ = some (.userAuthentication c) := by
  simp [AuthMachine.Refusal.ofHttp?, h]

/-- MCP step-up: a `403` naming `insufficient_scope` is acted on, with the
challenge's scope. -/
theorem ofHttp?_insufficientScope (c : Oauth.BearerChallenge) (h : c.error = some .insufficientScope) :
    AuthMachine.Refusal.ofHttp? ⟨403, some c⟩ = some (.insufficientScope c) := by
  simp [AuthMachine.Refusal.ofHttp?, h]

/-- A `403` the machine cannot act on — no challenge, or another code — is
not acted on: the channel reports it. Until 2026-11-11 such a response was
not a refusal at all, and its body was read as JSON-RPC. -/
theorem ofHttp?_403_other (c : Option Oauth.BearerChallenge)
    (h : ∀ b, c = some b → b.error ≠ some .insufficientScope) :
    AuthMachine.Refusal.ofHttp? ⟨403, c⟩ = none := by
  unfold AuthMachine.Refusal.ofHttp?
  cases c with
  | none => rfl
  | some b => simp [h b rfl]

end McpHttpClient
