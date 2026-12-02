-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthRs.Bearer
public import Ndugueo.Route

public section
@[expose] section

/-!
# `OauthRsNdugueo.Guard` — the bearer guard, as an Ndugueo route

`OauthRs.Bearer` is the pure half: the endpoint, `admit`, the certificate's
judge, the RFC 9728 document. This module is what only a web framework needs:
the guard at the request's time (`admitAt`, over `Ndugueo.RequestTime`), a
challenge as an Ndugueo refusal (`challengeRefusal`, `TokenRefusal`), RFC 6750
§3.1's table as `Ndugueo.CredentialFault`, the `Authorization` read, and the
metadata route. Kept out of `OauthRs.Bearer` so that the pure
package reaches no framework (`#forbid_imports Ndugueo` in `OauthRs.All`),
in the namespace `Oauth.ResourceServer`.
-/

open Lean Ndugueo
open Oauth Oauth.AccessToken

namespace Oauth.ResourceServer

private def sampleEndpoint : Endpoint := .ofLiteral "https://rs.example/mcp"

private def sampleToken : AuthHeaders.Authorization.BearerToken := ⟨"t", by decide⟩

/-- **The guard's decision at the request's time.** With the dispatcher's
reading `t`: `admit` at `t.now`. With none: `Endpoint.unstamped`, a refusal. -/
def admitAt {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint) :
    Option RequestTime → AuthHeaders.Authorization.Presentation → Except BearerChallenge α
  | some t, f => admit verify e t.now f
  | none, f => e.unstamped f

theorem admitAt_stamped {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (t : RequestTime) (f : AuthHeaders.Authorization.Presentation) : admitAt verify e (some t) f = admit verify e t.now f := rfl

/-- **Whatever the guard admits was verified at the dispatcher's reading for
the request** — so there is a reading, and the token verified at it. A request
with no time is never admitted. -/
theorem admitAt_ok {α : Type} {verify : String → Nat → Except AccessTokenError α} {e : Endpoint}
    {time? : Option RequestTime} {f : AuthHeaders.Authorization.Presentation} {a : α} (h : admitAt verify e time? f = .ok a) :
    ∃ t, time? = some t ∧ ∃ tok, f = .present (.bearer tok) ∧ verify tok.value t.now = .ok a := by
  cases time? with
  | none => exact absurd h (e.unstamped_ne_ok f a)
  | some t => exact ⟨t, rfl, admit_ok h⟩

/-- Every refusal points at the metadata, with or without a time. -/
theorem admitAt_challenge_points {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {time? : Option RequestTime} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : admitAt verify e time? f = .error c) : c.resourceMetadata = some e.metadataUrl := by
  cases time? with
  | none => exact Endpoint.unstamped_points h
  | some _ => exact admit_challenge_points h

/-- The property, over guards: whatever a guard admits, it admitted at the
request's own time — a reading exists, and the token verified at it. -/
def JudgedAtRequestTime
    (g : (String → Nat → Except AccessTokenError Unit) → Endpoint → Option RequestTime →
      AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) : Prop :=
  ∀ verify e time? f, g verify e time? f = .ok () →
    ∃ t, time? = some t ∧ ∃ tok, f = .present (.bearer tok) ∧ verify tok.value t.now = .ok ()

/-- **The application clock with a default**: a field with a default so the
boot environment can be built, refreshed per request by a line the application
must remember to write. -/
structure AppClock where
  now : Nat := 0

/-- **The guard with the refresh line forgotten**: the
request's time is ignored and the token judged at the application's clock,
which still reads its default. -/
def appClockGuard {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (_ : Option RequestTime) (f : AuthHeaders.Authorization.Presentation) : Except BearerChallenge α :=
  admit verify e ({} : AppClock).now f

/-- A token that expires at the first second of the epoch: valid at `0`,
expired at every later instant. -/
private def expiresAtOne (_ : String) (now : Nat) : Except AccessTokenError Unit :=
  if now < 1 then .ok () else .error (.time (.expired 1 now))

/-- **A request with no time is never admitted, with teeth.** The counter is
the default-zero application clock: on a request with no reading it admits a
token that expired in 1970 — and so every token whose `exp` is after the
epoch, which is every token. -/
def unstampedSpec : Formality.Spec
    ((String → Nat → Except AccessTokenError Unit) → Endpoint → Option RequestTime →
      AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) where
  prop := JudgedAtRequestTime
  impl := admitAt
  satisfies := fun _ _ _ _ h => admitAt_ok h
  counter := appClockGuard
  rejects := by
    intro h
    obtain ⟨_, ht, _⟩ := h expiresAtOne sampleEndpoint none (.present (.bearer sampleToken)) rfl
    cases ht

/-! ## The challenge, as an Ndugueo refusal -/

/-- The status a challenge implies (`BearerChallenge.status` is a number). -/
def challengeStatus : Nat → Std.Http.Status
  | 400 => .badRequest
  | 403 => .forbidden
  | _ => .unauthorized

/-- The HTTP response for a challenge: its status, the `WWW-Authenticate`
header, and an RFC 6750-shaped body. One function, so a refusal the pure guard
makes and one an `IO` step makes (introspection) cannot render differently. -/
def challengeResponse (c : BearerChallenge) : HttpErrorResponse :=
  { status := challengeStatus c.status
  , body := Ndugueo.strObj <|
      [("error", (c.error.map BearerError.wire).getD "unauthorized")]
      ++ (match c.errorDescription with | some d => [("error_description", d)] | none => [])
  , challenges := [c.toChallenge] }

/-- **A challenge body is two levels deep** — so a transport that must frame it
as a `Mcp.Message` (`McpHttp.challengeReply`) discharges the depth in its type
rather than checking it (`Ndugueo.strObj_depth`). -/
theorem challengeResponse_body_depth (c : BearerChallenge) :
    (challengeResponse c).body.depth ≤ 2 := by
  unfold challengeResponse
  exact Ndugueo.strObj_depth _

/-- The Ndugueo refusal for a guard decision. Uniform: a bearer-token caller
is a program, never a browser to redirect. -/
def challengeRefusal (c : BearerChallenge) : Ndugueo.Refusal := .uniform (challengeResponse c)

/-- A refusal, as a route's error type — for a refusal decided AFTER the pure
guard (`Oauth.ResourceServer.Pending.establish`), which must still carry the challenge. -/
structure TokenRefusal where
  challenge : BearerChallenge

instance : ApiErrorLike TokenRefusal where
  toHttpErrorResponse r := challengeResponse r.challenge

/-- Every challenge response carries the challenge, rendered, in
`WWW-Authenticate`. -/
theorem challengeResponse_header (c : BearerChallenge) :
    (wwwAuthenticateHeader, c.render) ∈ (challengeResponse c).wireHeaders := by
  simp [challengeResponse, HttpErrorResponse.wireHeaders, BearerChallenge.render]

/-! ## The table: RFC 6750 §3.1 as `Ndugueo.CredentialFault`

Reconciling RFC 9110 §11.4 with RFC 6750 §3.1 — **the table is the type**:

| the request | `CredentialFault` | status | `error` |
|---|---|---|---|
| no bearer credential (`LacksBearer`) | `missing` | 401 | none |
| a malformed or repeated `Authorization` | `malformed` | 400 | `invalid_request` |
| a token that does not verify | `invalid` | 401 | `invalid_token` |
| a token without the scope | `insufficient` | 403 | `insufficient_scope` |

`Ndugueo.CredentialFault.status` is the status column, total;
`faultError` is the `error` column, total; `faultError_status` proves the two
agree with RFC 6750's own table (`Oauth.BearerChallenge.status`) row by row,
and `admit_table` that the guard's every refusal is a row's challenge — so a
malformed header cannot be answered `401`, nor a missing token `400`, without
breaking a theorem (`bearerTableSpec`, whose counter answers a malformed
header `401 invalid_token`). `admit` itself is unchanged: an app's
`authenticate_agrees_guard` unfolds it.

The fourth row is formality-mcp's (a TOOL's scope, `McpHttp.refusalChallenge`):
the guard never refuses `insufficient` (`admit_not_insufficient`). -/

/-- **The `error` column**: RFC 6750 §3.1's code for each row. -/
def faultError : CredentialFault → Option BearerError
  | .missing => none
  | .malformed => some .invalidRequest
  | .invalid => some .invalidToken
  | .insufficient => some .insufficientScope

/-- **The two tables agree, row by row**: the status RFC 6750 gives a
challenge with a row's code (`Oauth.BearerChallenge.status`, sent by
`challengeStatus`) is the status Ndugueo's table gives the row. -/
theorem faultError_status (k : CredentialFault) (c : BearerChallenge) (h : c.error = faultError k) :
    challengeStatus c.status = k.status := by
  cases k <;> simp [BearerChallenge.status, h, faultError, challengeStatus, CredentialFault.status]

/-- The challenge for a row, at this endpoint. -/
def Endpoint.faultChallenge (e : Endpoint) (k : CredentialFault) (why : Option String) : BearerChallenge :=
  e.challenge (faultError k) why

/-- **A row's challenge is sent with the row's status**, `WWW-Authenticate`
carrying it (`challengeResponse_header`). -/
theorem faultChallenge_status (e : Endpoint) (k : CredentialFault) (why : Option String) :
    (challengeResponse (e.faultChallenge k why)).status = k.status :=
  faultError_status k _ rfl

/-- **Where an `Authorization` field falls in the table**, before any token
is verified: the presented bearer token, or the row and its description. -/
def fieldFault : AuthHeaders.Authorization.Presentation → Except (CredentialFault × Option String) AuthHeaders.Authorization.BearerToken
  | .present (.bearer t) => .ok t
  | .present (.basic _) | .present (.dpop _) | .undeclaredScheme _ | .absent | .invalid .unsupportedScheme => .error (.missing, none)
  | .invalid _ => .error (.malformed, some "malformed Authorization header")
  | .repeated _ => .error (.malformed, some "Authorization header sent more than once")

/-- **`admit` is the table**: a field the table refuses gets its row's
challenge; a presented token that does not verify, `invalid`'s, with the
reason. -/
theorem admit_table {α : Type} (verify : String → Nat → Except AccessTokenError α) (e : Endpoint)
    (now : Nat) (f : AuthHeaders.Authorization.Presentation) :
    admit verify e now f =
      match fieldFault f with
      | .error (k, why) => .error (e.faultChallenge k why)
      | .ok t => (verify t.value now).mapError fun err => e.faultChallenge .invalid (some err.describe) := by
  rcases f with _ | c | err | s | n
  · simp [admit, fieldFault, Endpoint.faultChallenge, faultError]
  · cases c with
    | bearer t => simp only [admit, fieldFault]; cases verify t.value now <;> rfl
    | basic _ => simp [admit, fieldFault, Endpoint.faultChallenge, faultError]
    | dpop _ => simp [admit, fieldFault, Endpoint.faultChallenge, faultError]
  · cases err <;> simp [admit, fieldFault, Endpoint.faultChallenge, faultError]
  · simp [admit, fieldFault, Endpoint.faultChallenge, faultError]
  · simp [admit, fieldFault, Endpoint.faultChallenge, faultError]

/-- **`presented` is the table too**, before the clock. -/
theorem presented_table (e : Endpoint) (f : AuthHeaders.Authorization.Presentation) :
    presented e f = (fieldFault f).mapError fun (k, why) => e.faultChallenge k why := by
  rcases f with _ | c | err | s | n
  · simp [presented, fieldFault, Endpoint.faultChallenge, faultError, Except.mapError]
  · cases c <;> simp [presented, fieldFault, Endpoint.faultChallenge, faultError, Except.mapError]
  · cases err <;> simp [presented, fieldFault, Endpoint.faultChallenge, faultError, Except.mapError]
  · simp [presented, fieldFault, Endpoint.faultChallenge, faultError, Except.mapError]
  · simp [presented, fieldFault, Endpoint.faultChallenge, faultError, Except.mapError]

/-- **Every refusal of the guard is a row's challenge, sent with the row's
status** — and never the fourth row, which is a tool's to send. -/
theorem admit_status {α : Type} {verify : String → Nat → Except AccessTokenError α} {e : Endpoint}
    {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge} (h : admit verify e now f = .error c) :
    ∃ k why, c = e.faultChallenge k why ∧ (challengeResponse c).status = k.status ∧ k ≠ .insufficient := by
  rw [admit_table] at h
  split at h
  · rename_i k why _
    cases h
    refine ⟨k, why, rfl, faultChallenge_status e k why, ?_⟩
    rename_i hf
    unfold fieldFault at hf
    split at hf <;> cases hf <;> intro h <;> cases h
  · cases hv : verify _ now <;> rw [hv] at h <;> simp [Except.mapError] at h
    subst h
    exact ⟨.invalid, _, rfl, faultChallenge_status e .invalid _, by intro h; cases h⟩

/-- The guard never refuses `insufficient`: that row is a tool's. -/
theorem admit_not_insufficient {α : Type} {verify : String → Nat → Except AccessTokenError α}
    {e : Endpoint} {now : Nat} {f : AuthHeaders.Authorization.Presentation} {c : BearerChallenge}
    (h : admit verify e now f = .error c) : (challengeResponse c).status ≠ .forbidden := by
  obtain ⟨k, _, _, hs, hk⟩ := admit_status h
  rw [hs]
  cases k <;> simp_all [CredentialFault.status]

/-- The property, over guards: every field the table refuses is refused with
its row's status and code. -/
def FollowsTable (g : Endpoint → Nat → AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) : Prop :=
  ∀ e now f k why, fieldFault f = .error (k, why) →
    ∃ c, g e now f = .error c ∧ (challengeResponse c).status = k.status ∧ c.error = faultError k

/-- **The plausible wrong guard**: every refusal a `401 invalid_token`, as if
"something is wrong with your credential" covered a malformed header — the
reading RFC 6750 §3.1 rules out (`invalid_request` is a `400`). A client sent `401` re-authenticates in a loop instead of fixing
its request. -/
def admitMalformedIs401 (e : Endpoint) (now : Nat) : AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit
  | .repeated _ => .error (e.challenge (some .invalidToken) (some "Authorization header sent more than once"))
  | f => admit (fun _ _ => .ok ()) e now f

/-- **RFC 6750 §3.1's table, with teeth.** TheoDD-comment-required:
regression theorem added — `bearerTableSpec`, `admit_table` and
`faultError_status`; answering a malformed header `401` breaks `satisfies`
(checked: the wrong answer is a mutation of `admit`, and `tool/mutations-rs.sh`
  carries it). -/
def bearerTableSpec :
    Formality.Spec (Endpoint → Nat → AuthHeaders.Authorization.Presentation → Except BearerChallenge Unit) where
  prop := FollowsTable
  impl := admit (fun _ _ => .ok ())
  satisfies := fun e now f k why h => by
    refine ⟨e.faultChallenge k why, by rw [admit_table, h], faultChallenge_status e k why, rfl⟩
  counter := admitMalformedIs401
  rejects := by
    intro h
    obtain ⟨c, hc, _, he⟩ := h (.ofLiteral "https://rs.example/mcp") 0 (.repeated 2) .malformed
      (some "Authorization header sent more than once") rfl
    simp only [admitMalformedIs401, Except.error.injEq] at hc
    subst hc
    cases he

/-! ## The routes -/

/-- The `Authorization` read. Optional at the framework, so that its absence is
answered by `admit` with the challenge carrying `resource_metadata` (a required
read would be refused by Ndugueo's generic 401, which knows no metadata URL). -/
def bearerRead : Read := Read.auth [.bearer] .optional

/-- An RFC 9728 document as a route's output. Decoded by the same parser an
MCP client uses (`ResourceMetadata.parseFields`). -/
structure MetadataDocument where
  doc : ResourceMetadata

/-- The route body is the document's own `JsonValue` (`ResourceMetadata.toJson`),
written as it is: Ndugueo's route bodies are the stack's JSON
value, so the FRAMEWORK GAP this instance worked around (a lowering through
`JsonValue.toLean`) is closed. The members are in the document's
own order; over `Lean.Json` the served text was sorted. Its schema is `{}`:
the document is described by RFC 9728, not by a derived type. -/
instance : Ndugueo.ApiType MetadataDocument where
  encode m := m.doc.toJson
  decode j := match ResourceMetadata.parseFields (Rfc8259.jsonText j) with
    | .ok md => .ok ⟨md⟩
    | .error e => .error (.here (.other s!"not an RFC 9728 document: {repr e}"))
  schema := Json.Schema.any

/-- `{}` admits every value. -/
instance : Json.Schema.Conforms MetadataDocument := ⟨fun _ => Json.Schema.validateJson_any none _⟩

/-- `GET /.well-known/oauth-protected-resource<path>`. -/
def metadataRoute {Env : Type} (e : Endpoint) (md : ResourceMetadata) : AnyRoute Env :=
  anyRoute (fun _ => ())
    ({ method := .get, path := e.metadataPath
       summary := some "OAuth 2.0 Protected Resource Metadata (RFC 9728)"
       handler := fun _ (_ : NoBody) => pure (.ok ⟨md⟩) } : Route Unit NoBody MetadataDocument Empty)

theorem metadataRoute_key {Env : Type} (e : Endpoint) (md : ResourceMetadata) :
    (metadataRoute (Env := Env) e md).key = (.get, e.metadataPath) := rfl

end Oauth.ResourceServer
