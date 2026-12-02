-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route
public import Ndugueo.Ready
public import Ndugueo.Emission

public section
@[expose] section

/-!
# Typed request events — what the server says about itself

Until 2026-10-15 Ndugueo spoke only in free-form strings (`Ndugueo.logLine`):
`"ndugueo: handler for /x threw …"`, `"Ndugueo listening on …"`. A string is
the stringly-typed defect this framework refuses, one layer up from a query
lookup:
nothing says what a line contains, a consumer greps for it, and — the part that
makes it a *security* question rather than a taste question — nothing stops a
line from containing whatever the code that formatted it had in hand. "Log the
raw request line" is a one-line change, and the request line carries a
`?code=` and a `?state=`; "log the headers" carries the session cookie and the
bearer token. Secrets in logs is a recognised vulnerability class (OWASP
Logging Cheat Sheet, "data to exclude": session identifiers, access tokens,
authentication passwords, encryption keys).

## The redaction guarantee is a TYPE, then a theorem

**Correctness, not taste** (the project's second kind of rule: a recognised
vulnerability class, OWASP cited).

1. **Unrepresentable.** `RequestEvent` has no field that can hold request
   bytes. Every field is a number, an enumeration, or a `RoutePattern` — and a
   `RoutePattern` carries, as a field, the proof that it is the declared path of
   some route (`RoutePattern.minted`). There is no `String` field a cookie, an
   `Authorization` value, an authorization code, a PKCE verifier, a client
   secret, a `Set-Cookie` value or a raw query string could be put into. The
   route key is the route's *pattern* (`AnyRoute.path`), never the request's
   target, so `?code=…` cannot reach it.
2. **Noninterference.** `eventLineSpec`: the rendered line is a function of the
   request's method and path only — two requests that differ in query, headers
   or body produce the same line. The `counter` is the plausible wrong logger:
   the access-log line `METHOD path?query` every web server ships by default.

What it does NOT cover, stated: a *numeric* side channel (an implementation that
put `token.length` into `status`) is representable — the type rules out
carrying a secret, not encoding one deliberately. And the diagnostic events
(`Event.handlerThrew`, `Event.transportFailure`) carry the text of an
`IO.Error`, which is server-authored but can quote anything the throwing code
had; they are kept apart from `RequestEvent` precisely so the guarantee above is
about a type that holds it.

## Timings: telescoping stamps

A request's phases (`Phase`) are measured as consecutive differences of
monotonic clock stamps taken by the dispatcher (`Ndugueo.handle`, ndugueo-native) at the
seams `AnyRoute.run_factors` proves `run` has: prepare / handler / finish. So
the phases sum to the total *exactly* (`durations_sum`), given only that the
clock is monotone — a property of `IO.monoNanosNow` stated, not proved.
-/

open Rfc8259 (JsonValue)

open Rfc8259 (jsonText)

namespace Ndugueo

/-! ## The route key -/

/-- **A route's declared path, and nothing else.** The proof field is the point:
a `RoutePattern` is, by its own type, the `path` of some `AnyRoute` — a constant
of the application's source, never bytes a client sent. -/
structure RoutePattern where
  val : String
  minted : ∃ (Env : Type) (r : AnyRoute Env), r.path = val

/-- The only way the framework mints one: from the route the dispatcher found. -/
def RoutePattern.ofRoute {Env : Type} (r : AnyRoute Env) : RoutePattern :=
  ⟨r.path, ⟨Env, r, rfl⟩⟩

instance : BEq RoutePattern := ⟨fun a b => a.val == b.val⟩
instance : Repr RoutePattern := ⟨fun p _ => repr p.val⟩

/-- What the dispatcher looked a request up by: method and declared pattern. -/
structure RouteKey where
  method : Method
  pattern : RoutePattern

instance : BEq RouteKey := ⟨fun a b => a.method == b.method && a.pattern == b.pattern⟩

def RouteKey.ofRoute {Env : Type} (r : AnyRoute Env) : RouteKey :=
  ⟨r.method, .ofRoute r⟩

/-- `GET /api/study` — the form a person and the perf harness both read. -/
def RouteKey.render (k : RouteKey) : String := s!"{k.method.httpName} {k.pattern.val}"

/-! ## What the dispatcher decided -/

/-- Why the canonical-origin gate refused (`Ndugueo.Deployment`). -/
inductive RefusedAs where
  | redirect | misdirected | internal
  /-- The request named no authority (`Admission.noAuthority`). -/
  | noAuthority
  deriving DecidableEq, Repr

/-- **What a request was dispatched to** — the event's account of it, and the
SAME classification the dispatcher branches on (`Ndugueo.classify`). A static
file is `.static`: which file is not recorded (it is a client-chosen path). -/
inductive Target where
  | route (k : RouteKey)
  /-- A page route (`App.pages`), by its name: the app's shell. -/
  | page (name : String)
  | openapi
  | docs
  | static
  | notFound
  | methodNotAllowed
  | unsupportedMethod
  /-- The request path was not its own normal form (a dot segment, or an
  encoded unreserved character): `400`, before routing. -/
  | nonNormalPath
  | refused (why : RefusedAs)

def RefusedAs.name : RefusedAs → String
  | .redirect => "redirect" | .misdirected => "misdirected" | .internal => "internal"
  | .noAuthority => "no-authority"

def Target.render : Target → String
  | .route k => k.render
  | .page n => "page:" ++ n
  | .openapi => "openapi"
  | .docs => "docs"
  | .static => "static"
  | .notFound => "not-found"
  | .methodNotAllowed => "method-not-allowed"
  | .unsupportedMethod => "unsupported-method"
  | .nonNormalPath => "non-normal-path"
  | .refused w => "refused:" ++ w.name

/-- The route key, if the request reached a route. -/
def Target.key? : Target → Option RouteKey
  | .route k => some k
  | _ => none

/-! ## Phases and their durations -/

/-- The seams of a request. `prepare`, `handler` and `finish` are exactly the
three factors of `AnyRoute.run_factors`; `body` is reading the request body,
`env` the per-request environment (`App.perRequest` and `App.instrument`),
`respond` building the response. -/
inductive Phase where
  | body | env | prepare | handler | finish | respond
  /-- **Reserved for streamed responses** (coordinated with the streaming
  work). A streamed response's stamps continue past
  `respond`: `respond` ends when the head and first chunk are handed to the
  transport — so time-to-first-byte is the sum of the phases up to it — and
  `stream` ends with the last chunk. Being one more stamp, it keeps the
  telescoping law (`durations_sum`): the total is then the stream's whole
  duration, and TTFB is still read off the same event. Nothing marks it yet. -/
  | stream
  deriving DecidableEq, Repr

def Phase.name : Phase → String
  | .body => "body" | .env => "env" | .prepare => "prepare" | .handler => "handler"
  | .finish => "finish" | .respond => "respond" | .stream => "stream"

/-- Consecutive differences of a list of clock stamps. -/
def durations : List Nat → List Nat
  | a :: b :: rest => (b - a) :: durations (b :: rest)
  | _ => []

/-- A list of stamps is monotone. -/
def Monotone : List Nat → Prop
  | a :: b :: rest => a ≤ b ∧ Monotone (b :: rest)
  | _ => True

/-- In a monotone list the head is at most the last element. -/
theorem head_le_getLast : ∀ (b : Nat) (rest : List Nat), Monotone (b :: rest) →
    b ≤ (b :: rest).getLast (by simp)
  | _, [], _ => by simp
  | b, c :: cs, ⟨hbc, hm⟩ => by
    have := head_le_getLast c cs hm
    simp only [List.getLast_cons_cons]
    omega

/-- **The phases telescope**: for monotone stamps, the durations sum to last
minus first. So the per-phase split a report shows accounts for the whole
measured interval, with nothing double-counted and nothing lost. -/
theorem durations_sum : ∀ (a : Nat) (rest : List Nat), Monotone (a :: rest) →
    (durations (a :: rest)).sum = (a :: rest).getLast (by simp) - a
  | a, [], _ => by simp [durations]
  | a, b :: rest, ⟨hab, hm⟩ => by
    have ih := durations_sum b rest hm
    have hl := head_le_getLast b rest hm
    simp only [durations, List.sum_cons, List.getLast_cons_cons]
    rw [ih]
    omega

/-- One request's measured phases: `(phase, nanoseconds)`, in order. -/
structure Phases where
  spans : List (Phase × Nat) := []
  total : Nat := 0

/-- Build phases from a start stamp and the stamp taken at the end of each
phase. `total` is last minus first, so by `durations_sum` the spans add up to it
whenever the clock was monotone. -/
def Phases.ofStamps (start : Nat) (marks : List (Phase × Nat)) : Phases :=
  let ds := durations (start :: marks.map (·.2))
  { spans := marks.map (·.1) |>.zip ds
  , total := ((start :: marks.map (·.2)).getLast (by simp)) - start }

/-- The nanoseconds spent in `p` (0 if it did not run). -/
def Phases.get (ps : Phases) (p : Phase) : Nat :=
  (ps.spans.filter (·.1 == p)).foldl (fun acc s => acc + s.2) 0

/-! ## Database work, counted at the connection -/

/-- What one request asked of the database: counted by the connection the
handler used (formality-orm's `Conn.metered`), never by the handler. The
framework does not know the database; an app's `App.instrument` bridges. -/
structure DbCounts where
  transactions : Nat := 0
  statements : Nat := 0
  selects : Nat := 0
  inserts : Nat := 0
  updates : Nat := 0
  deletes : Nat := 0
  /-- Rows returned by SELECTs. The cost a statement COUNT cannot see: one
  SELECT of the whole catalogue is one statement and three hundred rows. -/
  rows : Nat := 0
  /-- Nanoseconds inside statement execution. -/
  nanos : Nat := 0
  deriving Repr, DecidableEq, Inhabited, Json.Encode, Json.Decode, Json.LawfulCodec

/-! ## The request event -/

/-- A request's identity in the event stream: a per-process sequence number,
minted by the server, never taken from the request. -/
structure RequestId where
  n : Nat
  deriving DecidableEq, Repr

/-- **One request, as the server reports it.** Every field is a number, an
enumeration, or a `RoutePattern` (a route's declared path, by proof). See the
module header for what that rules out. -/
structure RequestEvent where
  id : RequestId
  target : Target
  status : Nat
  phases : Phases
  db : Option DbCounts := none

/-- What the server measured about a request, apart from what it was. -/
structure Measured where
  id : RequestId
  status : Nat
  phases : Phases
  db : Option DbCounts := none

def RequestEvent.of (t : Target) (m : Measured) : RequestEvent :=
  { id := m.id, target := t, status := m.status, phases := m.phases, db := m.db }

/-! ## Non-request events -/

/-! `Skew` and `Emission` are `Ndugueo.Emission`'s: a route program emits them
(`Effect.emit`), and `Ndugueo.Effect` is below this module. -/

/-- **The events an Ndugueo server emits.** `request` is the redaction-
guaranteed one; the others are operator diagnostics whose strings are written
by the server or its operator (configuration, `IO.Error` text), never bytes a
client sent — except where noted. -/
inductive Event where
  | request (e : RequestEvent)
  /-- The listener is up. -/
  | listening (origin : String)
  /-- A startup precondition failed; the server will not serve. -/
  | startupRefused (e : StartupError)
  /-- A handler threw past the typed channel and was answered 500. The text is
  the `IO.Error`'s — server code wrote it, but it may quote anything that code
  had in hand. -/
  | handlerThrew (id : RequestId) (target : Target) (error : String)
  /-- A transport-level failure (`Std.Http` `onFailure`). -/
  | transportFailure (error : String)
  /-- `Cookie:` pairs that did not parse — by reason and byte length only. -/
  | cookiesRejected (id : RequestId) (rejected : List (String × Nat))
  /-- **What a route program emitted** (`Effect.emit`): a
  client-skew verdict (only a hex prefix of the client's declared
  identity is kept, `Ndugueo.Api.hashPrefix`) or an application's note.
  Rendered by `Emission.toJson` — the one renderer both hosts use. -/
  | emitted (e : Emission)
  /-- Migrations applied at boot, by name, and how many were already applied. -/
  | migrated (applied : List String) (alreadyApplied : Nat)
  /-- An application-specific startup fact, named by the app. -/
  | startup (app what detail : String)
  /-- **The untyped response channel, counted** (`Ndugueo.WireFields`,
  2026-11-10): a routed response carried these fields through
  `Envelope.headers`, by name (lower-case) — never their values. One event per
  such response, so which routes still use the escape hatch, and for what, is
  a query over the event log. -/
  | untypedFields (id : RequestId) (target : Target) (names : List String)

/-! ## Rendering: JSON lines -/

/-- A natural number, as JSON. -/
def natJ (n : Nat) : JsonValue := Json.encode n

private def nsObj (ps : Phases) : JsonValue :=
  .obj (ps.spans.map fun (p, d) => (p.name, natJ d))

/-- The `request` event's JSON object. Its string values are the target's
render (a route pattern or a fixed word) and fixed field names — nothing else.
Members in this order (`Lean.Json` sorted them). -/
@[no_expose] def RequestEvent.toJson (e : RequestEvent) : JsonValue :=
  let base : List (String × JsonValue) :=
    [ ("event", .str "request"), ("id", natJ e.id.n), ("target", .str e.target.render)
    , ("status", natJ e.status), ("phases_ns", nsObj e.phases)
    , ("total_ns", natJ e.phases.total) ]
  .obj (base ++ (match e.db with | some d => [("db", Json.encode d)] | none => []))

def Event.toJson : Event → JsonValue
  | .request e => e.toJson
  | .listening o => strObj [("event", "listening"), ("origin", o)]
  | .startupRefused e => strObj [("event", "startup-refused"),
      ("precondition", e.precondition), ("detail", e.detail), ("remedy", e.remedy)]
  | .handlerThrew i t err => .obj [("event", .str "handler-threw"), ("id", natJ i.n),
      ("target", .str t.render), ("error", .str err)]
  | .transportFailure err => strObj [("event", "transport-failure"), ("error", err)]
  | .cookiesRejected i rs => .obj [("event", .str "rejected-cookie-pairs"), ("id", natJ i.n),
      ("rejected", .arr (rs.map fun (r, n) => .obj [("reason", .str r), ("bytes", natJ n)]))]
  | .emitted e => e.toJson
  | .migrated as n => .obj [("event", .str "migrated"),
      ("applied", .arr (as.map .str)), ("already_applied", natJ n)]
  | .startup a w d => strObj [("event", "startup"), ("app", a), ("what", w), ("detail", d)]
  | .untypedFields i t ns => .obj [("event", .str "untyped-response-fields"), ("id", natJ i.n),
      ("target", .str t.render), ("names", .arr (ns.map .str))]

/-- One JSON line. -/
def Event.render (e : Event) : String := jsonText e.toJson

/-- Where events go. One function, so "where do logs go" has one answer. -/
abbrev Sink := Event → IO Unit

/-- **The default sink: one JSON line per event on stdout, flushed.** stdout
because the event stream IS this program's account of its work, for a
collector to read (the 12-factor "logs as event streams"); flushed because a
block-buffered stdout under redirection stays empty for the life of a server
(`Ndugueo.Diagnostics`, measured). Diagnostics that are not events keep going
to stderr through `logLine`. -/
def Sink.stdout : Sink := fun e => do
  let out ← IO.getStdout
  out.putStr (e.render ++ "\n")
  out.flush

/-! ## Server-Timing (W3C Server Timing) -/

/-- The `Server-Timing` field name (W3C Server Timing §3), spelled once. -/
def serverTimingFieldName : Std.Http.Header.Name := ⟨"server-timing", by decide, by decide⟩

/-- Milliseconds with three decimals, from nanoseconds — `dur` is in ms. -/
def msText (ns : Nat) : String :=
  let us := ns / 1000
  let frac := toString (us % 1000)
  s!"{us / 1000}.{"".pushn '0' (3 - frac.length)}{frac}"

#guard msText 12345678 == "12.345"
#guard msText 1000 == "0.001"
#guard msText 0 == "0.000"

/-- **The `Server-Timing` header value**, from the same measurements as the
event: one metric per phase that ran (`name;dur=ms`), and, when the connection
was metered, `db;dur=<ms in statements>;count=<statements>;rows=<rows>`.
`count` and `rows` are extension parameters, which the W3C grammar permits and
user agents ignore (§3, "server-timing-param"). The header carries durations
and counts only — no names of data, no ids. -/
def serverTiming (ps : Phases) (db : Option DbCounts) : String :=
  let phases := ps.spans.map fun (p, d) => s!"{p.name};dur={msText d}"
  let dbm := match db with
    | some d => [s!"db;dur={msText d.nanos};count={d.statements};rows={d.rows}"]
    | none => []
  ", ".intercalate (phases ++ dbm)

/-! ## Noninterference — the theorem with a counter -/

/-- Everything the server holds about a request: the parts the event may use
(method, path) and the parts it must not (query, headers, body). -/
structure RequestView where
  method : Method
  path : String
  rawQuery : String
  headers : List (String × String)
  body : String

/-- A logger: a request and the server's measurements, to a line. -/
abbrev Logger := RequestView → Measured → String

/-- **Noninterference**: the line depends on the request's method and path only.
Two requests differing in query, headers or body — where every secret a request
carries lives — give the same line. -/
def Noninterfering (log : Logger) : Prop :=
  ∀ v₁ v₂ m, v₁.method = v₂.method → v₁.path = v₂.path → log v₁ m = log v₂ m

/-- The target a request view reaches, by method and path — the same lookup the
dispatcher does (`findRoute`). Unmatched requests are `notFound` here; the
dispatcher refines them (static, 405) from the same two inputs. -/
def targetOf {Env : Type} (routes : List (AnyRoute Env)) (m : Method) (path : String) : Target :=
  match findRoute routes m path with
  | some r => .route (.ofRoute r)
  | none => .notFound

/-- The real logger: the event, rendered. -/
def eventLogger {Env : Type} (routes : List (AnyRoute Env)) : Logger :=
  fun v m => (Event.request (.of (targetOf routes v.method v.path) m)).render

/-- The plausible wrong logger: the access-log line every web server ships by
default — method, then the request target WITH its query. -/
def accessLogLine : Logger :=
  fun v m => s!"{v.method.httpName} {v.path}?{v.rawQuery} {m.status}"

/-- **The event line cannot leak a query, a header or a body**, and the default
access log can: two requests to `/callback` differing only in a query secret are told
apart by `accessLogLine` and not by `eventLogger`. -/
def eventLineSpec {Env : Type} (routes : List (AnyRoute Env)) : Formality.Spec Logger where
  prop := Noninterfering
  impl := eventLogger routes
  satisfies := by
    intro v₁ v₂ m hm hp
    simp only [eventLogger, hm, hp]
  counter := accessLogLine
  rejects := by
    intro h
    have := h ⟨.get, "/callback", "ticket=SECRET-A", [], ""⟩ ⟨.get, "/callback", "ticket=SECRET-B", [], ""⟩
      ⟨⟨0⟩, 200, {}, none⟩ rfl rfl
    simp only [accessLogLine] at this
    exact absurd this (by decide)

/-- **The route key is independent of the raw query** — a corollary stated on
its own because it is the property a reader looks for. -/
theorem targetOf_ignores_query {Env : Type} (routes : List (AnyRoute Env)) (v₁ v₂ : RequestView)
    (hm : v₁.method = v₂.method) (hp : v₁.path = v₂.path) :
    targetOf routes v₁.method v₁.path = targetOf routes v₂.method v₂.path := by
  rw [hm, hp]

/-- A route key names a route of the table it came from: `targetOf` mints only
from `findRoute`'s answer. -/
theorem targetOf_route_mem {Env : Type} (routes : List (AnyRoute Env)) (m : Method) (p : String)
    (k : RouteKey) (h : targetOf routes m p = .route k) :
    ∃ r ∈ routes, k.pattern.val = r.path ∧ k.method = r.method := by
  unfold targetOf at h
  split at h
  · rename_i r hr
    cases h
    exact ⟨r, List.mem_of_find?_eq_some hr, rfl, rfl⟩
  · cases h

end Ndugueo
