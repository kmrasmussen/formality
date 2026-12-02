-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.EventsThen
public import Spec

public section
@[expose] section

/-!
# What is provable about a route's events before its answer

`Ndugueo.EventsThen.answer` is `IO`: a task, two channels, a socket. What it
DECIDES is `EventsThen.step`, a total function it feeds every observation to
and whose actions it performs — so these theorems are about the decisions the
server takes, not about a model of them (the split `Ndugueo.Stream` and the
protocol layer's `Mcp.Cancel` made before this module, which absorbs the
latter's transport half).

| property | theorem | its `Formality.Spec` (the counter) |
|---|---|---|
| no event before the answer ⇒ the plain response, and nothing else is ever sent | `run_answer_first` | `plainSpec` (the transport that always streams) |
| every event before the answer is delivered, in order, then the answer, then nothing | `run_events_then_answer` | `lateSpec` (the transport that forwards an event emitted after the answer) |
| after a close, nothing more is sent; a close in flight cancels the work, once | `run_closed_silent`, `run_in_flight_closed` | `closeSpec` (the transport that keeps forwarding after the close) |
| a deadline asks the work to finish and still sends its answer | `run_deadline_answer` | — (a value, no plausible wrong twin worth pinning) |
| events of request A never reach request B | `mux_isolated` | `isolationSpec` (one shared phase for the endpoint) |
| the stream's last event carries the plain response's text | `finalTextOf_plain` | — (a definition's consequence) |
| a plain answer is byte-identical to the route returning that value | `answered_value` | — (`rfl`: the encoder and the envelope are the value's) |
| the document publishes both media types | `anyEventsRoute_documented` | — |

What is not here, and why: that `answer` performs exactly `step`'s actions
(read), that the work's thread is released on a cancellation (`handOver`,
checked by the MCP host's `McpCancelChecks`), that a closed socket is
noticed (the host's), and that the events cross the wire in order (Std.Http's
chunked writer; checked end to end by `eventsthentest` and `mcpndugueotest`).
-/

namespace Ndugueo.EventsThen

variable {Ev A : Type}

/-- The events a list of actions sends, in order. -/
def sentEvents : List (Action Ev A) → List Ev
  | [] => []
  | .send e :: as => e :: sentEvents as
  | _ :: as => sentEvents as

/-- How many times a list of actions cancels the work. -/
def cancels : List (Action Ev A) → Nat
  | [] => 0
  | .cancelWork :: as => cancels as + 1
  | _ :: as => cancels as

/-- What a list of actions puts on the wire — every action but `cancelWork`
and `finishWork`, which are the work's, not the client's. -/
def wire : List (Action Ev A) → List (Action Ev A)
  | [] => []
  | .cancelWork :: as => wire as
  | .finishWork :: as => wire as
  | a :: as => a :: wire as

/-! ## Laws of the plumbing -/

theorem runWith_append (st : Step Ev A) (p : Phase) (os qs : List (Observed Ev A)) :
    runWith st p (os ++ qs) =
      ((runWith st (runWith st p os).1 qs).1,
       (runWith st p os).2 ++ (runWith st (runWith st p os).1 qs).2) := by
  induction os generalizing p with
  | nil => simp [runWith]
  | cons o os ih => simp [runWith, ih, List.append_assoc]

theorem wire_append (as bs : List (Action Ev A)) : wire (as ++ bs) = wire as ++ wire bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [wire, ih]

theorem cancels_append (as bs : List (Action Ev A)) : cancels (as ++ bs) = cancels as + cancels bs := by
  induction as with
  | nil => simp [cancels]
  | cons a as ih => cases a <;> simp [cancels, ih] <;> omega

theorem cancels_map_send (es : List Ev) : cancels (es.map (Action.send (A := A))) = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [cancels, ih]

/-- **Once over, nothing more**: a finished or cancelled request's transport
does nothing, whatever it observes. -/
theorem run_finished (os : List (Observed Ev A)) : run .finished os = (.finished, []) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    show runWith step .finished (o :: os) = _
    simp only [runWith, step]
    rw [show runWith step .finished os = run .finished os from rfl, ih]; rfl

theorem run_cancelled (os : List (Observed Ev A)) : run .cancelled os = (.cancelled, []) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    show runWith step .cancelled (o :: os) = _
    cases o <;> simp only [runWith, step] <;>
      (rw [show runWith step .cancelled os = run .cancelled os from rfl, ih]; rfl)

/-- The events of a request, as the work hands them over. -/
def emitted (es : List Ev) : List (Observed Ev A) := es.map fun e => .item (.event e)

/-- Events while streaming: each forwarded, in order; the stream stays open. -/
theorem run_streaming_events (es : List Ev) :
    run .streaming (emitted (A := A) es) = (.streaming, es.map Action.send) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show runWith step .streaming (.item (.event e) :: emitted es) = _
    simp only [runWith, step]
    rw [show runWith step .streaming (emitted (A := A) es) = run .streaming (emitted es) from rfl, ih]
    rfl

/-! ## The rules -/

/-- **No event before the answer: the plain response, and nothing else, ever.**
Whatever follows the answer — a late event from a background task, a close, a
deadline — the transport answers `respond a` and does nothing more. With
`answered_value`, the plain response is byte-identical to a route that returns
`a` without the capability. -/
theorem run_answer_first (a : A) (rest : List (Observed Ev A)) :
    run .pending (.item (.done a) :: rest) = (.finished, [.respond a]) := by
  show runWith step .pending (.item (.done a) :: rest) = _
  simp only [runWith, step]
  rw [show runWith step .finished rest = run .finished rest from rfl, run_finished]; rfl

/-- **Events, then the answer, then nothing** (Streamable HTTP, "Receiving
Messages": notifications "before the final response", which "SHOULD terminate
the stream"). A request whose work emits `e :: es` and then answers `a` is
answered: the head committed, every event sent in the order emitted, the answer
as the last event — and whatever follows (a late event, a close) adds nothing.
The work is not cancelled. -/
theorem run_events_then_answer (e : Ev) (es : List Ev) (a : A) (rest : List (Observed Ev A)) :
    run .pending (emitted (e :: es) ++ .item (.done a) :: rest) =
      (.finished, .commit :: (e :: es).map Action.send ++ [.final a]) := by
  show runWith step .pending (.item (.event e) :: (emitted es ++ .item (.done a) :: rest)) = _
  simp only [runWith, step]
  rw [runWith_append,
    show runWith step .streaming (emitted (A := A) es) = run .streaming (emitted es) from rfl,
    run_streaming_events]
  simp only [runWith, step]
  rw [show runWith step .finished rest = run .finished rest from rfl, run_finished]
  simp

/-- **A close: nothing more is sent, whatever the work does.** For every phase
and every trace, what reaches the wire with a close in it — and anything at all
after the close — is exactly what reached it before the close (Streamable HTTP,
"Cancellation": the server "MUST NOT send any further messages for it"). -/
theorem run_closed_silent (p : Phase) (pre post : List (Observed Ev A)) :
    wire (run p (pre ++ .closed :: post)).2 = wire (run p pre).2 := by
  show wire (runWith step p (pre ++ .closed :: post)).2 = _
  rw [runWith_append]
  show wire ((run p pre).2 ++ (run (run p pre).1 (.closed :: post)).2) = _
  rw [wire_append]
  cases h : (run p pre).1 with
  | pending =>
    show _ ++ wire (runWith step .pending (.closed :: post)).2 = _
    simp only [runWith, step]
    rw [show runWith step .cancelled post = run .cancelled post from rfl, run_cancelled]
    simp [wire]
  | streaming =>
    show _ ++ wire (runWith step .streaming (.closed :: post)).2 = _
    simp only [runWith, step]
    rw [show runWith step .cancelled post = run .cancelled post from rfl, run_cancelled]
    simp [wire]
  | finished => rw [run_finished]; simp [wire]
  | cancelled => rw [run_cancelled]; simp [wire]

/-- **A close while the work is in flight cancels it, once** ("Closing the SSE
response stream MUST be treated by the server as cancellation of that
request"): the events emitted before it were sent, in order, then the work is
cancelled, and nothing follows — whatever the work does afterwards. -/
theorem run_in_flight_closed (e : Ev) (es : List Ev) (post : List (Observed Ev A)) :
    run .pending (emitted (e :: es) ++ .closed :: post) =
      (.cancelled, .commit :: (e :: es).map Action.send ++ [.cancelWork]) := by
  show runWith step .pending (.item (.event e) :: (emitted es ++ .closed :: post)) = _
  simp only [runWith, step]
  rw [runWith_append,
    show runWith step .streaming (emitted (A := A) es) = run .streaming (emitted es) from rfl,
    run_streaming_events]
  simp only [runWith, step]
  rw [show runWith step .cancelled post = run .cancelled post from rfl, run_cancelled]
  simp

theorem run_in_flight_closed_once (e : Ev) (es : List Ev) (post : List (Observed Ev A)) :
    cancels (run .pending (emitted (e :: es) ++ .closed :: post)).2 = 1 := by
  rw [run_in_flight_closed]
  simp [cancels, cancels_append, cancels_map_send]

/-- **A close before anything was sent cancels the work too** — the client
that leaves while the work is silent. -/
theorem run_pending_closed (post : List (Observed Ev A)) :
    run .pending (.closed :: post) = (.cancelled, [.cancelWork]) := by
  show runWith step .pending (.closed :: post) = _
  simp only [runWith, step]
  rw [show runWith step .cancelled post = run .cancelled post from rfl, run_cancelled]; rfl

/-- **A deadline keeps the answer**: the work is asked to finish (`finishWork`,
not `cancelWork`: its hand-overs are still taken), the events it
emits meanwhile are sent, and its answer is the last event (MCP's graceful
`subscriptions/listen` closure: the closing result is sent). -/
theorem run_deadline_answer (es : List Ev) (a : A) (rest : List (Observed Ev A)) :
    run .streaming (.deadline :: emitted es ++ .item (.done a) :: rest) =
      (.finished, .finishWork :: es.map Action.send ++ [.final a]) := by
  show runWith step .streaming (.deadline :: (emitted es ++ .item (.done a) :: rest)) = _
  simp only [runWith, step]
  rw [runWith_append,
    show runWith step .streaming (emitted (A := A) es) = run .streaming (emitted es) from rfl,
    run_streaming_events]
  simp only [runWith, step]
  rw [show runWith step .finished rest = run .finished rest from rfl, run_finished]
  simp

/-! ## With teeth -/

/-- **The plain-response property**, over a decision procedure: an answer
before any event is `respond a` and nothing else, whatever follows; and — so
a transport that never answers does not pass — that is what it does. -/
def PlainWhenFirst (st : Step Ev A) : Prop :=
  ∀ (a : A) (rest : List (Observed Ev A)), (runWith st .pending (.item (.done a) :: rest)).2 = [.respond a]

/-- **The plausible wrong transport**: it always opens a stream — what most
SDKs do, and what changes the bytes of every route that never emits: the
content type, the framing, the status an error was answered with. -/
def alwaysStreams : Step Ev A
  | .pending, .item (.done a) => (.finished, [.commit, .final a])
  | p, o => step p o

/-- **Byte-identity, with teeth**: `step` answers plainly when nothing was
emitted; the transport that always streams does not. -/
def plainSpec : Formality.Spec (Step Nat Nat) where
  prop := PlainWhenFirst
  impl := step
  satisfies := fun a rest => by
    show (run .pending (.item (.done a) :: rest)).2 = _
    rw [run_answer_first]
  counter := alwaysStreams
  rejects := by
    intro h
    have := h 7 []
    revert this
    decide

/-- **Nothing after the answer**, over a decision procedure: every event
emitted before it is sent in order, then the answer — and an event that
arrives after the answer (a background task still holding `emit`) is not
sent. -/
def NothingAfter (st : Step Ev A) : Prop :=
  ∀ (e : Ev) (es : List Ev) (a : A) (rest : List (Observed Ev A)),
    (runWith st .pending (emitted (e :: es) ++ .item (.done a) :: rest)).2 =
      .commit :: (e :: es).map Action.send ++ [.final a]

/-- **The plausible wrong transport**: it forwards whatever the work emits,
answered or not, trusting the connection to have ended — the shape of a
transport that reads its channel until it closes. -/
def forwardsLate : Step Ev A
  | .finished, .item (.event e) => (.finished, [.send e])
  | p, o => step p o

def lateSpec : Formality.Spec (Step Nat Nat) where
  prop := NothingAfter
  impl := step
  satisfies := fun e es a rest => by
    show (run .pending (emitted (e :: es) ++ .item (.done a) :: rest)).2 = _
    rw [run_events_then_answer]
  counter := forwardsLate
  rejects := by
    intro h
    have := h 1 [] 2 [.item (.event 3)]
    revert this
    decide

/-- **Cancellation**, over a decision procedure: nothing reaches the wire
after a close; a close in flight cancels the work; and — so that a transport
sending nothing passes nothing — an uninterrupted request's events and answer
are all sent. -/
def CancelsOnClose (st : Step Ev A) : Prop :=
  (∀ p (pre post : List (Observed Ev A)),
      wire (runWith st p (pre ++ .closed :: post)).2 = wire (runWith st p pre).2) ∧
  (∀ (e : Ev) (es : List Ev) (post : List (Observed Ev A)),
      Action.cancelWork ∈ (runWith st .pending (emitted (e :: es) ++ .closed :: post)).2) ∧
  NothingAfter st

/-- **The plausible wrong transport**: it notices the close and cancels the
work, but keeps forwarding what the work emits afterwards, trusting the
connection to drop it — the protocol layer's live path before 2026-11-12. -/
def keepsStreaming : Step Ev A
  | .cancelled, .item (.event e) => (.cancelled, [.send e])
  | .cancelled, .item (.done a) => (.finished, [.final a])
  | p, o => step p o

def closeSpec : Formality.Spec (Step Nat Nat) where
  prop := CancelsOnClose
  impl := step
  satisfies := by
    refine ⟨fun p pre post => run_closed_silent p pre post, fun e es post => ?_, lateSpec.satisfies⟩
    show Action.cancelWork ∈ (run .pending (emitted (e :: es) ++ .closed :: post)).2
    rw [run_in_flight_closed]; simp
  counter := keepsStreaming
  rejects := by
    intro h
    have := h.1 .pending [.item (.event 1)] [.item (.event 7)]
    revert this
    decide

/-! ## Isolation: events of one request never reach another

The driver creates each request's channel, context and phase inside
`EventsThen.answer`, so one request's work holds no handle on another's
stream. The statement, over a transport model with many requests: the
observations of all requests arrive interleaved, each tagged with its
request, and the transport keeps a phase per request. What request `r` is
sent is exactly what the machine decides from `r`'s own observations. -/

section Mux

variable {ρ : Type} [DecidableEq ρ]

/-- A transport serving many requests: their observations interleaved, each
tagged with its request; its actions, tagged likewise. -/
abbrev Transport (ρ Ev A : Type) := List (ρ × Observed Ev A) → List (ρ × Action Ev A)

/-- **The driver's shape, as a model**: one phase per request. -/
def muxFrom (phases : ρ → Phase) : List (ρ × Observed Ev A) → List (ρ × Action Ev A)
  | [] => []
  | (r, o) :: t =>
    let (p', acts) := step (phases r) o
    acts.map (r, ·) ++ muxFrom (fun r' => if r' = r then p' else phases r') t

/-- Every request starts pending. -/
def mux : Transport ρ Ev A := muxFrom fun _ => .pending

/-- What one request contributes to a tagged list. -/
def only {β : Type} (r : ρ) (l : List (ρ × β)) : List β :=
  l.filterMap fun (r', b) => if r' = r then some b else none

theorem only_append {β : Type} (r : ρ) (l l' : List (ρ × β)) : only r (l ++ l') = only r l ++ only r l' := by
  simp [only, List.filterMap_append]

theorem only_map_self {β : Type} (r : ρ) (bs : List β) : only r (bs.map (r, ·)) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp_all [only]

theorem only_map_other {β : Type} {r r' : ρ} (h : r' ≠ r) (bs : List β) : only r (bs.map (r', ·)) = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp_all [only]

theorem muxFrom_only (phases : ρ → Phase) (t : List (ρ × Observed Ev A)) (r : ρ) :
    only r (muxFrom phases t) = (runWith step (phases r) (only r t)).2 := by
  induction t generalizing phases with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨r', o⟩ := x
    simp only [muxFrom]
    rw [only_append, ih]
    by_cases h : r' = r
    · subst h
      have hc : only r' ((r', o) :: t) = o :: only r' t := by simp [only]
      rw [only_map_self, hc]
      simp [runWith]
    · rw [only_map_other h]
      have : only r ((r', o) :: t) = only r t := by simp [only, h]
      rw [this]
      simp [Ne.symm h]

/-- **Events of request A never reach request B**: in the model of the
driver, what request `r` is sent is the machine's decision over `r`'s own
observations, whatever the other requests emit, answer or close, and however
they are interleaved with `r`'s. -/
theorem mux_isolated (t : List (ρ × Observed Ev A)) (r : ρ) :
    only r (mux t) = (run .pending (only r t)).2 :=
  muxFrom_only _ t r

/-- The property, over transports: per request, the machine's decision over
that request's observations. -/
def Isolated (T : Transport ρ Ev A) : Prop :=
  ∀ t r, only r (T t) = (run .pending (only r t)).2

/-- **The plausible wrong transport**: ONE phase for the endpoint, as a
transport that keeps "the stream" in one shared slot — a subscription channel
reused for progress, say — would. Each action is tagged with the request whose
observation caused it, so nothing is sent to an uninvolved request; the defect
is that one request's events change how another is answered. -/
def sharedPhase : Transport ρ Ev A := fun t =>
  let rec go : Phase → List (ρ × Observed Ev A) → List (ρ × Action Ev A)
    | _, [] => []
    | p, (r, o) :: t => let (p', acts) := step p o; acts.map (r, ·) ++ go p' t
  go .pending t

/-- **Isolation, with teeth**: two requests, `1` streaming an event, then `2`
answering without one. Per request, `2` must be answered plainly; the shared
phase sends `2`'s answer as the last event of a stream `2` never opened. -/
def isolationSpec : Formality.Spec (Transport Nat Nat Nat) where
  prop := Isolated
  impl := mux
  satisfies := mux_isolated
  counter := sharedPhase
  rejects := by
    intro h
    have := h [(1, .item (.event 5)), (2, .item (.done 9))] 2
    revert this
    decide

end Mux

end Ndugueo.EventsThen

namespace Ndugueo

open EventsThen

/-! ## The route -/

/-- **A plain answer is byte-identical to the route without the capability**:
`Answered.value a`'s result — its JSON and its envelope — is exactly what
`RouteResult.ofOk` makes of `a` under the route's own envelope. The dispatcher
then plans and sends it as any response (`WireResponse`), so the status, the
fields and the content are a route returning `a`'s. -/
theorem answered_value {Ev A : Type} [ApiType Ev] [ApiType A] (envelopeOf : A → Envelope) (a : A) :
    RouteResult.ofOk (Answered.envelope (Ev := Ev) envelopeOf) (Answered.value a) =
      RouteResult.ofOk envelopeOf a := rfl

/-- **The stream's last event is the plain response's text**: whenever the
plain answer's content is text (every envelope a route builds), the final
event carries exactly that text — so JSON and SSE cannot disagree about an
answer (the protocol layer's `response_json_stream_agree`, now the framework's). -/
theorem finalTextOf_plain {A : Type} [Json.Encode A] (envelopeOf : A → Envelope) (a : A)
    (mt : Rfc9110.MediaType) (t : String)
    (h : (envelopeOf a).bodyPlan (Rfc8259.jsonText (Json.encode a)) = .bytes mt t) :
    finalTextOf envelopeOf a = t := by
  unfold finalTextOf; rw [h]

/-- **An events route is documented with both media types**: its success
response carries the answer's schema (as `application/json`) and the events'
(`precededBy`, published as the `text/event-stream` alternative), and it is
refused in the API form. -/
theorem anyEventsRoute_documented {Env Deps In Ev A Err : Type}
    [ApiType In] [ApiType Ev] [ApiType A] [ApiErrorLike Err]
    (provide : Env → Deps) (envelopeOf : A → Envelope) (r : Route Deps In (EventsThen Ev A) Err)
    (h : r.program = none) :
    (anyEventsRoute provide envelopeOf r h).successResponse.content.map (·.schema) =
        some (Json.Schema.schemaOf A) ∧
      (anyEventsRoute provide envelopeOf r h).successResponse.precededBy = some (Json.Schema.schemaOf Ev) ∧
      (anyEventsRoute provide envelopeOf r h).kind = .api :=
  ⟨rfl, rfl, rfl⟩

end Ndugueo
