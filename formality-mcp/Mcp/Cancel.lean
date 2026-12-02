-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Server

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

universe u

/-!
# `Mcp.Cancel` — a cancelled request's progress reaches no transport

## What the specification asks, and of whom

MCP's cancellation rules split by party and by transport
(`basic/patterns/cancellation`, `basic/transports/streamable-http` §Cancellation,
`basic/transports/stdio` §Cancellation):

| | Streamable HTTP | stdio |
|---|---|---|
| **client** signals | by **closing the request's SSE response stream** ("No `notifications/cancelled` message is required or expected") | by **sending `notifications/cancelled`** naming the request id (MUST: "There is no per-request stream to close") |
| **server** | MUST treat the close as cancellation; SHOULD stop work as soon as practical; **MUST NOT send any further messages for it** | SHOULD stop processing, free resources, not send a response |

The server half is the MUST (the catalogue's `http/cancellation` row); this
module states the dispatcher's part of it. The client half is in
`Mcp.Client` (`ClientNotification.cancelled`, the stdio client) and
`McpHttpClient` (see its docstring for what the HTTP client cannot do yet).

## The transport's half is Ndugueo's (since 2026-11-21)

This module once also held the TRANSPORT's machine — one
request's stream observing a notification, the reply or a close, and deciding
what is sent and whether the work is cancelled — with `run_closed_silent`,
`run_in_flight_closed`, `run_answered` and `closeSpec`. That rule is not MCP's:
any route that reports progress before its answer has it. It moved to Ndugueo,
generalized (`Ndugueo.EventsThen.step`: a request may also be answered plainly
when nothing preceded its answer, and a deadline asks the work to finish), and
the live HTTP path performs that machine; its theorems are in
`Ndugueo.EventsThenTheory` (`run_closed_silent`, `run_in_flight_closed`,
`run_events_then_answer`, `closeSpec`, `lateSpec`, `plainSpec`,
`isolationSpec`). Keeping a second copy here would be a machine no transport
runs, cited as evidence of what the server does.

What stays is the DISPATCHER's half, because a handler emits through
`Mcp.mkCall`, not through the transport: `mkCall_cancelled_silent` — a
cancelled request's `progress` hands the transport nothing — with `callSpec`,
whose counter is the builder that forgets to ask.

## What is not provable, and how it is covered

* **That the work stopped.** A Lean task cannot be killed; a handler that
  never consults `Call.cancelled` runs to completion. What is stated is that
  the handler is TOLD (`Call.cancelled` is the scope's), and that nothing it
  does afterwards reaches the client. That the handler then stops is the
  handler's; that the token is set when the socket closes is the host's
  (Ndugueo's connection context, `Std.Http`'s loop). Covered by `mcptest`'s
  cancellation checks: a fixture tool held on a rendezvous observes the
  cancellation, its later progress and reply are recorded as never sent, and
  the dispatcher's task ends — in process, and through a real socket that a
  client closes.
* **"As soon as practical"** is timing (catalogue class 3).
-/

open Rfc8259 (JsonValue)

namespace Mcp.Cancel

/-! ## The dispatcher: a cancelled request's progress reaches no transport -/

/-- A transport that records every notification handed to it, and answers
`cancelled` with `c`. -/
def recorder (c : Bool) : Scope (StateM (List Notification)) :=
  ⟨fun n => modify (· ++ [n]), pure c⟩

/-- **A cancelled request's `progress` hands the transport nothing**, whatever
the request, whatever the progress. -/
theorem mkCall_cancelled_silent (rm : RequestMeta) (ins : InputResponses) (st : Option String)
    (p : Nat) (t : Option Nat) (msg : Option String) :
    (((mkCall (recorder true) rm ins st false).progress p t msg).run []).2 = [] := by
  unfold mkCall
  cases rm.progressToken <;> rfl

/-- And the handler is told: its `Call.cancelled` is the transport's. -/
theorem mkCall_cancelled {m : Type → Type u} [Monad m] (sc : Scope m) (rm : RequestMeta)
    (ins : InputResponses) (st : Option String) (logs : Bool) :
    (mkCall sc rm ins st logs).cancelled = sc.cancelled := rfl

/-- How a dispatcher builds a handler's `Call` from the request's transport. -/
abbrev CallBuilder :=
  Scope (StateM (List Notification)) → RequestMeta → InputResponses → Option String → Bool →
    Call (StateM (List Notification))

/-- A request that asked for progress (token `1`). -/
def progressRequest : RequestMeta :=
  { protocolVersion := Mcp.protocolVersion
    clientCapabilities := { experimental := none, roots := none, sampling := none, elicitation := none
                            extensions := none }
    clientInfo := none, logLevel := none, progressToken := some (.num (.ofNat 1)) }

/-- The property, over call builders: a cancelled request's progress is never
handed to the transport; and — so that the builder dropping all progress does
not pass — a live request that asked for progress has it handed over. -/
def SilentWhenCancelled (b : CallBuilder) : Prop :=
  (∀ rm ins st p t msg, (((b (recorder true) rm ins st false).progress p t msg).run []).2 = []) ∧
  (((b (recorder false) progressRequest .empty none true).progress 1 none none).run []).2 ≠ []

/-- **The plausible wrong builder**: `mkCall` before cancellation existed —
progress bound to the request's token, never asking whether the request is
still wanted. -/
def mkCallUnasked : CallBuilder := fun sc rm ins st _logs =>
  { requestMeta := rm, inputResponses := ins, state := st
    progress := fun p t msg => match rm.progressToken with
      | some tok => sc.emit (progressNotification tok p t msg)
      | none => pure ()
    cancelled := sc.cancelled }

/-- **The dispatcher's half, with teeth.** -/
def callSpec : Formality.Spec CallBuilder where
  prop := SilentWhenCancelled
  impl := mkCall
  satisfies := ⟨mkCall_cancelled_silent, by
    unfold mkCall progressRequest recorder
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet]⟩
  counter := mkCallUnasked
  rejects := by
    intro h
    apply absurd (h.1 progressRequest .empty none 1 none none)
    unfold mkCallUnasked progressRequest recorder
    simp [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

end Mcp.Cancel
