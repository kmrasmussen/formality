-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Step
public import Effects.Codec
public import Spec
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Effects.Step
import all Effects.Codec

#lean_free_at_runtime

public section

/-! **Exposed bodies**: `Serves`, `Answers`, `Faithful`.
Each is a specification (Prop), a type-level construction, a wire format
(`Codec`), or the effect language's semantics: a predicate's body is its
statement, and a type-level construction is one code elsewhere is typed
against. -/

/-!
# `Effects.Boundary` — a step machine across a host boundary, as bytes

A Worker host sees bytes. The module hands it the bytes of the operation a
step is waiting on (`Step.request`); the host performs the operation and hands
back the bytes of the answer; the module decodes them and continues
(`Step.feed`) — or, if they do not decode, stops with a `Fault` and never
continues with a made-up value.

## The wire

A signature crosses when it has a codec for its operations and one for each
operation's answer (`Sig.Wire`): deterministic CBOR (`Effects.Codec`), so the
host speaks RFC 8949 and the round trip is `Codec.decode_encode`. A signature
extended by declared primitives gets its wire from its parts
(`Effects.Declared`).

## What is proved

The byte-level driver `Step.interpWire` is the step machine and nothing more:

* `interpWire_eq` — **unconditionally**, driving over the wire is driving the
  step with a handler that sends the request's bytes, decodes the reply, and
  faults on a reply that does not decode. No premise about the host at all.
* `interpWire_toStep` — so if the host `Serves` a handler (every reply decodes,
  and to what the handler would answer), driving a program across the
  boundary **is** `Program.interp handle`, in any lawful monad. Every theorem
  about a program — its footprint, its behaviour against a model, the safety
  theorems of `Effects.Safety` — therefore holds of what the module does
  across the boundary, relative to the host serving it.
* `driveWire_toStep`, `traceWire_toStep` — the earlier experiment's two
  statements, at a pure host: the result is `interp`, the operations
  asked for are `trace`.
* `driveWire_fault` — an undecodable answer is a fault carrying the operation
  and the bytes; never a value.
* `refHost_answers` — the reference host (decode the request, answer, encode)
  satisfies `Answers` whenever its answers fit. This is the specification of
  the JavaScript driver: it must behave as `refHost` does.
* `faithful` — a `Formality.Spec` over steppers. Its counter is the shortcut
  the experiment named: answer one operation inside the module (it is "only" the
  clock), which leaves every result unchanged and is rejected because the
  trace loses the operation. Generic: for every signature and every
  operation, not one example.

## What is not proved, and is the host's

That a real host serves its handler — answers every request with bytes the
module decodes, and to exactly what the handler would answer (`Serves`) — is
the host's obligation, not a theorem here. It becomes an axiom on the Worker
side, as `Tls.opensslVerifiesPeer` is on the TLS side.
-/

namespace Effects

universe u v

/-- **How a signature crosses a host boundary**: a codec for its operations,
and one for each operation's answer. -/
class Sig.Wire (σ : Sig.{u}) where
  op : Codec σ.Op
  ret : (o : σ.Op) → Codec (σ.Ret o)

/-- **A wire every value crosses**: the operation codec
and every answer codec are `Codec.Total` — because the payload types carry
their bound (`Effects.Bounded`: `Bytes n`, `Text n`, `Seq α n` with
`n < 2 ^ 64`, fixed-width integers), not because anything checks at run time.
On such a wire the boundary's theorems need no `Fits` premise
(`refHost_answers_total`, `feed_encode_total`, `refHostM_serves_total`), and
the module never sends the empty-bytes refusal (`encodeOp_total`,
`encodeOp_ne_empty`): an oversized operation is not a run-time fault here,
it is a value the program could not have built. -/
class Sig.TotalWire (σ : Sig.{u}) extends Sig.Wire σ where
  op_total : op.Total
  ret_total : ∀ o, (ret o).Total

/-- **The host answered an operation with bytes that are not an encoding of
its result type.** The computation stops here: what it would have done next
needs an answer it does not have. Both halves as the bytes that crossed —
the request the module sent and the reply it could not read — so a fault is
in `Type` at every signature, and is reported to the host as it saw it. -/
structure Fault where
  request : ByteArray
  answer : ByteArray
  deriving BEq

namespace Step

variable {σ : Sig.{u}} [Sig.Wire σ] {α : Type}

/-- The bytes of an operation. -/
abbrev encodeOp (o : σ.Op) : ByteArray := (Sig.Wire.op (σ := σ)).encode o

/-- An answer's bytes, read for `o`: its value, or a fault. -/
def answerOf (o : σ.Op) (b : ByteArray) : Except Fault (σ.Ret o) :=
  match (Sig.Wire.ret o).decode b with
  | some r => .ok r
  | none => .error ⟨encodeOp o, b⟩

/-! `answerOf`, as equations: its two cases, and the round trip
that is its specification — an answer encoded by the operation's return codec
reads back as itself. A proof cites these; the body is not exposed. -/

theorem answerOf_of_decode {o : σ.Op} {b : ByteArray} {r : σ.Ret o}
    (h : (Sig.Wire.ret o).decode b = some r) : answerOf o b = .ok r := by
  simp [answerOf, h]

theorem answerOf_of_decode_none {o : σ.Op} {b : ByteArray} (h : (Sig.Wire.ret o).decode b = none) :
    answerOf o b = .error ⟨encodeOp o, b⟩ := by
  simp [answerOf, h]

theorem answerOf_encode (o : σ.Op) (r : σ.Ret o) (h : (Sig.Wire.ret o).Fits r) :
    answerOf o ((Sig.Wire.ret o).encode r) = .ok r :=
  answerOf_of_decode (Codec.decode_encode _ _ h)

/-- **What the host is asked for**: the bytes of the pending operation, or
`none` when the step has finished. -/
def request : Step σ α → Option ByteArray
  | .done _ => none
  | .ask o _ => some (encodeOp o)

/-- **Resume with the host's answer bytes.** A finished step is left as it is
(the host's obligation is not to feed one; doing so changes nothing). -/
def feed : Step σ α → ByteArray → Except Fault (Step σ α)
  | .done a, _ => .ok (.done a)
  | .ask o k, b => (answerOf o b).map k

/-- **Drive a step across the boundary**: each request's bytes go to `host`,
each reply is decoded, the first reply that does not decode is a fault. -/
def interpWire {m : Type → Type v} [Monad m] (host : ByteArray → m ByteArray) :
    Step σ α → ExceptT Fault m α
  | .done a => pure a
  | .ask o k => do
      let r ← ExceptT.mk (answerOf o <$> host (encodeOp o))
      interpWire host (k r)

/-- **Unconditionally**, driving over the wire is driving the step with the
handler "send, decode, fault on failure". -/
theorem interpWire_eq {m : Type → Type v} [Monad m] (host : ByteArray → m ByteArray) (s : Step σ α) :
    s.interpWire host = s.interp (fun o => ExceptT.mk (answerOf o <$> host (encodeOp o))) := by
  induction s with
  | done a => rfl
  | ask o k ih => simp only [interpWire, interp, ih]

/-- **A host serves a handler**: every reply to an operation's request decodes,
and to what the handler would answer — in the host's own monad, so a host
whose answers depend on state (a clock, a database) is included. -/
@[expose] def Serves {m : Type → Type v} [Monad m] (host : ByteArray → m ByteArray)
    (handle : (o : σ.Op) → m (σ.Ret o)) : Prop :=
  ∀ o, answerOf o <$> host (encodeOp o) = Except.ok <$> handle o

/-- Driving a step across a host that serves `handle` is `interp handle`,
never a fault. -/
theorem interpWire_of_serves {m : Type → Type v} [Monad m] [LawfulMonad m]
    {host : ByteArray → m ByteArray} {handle : (o : σ.Op) → m (σ.Ret o)}
    (h : Serves host handle) (s : Step σ α) :
    s.interpWire host = ExceptT.lift (s.interp handle) := by
  rw [interpWire_eq, ← interp_lift]
  congr 1
  funext o
  rw [h o]
  rfl

/-! ### At a pure host -/

/-- Drive with a host that is a function of the request. -/
def driveWire (host : ByteArray → ByteArray) (s : Step σ α) : Except Fault α :=
  (s.interpWire (m := Id) host).run

/-- The operations asked for across the boundary, until the step finishes or
faults. -/
def traceWire (host : ByteArray → ByteArray) : Step σ α → List σ.Op
  | .done _ => []
  | .ask o k => o :: match answerOf o (host (encodeOp o)) with
    | .ok r => traceWire host (k r)
    | .error _ => []

/-- **A pure host answers as `answer` does**: the bytes it returns for each
operation's request decode to `answer o`. -/
@[expose] def Answers (host : ByteArray → ByteArray) (answer : (o : σ.Op) → σ.Ret o) : Prop :=
  ∀ o, (Sig.Wire.ret o).decode (host (encodeOp o)) = some (answer o)

theorem answerOf_of_answers {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Answers host answer) (o : σ.Op) : answerOf o (host (encodeOp o)) = .ok (answer o) := by
  simp [answerOf, h o]

/-- A pure host that answers as `answer` does serves it, at `Id`. -/
theorem serves_of_answers {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Answers host answer) : Serves (m := Id) host answer := fun o =>
  answerOf_of_answers h o

theorem driveWire_eq_drive {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Answers host answer) (s : Step σ α) : s.driveWire host = .ok (s.drive answer) := by
  simp only [driveWire, interpWire_of_serves (serves_of_answers h), drive_eq_interp]
  rfl

theorem traceWire_eq_trace {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Answers host answer) (s : Step σ α) : s.traceWire host = s.trace answer := by
  induction s with
  | done a => rfl
  | ask o k ih => simp only [traceWire, trace, answerOf_of_answers h o, ih]

/-- **An answer that does not decode is a fault**, carrying the operation and
the bytes. -/
theorem driveWire_fault (host : ByteArray → ByteArray) (o : σ.Op) (k : σ.Ret o → Step σ α)
    (hbad : (Sig.Wire.ret o).decode (host (encodeOp o)) = none) :
    (Step.ask o k).driveWire host = .error ⟨encodeOp o, host (encodeOp o)⟩ := by
  have : (answerOf o <$> (host (encodeOp o) : Id ByteArray) : Id _)
      = (answerOf o (host (encodeOp o)) : Id _) := rfl
  simp only [driveWire, interpWire, ExceptT.run_bind, ExceptT.run_mk, this, answerOf, hbad]
  rfl

/-- And so is a fed answer that does not decode. -/
theorem feed_fault (o : σ.Op) (k : σ.Ret o → Step σ α) (b : ByteArray)
    (hbad : (Sig.Wire.ret o).decode b = none) : (Step.ask o k).feed b = .error ⟨encodeOp o, b⟩ := by
  simp [feed, answerOf, hbad, Except.map]

/-- Feeding the encoding of an answer continues with that answer. -/
theorem feed_encode (o : σ.Op) (k : σ.Ret o → Step σ α) (r : σ.Ret o)
    (hr : (Sig.Wire.ret o).Fits r) : (Step.ask o k).feed ((Sig.Wire.ret o).encode r) = .ok (k r) := by
  simp [feed, answerOf, Codec.decode_encode _ _ hr, Except.map]

/-! ### The reference host: what a JavaScript driver must be -/

/-- **The reference host**: decode the request, answer it, encode the answer.
A request that does not decode gets an empty reply — which no answer codec
accepts as an answer, so the module faults rather than guessing. -/
def refHost (answer : (o : σ.Op) → σ.Ret o) (b : ByteArray) : ByteArray :=
  match (Sig.Wire.op (σ := σ)).decode b with
  | some o => (Sig.Wire.ret o).encode (answer o)
  | none => .empty

/-- The reference host answers as `answer` does, whenever the operations and
their answers fit CBOR's limits. -/
theorem refHost_answers (answer : (o : σ.Op) → σ.Ret o)
    (hop : ∀ o, (Sig.Wire.op (σ := σ)).Fits o) (hret : ∀ o, (Sig.Wire.ret o).Fits (answer o)) :
    Answers (refHost answer) answer := by
  intro o
  simp only [refHost, encodeOp, Codec.decode_encode _ _ (hop o)]
  exact Codec.decode_encode _ _ (hret o)

/-- The monadic reference host serves its handler, when every operation and
every answer fits (all fixed-width answer codecs: `Codec.Total`). -/
def refHostM {m : Type → Type v} [Monad m] (handle : (o : σ.Op) → m (σ.Ret o)) (b : ByteArray) :
    m ByteArray :=
  match (Sig.Wire.op (σ := σ)).decode b with
  | some o => (Sig.Wire.ret o).encode <$> handle o
  | none => pure .empty

theorem refHostM_serves {m : Type → Type v} [Monad m] [LawfulMonad m]
    (handle : (o : σ.Op) → m (σ.Ret o))
    (hop : ∀ o : σ.Op, (Sig.Wire.op (σ := σ)).Fits o) (hret : ∀ o : σ.Op, (Sig.Wire.ret o).Total) :
    Serves (refHostM (σ := σ) handle) handle := by
  intro o
  simp only [refHostM, encodeOp, Codec.decode_encode _ _ (hop o), ← comp_map]
  congr 1
  funext r
  simp [answerOf, Codec.decode_encode _ _ (hret o r)]

/-! ### On a total wire: no premise, no refusal -/

section Total

variable {σ : Sig.{u}} [w : Sig.TotalWire σ] {α : Type}

/-- **What a total wire sends is always the operation's CBOR**: the
deterministic encoding of an encodable value, never the empty refusal. -/
theorem encodeOp_total (o : σ.Op) :
    encodeOp o = (Rfc8949.EncodableValue.mk (w.op.enc o) (w.op_total o)).encodeDetBytes :=
  Codec.encode_of_fits _ (w.op_total o)

theorem encodeOp_ne_empty (o : σ.Op) : encodeOp o ≠ .empty := fun h =>
  ((Codec.encode_eq_empty_iff _ _).mp h) (w.op_total o)

theorem answerOf_encode_total (o : σ.Op) (r : σ.Ret o) :
    answerOf o ((Sig.Wire.ret o).encode r) = .ok r :=
  answerOf_encode o r (w.ret_total o r)

theorem feed_encode_total (o : σ.Op) (k : σ.Ret o → Step σ α) (r : σ.Ret o) :
    (Step.ask o k).feed ((Sig.Wire.ret o).encode r) = .ok (k r) :=
  feed_encode o k r (w.ret_total o r)

/-- **The reference host answers as `answer` does — for every answer**, with
no premise about sizes: the wire's types already bound them. -/
theorem refHost_answers_total (answer : (o : σ.Op) → σ.Ret o) : Answers (refHost answer) answer :=
  refHost_answers answer (fun o => w.op_total o) (fun o => w.ret_total o (answer o))

theorem refHostM_serves_total {m : Type → Type v} [Monad m] [LawfulMonad m]
    (handle : (o : σ.Op) → m (σ.Ret o)) : Serves (refHostM (σ := σ) handle) handle :=
  refHostM_serves handle (fun o => w.op_total o) w.ret_total

end Total

end Step

namespace Program

variable {σ : Sig.{u}} [Sig.Wire σ] {ε : Footprint σ.Kind} {α : Type}

/-- **The boundary is the deep embedding**: a program driven across a host
that serves `handle` computes `Program.interp handle`, in any lawful monad. -/
theorem interpWire_toStep {m : Type → Type v} [Monad m] [LawfulMonad m]
    {host : ByteArray → m ByteArray} {handle : (o : σ.Op) → m (σ.Ret o)}
    (h : Step.Serves host handle) (p : Program σ ε α) :
    p.toStep.interpWire host = ExceptT.lift (p.interp handle) := by
  rw [Step.interpWire_of_serves h, interp_toStep]

/-- At a pure host whose bytes decode to `answer`: the result is
`Program.interp answer` (the earlier experiment's `drive_toStep`). -/
theorem driveWire_toStep {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Step.Answers host answer) (p : Program σ ε α) :
    p.toStep.driveWire host = .ok (Id.run (p.interp (m := Id) answer)) := by
  rw [Step.driveWire_eq_drive h, Step.drive_eq_interp, interp_toStep]

/-- And the operations asked for are `Program.trace answer` (the earlier
experiment's `trace_toStep`). -/
theorem traceWire_toStep {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Step.Answers host answer) (p : Program σ ε α) :
    p.toStep.traceWire host = p.trace answer := by
  rw [Step.traceWire_eq_trace h, trace_toStep]

/-- So the footprint holds across the boundary: every operation the module
asks the host for is of a kind in `ε`. -/
theorem traceWire_kinds {host : ByteArray → ByteArray} {answer : (o : σ.Op) → σ.Ret o}
    (h : Step.Answers host answer) (p : Program σ ε α) :
    ∀ o ∈ p.toStep.traceWire host, σ.kind o ∈ ε := by
  rw [traceWire_toStep h]
  exact p.trace_kinds answer

end Program

/-! ## The `Spec`: a stepper that answers inside the module is rejected -/

namespace Boundary

variable {σ : Sig.{u}} [DecidableEq σ.Op]

/-- **A faithful stepper**: for every program and every way of answering, its
step computes what the program computes and asks for exactly what the program
performs. -/
@[expose] def Faithful (S : Program σ σ.every Unit → Step σ Unit) : Prop :=
  ∀ (p : Program σ σ.every Unit) (answer : (o : σ.Op) → σ.Ret o),
    (S p).drive answer = Id.run (p.interp (m := Id) answer) ∧ (S p).trace answer = p.trace answer

/-- **The shortcut**: answer `o₀` inside the module with `r₀` instead of asking
the host — "it is only the clock". Every result that agrees with `r₀` is
unchanged, which is what makes it plausible. -/
def toStepAnswering (o₀ : σ.Op) (r₀ : σ.Ret o₀) : Program σ σ.every Unit → Step σ Unit
  | .done a => .done a
  | .op o _ k =>
    if h : o = o₀ then toStepAnswering o₀ r₀ (k (h ▸ r₀))
    else .ask o fun r => toStepAnswering o₀ r₀ (k r)

/-- **`Formality.Spec`**: `toStep` is faithful; answering any one operation
locally — even with the very answer the host would give — is not, because the
host never sees the operation. -/
def faithful (o₀ : σ.Op) (answer : (o : σ.Op) → σ.Ret o) :
    Formality.Spec (Program σ σ.every Unit → Step σ Unit) where
  prop := Faithful
  impl := Program.toStep
  satisfies p answer := by
    refine ⟨?_, Program.trace_toStep answer p⟩
    rw [Step.drive_eq_interp, Program.interp_toStep]
  counter := toStepAnswering o₀ (answer o₀)
  rejects := by
    intro hf
    have := (hf (.op o₀ (σ.mem_kinds _) fun _ => .done ()) answer).2
    simp [toStepAnswering, Step.trace, Program.trace] at this

end Boundary

end Effects
