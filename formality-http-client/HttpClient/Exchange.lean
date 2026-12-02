-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Effects.Program
public import HttpClient.Limits
public import Spec

public section
@[expose] section

/-!
# `HttpClient.Exchange` — one request, read to end, close: a program

The client's connection management was one IO shape written three times —
`Http.exchangeOn`, `Fetch.exchange`, another client's `send`/`sendPlain`: render
one request, write it, read to end of stream, close. Nine RFC 9112 client
clauses rest on that shape, and it was *read, not stated*
(RFC9112-MATRIX F4, F7).

Here it is a value. `exchange bytes limits` is an `Effects.Program` over a
**connection signature** — `write`, `readAll`, `close` — and the live
connector (`HttpClient.Live`) runs it with `Effects.Program.interp` at `IO`,
while the scripted transport runs it with `Effects.Program.run` against a
pure `Effects.Model` (`HttpClient.Transport`). One program, two interpreters,
so a theorem about the program is a theorem about what both execute
(`interp_record` below: interpreting at a recording monad performs exactly
the trace).

## What is proved, over every answer the connection gives

`exchange_trace`: whatever the connection answers, the operations are
`[write bytes, readAll limits, close]` when the write succeeded and
`[write bytes, close]` when it failed. From that, row by row
(RFC9112-MATRIX, finding F7):

| row | the clause | the theorem |
|---|---|---|
| `9.2-2` | data with no outstanding request is not a response | `reads_after_write`: what precedes the one read is exactly the one write; `last_close`: nothing is read after the response |
| `9.3-4` | the client may send more requests (declined) | `one_write` |
| `9.3-6` | the whole response is read before reuse | `last_close`: there is no reuse |
| `9.3.2-1` | the client may pipeline (declined) | `one_write`, `reads_after_write` |
| `9.6-2` | after sending `close`, no further requests; close after the response | `one_write`, `close_after_read` (and `Http.Request.render_reads_back`: `close` is sent) |
| `9.6-8` | on a received `close`, stop and close | `close_after_read`, for every answer — whatever the response says |

`exchangeSpec` has a counter: the keep-alive exchange that returns the
connection to a pool instead of closing it, which violates `9.6-2` against the
`Connection: close` this client sends.

## What is not proved, and where it lives

That the live handler for `write` writes the bytes, `readAll` reads what the
peer sent within the bound, and `close` closes: those are formality-tls's
`Conn.write`/`Tls.read`/`Plain.read`/`Conn.close`, FFI and libuv. The
differential harness (`test/HttpClientTest.lean`) checks the live
interpretation against the scripted model; it does not prove it.

TheoDD-comment-required: regression theorem added — `exchangeSpec` (counter:
`keepAlive`, a connection returned to a pool after `Connection: close`) and
`exchange_trace`; mutation-checked by deleting the `close` after a failed
write (`exchange_trace` fails) and by moving the read before the write
(`reads_after_write` fails).
-/

namespace HttpClient

/-- Why a connection operation failed. -/
inductive ConnError where
  /-- The transport's own failure (formality-tls's `TlsError`, rendered). -/
  | io (why : String)
  /-- More than `Limits.wireBytes` arrived. -/
  | tooLarge (limit : Nat)
  /-- The exchange's deadline passed. -/
  | late (deadlineMs : Nat)
  deriving DecidableEq, Repr

def ConnError.toString : ConnError → String
  | .io w => w
  | .tooLarge n => s!"the response exceeded {n} bytes"
  | .late ms => s!"no complete response within {ms} ms"

instance : ToString ConnError := ⟨ConnError.toString⟩

/-- **The connection signature**: what an exchange may ask of a connection. -/
inductive ConnOp where
  /-- Write the whole buffer. -/
  | write (bytes : ByteArray)
  /-- Read to end of stream, within the bounds. -/
  | readAll (limits : Limits)
  /-- Release the connection. -/
  | close

/-- The kind of an operation: what a footprint is made of. -/
inductive ConnKind where
  | write
  | read
  | close
  deriving DecidableEq, Repr

def ConnOp.kind : ConnOp → ConnKind
  | .write _ => .write
  | .readAll _ => .read
  | .close => .close

/-- What each operation answers. Reducible, like `connSig` below: `exchange`
annotates its continuations with the reduced types (`Except ConnError Unit`),
and `Effects.Program.trace_op` — the equation a proof cites now that the
semantics' bodies are hidden — matches such a program only when
`connSig.Ret (.write b)` reduces to it at reducible transparency. -/
@[reducible] def ConnOp.Ret : ConnOp → Type
  | .write _ => Except ConnError Unit
  | .readAll _ => Except ConnError ByteArray
  | .close => Unit

/-- The signature, for `Effects.Program`. Reducible, so its operations are
`ConnOp`s to every tactic. -/
abbrev connSig : Effects.Sig where
  Op := ConnOp
  Ret := ConnOp.Ret
  Kind := ConnKind
  kind := ConnOp.kind
  kinds := [.write, .read, .close]
  mem_kinds := by intro k; cases k <;> simp

/-- A program over one connection. -/
abbrev ConnProgram (α : Type) := Effects.Program connSig connSig.every α

/-- Every operation is permitted in the full footprint. -/
theorem every (o : ConnOp) : connSig.kind o ∈ connSig.every := connSig.mem_kinds _

/-- **The exchange**: write the request; if that failed, close and report it;
otherwise read the response within the bounds, close, and return it. -/
def exchange (bytes : ByteArray) (limits : Limits) : ConnProgram (Except ConnError ByteArray) :=
  .op (.write bytes) (every _) fun (w : Except ConnError Unit) =>
    match w with
    | .error e => .op .close (every _) fun _ => .done (.error e)
    | .ok () => .op (.readAll limits) (every _) fun (r : Except ConnError ByteArray) =>
        .op .close (every _) fun _ => .done r

/-- How a connection answered each operation. -/
abbrev Answers := (o : connSig.Op) → connSig.Ret o

/-- What the connection answered to the write. -/
def Answers.wrote (ans : Answers) (bytes : ByteArray) : Except ConnError Unit := ans (.write bytes)

/-- The trace when the write succeeded. -/
theorem exchange_trace_ok (bytes : ByteArray) (limits : Limits) (ans : Answers)
    (h : ans.wrote bytes = .ok ()) :
    (exchange bytes limits).trace ans = [.write bytes, .readAll limits, .close] := by
  unfold Answers.wrote at h
  simp only [exchange, Effects.Program.trace_op]
  split
  · rename_i e he; rw [h] at he; cases he
  · simp only [Effects.Program.trace_op, Effects.Program.trace_done]

/-- The trace when the write failed. -/
theorem exchange_trace_error (bytes : ByteArray) (limits : Limits) (ans : Answers) (e : ConnError)
    (h : ans.wrote bytes = .error e) :
    (exchange bytes limits).trace ans = [.write bytes, .close] := by
  unfold Answers.wrote at h
  simp only [exchange, Effects.Program.trace_op]
  split
  · simp only [Effects.Program.trace_op, Effects.Program.trace_done]
  · rename_i he; rw [h] at he; cases he

/-- **The trace, over every answer**: one of exactly two. -/
theorem exchange_trace (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    (exchange bytes limits).trace ans = [.write bytes, .readAll limits, .close] ∨
    (exchange bytes limits).trace ans = [.write bytes, .close] := by
  cases h : ans.wrote bytes with
  | ok u => cases u; exact .inl (exchange_trace_ok bytes limits ans h)
  | error e => exact .inr (exchange_trace_error bytes limits ans e h)

/-- The kinds of a trace. -/
def kinds (ops : List ConnOp) : List ConnKind := ops.map ConnOp.kind

/-- **The shape of every exchange**: one write, first; at most one read,
after it; close, last and once. -/
def OneExchange (ops : List ConnOp) : Prop :=
  kinds ops = [.write, .read, .close] ∨ kinds ops = [.write, .close]

instance (ops : List ConnOp) : Decidable (OneExchange ops) := by
  unfold OneExchange; infer_instance

theorem exchange_shape (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    OneExchange ((exchange bytes limits).trace ans) := by
  rcases exchange_trace bytes limits ans with h | h <;> rw [h]
  · exact .inl rfl
  · exact .inr rfl

/-! ## The rows, each as its own statement -/

/-- **One request per connection** (RFC 9112 §9.3, §9.3.2: more requests and
pipelining declined): exactly one write, whatever the connection answers. -/
theorem one_write (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    ((exchange bytes limits).trace ans).countP (fun o => o.kind == .write) = 1 := by
  rcases exchange_trace bytes limits ans with h | h <;> rw [h] <;> rfl

/-- **The write is the first operation, and it writes the request.** -/
theorem first_write (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    ((exchange bytes limits).trace ans).head? = some (.write bytes) := by
  rcases exchange_trace bytes limits ans with h | h <;> rw [h] <;> rfl

/-- **Reads only after the request** (RFC 9112 §9.2: nothing read before
there is an outstanding request): whatever precedes a read is exactly the one
write of the request. -/
theorem reads_after_write (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    ∀ pre post l, (exchange bytes limits).trace ans = pre ++ .readAll l :: post →
      kinds pre = [.write] := by
  intro pre post l h
  rcases exchange_trace bytes limits ans with ht | ht <;> rw [ht] at h
  · match pre, h with
    | [], h => simp at h
    | [a], h => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; rw [← h.1]; rfl
    | a :: b :: rest, h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, -, h⟩ := h
      cases rest <;> simp at h
  · match pre, h with
    | [], h => simp at h
    | [a], h => simp at h
    | a :: b :: rest, h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, -, h⟩ := h
      cases rest <;> simp at h

/-- **Every read uses the request's bounds.** -/
theorem reads_bounded (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    ∀ l, ConnOp.readAll l ∈ (exchange bytes limits).trace ans → l = limits := by
  intro l hl
  rcases exchange_trace bytes limits ans with h | h <;> rw [h] at hl <;> simp at hl
  cases hl; rfl

/-- **The connection is closed last** (RFC 9112 §9.6: close after the
response; §9.3: no reuse, so no response is left half-read on a live
connection). -/
theorem last_close (bytes : ByteArray) (limits : Limits) (ans : Answers) :
    ((exchange bytes limits).trace ans).getLast? = some .close := by
  rcases exchange_trace bytes limits ans with h | h <;> rw [h] <;> rfl

/-- **Close follows the read, whatever the response said** (RFC 9112 §9.6:
"close the connection after reading the response message"): if the request
was written, the operations are write, read, close — for every answer the
read returns. -/
theorem close_after_read (bytes : ByteArray) (limits : Limits) (ans : Answers)
    (h : ans.wrote bytes = .ok ()) :
    (exchange bytes limits).trace ans = [.write bytes, .readAll limits, .close] :=
  exchange_trace_ok bytes limits ans h

/-! ## Interpreting at a recording monad performs exactly the trace

The link between `trace` — what the theorems are about — and `interp` — what
the live connector runs. This is a fact about `Effects.Program`, not about
HTTP, and belongs in formality-effects (`Effects/Program.lean`); it is stated
here because that module is still being changed. -/

/-- Answer every operation by `ans`, and record it. -/
def recorder (ans : Answers) (o : connSig.Op) : StateM (List ConnOp) (connSig.Ret o) := do
  modify (· ++ [o]); pure (ans o)

/-- The value a program computes when every operation is answered by `ans`. -/
def eval (ans : Answers) {α : Type} : ConnProgram α → α
  | .done a => a
  | .op o _ k => eval ans (k (ans o))

/-- **`interp` at a recording handler performs exactly `trace`**, appended to
whatever was recorded before, and computes `eval`. -/
theorem interp_record (ans : Answers) {α : Type} (p : ConnProgram α) (log : List ConnOp) :
    StateT.run (Effects.Program.interp (m := StateM (List ConnOp)) (recorder ans) p) log
      = (eval ans p, log ++ p.trace ans) := by
  induction p generalizing log with
  | done a =>
    rw [Effects.Program.interp_done, Effects.Program.trace_done]
    show (a, log) = (a, log ++ []); simp
  | op o h k ih =>
    rw [Effects.Program.interp_op, Effects.Program.trace_op]
    simp only [recorder, eval]
    show StateT.run (Effects.Program.interp (recorder ans) (k (ans o))) (log ++ [o]) = _
    rw [ih]
    simp [List.append_assoc]

/-! ## The shape has teeth -/

/-- A client's exchange: request bytes and bounds in, a program out. -/
abbrev Exchanger := ByteArray → Limits → ConnProgram (Except ConnError ByteArray)

/-- The property: every trace, over every answer, is one exchange. -/
def AlwaysOneExchange (x : Exchanger) : Prop :=
  ∀ bytes limits ans, OneExchange ((x bytes limits).trace ans)

/-- **The plausible wrong exchange**: read the response and keep the
connection for the next request (a pool) — after sending `Connection: close`,
which RFC 9112 §9.6 says obliges the client to close. -/
def keepAlive : Exchanger := fun bytes limits =>
  .op (.write bytes) (every _) fun (w : Except ConnError Unit) =>
    match w with
    | .error e => .op .close (every _) fun _ => .done (.error e)
    | .ok () => .op (.readAll limits) (every _) fun r => .done r

/-- An answer under which every operation succeeds with nothing. -/
def quiet : Answers
  | .write _ => .ok ()
  | .readAll _ => .ok .empty
  | .close => ()

/-- **`Formality.Spec`: one request, read, close — over every answer.** The
counter is the pooling exchange, rejected on a connection that answers
everything. -/
def exchangeSpec : Formality.Spec Exchanger where
  prop := AlwaysOneExchange
  impl := exchange
  satisfies := exchange_shape
  counter := keepAlive
  rejects := by
    intro h
    have := h .empty ⟨0, 0, 0⟩ quiet
    revert this
    simp only [keepAlive, quiet, Effects.Program.trace_op, Effects.Program.trace_done]
    simp [OneExchange, kinds, ConnOp.kind]

end HttpClient
