-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Respond
public import Ndugueo.Effect

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpNdugueo.Program` — the MCP endpoint as a Ndugueo program

**The Ndugueo binding of `Mcp.Http.respondWith`**: the endpoint's
logic is the protocol core's, stated over any monad with a clock
(`Mcp/Respond.lean`); this module supplies Ndugueo's clock and states what only
Ndugueo's signature can say — the trace.

`Mcp.Http`'s endpoint is generic in its monad; this module instantiates it at
`Ndugueo.Effect.Program ε`, the programs-as-data both Ndugueo hosts run (the
native one through `Effect.Caps`, a Cloudflare Worker through the worker
package's driver). A request is admitted (origin, JSON, header/body agreement — the
same `Http.admit` the native live path uses), then the clock is read **once**
(`Effect.now`), then the server's own tools run as program operations. The
reply is `application/json`, or a finite `text/event-stream` for
`subscriptions/listen` (acknowledged, then closed at once) — MCP Streamable
HTTP, "Sending Messages" item 6: a server answers a request with "either
`Content-Type: application/json` … or `Content-Type: text/event-stream`. The
client MUST support both."

What a program cannot do, and so what this slice does not do:

* **No streaming.** There is no stream or emit operation in Ndugueo's
  signature, so progress is dropped (`noEmit`) and a reply is one value.
  Progress is a MAY; the long-lived `subscriptions/listen` stream is not
  carried. A host that can stream supplies an emit capability instead (the
  native one does: `McpNdugueo.Http.Program`).
* **No seal.** The server must have `stateSeal = none` (`respond`'s `hs`):
  the Worker has no AEAD (`Mcp.Unsealed` says why that is conformant and what
  it still guarantees). A server whose tools park state needs the AEAD effect
  supplied by its host.
* **No cancellation signal.** A program cannot observe its connection; on
  JSON delivery there is no response stream whose closing is the signal.

Its run-time closure holds no foreign symbol of the stack's packages (no
OpenSSL, no TLS, no SQLite) — pinned in `McpNdugueoGuards`.
-/

open Mcp Mcp.Http

namespace McpProgram

/-- **The endpoint, as a program.** `Mcp.Http.respondWith` with Ndugueo's clock
(`Effect.now`): admission first and pure; a request it answers (refused origin,
bad JSON, header mismatch, the handshake era's `initialize`) performs **no**
operation at all (`respond_answer`). -/
def respond {ε : Ndugueo.Effect.Footprint} (s : Server (Ndugueo.Effect.Program ε))
    (hs : s.stateSeal = none) (policy : OriginPolicy) (h : HttpRequest)
    (hc : Ndugueo.Effect.Kind.clock ∈ ε := by decide) : Ndugueo.Effect.Program ε HttpResponse :=
  respondWith (Ndugueo.Effect.now hc) s hs policy h

variable {ε : Ndugueo.Effect.Footprint} (s : Server (Ndugueo.Effect.Program ε))
  (hs : s.stateSeal = none) (policy : OriginPolicy) (h : HttpRequest)
  (hc : Ndugueo.Effect.Kind.clock ∈ ε)

/-- **A request the endpoint refuses (or answers itself) is inert**: the
program is its answer, with no operation — no clock, no store, nothing a
host must cross a boundary for. (`respondWith_answer` at Ndugueo's program
monad, whose `pure` is `.done`.) -/
theorem respond_answer (a : HttpResponse) (ha : admit checkHeaders s policy h = .answer a) :
    respond s hs policy h hc = .done a :=
  respondWith_answer (Ndugueo.Effect.now hc) s hs policy h a ha

/-- **A dispatched request is the buffered endpoint at the clock's reading**:
`Mcp.Http.handle` — the function every endpoint theorem in `Mcp.Theory` is
about (`handleWith_admits`) — at the one `now` the program reads. -/
theorem respond_dispatch (r : Request) (e : Era) (hd : admit checkHeaders s policy h = .dispatch r e) :
    respond s hs policy h hc =
      Ndugueo.Effect.now hc >>= fun now => handle s policy now (s.noFresh hs) noEmit h :=
  respondWith_dispatch (Ndugueo.Effect.now hc) s hs policy h r e hd

/-- **The endpoint adds exactly one operation of its own** — `now` — to what
the server's tools do: whatever the store answers, a dispatched request's
trace starts with the clock reading, and the rest is the server's. -/
theorem respond_trace_head (r : Request) (e : Era) (hd : admit checkHeaders s policy h = .dispatch r e)
    (answer : (o : Ndugueo.Effect.Op) → o.Ret) :
    ∃ rest, (respond s hs policy h hc).trace answer = .now :: rest := by
  rw [respond_dispatch s hs policy h hc r e hd]
  exact ⟨_, rfl⟩

end McpProgram
