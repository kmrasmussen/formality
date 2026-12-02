-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Http
public import Mcp.Unsealed

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

universe u

/-!
# `Mcp.Respond` — the endpoint over exactly one operation of its own

`Mcp.Http.handle` takes the decision instant `now` as a value, which is what
makes the endpoint testable; a host that is itself a **program** (an effect
language whose operations are data) has to READ the instant first. This is the
endpoint for such a host, parametric in the one operation it needs:

```
respondWith (clock : m Nat) s hs policy h : m HttpResponse
```

The endpoint's logic — admission, then the clock **once**, then the server —
is stated here over any monad with a clock; it names no effect signature. What
a particular host does with it is that host's binding: Ndugueo's is
`McpProgram.respond` (`clock := Ndugueo.Effect.now`), whose trace theorem
(`McpProgram.respond_trace_head`) is about Ndugueo's operations and so lives
with them. A framework that is not Ndugueo instantiates `m` and `clock` and
inherits the two theorems below unchanged.

Admission is pure and first: a request it answers (refused origin, bad JSON,
header mismatch, the handshake era's `initialize`) performs no operation at
all, **not even the clock** — `respondWith_answer`, which holds for every `m`
and every `clock`, the clock being an argument it never gets to use.
-/

open Mcp Mcp.Http

namespace Mcp.Http

/-- **The endpoint, parametric in its clock.** The server's tools run in `m`;
`clock` is the host's reading of the decision instant, performed once, after
admission, and only for a request that is dispatched. `hs`: the server parks no
state (`Mcp.Unsealed`), so it is served with no nonce. -/
def respondWith {m : Type → Type u} [Monad m] (clock : m Nat) (s : Server m)
    (hs : s.stateSeal = none) (policy : OriginPolicy) (h : HttpRequest) : m HttpResponse :=
  match admit checkHeaders s policy h with
  | .answer a => pure a
  | .dispatch r e => do
    let now ← clock
    let reply ← serve s now (s.noFresh hs) noEmit r
    pure (e.respond s.info reply)

variable {m : Type → Type u} [Monad m] (clock : m Nat) (s : Server m)
  (hs : s.stateSeal = none) (policy : OriginPolicy) (h : HttpRequest)

/-- **A request the endpoint refuses (or answers itself) is inert**: its
program is its answer — `clock` is not run. -/
theorem respondWith_answer (a : HttpResponse) (ha : admit checkHeaders s policy h = .answer a) :
    respondWith clock s hs policy h = pure a := by
  simp [respondWith, ha]

/-- **A dispatched request is the buffered endpoint at the clock's reading**:
`Mcp.Http.handle` — the function every endpoint theorem in `Mcp.Theory` is
about (`handleWith_admits`) — at the one `now` the clock yields. -/
theorem respondWith_dispatch (r : Request) (e : Era)
    (hd : admit checkHeaders s policy h = .dispatch r e) :
    respondWith clock s hs policy h =
      clock >>= fun now => handle s policy now (s.noFresh hs) noEmit h := by
  simp only [respondWith, hd, handle, handleWith_admits]

end Mcp.Http
