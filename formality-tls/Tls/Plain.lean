-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Tls
public import Std.Async.TCP
import Std.Async.DNS

public section
@[expose] section

/-!
# `Plain` — the plaintext half of a transport

## Why this module exists

`formality-tls` had no plaintext client. That reads like an omission and was
in fact a **trap**, because the type that looks like it chooses a transport
does not: `Tls.Policy` chooses whether the peer is *verified*, and
`Tls.connectWith` performs a TLS handshake on **both** of its branches. A
caller wanting `http://` therefore had no way to ask for it, and the nearest
thing to asking — an `insecure` policy — still sent a ClientHello.

The consequence, measured on this machine rather than assumed (see
`Transport.lean`'s "the failure direction" section for the numbers): against a
server that answers, the mismatch fails in **3 ms**; against a server that
waits silently for a request line it consumed the whole socket timeout, and
with the timeout disabled it **never returned at all**. A stall on a login path
does not read as "wrong scheme", it reads as a broken server — which is how it
cost a day, and why a TLS terminator was standing in front of a mock OAuth
provider that spoke plaintext.

## Zero new FFI, deliberately

Nothing here is `@[extern]`. The transport is `Std.Async.TCP` plus
`Std.Async.DNS`, both already in Lean 4.33 and both already trusted by the
framework's server. That matters for this package's central claim: `formality-tls`'s trusted
computing base is `c/tls.c` *and nothing else*, and closing this gap did not
grow it. Writing a second C socket binding to sit beside `tcp_connect` would
have added trusted code to remove a workaround, which is a poor trade.

`await` (`Async.asTask`, then `IO.wait`) turns the event-loop-shaped API back
into the blocking `IO` shape
`Tls.connect` already has, so the two transports have the same signature and
`Transport` can choose between them without either side knowing.

**BLOCKING, exactly like the TLS path.** `await` parks the calling thread until
the operation finishes, so a handler must run these on a pool thread for the
same reason it must run `Tls.connect` there. This is
a like-for-like replacement, not a concurrency improvement.

## Errors are the same values

A caller should not have to learn a second error vocabulary to switch transport,
and more importantly a caller that *handles* `TlsError` should keep handling the
plaintext failures too. So `PlainConn` reuses `Tls.TlsError`, mapping to the
cases that still mean something without a handshake: `.resolve` when DNS says
no, `.connect` when TCP will not come up, `.io` mid-stream, `.closed` after a
teardown. `.handshake` and `.certificate` are unreachable here — there is no
handshake and no certificate — and that absence is the point rather than an
oversight. `Transport.lean` states it as a theorem.
-/
open Std.Async Std.Net

namespace Tls.Plain

/-- An open plaintext TCP connection.

Carries the socket plus a mutable `closed` flag so that a read or write after
`close` is a `TlsError.closed` **value** rather than an exception — matching
what `c/tls.c` does with its `closed` field, so the two transports fail the
same way at the same boundary. -/
structure PlainConn where
  sock : TCP.Socket.Client
  closed : IO.Ref Bool

/-- **Run `x` and wait for it, as an effect.** Every operation in this module
goes through here, never through `Async.block`.

`Async.block` waits with `Task.get`, which is a *pure* function
(`ETask.block x := match x.get with …`). When a caller discards both the result
and the error — `let _ ← x.block.toBaseIO`, `try x.block catch _ => pure ()` —
nothing depends on the `Task.get`, the compiler deletes it as dead code, and
`block` returns at once **without waiting**. It takes both halves: `block` is
`@[inline]`, so its `Task.get` lands in the caller's body where the discard is
visible (the same `Task.get` in a function that is not inlined survives, since
its result is that function's return value — mutation P2, measured). `IO.wait`
is an `@[extern]` effect, so the wait stays whatever the inliner decides and
whether or not anyone reads the result.

This is how `close` lost its wait (2026-11-12): it was
`let _ ← c.sock.shutdown.block.toBaseIO`, and the compiled C started the
shutdown on a task, dropped the task and returned. The shutdown then completed
on the libuv thread at any later time, including after `main` had returned and
`lean_finalize_task_manager` had deleted the task manager, when resolving its
promise dereferences a null `g_task_manager`: a SIGSEGV after the program's
output was complete (a deployed front desk, a relay CLI and two MCP drive
programs). Two standalone reproductions were prepared for upstream: one for
the discarded wait (this trap) and one for the task manager finalized under
the event loop (the crash).

The callers that read the result were not affected, but they use this too, so
that a later edit which stops reading a result cannot remove a wait.

TheoDD-comment-required: not provable — whether the compiler keeps a `Task.get`
is a property of code generation, not of a Lean term, and a property of the
result cannot tell a waiting `close` from one that returned early. Covered by
`plaincheck`: "close waits for its shutdown" (fails under the old `close`,
checked) and the exit soak (a child that closes connections and returns from
`main`, run repeatedly; any death by signal fails it). -/
def await (x : Async α) : BaseIO (Except IO.Error α) := do
  match ← x.asTask.toBaseIO with
  | .ok t => IO.wait t
  | .error e => pure (.error e)

/-- Every address `getAddrInfo` returned, paired with the port to dial.

Both families are kept. Taking only the first address is a bug that hides on a
loopback-only box and appears on a dual-stack host whose AAAA record answers
first: `localhost` resolves to three addresses here, and a client that dials
only `[0]` fails whenever that one is not listening. `c/tls.c`'s `tcp_connect`
already loops over `getaddrinfo`'s whole list; this matches it deliberately. -/
private def socketAddresses (addrs : Array IPAddr) (port : UInt16) :
    Array SocketAddress :=
  addrs.map fun
    | .v4 a => .v4 ⟨a, port⟩
    | .v6 a => .v6 ⟨a, port⟩

/-- Try each address in turn, returning the first that connects.

The last error is reported rather than the first: when a dual-stack host
refuses IPv6 and accepts IPv4 the interesting failure is the one that actually
ended the attempt. A caller sees a `.connect` error naming host and port, in the
same shape `c/tls.c` produces. -/
private def connectAny (host : String) (port : UInt16) (addrs : Array SocketAddress) :
    Async (Except Tls.TlsError TCP.Socket.Client) := do
  let mut lastErr : String := "no addresses returned by resolver"
  for addr in addrs do
    let sock ← TCP.Socket.Client.mk
    -- A refused connection THROWS in `Async`; catch it so the next address is
    -- tried and so the result is a VALUE. The house rule is that errors are
    -- values: the IO layer only ever carries `ok`.
    match ← tryCatch (do sock.connect addr; pure (none : Option String))
                     (fun (e : IO.Error) => pure (some e.toString)) with
    | none => return .ok sock
    | some e => lastErr := e
  return .error (.connect s!"{host}:{port}: {lastErr}")

/-- Resolve `host` once: every address the resolver returns, both families,
in its order. Separate from `connectAddrs` so a caller can decide over the
addresses before any is dialled — `Tls.connectLoopback` refuses unless every
one is loopback — and then dial exactly those, with no second lookup for an
answer to change between the decision and the connection. -/
@[no_expose] def resolve (host : String) (port : UInt16) : IO (Except Tls.TlsError (Array IPAddr)) := do
  let go : Async (Except Tls.TlsError (Array IPAddr)) :=
    tryCatch (Except.ok <$> DNS.getAddrInfo host (toString port))
      (fun (e : IO.Error) => pure (.error (Tls.TlsError.resolve s!"{host}:{port}: {e.toString}")))
  match ← await go with
  | .ok r => pure r
  | .error e => pure (.error (.resolve s!"{host}:{port}: {e.toString}"))

/-- Dial the first of `addrs` that accepts, over **plaintext TCP**. `host` is
for the error message only: no name is resolved here. -/
@[no_expose] def connectAddrs (host : String) (port : UInt16) (addrs : Array IPAddr) :
    IO (Except Tls.TlsError PlainConn) := do
  let go : Async (Except Tls.TlsError PlainConn) := do
    match ← connectAny host port (socketAddresses addrs port) with
    | .error e => return .error e
    | .ok sock =>
      let closed ← IO.mkRef false
      return .ok { sock, closed }
  -- `await` returns anything that escaped as `.error`, so the IO layer still only ever
  -- carries `ok`: an escaped exception becomes a `.connect` value here.
  match ← await go with
  | .ok r => pure r
  | .error e => pure (.error (.connect s!"{host}:{port}: {e.toString}"))

/-- Connect to `host:port` over **plaintext TCP**. No handshake, no certificate,
no encryption — anyone on the path reads and rewrites the traffic.

This is the function `Transport.plaintext` reaches, and it is deliberately not
exported as a convenient default: reaching it requires writing a reason down in
a `Transport` value. `resolve`, then `connectAddrs` over what it returned. -/
@[no_expose] def connect (host : String) (port : UInt16) : IO (Except Tls.TlsError PlainConn) := do
  match ← resolve host port with
  | .error e => pure (.error e)
  | .ok addrs => connectAddrs host port addrs

/-- Write the whole buffer. -/
def write (c : PlainConn) (bytes : ByteArray) : IO (Except Tls.TlsError Unit) := do
  if ← c.closed.get then
    return .error (.closed "write on a closed connection")
  match ← await (c.sock.send bytes) with
  | .ok () => pure (.ok ())
  | .error e => pure (.error (.io s!"write failed: {e.toString}"))

/-- Read up to `max` bytes. ONE read: a short result does **not** mean end of
stream.

**An empty ByteArray means clean end-of-stream**, matching `Tls.read` exactly.
`Std`'s `recv?` reports EOF as `none`; it is translated here rather than
surfaced, so that a caller written against `Tls.read` — including
`Tls.readAll`'s termination condition — behaves identically on this transport.
Two EOF conventions across two transports is precisely the kind of drift that
produces a truncated body that still parses. -/
def read (c : PlainConn) (max : USize := 65536) : IO (Except Tls.TlsError ByteArray) := do
  if ← c.closed.get then
    return .error (.closed "read on a closed connection")
  match ← await (c.sock.recv? max.toUInt64) with
  | .ok (some b) => pure (.ok b)
  | .ok none => pure (.ok ByteArray.empty)      -- clean EOF
  | .error e => pure (.error (.io s!"read failed: {e.toString}"))

/-- Release the socket. Idempotent, and safe to skip — the flag makes a second
call a no-op rather than an error, matching `Tls.close`.

**Returns only once the shutdown has completed** (the FIN is handed to the
kernel, after every pending write): a program may exit right after `close`
without a libuv callback of ours still to run. Its error is not reported — a
shutdown failing on a connection we are finished with is not actionable — but
it is waited for, through `await` (whose docstring says why this needs saying). -/
def close (c : PlainConn) : IO Unit := do
  if ← c.closed.get then return
  c.closed.set true
  discard <| await c.sock.shutdown

/-- Read until end-of-stream, concatenating.

A structural copy of `Tls.readAll`, including its fuel bound and its choice to
report exhaustion as an error rather than return a truncated body silently. The
duplication is deliberate for now and is the first thing `Transport` should
abstract once a third transport exists; see the note in `Transport.lean`. -/
def readAll (c : PlainConn) (fuel : Nat := 100000) : IO (Except Tls.TlsError ByteArray) :=
  go fuel ByteArray.empty
where
  go : Nat → ByteArray → IO (Except Tls.TlsError ByteArray)
  | 0, _ => pure (.error (.io "readAll: exceeded read budget before end of stream"))
  | Nat.succ n, acc => do
    match ← read c with
    | .error e => pure (.error e)
    | .ok chunk =>
      match chunk.size with
      | 0 => pure (.ok acc)
      | _ => go n (acc ++ chunk)

end Tls.Plain
