-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Tls.Plain
import Check

/-!
# `plaincheck` — `Tls.Plain.close` waits for its shutdown, so a program may exit after it

A bug found 2026-11-12. `Tls.Plain.close` was
`let _ ← c.sock.shutdown.block.toBaseIO`.
`Async.block` waits with the pure `Task.get`; with the result and the error both
discarded the compiler deleted the wait, and `close` returned with the shutdown
still in flight (`Tls.Plain.await`'s docstring has the mechanism). When that was the
last thing a program did, the shutdown completed on the libuv thread after `main`
had returned and the runtime had deleted its task manager, and resolving the
shutdown's promise dereferenced the null `g_task_manager`: SIGSEGV, after all the
output (a deployed front desk, a relay CLI and two MCP drive programs; 31
such cores in two days on one machine).

Two checks, both on loopback, both with teeth (each fails under the old
`close`):

1. **`close` waits for its shutdown.** A shutdown completes only after every
   pending write, so a peer that reads nothing holds it open. A 64 MiB write is
   left stuck against such a peer, `close` is called beside it, and it must still
   be running 300 ms later; once the peer drains, it must finish, and the peer
   must then see end-of-stream. A `close` that does not wait has returned long
   before.
2. **The exit soak.** This executable runs itself as a child
   (`plaincheck --exit-after-closes N`) that opens and closes `N` connections and
   then returns from `main` at once. A shutdown still in flight at that point is
   the crash above. The child is run `soakRuns` times; any exit other than 0 fails
   the check.

The soak is the check for the *runtime* half, which is not ours: on Lean v4.35.0
any libuv callback that resolves a promise after `main` returns is that SIGSEGV
(lean4#15668, open, would tear the loop down first). What is ours is to leave no
such callback behind, and that is what the soak measures.

TheoDD-comment-required: not provable — that `close` waits is a property of the
compiled code, and that nothing is in flight at exit is a property of threads and
libuv; neither is a Lean term. Covered by the two checks above.
-/

open Std.Async Std.Net

/-- The loopback address, as `Tls.Plain.connectAddrs` takes it (no resolver involved). -/
def loopback : Array IPAddr := #[.v4 (.ofParts 127 0 0 1)]

/-- A listener on a loopback port the kernel picks. -/
def listen : IO (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  server.listen 128
  let port := match ← server.getSockName with
    | .v4 a => a.port
    | .v6 a => a.port
  return (server, port)

/-- One plaintext connection, and the server's end of it. -/
def pair (server : TCP.Socket.Server) (port : UInt16) :
    IO (Except String (Tls.Plain.PlainConn × TCP.Socket.Client)) := do
  let accepted ← (server.accept).asTask
  match ← Tls.Plain.connectAddrs "127.0.0.1" port loopback with
  | .error e => return .error s!"connect: {repr e}"
  | .ok c =>
    match ← IO.wait accepted with
    | .error e => return .error s!"accept: {e}"
    | .ok peer => return .ok (c, peer)

/-- `t`'s result if it finishes within `ms`, else `none`. -/
def within (ms : UInt32) (t : Task α) : IO (Option α) := do
  let timer ← IO.asTask (prio := .dedicated) (IO.sleep ms)
  match ← IO.waitAny [t.map some, timer.map fun _ => none] with
  | some a => return some a
  | none => return none

/-- Read the peer until end-of-stream; `true` if it came. -/
partial def drain (peer : TCP.Socket.Client) : IO Bool := do
  match ← Tls.Plain.await (peer.recv? 65536) with
  | .ok none => return true
  | .ok (some b) => if b.isEmpty then return true else drain peer
  | .error _ => return false

/-- Check 1. `(running 300 ms after close was called, finished once drained, EOF seen)`. -/
def closeWaits : IO (Except String (Bool × Bool × Bool)) := do
  let (server, port) ← listen
  match ← pair server port with
  | .error e => return .error e
  | .ok (c, peer) =>
    -- Larger than any loopback socket buffer pair (Linux caps them at a few MiB),
    -- so the write is stuck until the peer reads.
    let big := ByteArray.mk (Array.replicate (64 * 1024 * 1024) 0)
    let writer ← IO.asTask (prio := .dedicated) (Tls.Plain.write c big)
    IO.sleep 200
    let closer ← IO.asTask (prio := .dedicated) (Tls.Plain.close c)
    IO.sleep 300
    let runningAfterwards := !(← IO.hasFinished closer)
    let sawEof ← drain peer
    let finished := (← within 10000 closer).isSome
    discard <| within 10000 writer
    return .ok (runningAfterwards, finished, sawEof)

/-- The soak's child: `n` connections opened, then all closed in a burst, then
straight out of `main`. The burst is what gives the soak its teeth: with a
`close` that does not wait, the last shutdowns are still in flight at exit (one
`close` followed by more work, by contrast, is long finished by then). -/
def child (n : Nat) : IO UInt32 := do
  let (server, port) ← listen
  let mut conns := #[]
  let mut peers := #[]
  for _ in [0:n] do
    match ← pair server port with
    | .error e => IO.eprintln e; return 2
    | .ok (c, peer) =>
      discard <| Tls.Plain.write c "x".toUTF8
      conns := conns.push c
      peers := peers.push peer      -- held: no finalizer closes them early
  for c in conns do Tls.Plain.close c
  IO.println s!"closed {conns.size} (holding {peers.size} peers)"
  return 0

/-- How many child runs, and how many connections each. Measured: the old
`close` fails this many runs with certainty in practice, at about 4 s. -/
def soakRuns : Nat := 40
def soakConns : Nat := 100

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--exit-after-closes", n] => return ← child (n.toNat?.getD 100)
  | _ => pure ()
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef (#[] : Array String)
  let check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    if ok then passed.modify (· + 1); IO.println s!"  ok   {name}"
    else
      failed.modify (·.push name)
      IO.println s!"  FAIL {name}{if detail.isEmpty then "" else s!": {detail}"}"
  match ← closeWaits with
  | .error e => check "close waits for its shutdown: the fixture came up" false e
  | .ok (running, finished, eof) =>
    check "close is still waiting 300 ms in, its shutdown queued behind a stuck write" running
    check "close returns once the peer has drained the write" finished
    check "the peer then reads end-of-stream (the shutdown happened)" eof
  let self ← IO.appPath
  let mut deaths : Array String := #[]
  for i in [0:soakRuns] do
    let out ← IO.Process.output
      { cmd := self.toString, args := #["--exit-after-closes", toString soakConns] }
    if out.exitCode != 0 then
      deaths := deaths.push s!"run {i}: exit {out.exitCode} {out.stderr.trimAscii}"
  check s!"exit soak: {soakRuns} runs that close {soakConns} connections and return from main, none died"
    deaths.isEmpty (", ".intercalate deaths.toList)
  let fs ← failed.get
  Check.reportCounts "tls plaincheck" (← passed.get) fs.size fs
