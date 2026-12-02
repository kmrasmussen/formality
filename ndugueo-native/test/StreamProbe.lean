-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Ndugueo
import NdugueoNative
open Std Std.Async Std.Http Std.Async.TCP Ndugueo

/-!
# `streamprobe` — the measurements behind `Ndugueo.Stream`'s limits

Not a suite: it takes ~40 s by construction, and every number it prints is a
fact about `Std.Http`'s connection loop on the machine it runs on: the idle cut
it applies, and what a heartbeat does against it. Run it after a toolchain
bump.

1. **Does `Std.Http` cut a long-held, idle response?** A raw `Std.Http`
   handler (no Ndugueo) sends one chunk and then nothing for 20 s. When does
   the client see the connection end?
2. **Does a heartbeat keep it alive?** An Ndugueo stream whose producer is
   silent, with `StreamPolicy.recommended` (heartbeat every 5 s), held for
   25 s: is it still open, and how many heartbeats arrived?
3. **A silent HANDLER (no head yet) is not cut**: the handler sleeps 15 s
   before answering at all.
-/

structure Tick where
  n : Nat
  deriving ApiType

def connect (addr : Net.SocketAddress) (path : String) : Async Socket.Client := do
  let c ← Socket.Client.mk
  c.connect addr
  c.send s!"GET {path} HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n".toUTF8
  return c

/-- Read until EOF or `ms`; returns (bytes, ms until EOF or none). -/
def readUntilEof (c : Socket.Client) (ms : Nat) : Async (String × Option Nat) := do
  let t0 ← IO.monoMsNow
  let mut acc := ByteArray.empty
  let mut eof : Option Nat := none
  while eof.isNone do
    let now ← IO.monoMsNow
    if now - t0 ≥ ms then break
    let r ← Selectable.one #[
      .case (c.recvSelector 65536) (fun x => pure (some x)),
      .case (← Selector.sleep (.ofNat (ms - (now - t0)))) (fun _ => pure none) ]
    match r with
    | some (some bs) => acc := acc ++ bs
    | some none => eof := some ((← IO.monoMsNow) - t0)
    | none => break
  return (String.fromUTF8! acc, eof)

structure Env where
  budget : StreamBudget

def idle : AnyRoute Env :=
  anyStreamRoute (fun e => e)
    ({ method := .get, path := "/idle"
       handler := fun env (_ : NoBody) => pure (.ok
         { budget := env.budget
           produce := fun emit => do
             emit ⟨0⟩
             ContextAsync.awaitCancellation }) } : Route Env NoBody (EventStream Tick) Empty)

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  -- 1. Std.Http alone.
  let raw : Server.StatelessHandler :=
    { onRequest := fun req => do
        if toString req.line.uri.path == "/slow-head" then
          Async.sleep 15000
          Response.ok.text "late"
        else
          Response.ok.stream fun s => do
            s.send (Chunk.ofByteArray "first\n".toUTF8)
            Async.sleep 20000
            s.send (Chunk.ofByteArray "second\n".toUTF8)
      onFailure := fun e => liftM (m := IO) do
        IO.println s!"  [std onFailure at +{(← IO.monoMsNow) - t0} ms] {e}" }
  let s1 ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) raw)
  let some a1 := s1.localAddr | throw (IO.userError "no addr")
  let (body, eof) ← Async.block do readUntilEof (← connect a1 "/") 25000
  IO.println s!"1. Std.Http, body idle after one chunk: connection ended after {eof} ms; \
    second chunk received: {decide ((body.splitOn "second").length > 1)}"
  let (body3, eof3) ← Async.block do readUntilEof (← connect a1 "/slow-head") 20000
  IO.println s!"3. Std.Http, handler silent 15 s before the head: ended after {eof3} ms; \
    answered: {decide ((body3.splitOn "late").length > 1)}"
  -- 2. Ndugueo, heartbeats.
  let budget ← StreamBudget.new 4 StreamPolicy.recommended
  let app : App Env := { info := { title := "probe", version := "0" }, env := { budget }
                         deployment := .anyHost "probe", routes := [idle], staticDir := none }
  let h : Server.StatelessHandler := { onRequest := handle app .silent, onFailure := fun _ => pure () }
  let s2 ← Async.block (Server.serve (.v4 { addr := .ofParts 127 0 0 1, port := 0 }) h)
  let some a2 := s2.localAddr | throw (IO.userError "no addr")
  let (body2, eof2) ← Async.block do readUntilEof (← connect a2 "/idle") 25000
  let beats := (body2.splitOn ": \n").length - 1
  IO.println s!"2. Ndugueo stream, heartbeat {StreamPolicy.recommended.heartbeatMs} ms, held 25 s: \
    ended early: {eof2}; heartbeats received: {beats}"
  Async.block s1.shutdown
  Async.block s2.shutdown
