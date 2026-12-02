-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Stdio
public import Mcp.Legacy
public import Std.Sync.Mutex

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

/-!
# `Mcp.StdioLegacy` — the handshake-era stdio loop, with server pushes

The IO shell around `Mcp.Legacy.step`, the way `Mcp.Stdio` is the shell
around `serve`: read a line, decide (pure), dispatch through the one `serve`,
write. What it adds is the only thing the handshake era has that this
package's 2026-07-28 transport does not: **notifications the server sends of
its own accord** (a `Push`), e.g. Claude Code's `notifications/claude/channel`.

* **One writer.** Replies and pushes come from different threads; every
  message goes out under one lock, whole, as one line (`Stdio.writeMessage`),
  so two messages can never interleave inside a line.
* **Pushes start after the handshake.** `onReady` runs once, on its own
  dedicated thread, when the client's `notifications/initialized` arrives —
  the lifecycle's "the server SHOULD NOT send requests other than pings and
  logging before receiving the initialized notification", applied to
  notifications too.
* **Pushes end with the connection.** When stdin closes the loop returns, and
  `Push` becomes a no-op: a watcher thread still running is not an error.
-/

open Rfc8259 (JsonValue)

namespace Mcp.StdioLegacy

/-- A notification the server sends unprompted. -/
abbrev Push := Notification → IO Unit

/-- What a handshake-era server adds to its `Server`. -/
structure Config where
  options : Legacy.Options := {}
  /-- Started once, on a dedicated thread, after `notifications/initialized`. -/
  onReady : Push → IO Unit := fun _ => pure ()

/-- The serialised writer. -/
structure Writer where
  lock : Std.Mutex Bool   -- `true` while the connection is open
  out : IO.FS.Stream

def Writer.write (w : Writer) (m : Message) : IO Unit :=
  w.lock.atomically do
    if (← get) then Stdio.writeMessage w.out m

def Writer.close (w : Writer) : IO Unit := w.lock.atomically (set false)

/-- Handle one line; returns the new phase and whether the handshake just
completed. Separate from the loop so tests can drive it without a process. -/
def handleLine (s : Server IO) (c : Config) (w : Writer) (phase : Legacy.Phase)
    (line : String) : IO (Legacy.Phase × Bool) := do
  let inc := match JsonValue.Bounded.parse line with
    | .error _ => Incoming.invalid none (.parse "the line is not valid JSON")
    | .ok j => decodeIncoming j
  let (phase', act) := Legacy.step s c.options phase inc
  match act with
  | .answer msgs => for j in msgs do w.write j
  | .dispatch r =>
    -- Never cancelled: requests are dispatched one at a time (`Mcp.Stdio`).
    let scope := Scope.uncancelled fun (n : Notification) => w.write (encodeNotification n)
    let reply ← try serve s (← Crypto.unixNow) (← s.drawFresh) scope r
      catch e => pure { id := r.id, notifications := [], body := .error (.internal s!"handler failed: {e}") }
    for j in encodeReply s.info reply do w.write j
  | .ready | .nothing => pure ()
  return (phase', match act with | .ready => true | _ => false)

/-- The loop: until stdin closes. -/
def run (s : Server IO) (c : Config) : IO Unit := do
  let stdin ← IO.getStdin
  let w : Writer := { lock := ← Std.Mutex.new true, out := ← IO.getStdout }
  let mut phase : Legacy.Phase := .fresh
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let body := line.trimAsciiEnd.toString
    unless body.isEmpty do
      let (p, ready) ← handleLine s c w phase body
      phase := p
      if ready then
        let push : Push := fun n => w.write (encodeNotification n)
        discard <| IO.asTask (prio := .dedicated) do
          try c.onReady push
          catch e => Stdio.logErr s!"push source stopped: {e}"
  w.close

end Mcp.StdioLegacy
