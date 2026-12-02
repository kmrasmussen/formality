-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Mcp.Wire
public import CryptoOpenssl.Token
public import Mcp.State.Openssl

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime
public section
@[expose] section

/-!
# `Mcp.Stdio` — the stdio transport, server side

The thin IO shell around `serve`. Everything with a rule in it is in the pure
layers; this module reads a line, hands it down, and writes what comes back.

What the transport page asks of a server, and where it is met:

| rule | where |
|---|---|
| one JSON-RPC message per line, no embedded newlines | `frame` (`Mcp.Wire`) |
| MUST NOT write anything to stdout that is not a valid MCP message | diagnostics go to stderr, below |
| MUST NOT write requests to stdout | there is no request type to write |
| SHOULD exit when stdin closes | the loop ends on EOF |
| cancellation: MUST NOT send further messages for a cancelled request | requests are processed one at a time, to completion, before the next line is read — so a `notifications/cancelled` always arrives after its request's response and there is nothing left to suppress |

## Known limits (not hidden)

* **Line length is unbounded.** `IO.FS.Stream.getLine` reads to the newline
  however far away it is; a client that never sends one makes the server
  allocate without limit. JSON *depth* is bounded (by the parser); *length* is
  not. A bounded line reader over `Handle.read` is the fix.
* **Sequential.** One request at a time. The spec permits it ("Servers SHOULD
  be prepared to handle requests associated with multiple tasks" — prepared,
  i.e. correct under interleaving, which a stateless sequential server is), but
  a slow tool blocks every other request on the same process.
-/

open Rfc8259 (JsonValue)

namespace Mcp.Stdio

/-- Write one message as one line, and flush: a reader waiting on our stdout
must not depend on libc buffering (Ndugueo's `FlushTest` measured that it does
not flush on its own). `frame` is total: a `Message` is within the printer's
budget by its type, so there is no refusal for stdio to answer or drop. -/
def writeMessage (out : IO.FS.Stream) (m : Message) : IO Unit := do
  out.putStr (frame m ++ "\n")
  out.flush

def logErr (msg : String) : IO Unit := do
  let e ← IO.getStderr
  e.putStrLn s!"mcp: {msg}"
  e.flush

/-- Handle one line. Returns the messages to write. Separate from the loop so
tests can drive it without a process. Draws the request's fresh nonce (for
sealing any `requestState` in the reply) itself, so no caller can supply one. -/
def handleLine (s : Server IO) (now : Nat) (scope : Scope IO) (line : String) :
    IO (List Message) := do
  match JsonValue.Bounded.parse line with
  | .error _ => return [encodeError none (.parse "the line is not valid JSON")]
  | .ok j =>
    match decodeIncoming j with
    | .request r => return encodeReply s.info (← serve s now (← s.drawFresh) scope r)
    | .invalid id e => return [encodeError id e]
    | .notification method _ =>
        -- `notifications/cancelled` is the only client notification in
        -- 2026-07-28; see the module docstring for why it needs no action here.
        logErr s!"notification {method} (no action)"
        return []
    | .ignored why =>
        logErr why
        return []

/-- The server loop: until stdin closes.

Written with `repeat` rather than as a `partial def`: a `partial def` compiles
to an `opaque` constant, which the axiom audit (rightly) counts as trusted base. -/
def run (s : Server IO) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    -- `getLine` returns "" exactly at end of input: a blank LINE is "\n".
    if line.isEmpty then break
    let body := line.trimAsciiEnd.toString
    unless body.isEmpty do
      let now ← Crypto.unixNow
      -- Request-scoped notifications (progress) go out as they happen,
      -- ahead of the response, on the same channel.
      -- Never cancelled: one request at a time, so a `notifications/cancelled`
      -- is read only after its request has been answered (module docstring).
      let scope := Scope.uncancelled fun (n : Notification) => writeMessage stdout (encodeNotification n)
      for msg in (← handleLine s now scope body) do
        writeMessage stdout msg

end Mcp.Stdio
