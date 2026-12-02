-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Error

public section
@[expose] section
open Std.Http

/-!
# Saying something when a request fails

Two defects, found together on 2026-09-10 by clicking a link, which is the
failure mode this project exists to refuse.

A user signed in to a blog app and landed on

```
{"detail":"token endpoint returned 500: ","status":"rejected"}
```

The provider had answered `500 Internal Server Error` with `Content-Length: 0`
and closed the connection. **Both server logs were completely empty**, so the
only way to find the cause was to replay the OAuth flow by hand.

## Why the body was empty, and why the log was

One mechanism, surfacing twice. `Std.Http`'s `Handler.onFailure` defaults to

```lean
onFailure (self : σ) (error : IO.Error) : Async Unit := pure ()
```

— it *discards* the error — and the connection state machine then does
`closeWithError .internalServerError`. So an `IO` exception thrown inside a
handler escapes `Ndugueo.handle` entirely, past the typed `Except
HttpErrorResponse` channel, and becomes a bodyless 500 that nobody is told
about. `Handler.ofFn` builds a `StatelessHandler` from the request function
alone, inheriting that silent default.

That is a framework defect rather than an application one: every site built on
Ndugueo has it, and no application code can opt out.

## Why `IO.println` was not enough

Measured on this machine, Lean 4.33, rather than assumed. A program that calls
`IO.println` and then blocks, with stdout redirected to a file, leaves that file
**zero bytes** for as long as it runs:

```
$ lean --run probe.lean > out.log &   # probe: IO.println, then sleep 30
$ cat out.log        # (empty, 0 bytes)
```

Lean's stdout is block-buffered when it is not a TTY, and a long-running server
never reaches the exit-time flush. The buffer is shared, so an *unrelated* later
flush drains earlier lines too — which makes the behaviour look intermittent and
cost an hour of the wrong diagnosis. Hence `logLine` below flushes explicitly,
and writes to **stderr**, which is where a diagnostic belongs: stdout is a
program's output, stderr is its account of itself, and redirecting one should
not silence the other.

TheoDD-comment-required: not provable — "the bytes reached the file descriptor"
is a property of libc's buffering and the OS, not of any Lean term, so nothing
in this tree can state it. Covered by the measurement above, re-runnable as
`test/FlushTest.lean`, and by `recoverySpec` in `Ndugueo.Theory` for the half
that *is* statable: that a failed handler still produces a typed response body.
-/

namespace Ndugueo

/-- Write one diagnostic line, and make sure it actually leaves the process.

Stderr rather than stdout, and flushed rather than buffered. See the module
header for the measurement that made both necessary: `IO.println` alone leaves a
redirected log file empty for the entire life of a long-running server, which is
precisely when a diagnostic is wanted.

`IO.FS.Stream.flush` is the whole fix; there is no line-buffering setting to
change from inside Lean 4.33. -/
def logLine (msg : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStr (msg ++ "\n")
  err.flush

/-- The response a handler failure turns into.

**A value, not a computation**, and that is deliberate. The property worth
pinning — *a failed handler still yields a typed response rather than nothing* —
is an equation between values, and stating it at the least monadic layer that
still says the thing is what let `refusalSpec` be proved without unfolding
`ReaderT`. The same lesson, applied a second time.

The body is `internalErrorJson`, which existed in `Ndugueo.Error` from the
beginning and had no caller on this path: the framework anticipated this case
and never wired it up.

The error text is deliberately **not** in the response. A handler's `IO.Error`
can name a filesystem path, a command line or a database column, and a 500 is
reachable by anyone who can reach the route. It goes to the log, which is
authenticated by being on the server. -/
def handlerFailureResponse : HttpErrorResponse :=
  { status := Status.internalServerError, body := internalErrorJson }

/- What the operator is told when a handler throws is now the typed event
`Ndugueo.Event.handlerThrew` (see `Ndugueo.Event`), not a formatted line. -/

end Ndugueo
