-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Diagnostics
public import Check

public section
@[expose] section

/-!
# The measurement behind `Ndugueo.logLine`

`logLine` writes to stderr and flushes. Both halves were chosen against a
measurement rather than a belief, and this file is that measurement, kept
runnable so the belief cannot quietly become false.

## What it demonstrates

Run with stdout redirected to a file, then read the file **while this process is
still alive**:

```
$ lake build flushtest && ./.lake/build/bin/flushtest > out.log 2>err.log &
$ cat out.log     # empty
$ cat err.log     # the logLine output, already there
```

`IO.println` alone leaves `out.log` at **zero bytes** for the entire life of a
long-running server, because Lean's stdout is block-buffered when it is not a
TTY and a server never reaches the exit-time flush. That is why both
`/tmp/mockop.log` and `/tmp/app.log` were completely empty while `/token`
was returning 500 on 2026-09-10, and why the failure had to be reconstructed by
replaying the OAuth flow by hand.

The buffer is *shared*, so an unrelated later flush drains earlier `println`
lines too — which makes the behaviour look intermittent and cost an hour of the
wrong diagnosis. That is the trap this file exists to stop someone re-entering.

## Why it is a runnable binary rather than a `#guard`

There is nothing here for the kernel to check. "The bytes reached the file
descriptor" is a fact about libc's buffering and the OS, not about any Lean
term. The project's verdict for that case is a test, and this is it — the honest
form, rather than a theorem that would have to be about something else.

TheoDD-comment-required: not provable — stdout buffering is outside Lean's
logic. Covered by this executable check, which fails visibly (an empty `err`
stream) if `logLine` ever stops flushing.
-/

/-- The measurement itself: what a long-running server does. -/
def child : IO Unit := do
  -- Unflushed, on stdout: invisible in a redirected log until the process ends.
  IO.println "flushtest: this line is buffered on stdout"
  -- Flushed, on stderr: present immediately, which is what a diagnostic needs.
  Ndugueo.logLine "flushtest: this line is flushed to stderr"
  -- Stay alive, the way a server does. Without this the exit-time flush hides
  -- the whole effect -- which is precisely why the bug was hard to see.
  IO.sleep 2000
  Ndugueo.logLine "flushtest: still alive, and you could read the line above"

/-! ## The check

Until 2026-10-11 `main` WAS `child`: it printed, slept and exited 0, and the
reading of `out.log` and `err.log` described above was left to whoever ran it
by hand. Listed as a CI suite, it therefore passed unconditionally, and the
gate reported `flushtest ?`. Now `main` performs the measurement it documents:
it runs itself as `--child` with both streams redirected to files, reads the
files **while the child is still alive**, and asserts what the header claims. -/

def main (argv : List String) : IO UInt32 := do
  if argv == ["--child"] then child; return 0
  let dir ← IO.FS.createTempDir
  let out := dir / "out.log"
  let err := dir / "err.log"
  let self ← IO.appPath
  -- `sh` only for the redirection: `IO.Process.spawn` can pipe a stream but not
  -- point it at a file, and a pipe is not what a server's log is.
  let p ← IO.Process.spawn
    { cmd := "sh", args := #["-c", "exec \"$0\" --child >\"$1\" 2>\"$2\"",
        self.toString, out.toString, err.toString] }
  -- Poll for the flushed line rather than sleeping a fixed time; the child
  -- sleeps 2 s after writing it, so 1.5 s of polling is well inside its life.
  let mut errNow := ""
  for _ in [0:30] do
    errNow ← (try IO.FS.readFile err catch _ => pure "")
    if !errNow.isEmpty then break
    IO.sleep 50
  let outNow ← (try IO.FS.readFile out catch _ => pure "<unreadable>")
  let alive := (← p.tryWait).isNone
  let rc ← p.wait
  let outAfter ← (try IO.FS.readFile out catch _ => pure "")
  IO.FS.removeDirAll dir
  Check.main "flushtest"
    [ ("logLine flushes; println does not", do
        Check.check "the child was still running when its logs were read" alive
          "it exited early, so the exit-time flush may explain everything below"
        Check.check "logLine's line is in the redirected stderr while the process lives"
          ((errNow.splitOn "flushed to stderr").length > 1) s!"stderr held: {errNow.quote}"
        Check.check "println's line is NOT yet in the redirected stdout (block-buffered)"
          outNow.isEmpty s!"stdout already held: {outNow.quote} — if Lean now flushes \
stdout eagerly, the premise of `logLine` has changed; update this file and its header"
        Check.checkEq "the child exited 0" rc 0
        Check.check "the buffered line does arrive at exit"
          ((outAfter.splitOn "buffered on stdout").length > 1) s!"stdout at exit: {outAfter.quote}") ]
