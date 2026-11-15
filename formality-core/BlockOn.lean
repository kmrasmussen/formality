-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Async.Basic

public section

/-!
# `BlockOn` — wait for an asynchronous computation, with the wait an effect

## Why this exists (FP-jj8f20rr, from FP-vef71xc2)

`Std.Async`'s blocking waits — `Async.block`, `EAsync.block`, `ETask.block`,
`EAsync.wait`, `BaseAsync.wait` — are `@[inline]` and wait with `Task.get`,
which is a **pure** function. When a caller discards both the result and the
error, as in `let _ ← x.block.toBaseIO` or `try x.block catch _ => pure ()`,
nothing depends on the `Task.get` once the wait is inlined, and the compiler
deletes it: `block` starts `x` on a task and returns at once. That is how
formality-tls's `Plain.close` returned before its TCP shutdown had run, and how
31 executables crashed after `main` returned (`formality-tls/NOTES.md`,
FP-vef71xc2; standalone repro `async-block-discarded-does-not-wait`,
unchanged on Lean master as of 2026-11-12).

The functions here start the computation with `asTask` and wait with
`IO.wait`, an `@[extern "lean_io_wait"]` effect. The compiler cannot delete an
effect, so the wait stays whatever the inliner decides and whether or not
anyone reads the result. They are what `#forbid_discarded_waits` and
`fl-audit --waits` (`DiscardedWait`) point to when they refuse a discarded
`block`.

## Why in formality-core

formality-core holds the method, not domain code (`NOTES.md`, "The rule"), and
a wait is not a way of stating or checking anything. It is here because the
check that refuses `block` runs on every package in the tree, and a check's
remedy has to be within reach of everything the check judges. formality-core
is the one package every package requires. It requires `Std.Async.Basic` only,
which is in the toolchain; nothing here imports `Lean`.

## Which one

| you have | you want | use |
|---|---|---|
| `x : Async α` / `EAsync ε α` | its value, its error propagated | `blockOn x` |
| `x : Async α` / `EAsync ε α` | its outcome as a value, nothing thrown | `blockOnResult x` |
| `t : ETask ε α` (already started) | its value, its error propagated | `blockOnTask t` |
| `x : BaseAsync α` | its value | `blockOnBase x` |

`blockOnResult` is the one for "best effort, but finish it": a `close` or
`shutdown` whose failure is not actionable is `discard <| blockOnResult x`,
and it waits.

TheoDD-comment-required: not provable — that the compiled code keeps a wait is
a property of code generation, not of a Lean term, and a property of the
result cannot tell a waiting function from one that returned early. Covered by
formality-tls's `plaincheck` (the same shape as `blockOnResult`, in
`Plain.await`, with mutations P1/P2 killed) and by `coretest`'s "blockOn
waits" checks, which fail when the wait is `Task.get` (checked, see
`NOTES.md`).
-/

open Std.Async

namespace Formality

/-- **Wait for an already-started task**, as an effect (`IO.wait`), and
rethrow its error. The replacement for `ETask.block`. -/
def blockOnTask (t : ETask ε α) : EIO ε α := do
  match ← IO.wait t with
  | .ok a => pure a
  | .error e => throw e

/-- **Run `x` and wait for it**, as an effect (`IO.wait`); its error is
rethrown. The replacement for `Async.block`, `EAsync.block` and `EAsync.wait`:
on `x : Async α` it is an `IO α`. -/
def blockOn (x : EAsync ε α) (prio := Task.Priority.default) : EIO ε α := do
  blockOnTask (← x.asTask (prio := prio))

/-- **Run `x` and wait for its outcome**, as an effect (`IO.wait`), returning
the error as a value. Nothing is thrown, so `discard <| blockOnResult x` is a
best-effort call that still waits — the shape that `let _ ← x.block.toBaseIO`
was meant to have. -/
def blockOnResult (x : EAsync ε α) (prio := Task.Priority.default) :
    BaseIO (Except ε α) := do
  match ← (x.asTask (prio := prio)).toBaseIO with
  | .ok t => IO.wait t
  | .error e => pure (.error e)

/-- **Run `x` and wait for its value**, as an effect (`IO.wait`). The
replacement for `BaseAsync.wait`, whose `Task.get` is deleted when the value is
unused. -/
def blockOnBase (x : BaseAsync α) (prio := Task.Priority.default) : BaseIO α := do
  IO.wait (← x.asTask (prio := prio))

end Formality
