-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import DiscardedWait
import BlockOn
import Std.Async
meta import DiscardedWait.Analysis
meta import Lean.Elab.Command
meta import Lean.Compiler.InlineAttrs

/-! # `DiscardedWait`, seen failing and seen passing

Every shape below is elaborated by Lean, inspected, and then **rolled back**
(`probe` restores the environment), so the planted discards never reach this
module's `.olean`. That matters: a tree-wide audit (`DiscardedWait.Olean`) reads every module a
build produced, and a planted control that stayed in the `.olean` would need
an exemption — the usual way a check gets silenced. There is none: this
package passes that audit like every other.

Each shape was first checked against the compiled code it stands for: the IR
of `let _ ← x.block.toBaseIO` is `BaseIO.asTask …; dec` (no `Task.get`), that
of `discard x.block` keeps `Task.get` and its `case` (read 2026-11-12, Lean
v4.35.0; the standalone repro `async-block-discarded-does-not-wait` runs them). -/

open Lean Elab Command Formality.DiscardedWait

/-- Elaborate `cmds`, return the findings in the declarations they added, and
restore the environment. -/
meta def probe (cmds : Array (TSyntax `command)) : CommandElabM (Array Finding) := do
  let env ← getEnv
  try
    for c in cmds do elabCommand c
    let added := (← getEnv).constants.map₂.foldl (fun acc n c =>
      if env.constants.map₂.contains n then acc else acc.push c) #[]
    let added := added.qsort (fun a b => Name.lt a.name b.name)
    let env' ← getEnv
    let inlined := fun n => match Compiler.getInlineAttribute? env' n with
      | some .noinline | none => false
      | some _ => true
    return findings added inlined
  finally
    setEnv env

/-- Report the findings of `cmds`, one line each, as `decl waiter`. -/
meta def report (cmds : Array (TSyntax `command)) : CommandElabM Unit := do
  let fs ← probe cmds
  if fs.isEmpty then logInfo "none"
  else logInfo (String.intercalate "\n" (fs.toList.map fun f =>
    s!"{privateToUserName f.decl} {f.waiter}" ++ (if f.reason == .discarded then "" else s!" ({repr f.reason})")))

set_option hygiene false

/-! ## Discarded: each is reported

The five waiters; the absorbers `toBaseIO`, `try … catch _ => pure ()`,
`observing`; through `discard`, a `do` sequence, a `match` arm, an `if`, a
loop body and a lift; the full name; an inlined alias. Each of these, compiled
with the toolchain's `lean -c`, has no `lean_task_get` left in its C
(2026-11-12). -/

/--
info: Probe.abbrevBlock Std.Async.Async.block (Formality.DiscardedWait.Reason.inlined)
Probe.baseWait Std.Async.BaseAsync.wait
Probe.catchEx Std.Async.Async.block
Probe.eAsyncBlock Std.Async.EAsync.block
Probe.eAsyncWait Std.Async.EAsync.wait
Probe.eTaskBlock Std.Async.ETask.block
Probe.inIf Std.Async.Async.block
Probe.inLoop Std.Async.Async.block
Probe.inMatch Std.Async.Async.block
Probe.inRepeat Std.Async.Async.block
Probe.inlineBlock Std.Async.Async.block (Formality.DiscardedWait.Reason.inlined)
Probe.letBound Std.Async.Async.block (Formality.DiscardedWait.Reason.handedOff)
Probe.observed Std.Async.Async.block
Probe.orElseUnit Std.Async.Async.block
Probe.toBaseIODiscard Std.Async.Async.block
Probe.toBaseIODiscarded Std.Async.Async.block
Probe.tryCatchNat Std.Async.Async.block
Probe.tryCatchUnit Std.Async.Async.block
Probe.viaAlias Std.Async.Async.block
Probe.viaGuard Std.Async.Async.block (Formality.DiscardedWait.Reason.handedOff)
Probe.viaQuietly Std.Async.Async.block (Formality.DiscardedWait.Reason.handedOff)
-/
#guard_msgs in
run_cmd report #[
  ← `(command| open Std.Async in
      def Probe.toBaseIODiscarded (x : Async Unit) : IO Unit := do
        let _ ← x.block.toBaseIO),
  ← `(command| open Std.Async in
      def Probe.toBaseIODiscard (x : Async Nat) : IO Unit := do
        discard <| x.block.toBaseIO
        IO.println "after"),
  ← `(command| open Std.Async in
      def Probe.tryCatchUnit (x : Async Unit) : IO Unit := do
        try x.block catch _ => pure ()),
  -- a used value would keep it; here the `try` is followed by more work
  ← `(command| open Std.Async in
      def Probe.tryCatchNat (x : Async Nat) : IO Unit := do
        let _ ← (try x.block catch _ => pure 0)
        IO.println "after"),
  -- OVER-REPORTED ON PURPOSE: today neither is inlined and the C keeps
  -- `lean_task_get` (2026-11-12); they absorb exactly as `try … catch` does,
  -- and inlining them is the compiler's choice, not a fact to rest on
  ← `(command| open Std.Async in
      def Probe.catchEx (x : Async Unit) : BaseIO Unit :=
        EIO.catchExceptions x.block (fun _ => pure ())),
  ← `(command| open Std.Async in
      def Probe.orElseUnit (x : Async Unit) : IO Unit := do
        x.block <|> pure ()),
  -- handed to a function the walk does not model: refused, since an inlined
  -- `try a catch _ => pure ()` there loses the wait (C read 2026-11-12) and
  -- a non-inlined one does not, and the walk cannot see which
  ← `(command| @[inline] def Probe.quietly (a : IO Unit) : IO Unit :=
        try a catch _ => pure ()),
  ← `(command| open Std.Async in
      def Probe.viaQuietly (x : Async Unit) : IO Unit := do
        Probe.quietly x.block
        IO.println "after"),
  ← `(command| def Probe.guard (act : IO α) : IO (Except String α) := do
        match ← act.toBaseIO with
        | .ok a => pure (.ok a)
        | .error e => pure (.error (toString e))),
  ← `(command| open Std.Async in
      def Probe.viaGuard (x : Async Nat) : IO Unit := do
        match ← Probe.guard x.block with
        | .ok n => IO.println s!"{n}"
        | .error e => IO.eprintln e),
  -- bound by `let`, then used where the walk cannot follow
  ← `(command| open Std.Async in
      def Probe.letBound (x : Async Unit) : IO Unit := do
        let act := x.block
        let _ ← act.toBaseIO
        IO.println "after"),
  -- `repeat`: a test fixture's retry loop, before it used `blockOn`
  ← `(command| open Std.Async in
      def Probe.inRepeat (x : Async Unit) : IO Unit := do
        repeat
          try x.block catch _ => pure ()),
  ← `(command| open Std.Async in
      def Probe.observed (x : Async Unit) : IO Unit := do
        let _ ← observing x.block
        IO.println "after"),
  ← `(command| open Std.Async in
      def Probe.eAsyncBlock (x : EAsync String Unit) : BaseIO Unit := do
        let _ ← (EAsync.block x).toBaseIO),
  ← `(command| open Std.Async in
      def Probe.eAsyncWait (x : EAsync String Unit) : BaseIO Unit := do
        let _ ← (EAsync.wait x).toBaseIO),
  ← `(command| open Std.Async in
      def Probe.eTaskBlock (t : ETask String Unit) : BaseIO Unit := do
        let _ ← (ETask.block t).toBaseIO),
  -- no error to escape: an unused value is enough
  ← `(command| open Std.Async in
      def Probe.baseWait (x : BaseAsync Unit) : IO Unit := do
        let _ ← x.wait
        IO.println "after"),
  ← `(command| open Std.Async in
      def Probe.inMatch (x : Async Unit) (b : Option Nat) : IO Unit := do
        match b with
        | some _ => let _ ← x.block.toBaseIO
        | none => pure ()
        IO.println "after"),
  ← `(command| open Std.Async in
      def Probe.inIf (x : Async Unit) (b : Bool) : IO Unit := do
        if b then try x.block catch _ => pure ()
        IO.println "after"),
  -- a test fixture's loop, before it used `blockOn`
  ← `(command| open Std.Async in
      def Probe.inLoop (xs : List (Async Unit)) : IO Unit := do
        for x in xs do
          try x.block catch _ => pure ()),
  -- the full name, no dot notation, no `open`: the term is the same
  ← `(command|
      def Probe.viaAlias (x : Std.Async.Async Unit) : IO Unit := do
        let _ ← (Std.Async.Async.block x).toBaseIO),
  -- an alias the compiler inlines exports the hazard to every caller: a
  -- caller of either that discards loses the wait (IR read 2026-11-12), so
  -- the alias itself is the finding
  ← `(command| open Std.Async in
      @[inline] def Probe.inlineBlock (x : Async α) : IO α := x.block),
  ← `(command| open Std.Async in
      abbrev Probe.abbrevBlock (x : Async α) : IO α := x.block)
]

/-! ## Kept: none is reported

The error escapes (`discard`, a bare statement, the declaration's result, a
handler that reads or acts on the error), or the value is consumed. Each of
these waits in the compiled code. -/

/-- info: none -/
#guard_msgs in
run_cmd report #[
  ← `(command| open Std.Async in
      def Keep.discarded (x : Async Unit) : IO Unit := do
        discard x.block
        IO.println "after"),
  ← `(command| open Std.Async in
      def Keep.statement (x : Async Unit) : IO Unit := do
        x.block
        IO.println "after"),
  ← `(command| open Std.Async in
      def Keep.result (x : Async Nat) : IO Nat := x.block),
  ← `(command| open Std.Async in
      def Keep.used (x : Async Nat) : IO Unit := do
        match ← x.block.toBaseIO with
        | .ok n => IO.println s!"{n}"
        | .error _ => pure ()),
  ← `(command| open Std.Async in
      def Keep.handlerActs (x : Async Unit) : IO Unit := do
        try x.block catch e => IO.eprintln s!"{e}"),
  ← `(command| open Std.Async in
      def Keep.handlerLogs (x : Async Unit) : IO Unit := do
        try x.block catch _ => IO.eprintln "failed"),
  ← `(command| open Std.Async in
      def Keep.valueUsed (x : Async Nat) : IO Unit := do
        let n ← (try x.block catch _ => pure 0)
        IO.println s!"{n}"),
  -- a closure handed to a task: its result is the closure's return value
  ← `(command| open Std.Async in
      def Keep.inTask (x : Async Unit) : IO Unit := do
        discard <| IO.asTask x.block),
  -- `AsyncTask.block` is not `@[inline]`: its `Task.get` is its own result
  ← `(command| open Std.Async in
      def Keep.asyncTask (t : AsyncTask Unit) : IO Unit := do
        let _ ← t.block.toBaseIO),
  -- the error skips work only success does (`IO.println "inner"`), so the
  -- outer `toBaseIO` cannot merge the two paths
  ← `(command| open Std.Async in
      def Keep.nested (x : Async Unit) : IO Unit := do
        let _ ← (do discard x.block; IO.println "inner").toBaseIO),
  -- an alias the compiler does not inline is called, not inlined: kept
  ← `(command| open Std.Async in
      def Keep.plainAlias (x : Async α) : IO α := x.block),
  -- the replacement
  ← `(command| open Std.Async in
      def Keep.blockOn (x : Async Unit) : IO Unit := do
        discard <| Formality.blockOnResult x)
]

/-! ## The audit's control is what Lean elaborates

`controlValue`, which a tree-wide audit checks itself against before it
judges a package, is the term Lean produces for the canonical discarded wait
— not a hand-written approximation of it. -/

/-- info: control matches -/
#guard_msgs in
run_cmd do
  let env ← getEnv
  try
    elabCommand (← `(command| open Std.Async in
      def Control.planted (x : Async Unit) : IO Unit := do
        let _ ← x.block.toBaseIO))
    -- a `module` makes it private: look it up by its user-facing name
    let some c := (← getEnv).find? (mkPrivateName (← getEnv) `Control.planted)
      | throwError "not added"
    let v := c.value!
    -- `==` on `Expr` is alpha-equivalence: binder names are not compared
    if v == controlValue then logInfo "control matches"
    else logInfo m!"control differs:\n{v}\nvs\n{controlValue}"
  finally
    setEnv env

#guard controlsCaught

/-! ## The command, on this module

Nothing above stayed in the environment, so this file is clean, which is what
a tree-wide audit over formality-core reads too. -/

/-- info: no discarded wait in this module's 4 declaration(s) -/
#guard_msgs in
#forbid_discarded_waits
