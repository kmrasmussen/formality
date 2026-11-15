-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Declaration
public import Lean.Util.FoldConsts

public section

/-!
# `DiscardedWait.Analysis` — a `Std.Async` wait whose result and error go nowhere

## The defect (FP-jj8f20rr, from FP-vef71xc2)

`Std.Async`'s blocking waits are `@[inline]` and wait with the pure
`Task.get`:

```lean
@[inline] def ETask.block (x : ETask ε α) : EIO ε α := do
  match x.get with
  | .ok a => return a
  | .error e => throw e
```

Once that is inlined into a caller that discards the value AND the error, the
two branches of the `match` continue identically, the `match` goes, and the
`Task.get` is dead code. The compiler deletes it, and `block` returns without
waiting. Measured on Lean v4.35.0 (the standalone repro `async-block-discarded-does-not-wait`,
and the IR read in this branch): `let _ ← x.block.toBaseIO` and
`try x.block catch _ => pure ()` return at once; `discard x.block` (the error
still propagates) and a used result wait. `let _ ← (x : BaseAsync Unit).wait`
loses its wait too: there is no error at all, so an unused value is enough.

## What this module decides, on elaborated terms

A **waiter** is one of the five Std functions above (`waiters`). The walk
(`visit`) carries, for the action at each position, whether its value is
consumed (`Ctx.used`) and whether its error escapes (`Ctx.errOut`). At a
declaration's top both are true: value and error leave through the
declaration's own result. An occurrence of a waiter is a **finding** when

* **`discarded`**: its value is not consumed (or is `Unit`/`PUnit`, which
  carries nothing) and its error does not escape: it is caught by an absorber
  whose output is not consumed (`EIO.toBaseIO`, `EIO.toIO'`, `observing`) or
  by a `try … catch` whose handler is `fun _ => pure v` (`tryCatch`,
  `tryCatchThe`, `EIO.catchExceptions`, `<|>`), with no effectful work between
  it and the absorber that only success would do (`bind`'s and `*>`'s
  continuation, `<*`'s second action). `BaseAsync.wait` has no error.
* **`inlined`**: it sits in a definition with an inline attribute (an
  `abbrev` has one). Its callers inline it, and each decides whether the wait
  survives, so an inlined alias of `block` is refused at the alias.
* **`handedOff`**: it reaches a function the walk does not model — as an
  argument, inside a lambda or action argument, or bound by `let` — in a
  position where its error would escape only into that function. Whether that
  function keeps the error is in a body this walk does not see: an
  `@[inline] def quietly (a : IO Unit) := try a catch _ => pure ()` makes
  `quietly x.block` lose its wait (C read 2026-11-12), a non-inlined one does
  not. So it is refused, and `blockOn` is the answer either way. The
  exception is `boundaries`: `IO.asTask` and its siblings run their argument
  as a closure whose result they keep.

Modelled through: `bind`, `=<<`, `discard`, `*>`, `<*`, `<$>`, `<&>`, the
lifts, `try … finally`, `ite`, `dite`, `cond`, matchers, `casesOn`/`rec`,
and the loops `for … in` (`forIn`, `forIn'`), `forM` and `repeat`.

**Precision, measured.** Over the 1422 `.olean`s of this tree's 61 packages
(2026-11-12) the walk reported exactly the two known discarded sites
(`formality-http-client`'s `serveOnce`, `formality-compose`'s `DoorFixture`)
and three `handedOff` sites (`formality-openrouter`'s `guard .io
(EAsync.block …)`, whose `guard` is not inlined, so they did wait). All five
are now `blockOn`. Every shape in `DiscardedWait.SelfTest` was compiled with
`lean -c` and its C read for `lean_task_get`; the walk agrees with the C on
all of them except the three it over-reports on purpose: `EIO.catchExceptions`
and `<|>` absorb exactly as `try … catch` does, and today the compiler keeps
their `Task.get` only because it does not inline them; and a `handedOff` to a
function that is not inlined (`Probe.viaGuard`, the openrouter shape), which
the walk cannot tell from one that is.

## The honest wall

The compiler deletes the wait after inlining; this walk reads the term before
it. It refuses what it cannot see through rather than passing it, so what is
left is where its MODEL of a known function could be wrong:

* A user `MonadLift`/`Bind` instance that swallows errors: lifts and `bind` are
  modelled as the standard ones (transparent, error-propagating), whatever
  instance the term names.
* A Lean release that changes which of `Std.Async`'s waits are `@[inline]`
  pure-`Task.get` waits (`waiters`), or adds an absorber the table does not
  name. Re-read `Std/Async/Basic.lean` on every toolchain bump; NOTES.md says
  so.
* Raw `Task.get` and `MaybeTask.get` are pure functions of a task, not
  actions: an unused pure value is deleted by the language's semantics, and
  `IO.wait` is the effectful wait. Out of scope.
* `AsyncTask.block` is not `@[inline]`; its `Task.get` is its own return value
  and is kept (C read 2026-11-12). It is not a waiter.

TheoDD-comment-required: not provable — whether the compiler keeps a wait is a
property of code generation, and the walk's own behaviour is over `Name`s,
whose equality is `@[extern]` and does not reduce in the kernel. Covered by
`DiscardedWait.SelfTest` (each planted shape reported, each kept one not, both
read against the compiled C), by `controlsCaught` and `inlineReaderCaught`
(the gate's run refuses to answer unless its own controls are reported), and
by the mutation rows in `tool/mutations.sh`.
-/

namespace Formality.DiscardedWait

open Lean

/-- A `Std.Async` function that waits with the pure `Task.get`. -/
structure Waiter where
  name : Name
  /-- Index of the value type among its arguments. -/
  valueArg : Nat
  /-- Arguments up to and including the computation waited for. -/
  arity : Nat
  /-- It can fail, so its error can keep the wait alive. -/
  fallible : Bool
deriving Inhabited, Repr

/-- The waiters of Lean v4.35.0's `Std.Async.Basic`, by their elaborated
names. Re-read `Std/Async/Basic.lean` on a toolchain bump: a new `@[inline]`
wait built on `Task.get` belongs here, and a Std that waits with `IO.wait`
removes one. -/
def waiters : Array Waiter := #[
  { name := `Std.Async.ETask.block,   valueArg := 1, arity := 3, fallible := true },
  { name := `Std.Async.EAsync.block,  valueArg := 1, arity := 3, fallible := true },
  { name := `Std.Async.Async.block,   valueArg := 0, arity := 2, fallible := true },
  { name := `Std.Async.EAsync.wait,   valueArg := 1, arity := 3, fallible := true },
  { name := `Std.Async.BaseAsync.wait, valueArg := 0, arity := 2, fallible := false } ]

/-- What happens to an action's value and error. -/
structure Flow where
  /-- Its value is consumed. -/
  used : Bool
  /-- Its error escapes: to the declaration's caller, into a value that is
  consumed, into a handler that does something with it, or past work that
  only the success path does. -/
  errOut : Bool
deriving Inhabited, Repr, BEq

/-- Both leave: a declaration's own result. -/
def Flow.escapes : Flow := { used := true, errOut := true }

/-- What happens to the action at the current position, under two readings
computed in lockstep: `strict`, where anything handed to a function the walk
does not model is discarded, and `lenient`, where it escapes. The verdict is
`strict`'s; `lenient` only names the reason (`discarded` when even the lenient
reading loses the wait, `handedOff` when only the unknown function does). -/
structure Ctx where
  strict : Flow
  lenient : Flow
deriving Inhabited, Repr, BEq

/-- A declaration's own result: both value and error leave, in both readings. -/
def Ctx.escapes : Ctx := { strict := .escapes, lenient := .escapes }

/-- Inside something handed to a function the walk does not model. -/
def Ctx.handed : Ctx := { strict := { used := false, errOut := false }, lenient := .escapes }

/-- The same rule, applied to both readings. -/
def Ctx.map (f : Flow → Flow) (c : Ctx) : Ctx := { strict := f c.strict, lenient := f c.lenient }

/-- Why an occurrence is a finding. -/
inductive Reason where
  /-- Its value and its error are both discarded where it stands. -/
  | discarded
  /-- It is in an `@[inline]`/`@[macro_inline]`/`@[always_inline]`
  definition (an `abbrev` is `@[inline]`): every caller inlines it, and the
  caller decides whether the wait survives. -/
  | inlined
  /-- It reaches a function this walk does not model, where its error would
  escape only into that function: whether the function keeps it is in a body
  the walk does not see. -/
  | handedOff
deriving Inhabited, Repr, BEq

/-- One finding. -/
structure Finding where
  /-- The declaration whose term contains it. -/
  decl : Name
  /-- The waiter. -/
  waiter : Name
  reason : Reason := .discarded
deriving Inhabited, Repr, BEq

/-- `Unit` or `PUnit`: a value that carries nothing, so "consumed" is moot. -/
def isUnitType (e : Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const n _ => n == ``Unit || n == ``PUnit
  | _ => false

/-- Does this flow lose the wait of this occurrence? -/
def discards (ctx : Flow) (w : Waiter) (args : Array Expr) : Bool :=
  let informative := ctx.used && !isUnitType (args[w.valueArg]?.getD default)
  let errLost := !w.fallible || !ctx.errOut
  !informative && errLost

/-- The body of `f` with its first `n` binders removed, if it has them. -/
def lamBody? (f : Expr) : Nat → Option Expr
  | 0 => some f
  | n + 1 => match f.consumeMData with
    | .lam _ _ b _ => lamBody? b n
    | _ => none

/-- Does the one-argument function `f` read its argument? A function that is
not a literal lambda is assumed to. -/
def readsArg (f : Expr) : Bool :=
  match f.consumeMData with
  | .lam _ _ b _ => b.hasLooseBVar 0
  | _ => true

/-- `pure v`, nothing else: an action with no effect. -/
def isPure (b : Expr) : Bool :=
  match b.consumeMData.getAppFn with
  | .const n _ => n == ``Pure.pure
  | _ => false

/-- A continuation `fun x => pure v` that does not read `x`: running it or
skipping it cannot be told apart, so an error that skips it is not seen. -/
def trivialCont (k : Expr) : Bool :=
  match k.consumeMData with
  | .lam _ _ b _ => !b.hasLooseBVar 0 && isPure b
  | _ => false

/-- A handler `fun e => pure v` that does not read `e`: the error path and the
success path can be identical. -/
def silentHandler (h : Expr) : Bool := trivialCont h

/-- A matcher, recursor or `casesOn`: its lambda arguments are alternatives,
each the whole application's result. -/
def isMatchLike (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "match_" || s == "casesOn" || s == "rec" || s == "recOn"
  | _ => false

/-- Lifts: the last argument is the action, passed through unchanged. -/
def lifts : Array Name :=
  #[``liftM, ``monadLift, ``MonadLiftT.monadLift, ``MonadLift.monadLift,
    ``BaseIO.toIO, ``BaseIO.toEIO, ``IO.toEIO, ``EIO.toIO]

/-- Absorbers whose output is `Except ε α`: the error becomes part of a value,
so it escapes exactly when that value is consumed. All three are inlined
(IR read 2026-11-12). -/
def toExcept : Array Name := #[``EIO.toBaseIO, ``EIO.toIO', ``observing]

/-- `try … catch`, as elaborated: `@tryCatch ε m inst α x h` (6 arguments).
All three are inlined for `IO` (C read 2026-11-12). `EIO.catchExceptions` and
`<|>` are modelled the same way below although, today, the compiler does not
inline them and their `Task.get` survives: they absorb exactly as `try …
catch` does, and whether they are inlined is the compiler's choice. -/
def tryCatches : Array Name :=
  #[``MonadExcept.tryCatch, ``MonadExceptOf.tryCatch, ``tryCatchThe]

/-- Functions an action may be handed to whose argument is compiled as a
closure they run and whose result they keep: a waiter inside keeps its wait.
Every OTHER function the walk does not model may absorb (`Reason.handedOff`). -/
def boundaries : Array Name :=
  #[``IO.asTask, ``BaseIO.asTask, ``EIO.asTask, ``IO.mapTask, ``BaseIO.mapTask,
    ``EIO.mapTask, ``IO.bindTask, ``BaseIO.bindTask, ``EIO.bindTask]

/-- The walk. `ctx` describes the action `e` denotes (when `e` is one). -/
partial def visit (decl : Name) (ctx : Ctx) (e : Expr) : StateM (Array Finding) Unit := do
  match e with
  | .mdata _ b => visit decl ctx b
  | .lam _ t b _ => visit decl .escapes t; visit decl ctx b
  | .forallE _ t b _ => visit decl .escapes t; visit decl .escapes b
  | .letE _ t v b _ =>
    -- a `let`-bound action is run wherever the body says: not modelled
    visit decl .escapes t; visit decl .handed v; visit decl ctx b
  | .proj _ _ s => visit decl .escapes s
  | .app .. => visitApp ctx e
  | _ => pure ()
where
  /-- An argument, if present, under `c`. -/
  arg (c : Ctx) (args : Array Expr) (i : Nat) : StateM (Array Finding) Unit :=
    match args[i]? with
    | some a => visit decl c a
    | none => pure ()
  /-- A lambda argument with `n` binders whose body is under `c`. -/
  body (c : Ctx) (n : Nat) (args : Array Expr) (i : Nat) : StateM (Array Finding) Unit :=
    match args[i]? with
    | some a => match lamBody? a n with
      | some b => visit decl c b
      | none => visit decl .handed a
    | none => pure ()
  /-- Everything not given a role: the rest of the arguments — escaping for a
  function the walk models (types, instances, plain values), handed over for
  one it does not. -/
  rest (args : Array Expr) (handled : List Nat) (known : Bool := true) :
      StateM (Array Finding) Unit := do
    for i in [0:args.size] do
      unless handled.contains i do
        visit decl (if known then .escapes else .handed) args[i]!
  /-- An absorber `x` caught by handler/thunk `h` whose result has type `t`. -/
  caught (ctx : Ctx) (t : Expr) (h : Expr) : Ctx :=
    ctx.map fun c => { used := c.used, errOut := (c.used && !isUnitType t) || !silentHandler h }
  visitApp (ctx : Ctx) (e : Expr) : StateM (Array Finding) Unit := do
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let some n := fn.constName? | do visit decl .handed fn; rest args [] (known := false)
    let sz := args.size
    if let some w := waiters.find? (·.name == n) then
      if sz ≥ w.arity && discards ctx.strict w args then
        let reason := if discards ctx.lenient w args then Reason.discarded else .handedOff
        modify (·.push { decl, waiter := n, reason })
      rest args []
    else if n == ``Bind.bind && sz == 6 then
      -- @bind m inst α β x f: an error of `x` skips `f`
      let k := args[5]!
      arg (ctx.map fun c => { used := readsArg k, errOut := c.errOut || !trivialCont k }) args 4
      body ctx 1 args 5
      rest args [4, 5]
    else if n == ``Bind.bindLeft && sz == 6 then
      -- @bindLeft α m β inst f x
      let k := args[4]!
      arg (ctx.map fun c => { used := readsArg k, errOut := c.errOut || !trivialCont k }) args 5
      body ctx 1 args 4
      rest args [4, 5]
    else if n == ``Functor.discard && sz == 4 then
      arg (ctx.map ({ · with used := false })) args 3
      rest args [3]
    else if n == ``SeqRight.seqRight && sz == 6 then
      -- @seqRight f inst α β x (fun _ => y)
      let k := args[5]!
      arg (ctx.map fun c => { used := false, errOut := c.errOut || !trivialCont k }) args 4
      body ctx 1 args 5
      rest args [4, 5]
    else if n == ``SeqLeft.seqLeft && sz == 6 then
      let k := args[5]!
      arg (ctx.map fun c => { c with errOut := c.errOut || !trivialCont k }) args 4
      body (ctx.map ({ · with used := false })) 1 args 5
      rest args [4, 5]
    else if n == ``Functor.map && sz == 6 then
      let g := args[4]!
      arg (ctx.map fun c => { c with used := c.used && readsArg g }) args 5
      rest args [5]
    else if n == ``Functor.mapRev && sz == 6 then
      let g := args[5]!
      arg (ctx.map fun c => { c with used := c.used && readsArg g }) args 4
      rest args [4]
    else if lifts.contains n && sz ≥ 1 then
      arg ctx args (sz - 1)
      rest args [sz - 1]
    else if toExcept.contains n && sz ≥ 1 then
      -- the Except value carries the error: it escapes iff the value is used
      arg (ctx.map fun c => { used := c.used, errOut := c.used }) args (sz - 1)
      rest args [sz - 1]
    else if tryCatches.contains n && sz == 6 then
      -- @tryCatch ε m inst α x h
      arg (caught ctx args[3]! args[5]!) args 4
      body ctx 1 args 5
      rest args [4, 5]
    else if n == ``EIO.catchExceptions && sz == 4 then
      -- @EIO.catchExceptions ε α x h
      arg (caught ctx args[1]! args[3]!) args 2
      body ctx 1 args 3
      rest args [2, 3]
    else if n == ``HOrElse.hOrElse && sz == 6 then
      -- `x <|> y` on an action: @hOrElse α β γ inst x (fun _ => y), α = m T
      arg (caught ctx (args[0]!.getAppArgs.back?.getD default) args[5]!) args 4
      body ctx 1 args 5
      rest args [4, 5]
    else if n == ``ForIn.forIn && sz == 8 then
      -- @forIn m ρ α inst β xs init (fun x s => body): the loop consumes the
      -- body's step, and the body's error ends the loop
      body (ctx.map fun c => { used := true, errOut := c.errOut }) 2 args 7
      rest args [7]
    else if n == ``ForIn'.forIn' && sz == 9 then
      body (ctx.map fun c => { used := true, errOut := c.errOut }) 3 args 8
      rest args [8]
    else if n == ``ForM.forM && sz == 6 then
      body (ctx.map fun c => { used := true, errOut := c.errOut }) 1 args 5
      rest args [5]
    else if n == ``tryFinally && sz == 7 then
      -- @tryFinally m α β inst inst x fin: `fin` runs on both paths
      arg ctx args 5
      arg (ctx.map ({ · with used := false })) args 6
      rest args [5, 6]
    else if n == ``ite && sz == 5 then
      arg ctx args 3; arg ctx args 4; rest args [3, 4]
    else if n == ``dite && sz == 5 then
      body ctx 1 args 3; body ctx 1 args 4; rest args [3, 4]
    else if n == ``cond && sz == 4 then
      arg ctx args 2; arg ctx args 3; rest args [2, 3]
    else if isMatchLike n then
      -- alternatives are lambdas whose bodies are the result; the motive is a
      -- lambda too, and visiting it under `ctx` finds nothing (it is a type)
      for a in args do
        match a.consumeMData with
        | .lam .. => visit decl ctx a
        | _ => visit decl .escapes a
    else if boundaries.contains n then
      rest args []
    else
      rest args [] (known := false)

/-- Every waiter occurrence in `e`, whatever its context. -/
def waitersIn (e : Expr) : Array Name :=
  e.foldConsts #[] fun n acc => if waiters.any (·.name == n) then acc.push n else acc

/-- The findings in one declaration's value. `inlined`: the declaration
carries an inline attribute, so every waiter in it is one (`Reason.inlined`).
Theorems, axioms, inductives and constructors have no run-time value. -/
def findingsOf (c : ConstantInfo) (inlined : Bool := false) :
    Array Finding :=
  let v? := match c with
    | .defnInfo d => some d.value
    | .opaqueInfo d => some d.value
    | _ => none
  match v? with
  | none => #[]
  | some v =>
    if inlined then (waitersIn v).map fun w => { decl := c.name, waiter := w, reason := .inlined }
    else ((visit c.name .escapes v).run #[]).2

/-- The findings in a set of declarations, in order. -/
def findings (cs : Array ConstantInfo) (inlined : Name → Bool := fun _ => false)
    : Array Finding :=
  cs.foldl (fun acc c => acc ++ findingsOf c (inlined c.name)) #[]

/-- The line a finding is reported as. -/
def Finding.describe (f : Finding) : String :=
  let why := match f.reason with
    | .discarded => "with its result and its error both discarded; the compiler \
deletes its wait (`Task.get` is pure), so it returns before the computation has run"
    | .inlined => "inside an inlined definition: each caller decides whether its \
wait survives, and one that discards the result deletes it"
    | .handedOff => "handed to a function that may discard its result and error"
  s!"{f.decl}: `{f.waiter}` {why} (FP-jj8f20rr). Use `Formality.blockOnResult` \
(or `blockOn`, `blockOnTask`, `blockOnBase`; formality-core `BlockOn`), which \
waits with `IO.wait`"

/-! ## The control the gate's run checks itself against

`let _ ← x.block.toBaseIO` in `IO`, exactly as Lean v4.35.0 elaborates it
(`DiscardedWait.SelfTest` checks it against the elaborated
`DiscardedWait.Fixture.Planted.toBaseIODiscarded`, so it cannot drift from
what the elaborator produces). `fl-audit --waits` refuses to judge a package
unless this is reported. -/

/-- `fun x => let _ ← x.block.toBaseIO; pure ()`, as elaborated. -/
def controlValue : Expr :=
  let ioErr := Expr.const ``IO.Error []
  let unit := Expr.const ``Unit []
  let io := mkApp (.const ``EIO []) ioErr
  let baseIO := Expr.const ``BaseIO []
  let exc := mkApp2 (.const ``Except [0, 0]) ioErr unit
  let asyncUnit := mkApp (.const `Std.Async.Async []) unit
  let monadIO := mkApp (.const ``instMonadEIO []) ioErr
  let liftInst := mkApp3 (.const ``instMonadLiftTOfMonadLift [0, 0, 0, 0]) baseIO baseIO io
    |>.app (mkApp (.const ``instMonadLiftBaseIOEIO []) ioErr)
    |>.app (mkApp (.const ``instMonadLiftT [0, 0]) baseIO)
  let x := Expr.bvar 0
  let blk := mkApp2 (.const `Std.Async.Async.block []) unit x
    |>.app (.const ``Task.Priority.default [])
  let toB := mkApp3 (.const ``EIO.toBaseIO []) ioErr unit blk
  let lifted := mkApp5 (.const ``liftM [0, 0, 0]) baseIO io liftInst exc toB
  -- the do block's monad is the constant `IO`; the lift's target is `EIO IO.Error`
  let ioC := Expr.const ``IO []
  let pureU := mkApp4 (.const ``Pure.pure [0, 0]) ioC
      (mkApp2 (.const ``Applicative.toPure [0, 0]) ioC
        (mkApp2 (.const ``Monad.toApplicative [0, 0]) ioC monadIO)) unit (.const ``Unit.unit [])
  let k := Expr.lam `__x exc pureU .default
  let bnd := mkApp6 (.const ``Bind.bind [0, 0]) ioC
    (mkApp2 (.const ``Monad.toBind [0, 0]) ioC monadIO) exc unit lifted k
  .lam `x asyncUnit bnd .default

/-- The control, as a constant. -/
def control : ConstantInfo :=
  .defnInfo { name := `Formality.DiscardedWait.control, levelParams := [],
              type := .sort 0, value := controlValue, hints := .opaque,
              safety := .safe }

/-- The walk reports the control: the one condition under which a run of it
over a package may be read as a verdict. -/
def controlsCaught : Bool :=
  findingsOf control == #[{ decl := `Formality.DiscardedWait.control,
                            waiter := `Std.Async.Async.block }]

end Formality.DiscardedWait
