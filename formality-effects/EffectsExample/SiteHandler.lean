-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Effects
import Std.Async
import Substitutions.Control -- the planted control #audit_no_laundering runs first

/-!
# `EffectsExample.SiteHandler` — proof that this fits a REAL web framework

`EffectsExample/Handler.lean` uses a simplified `EffRoute`. This file removes
the simplification and checks the claim against the handler type a web
framework's route actually has:

```lean
-- the framework's route module
structure Route (Deps In Out Err : Type) ... where
  handler : Deps -> In -> ContextAsync (Except Err Out)
```

That type is `ContextAsync`, **not** `IO`. `ContextAsync` is
`ReaderT CancellationContext Async` (`Std/Async/ContextAsync.lean:28`), which is
a different monad from the one `Eff` wraps. If the two could not be bridged, the
whole package would be a nice idea that does not fit the framework it was
designed for — so this file exists to check, not to assert.

**They bridge.** `Std.Async` ships `instance : MonadLift IO ContextAsync`
(`ContextAsync.lean:216`), so `Eff.runIn` discharges an `Eff` into a
`ContextAsync` and the resulting function has exactly the handler shape a route
declares. `#guard_msgs` on the `#check` below pins that, so a future change to
either side breaks this file rather than being discovered during a migration.

This file deliberately does **not** `require` the framework. Depending on it to
prove a type-level claim about it would make `formality-effects` un-buildable
whenever the framework is mid-refactor, and a cross-package path dependency is a
*live* coupling. The handler type is reproduced literally instead; if the
framework's shape changes, this file goes stale silently, which is the accepted
cost and is item 2 of the package README's gap list.
-/

namespace EffectsExample.SiteHandler

open Effects Effects.Eff Effects.Prim Std.Async

/-! ## A web framework's handler shape, reproduced literally -/

/-- Stand-in for a route's dependency record. A real `Deps` is a type
    parameter; the shape is what matters. Note it is *itself* a capability
    record in the reader-passing style — the pattern is kept and augmented
    rather than replaced, because a record with no write capability in it does
    nothing about ambient `IO`; the effect index on top is what does. -/
structure Deps where
  configPath : System.FilePath

/-! ## A handler written as an `Eff` -/

/-- The effectful core, honestly typed. This is where the guarantee lives. -/
def lookupEff (d : Deps) (key : String) : Eff [Cap.readsFS] (Except String String) := do
  let present ← pathExists d.configPath
  if !present then return .error "no config"
  let body ← readFile d.configPath
  match body.splitOn "\n" |>.find? (·.startsWith (key ++ "=")) with
  | none => return .error s!"no key {key}"
  | some line => return .ok (line.drop (key.length + 1)).toString

/--
**The handler.** Type is `Deps → In → ContextAsync (Except Err Out)` —
byte-for-byte the shape a route's handler field demands.

The migration for an existing route is therefore:
1. move the body into an `Eff ε` function, and
2. wrap the call site in `Eff.runIn`.

Nothing about the route table, the codecs, the OpenAPI generation or the
dispatcher changes. That is the whole diff.
-/
def lookupHandler (d : Deps) (key : String) : ContextAsync (Except String String) :=
  Eff.runIn (lookupEff d key)

/-! ## The assertion

`#guard_msgs` pins the type. If `Eff.runIn` stopped producing exactly that
handler shape — or if `MonadLift IO ContextAsync` went away — this breaks the
build instead of surfacing later as a failed migration.

**Why `#check lookupHandler` and not `#check @lookupHandler`.** The two print
differently, and only one of them pins what this file claims to pin:

* `#check @f` prints the **short**, namespace-relative name and the type in
  **arrow** form: `lookupHandler : Deps → String → ...`.
* `#check f` prints the **fully-qualified** name and the type in **binder**
  form: `EffectsExample.SiteHandler.lookupHandler (d : Deps) (key : String) : ...`.

The qualified name is worth having — it pins *which* declaration is being
checked, so moving this definition to another namespace is a build break rather
than a silent pass. Hence the un-`@`'d form.
-/

/--
info: EffectsExample.SiteHandler.lookupHandler (d : Deps) (key : String) : ContextAsync (Except String String)
-/
#guard_msgs in
#check lookupHandler

/-! ## What this does NOT show

Honesty about the seam, because it is the thing most likely to bite:

An `Eff` cannot **await**. `Eff.runIn` discharges a *complete* `Eff` computation
into `ContextAsync`; it does not let `Async` operations appear *inside* one. A
handler that reads a file, then awaits a database query, then reads another
file cannot be one `Eff` — it is two `Eff`s with an await between them, which
works but means the capability set is stated twice.

Fixing that means generalising `Eff` over a base monad
(`Eff (m := ContextAsync) ε α`), which is a genuine piece of work: every
primitive in `Effects/Prim.lean` would need to be polymorphic or lifted, and the
`LawfulMonad` proof would need `LawfulMonad ContextAsync`, which Lean does not
ship (it ships no `LawfulMonad IO` either — this package had to prove that one;
see `Effects/Core.lean`). Listed as gap 1 in the README.

A framework's database layer is the concrete case: its `query` returns
`ContextAsync (Except DbErr (Array Row))`, so a handler doing FS-then-DB-then-FS
hits this immediately.
-/

#audit_no_unsafe_assume EffectsExample.SiteHandler
#audit_no_laundering EffectsExample.SiteHandler
#audit_no_forging EffectsExample.SiteHandler

end EffectsExample.SiteHandler
