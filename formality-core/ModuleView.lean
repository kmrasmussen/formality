-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Elab.Command

public section

/-!
# `ModuleView` — does this environment see every body and every import?

## Why this exists

Lean 4.33 builds an environment at one of three levels
(`Lean.OLeanLevel`: `exported`, `server`, `private`). Which one is decided in
two places, and they are different places:

* **Elaborating a file.** A file whose header starts with `module` is
  elaborated at `.exported` (`.server` in the editor); any other file at
  `.private` (`Lean/Elab/Import.lean`, `processHeaderCore`).
* **Importing at run time.** `importModules … (level := …)`, default
  `.private`. An executable decides this by the argument it passes, NOT by
  whether its own source is a `module`.

Either way, `finalizeImport` records the outcome as
`env.header.isModule := level != .private` (`Lean/Environment.lean`). That one
bit is what this module reads.

At `.exported`, three things a tool of ours relies on are missing, each
measured, and pinned in this package's self-tests against real module
fixtures (`ModuleView/Fixture/`):

* **Values.** An imported theorem, and an imported `def` that is not
  `@[expose]`d, arrive as an axiom with no value. A walk over values (`#mints`,
  `#uses`) finds nothing in them.
* **Imports.** A module's *private* imports are not loaded, so they are not in
  `env.header.moduleNames`. `#forbid_imports` reads exactly that list.
* **Private declarations** are not in the exported `.olean` at all.

None of these makes a tool fail. Each makes it answer from less, and the
answer reads like a pass: "no mints", "import closure clear". That is the
permissive direction, the one a check must never fail in.

## The rule

A tool that needs the whole environment asks `seesEverything` and **refuses**
when it is false, rather than answering from part of it. Refusal is the
temporary answer, until a tool is made module-aware (reading headers instead
of `moduleNames`, or `import all`), and then it is that tool's own change to
lift its refusal.

`seesEverything` is the one place the bit is read, so that "which tools trust
a partial view" has one definition to audit and one name to grep for.

TheoDD-comment-required: not provable — "the tool saw every body it needed" is
a property of how an environment was assembled (the import level), not of any
term in it, so it has no statement inside Lean's logic. Covered instead by
refusing on the one recorded fact that decides it (`header.isModule`), and by
negative controls that run each real tool against an environment Lean itself
assembled at `.exported` from real `module` fixtures, so the refusal is seen
to fire and, with it removed, the under-report is seen to happen.
-/

namespace Formality.ModuleView

open Lean Elab Command

/-- Does `env` hold every module's private data — every body, every import,
every private declaration? True exactly when it was assembled at
`OLeanLevel.private`, which is what `header.isModule = false` records. -/
def seesEverything (env : Environment) : Bool :=
  !env.header.isModule

/-- The explanation a refusing tool gives. `hidden` says what *this* tool
would miss, so the message is about the tool and not a generic warning. -/
def refusal (tool hidden : String) : String :=
  s!"{tool} refuses to run inside a `module`. Here the environment is built at \
the exported level, so {hidden}; its answer would be an under-report that reads \
like a pass. Run it from a file without a `module` header (such a file imports \
everything, at the private level), or make {tool} module-aware first and lift \
this refusal in the same change."

/-- For an elaborator: throw `refusal` unless the current environment sees
everything. Call it FIRST, before the command reads anything, so that no
partial answer can be logged before the refusal. -/
def refuseInModule (tool hidden : String) : CommandElabM Unit := do
  unless seesEverything (← getEnv) do
    throwError (refusal tool hidden)

/-- For an executable that assembles its own environment at run time
(an audit that reads `.olean`s): an error unless `env` sees everything. What
decides this is the `level` the executable passed to `importModules`, not
whether its own source is a `module` — see the module header. -/
def requireFullView (tool : String) (env : Environment) : Except String Unit :=
  if seesEverything env then .ok ()
  else .error s!"{tool}: the environment it built is at the exported level, so \
theorem bodies, unexposed definitions and private declarations are not in it. \
No verdict may rest on the exported part only (it carries Lean's per-module \
axiom summary, a cache that is inexact on cyclic inductives in Lean v4.35.0; \
the fix, lean4#15556, came later). \
Import at OLeanLevel.private. Nothing was examined."

/-! ## For the negative controls

The self-tests (`ModuleView.SelfTest`, `Mints.SelfTest` §5,
`ImportGuard.SelfTest`) must run each tool where it would actually be wrong:
in an environment Lean itself assembled at the exported level. A file of this
package cannot simply *be* a `module` and run the commands, because a `module`
cannot import a non-`module` (`cannot import non-\`module\` …`), and `Mints`
and `ImportGuard` are not modules. That import rule is, today, the first
refusal; these helpers test the second one, which takes over the day the tools
themselves convert. -/

/-- The environment a `module` whose header imports `mods` is elaborated in:
Lean's own `importModules` at `OLeanLevel.exported`. Not a hand-built
imitation: the header bit and the missing bodies are Lean's. Extensions are
not loaded (`loadExts := false`, as an audit executable imports): `processHeaderCore`
loads them, but that needs `enableInitializersExecution`, which an elaboration
of this package has not run, and nothing a refusal or a gap measurement reads
lives in an extension. -/
def importAsModule (mods : Array Name) : IO Environment :=
  importModules (mods.map ({ module := · })) {} (level := .exported)

/-- The same imports at `OLeanLevel.private`: what a file without a `module`
header, or an audit executable, sees. The other half of each gap measurement. -/
def importAsLegacy (mods : Array Name) : IO Environment :=
  importModules (mods.map ({ module := · })) {} (level := .private)

/-- Run `act` with `env` as the current environment, restoring the caller's
afterwards, whether `act` succeeds or throws. -/
def withEnvironment (env : Environment) (act : CommandElabM α) : CommandElabM α := do
  let saved ← getEnv
  setEnv env
  try act finally setEnv saved

end Formality.ModuleView
