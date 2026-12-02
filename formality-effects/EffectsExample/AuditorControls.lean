-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Effects.Audit
import Mints
import EffectsExample.Registered
import EffectsExample.Handler
import EffectsExample.Escape
import ModuleView.Fixture.Mint
import Substitutions.Control -- the planted control #audit_no_laundering runs first

/-!
# The auditor must be able to FAIL

`Effects.Audit`'s value is that it catches laundering. An auditor never observed
to fail is a rubber stamp. The check cannot be run at runtime (it is a command
elaborator), so it is negative-controlled at ELABORATION time instead: the block
below asserts, with `#guard_msgs`, that `#audit_no_laundering` **fails** on
`EffectsExample.Escape` and that `#audit_no_unsafe_assume` **fails** on it too.

Moved here from `test/EffectsTest.lean` (§7) on 2026-10-16, unchanged:
these blocks are elaboration-time facts, and the suite executable linked the
whole Lean compiler only to carry them. `EffectsExample` is a default target,
so `lake build` still checks every one.
-/

/-! ## The audit gate over `EffectsExample.Handler`

These are the mechanism behind "the classification was audited". They run at
build time; a stray `unsafeAssume` or a laundering helper anywhere in that
namespace breaks the build. (Moved from the end of `Handler.lean`.)
-/

#audit_no_unsafe_assume EffectsExample.Handler
#audit_no_laundering EffectsExample.Handler
#audit_no_forging EffectsExample.Handler

/-! ## The library itself, and every example namespace that ships

Finding B3 of the 2026-11-29 proof audit: `Effects.Audit`'s docstring said
`test/EffectsTest.lean` ran the audits over every namespace, and nothing did
any more (they had moved here, over `EffectsExample.Handler` only). They cannot
go back into `EffectsTest`: that executable is declared slim (`gate.json`,
`slim`), and these are elaboration-time commands that would link the compiler
into it. So they run here, over the library's own namespace and each example
namespace that is not a planted escape (`EffectsExample.SiteHandler` and
`EffectsExample.Negative` audit themselves). The build-wide answer for apps
is `fl-audit`'s substitution check, which every package's gate row runs. -/

#audit_no_laundering Effects
#audit_no_laundering EffectsExample.Registered

section AuditorNegativeControls

-- The auditor detects the `unsafe`/`implemented_by` laundering that
-- `#print axioms` cannot see. It names the `unsafe` declarations, the
-- `opaque` faces that hide them, and (transitively, since 2026-11-29, finding
-- B2) every declaration whose compiled code runs one: `launderGeneric` goes
-- through a GENERIC cast that names no `Eff`, and `laundered`/`demonstrate`
-- carry nothing themselves. The pre-2026-11-29 auditor listed 4 of these 9.
/--
error: audit FAILED: 9 declaration(s) under `EffectsExample.Escape` run code the kernel never checked, through `unsafe` or `@[implemented_by]` (this is INVISIBLE to `#print axioms`):
  EffectsExample.Escape.castS is `@[implemented_by EffectsExample.Escape.castU]`
  EffectsExample.Escape.castU is `unsafe`
  EffectsExample.Escape.coerceUnsafe is `unsafe`
  EffectsExample.Escape.demonstrate reaches `EffectsExample.Escape.launder`, which runs as `EffectsExample.Escape.coerceUnsafe`
  EffectsExample.Escape.extract is `@[implemented_by EffectsExample.Escape.extractUnsafe]`
  EffectsExample.Escape.extractUnsafe is `unsafe`
  EffectsExample.Escape.launder is `@[implemented_by EffectsExample.Escape.coerceUnsafe]`
  EffectsExample.Escape.launderGeneric reaches `EffectsExample.Escape.castS`, which runs as `EffectsExample.Escape.castU`
  EffectsExample.Escape.laundered reaches `EffectsExample.Escape.launder`, which runs as `EffectsExample.Escape.coerceUnsafe`
-/
#guard_msgs in
#audit_no_laundering EffectsExample.Escape

-- And the sanctioned hatch is found too, on the deliberately mis-classified
-- primitive in that module.
-- `hiddenAssume` is PRIVATE. Before 2026-10-14 this listing had one entry: the
-- namespace filter dropped `_private.…` names, so the private hatch passed.
/--
error: audit FAILED: 2 declaration(s) under `EffectsExample.Escape` call `Eff.unsafeAssume`, which asserts a capability set rather than deriving one:
[EffectsExample.Escape.misclassified, _private.EffectsExample.Escape.0.EffectsExample.Escape.hiddenAssume]
-/
#guard_msgs in
#audit_no_unsafe_assume EffectsExample.Escape

-- The routes that need no `unsafe`: the `constructor` tactic forges an `Eff`,
-- and the public `ReadHandle.casesOn` reads a private field. Both passed every
-- audit above until 2026-10-14. Mutation-checked: making `#audit_no_forging`
-- ignore eliminators drops the third line and fails this pin. The second is a
-- forged `Registration` (see `Effects.Registry`): a live interpreter attached past
-- `Registration.register`, so absent from every `#uses` pin below.
/--
error: audit FAILED: 3 forging/unwrapping use(s) under `EffectsExample.Escape` — `private` stops term notation only (`formality-core/Mints.lean`):
  EffectsExample.Escape.forgedByConstructor builds a capability with Effects.Eff.mk (private)
  EffectsExample.Escape.forgedRegistration builds a capability with Effects.Registration.mk (private)
  EffectsExample.Escape.writeThroughReadHandle takes a ReadHandle apart with Effects.Eff.ReadHandle.casesOn
-/
#guard_msgs in
#audit_no_forging EffectsExample.Escape

/-- info: audit: no capability forged or unwrapped under `EffectsExample.Handler` -/
#guard_msgs in
#audit_no_forging EffectsExample.Handler

-- POSITIVE control on the auditor: it must PASS on a clean module, or a check
-- that always fails would be equally useless.
/--
info: audit: no laundering under `EffectsExample.Handler` (59 declarations; no compiled code reaches a substitution)
-/
#guard_msgs in
#audit_no_laundering EffectsExample.Handler

-- WITHOUT its control the laundering audit refuses, rather than judge with an
-- analysis it has not seen find the planted cast. Run in an environment Lean
-- assembled at the private level from the escape fixture alone (no
-- `Substitutions.Control`): what a file that forgot the import would see.
open Lean Elab Command Formality.ModuleView in
/--
error: #audit_no_laundering refuses: the substitution analysis failed its own control, so its verdict on `EffectsExample.Escape` would mean nothing. (`import Substitutions.Control` from formality-core puts the planted control in the environment.)
  Substitutions.Control is not in the environment: the substitution analysis has nothing to be tested against, so it is not a check
-/
#guard_msgs in
run_cmd do
  let env ← importAsLegacy #[`EffectsExample.Escape]
  let stx ← `(command| #audit_no_laundering $(mkIdent `EffectsExample.Escape))
  try withEnvironment env (Effects.Audit.elabAuditNoLaundering stx)
  catch e => logError e.toMessageData

end AuditorNegativeControls

/-! ## Registrations: enumerable and pinned

`Effects.Registration` is where `IO` enters a program from another package,
so its mints and its registrations are pinned here, at the private level,
over everything this package builds. A new registration — or a forgery —
changes a listing and stops the build. `#mints` names the forgery in the
escape fixture as a mint outside `Effects.Registry`; `#uses` lists the
registrations made through the one mint (here, the worked example's). Every
application that imports a registering package pins its own `#uses` the same
way (the HTTP client layer's audit does). -/

/--
info: mints of Effects.Registration (constructor private to Effects.Registry):
  Effects.Registration.register
  EffectsExample.Escape.forgedRegistration  -- CROSS-MODULE, from EffectsExample.Escape
-/
#guard_msgs in
#mints Effects.Registration

/--
info: uses of Effects.Registration.register (declarations whose value applies it; theorems excluded):
  EffectsExample.Registered.remoteLive  [EffectsExample.Registered]
-/
#guard_msgs in
#uses Effects.Registration.register

/-! ## Inside a `module`, every audit refuses

The audits judge code they IMPORT. Inside a `module` that code is seen at the
exported level: imported theorems and non-`@[expose]`d `def`s have no value,
imported `private` declarations are absent. Each audit would then examine what
is left and print its clean line (`Effects.Audit`'s module docstring).

A `module` cannot import this package today (it is not one), so the four
commands are run here by their own elaborators in an environment Lean itself
assembled at that level from formality-core's `module` fixture
`ModuleView.Fixture.Mint` (`Formality.ModuleView.importAsModule`): the same
method as `Mints.SelfTest` §5. Each must refuse. Delete the `refuseInModule`
line from any of the four and its block here fails, printing the under-report
instead.

First, the fixture's population as an audit sees it at the PRIVATE level
(this file is not a module), so the refusals below are not passing because the
namespace is empty. Built with `mkIdent`: a quoted identifier carries macro
scopes and names no namespace. -/

/--
info: audit: no `unsafeAssume` under `Formality.ModuleView.Fixture` (16 declarations checked)
-/
#guard_msgs in
#audit_no_unsafe_assume Formality.ModuleView.Fixture

open Lean Elab Command Formality.ModuleView in
/--
error: #audit_no_unsafe_assume refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and imported `private` declarations are absent, so an `unsafeAssume`, a laundering helper or a forged capability inside such a body (or such a declaration) is invisible to the audit; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #audit_no_unsafe_assume module-aware first and lift this refusal in the same change.
---
error: #audit_no_laundering refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and imported `private` declarations are absent, so an `unsafeAssume`, a laundering helper or a forged capability inside such a body (or such a declaration) is invisible to the audit; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #audit_no_laundering module-aware first and lift this refusal in the same change.
---
error: #audit_no_forging refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and imported `private` declarations are absent, so an `unsafeAssume`, a laundering helper or a forged capability inside such a body (or such a declaration) is invisible to the audit; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #audit_no_forging module-aware first and lift this refusal in the same change.
---
error: #audit_report refuses to run inside a `module`. Here the environment is built at the exported level, so every imported theorem, and every imported `def` that is not `@[expose]`d, is an axiom with no value, and imported `private` declarations are absent, so an `unsafeAssume`, a laundering helper or a forged capability inside such a body (or such a declaration) is invisible to the audit; its answer would be an under-report that reads like a pass. Run it from a file without a `module` header (such a file imports everything, at the private level), or make #audit_report module-aware first and lift this refusal in the same change.
-/
#guard_msgs in
run_cmd do
  let env ← importAsModule #[`ModuleView.Fixture.Mint]
  let ns := mkIdent `Formality.ModuleView.Fixture
  let runs : List (CommandElab × Syntax) :=
    [ (Effects.Audit.elabAuditNoUnsafeAssume, ← `(command| #audit_no_unsafe_assume $ns))
    , (Effects.Audit.elabAuditNoLaundering, ← `(command| #audit_no_laundering $ns))
    , (Effects.Audit.elabAuditNoForging, ← `(command| #audit_no_forging $ns))
    , (Effects.Audit.elabAuditReport, ← `(command| #audit_report $ns)) ]
  for (audit, stx) in runs do
    try withEnvironment env (audit stx)
    catch e => logError e.toMessageData
