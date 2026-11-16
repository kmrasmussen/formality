-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import DiscardedWait.Analysis
public meta import Lean.Elab.Command
meta import Lean.Compiler.InlineAttrs
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The command runs only while a file elaborates, so its analysis is a `meta`
-- import, as in `Mints` and `ImportGuard`. An audit executable that runs the
-- analysis over every module a build produced imports
-- `DiscardedWait.Analysis` (or `DiscardedWait.Olean`) itself.
#lean_free_at_runtime

public section

/-!
# `#forbid_discarded_waits` — no `Std.Async` wait in this module loses its wait

`Async.block` and its siblings wait with the pure `Task.get`; with the result
and the error both discarded, the compiler deletes the wait
(`DiscardedWait.Analysis` has the whole story, and what it does not see).

**Where the rule is enforced: a tree-wide audit, not this command.** In the
workspace this package comes from, the CI runs the same analysis
(`DiscardedWait.Olean`) over every module each package's build produced, test
roots included, after every build. This command is the same check on the
module it sits in: for the planted controls in `DiscardedWait.SelfTest`, and
for a file that wants the answer while it is being written.

Unlike `#mints` and `#forbid_imports` it may sit inside a `module`: it reads
only this module's own declarations, whose bodies are in the environment
while the module elaborates, whatever their visibility.
-/

namespace Formality.DiscardedWait

open Lean Elab Command

/-- `#forbid_discarded_waits` — fail if any declaration of this module holds a
`Std.Async` wait whose result and error are both discarded. -/
syntax (name := forbidDiscardedWaitsCmd) "#forbid_discarded_waits" : command

/-- The elaborator. -/
@[command_elab forbidDiscardedWaitsCmd] meta def elabForbidDiscardedWaits : CommandElab :=
  fun _ => do
  let env ← getEnv
  let own := env.constants.map₂.foldl (fun acc _ c => acc.push c) #[]
  -- `map₂` is a hash map: order the report by name so a pin is stable
  let own := own.qsort (fun a b => Name.lt a.name b.name)
  let inlined := fun n => match Compiler.getInlineAttribute? env n with
    | some .noinline | none => false
    | some _ => true
  let found := findings own inlined
  unless found.isEmpty do
    throwError m!"{found.size} discarded wait(s) in this module:\n\
{String.intercalate "\n" (found.toList.map (·.describe))}"
  logInfo m!"no discarded wait in this module's {own.size} declaration(s)"

end Formality.DiscardedWait
