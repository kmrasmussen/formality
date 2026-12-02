-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import ModuleView
public meta import Lean.Compiler.ImplementedByAttr
public meta import Substitutions
public meta import Mints.Analysis
import Effects.Core
import Lean.Exception

public section

/-!
# `Effects.Audit` — mechanising "the classification was audited"

The guarantee this package offers is conditional:

> The discipline holds for a codebase in which every `Eff` value is built from
> `Effects.Prim`, or from `Eff.unsafeAssume` calls whose classification has been
> audited, **and in which no declaration launders an `Eff` through `unsafe` +
> `unsafeCast` + `@[implemented_by]`**.

Three clauses, and a promise is not a mechanism. This module turns each clause
into a command that fails the build.

## Why the third clause exists, and why it is the important one

`EffectsExample/Escape.lean` contains a **working, compiling, running** escape:

```lean
unsafe def coerceU (x : Eff [.writesFS] Unit) : Eff [] Unit := unsafeCast x
@[implemented_by coerceU] opaque launder (x : Eff [.writesFS] Unit) : Eff [] Unit
```

`launder` has type `Eff [.writesFS] Unit → Eff [] Unit` and at runtime it is the
identity. A `Eff [] Unit` obtained this way **writes to the filesystem**. This
was verified by running it and observing the file appear.

The part that matters for anyone relying on `#print axioms` as their audit:

```
'launder' does not depend on any axioms
'extract' does not depend on any axioms
```

**`#print axioms` does not see it.** `opaque` + `@[implemented_by]` leaves no
axiom trace, because the *logic* is untouched — the kernel never learns that
`launder` is the identity, and no proof about `Eff [] Unit` becomes provable.
What changes is the *compiled program*. So the proof-level guarantees in
`Theory.lean` survive this attack completely intact and are still true; it is
the operational reading of them ("therefore the deployed binary cannot write")
that fails.

That gap — logic sound, runtime compromised, standard audit blind — is the
single most important thing in this package, and it is why `Audit` exists and
why the README recommends running every audit over every namespace you compile.
-/

namespace Effects.Audit

open Lean Elab Command

/-! ## Inside a `module`, every audit here refuses

Each command walks the declarations under a namespace and reads their
**values** (`#audit_no_unsafe_assume`, `#audit_no_laundering`,
`#audit_no_forging`) or their **presence** (`#audit_report`, and all four
through `declsUnder`). A `module` file is elaborated at the exported level,
where an imported theorem or non-`@[expose]`d `def` is an axiom with no value
and an imported `private` declaration is not in the environment at all. The
audits are written to be placed in a file that IMPORTS the code they judge
(`EffectsExample.AuditorControls` imports `EffectsExample.Escape`). Were both
`module`s, the audit would examine only the names left and report them clean:
`Escape.hiddenAssume` is `private` and `Escape.misclassified`'s body would not
be exported, so both findings the negative control pins would vanish into
"no `unsafeAssume`", a pass. Today a `module` cannot import this package at all
(it is not one), so Lean's import rule is the first refusal; this is the
second, for the day it converts.

So each elaborator refuses first, through the one rule every such tool uses
(`Formality.ModuleView.refuseInModule`). Pinned by
`EffectsExample.AuditorControls` §"Inside a module", which runs all four,
unchanged, in an environment Lean assembled at the exported level. -/

/-- What every audit here would miss inside a `module`: the `hidden` clause of
`ModuleView.refusal`. -/
private meta def hiddenInModule : String :=
  "every imported theorem, and every imported `def` that is not `@[expose]`d, \
is an axiom with no value, and imported `private` declarations are absent, so \
an `unsafeAssume`, a laundering helper or a forged capability inside such a \
body (or such a declaration) is invisible to the audit"

/-- Does `n` live under namespace `ns`? -/
private meta def inNamespace (ns n : Name) : Bool := ns.isPrefixOf n

/-- Every declaration in the environment under `ns`, **including `private`
    ones**, excluding compiler-generated auxiliaries.

    Until 2026-10-14 this was `inNamespace ns n && !n.isInternal`, and that
    filter silently dropped every `private` declaration twice over: a private
    name is `_private.<Module>.0.<ns>.<x>`, which does not start with `ns`, and
    whose `_private` component makes it `isInternal`. So
    `private def hidden := Eff.unsafeAssume [] …` under an audited namespace
    passed `#audit_no_unsafe_assume`. The build gate's trust audit records the
    same blind spot. Now the test is made on the user-facing name
    (`privateToUserName`), and `isInternal` is asked of THAT,
    so `_private` no longer hides anything while `foo._unsafe_rec`-style
    auxiliaries are still skipped. Pinned by `EffectsExample.Escape.hiddenAssume`
    in the negative control. -/
private meta def declsUnder (env : Environment) (ns : Name) : Array Name := Id.run do
  let mut out := #[]
  for (n, _) in env.constants.toList do
    let u := privateToUserName n
    if inNamespace ns u && !u.isInternal then
      out := out.push n
  return out

/-- Does the value of `n` mention any constant in `targets`? -/
private meta def mentions (env : Environment) (targets : Array Name) (n : Name) : Bool :=
  match env.find? n with
  | none => false
  | some info =>
    match info.value? with
    | none => false
    | some v => v.getUsedConstants.any (targets.contains ·)

/--
`#audit_no_unsafe_assume Ns` — fail unless **no** declaration under namespace
`Ns` calls `Effects.Eff.unsafeAssume`.

This is the check that makes the classification table the *only* place a
capability set is asserted rather than derived. Put it at the bottom of your
handler module; a new `unsafeAssume` anywhere in that namespace then breaks the
build rather than passing review by not being noticed.
-/
syntax (name := auditNoUnsafeAssume) "#audit_no_unsafe_assume " ident : command

@[command_elab auditNoUnsafeAssume]
meta def elabAuditNoUnsafeAssume : CommandElab := fun stx => do
  Formality.ModuleView.refuseInModule "#audit_no_unsafe_assume" hiddenInModule
  let ns := stx[1].getId
  let env ← getEnv
  let targets := #[``Effects.Eff.unsafeAssume]
  let bad := (declsUnder env ns).filter (mentions env targets)
  if bad.isEmpty then
    logInfo s!"audit: no `unsafeAssume` under `{ns}` ({(declsUnder env ns).size} declarations checked)"
  else
    throwError "audit FAILED: {bad.size} declaration(s) under `{ns}` call \
`Eff.unsafeAssume`, which asserts a capability set rather than deriving one:\n\
{bad.toList}"

/--
`#audit_no_laundering Ns` — fail if any declaration under `Ns` (private ones
included) is `unsafe`, or its COMPILED code reaches an `@[implemented_by]`
substitution outside the toolchain, transitively
(`Formality.Substitutions.reaching`).

This is the check `#print axioms` cannot do. It catches the escapes in
`EffectsExample/Escape.lean` — verified there by a negative control that
asserts this command *fails* on the laundering module and *passes* on a clean
one.

**Transitive since 2026-11-29** (proof audit, finding B2). Until then it asked
only whether a declaration was ITSELF `unsafe` or ITSELF carried the attribute,
and only when it mentioned `Effects.Eff`. A generic cast defeated both:

```lean
unsafe def castU {α β : Type} [Inhabited β] (x : α) : β := unsafeCast x
@[implemented_by castU] opaque castS {α β : Type} [Inhabited β] (x : α) : β
def launder (p : System.FilePath) : Eff [] Unit := castS (honestWrite p)
```

`castU`/`castS` mention no `Eff`, and `launder` carries no attribute. Now
`launder` is reported because its compiled code runs `castS`'s substitute.
The `Eff` filter is gone with it: a cast to any type with a private mint
(`VerifiedJwt`, `Grant`) is the same laundering, and a declaration that runs
unchecked code is reported whatever it returns.

**Its own control first.** Before it judges `Ns`, it runs
`Formality.Substitutions.selfCheck`, which needs the planted
`Substitutions.Control` in the environment: a file that uses this command
imports it. Without it the command refuses rather than reporting a pass it
has never been seen to withhold.

Limitations, stated because a security check whose limits are unstated is worse
than none:

* It judges the declarations under `Ns`. One that reaches a substitution
  declared in a dependency IS reported (the walk crosses packages); a
  laundering declaration in another namespace is not, unless `Ns` reaches it.
  The build's `fl-audit` lists every substitution each package declares and
  requires each to be named in its `gate.json` row (`permittedSubstitutions`),
  over every package, apps included.
* The toolchain (`Init`, `Std`, `Lean`, `Lake`) is trusted with the compiler:
  its substitutions are not followed.
* It is a **build-time** check on the elaborated environment. A `.olean` edited
  after the fact is not in scope for any Lean-level mechanism.
-/
syntax (name := auditNoLaundering) "#audit_no_laundering " ident : command

@[command_elab auditNoLaundering]
meta def elabAuditNoLaundering : CommandElab := fun stx => do
  Formality.ModuleView.refuseInModule "#audit_no_laundering" hiddenInModule
  let ns := stx[1].getId
  let env ← getEnv
  let control := Formality.Substitutions.selfCheck env
  unless control.isEmpty do
    throwError "#audit_no_laundering refuses: the substitution analysis failed its own \
control, so its verdict on `{ns}` would mean nothing. (`import Substitutions.Control` \
from formality-core puts the planted control in the environment.)\n\
{"\n".intercalate (control.toList.map ("  " ++ ·))}"
  let reach := Formality.Substitutions.reaching env
  let mut bad : Array (Name × String) := #[]
  for n in declsUnder env ns do
    let some info := env.find? n | continue
    if info.isUnsafe then
      bad := bad.push (n, "is `unsafe`")
    else if let some w := reach.get? n then
      let impl := (Lean.Compiler.getImplementedBy? env w).getD w
      bad := bad.push <| if w == n then (n, s!"is `@[implemented_by {impl}]`")
        else (n, s!"reaches `{w}`, which runs as `{impl}`")
  bad := bad.qsort (·.1.toString < ·.1.toString)
  if bad.isEmpty then
    logInfo s!"audit: no laundering under `{ns}` ({(declsUnder env ns).size} declarations; \
no compiled code reaches a substitution)"
  else
    throwError "audit FAILED: {bad.size} declaration(s) under `{ns}` run code the kernel \
never checked, through `unsafe` or `@[implemented_by]` (this is INVISIBLE to `#print axioms`):\n\
{"\n".intercalate (bad.toList.map (fun (n, why) => s!"  {n} {why}"))}"

/--
`#audit_no_forging Ns` — fail if any declaration under `Ns` (private ones
included) builds an `Eff`, `ReadHandle`, `Grant` or `Registration` with its
constructor, or
takes a `ReadHandle` apart with an eliminator.

**Why this is needed although `Eff.mk` is private** (found 2026-10-14,
`formality-core/Mints.lean`): `private mk ::` refuses `⟨…⟩`, `{ … }` and
`Eff.mk`, but not the `constructor` tactic —

```lean
def forged : Eff [] Unit := by constructor; exact IO.FS.writeFile "x" "owned"
```

compiles from any module, runs, writes the file, has no axioms, and passed
both audits above. And `private` on a FIELD hides the projection but not
`ReadHandle.casesOn`, which Lean generates public, so

```lean
def w (h : ReadHandle) : IO Unit := ReadHandle.casesOn h (·.putStr "x")
```

writes through a read-only capability in plain term notation. Both still apply
the constructor or the eliminator in the kernel term, so this check is exact,
not a grep. The build's audit runs the module-scoped form of it over every
package.

What is deliberately NOT flagged: `Eff.casesOn`. Unwrapping an `Eff` yields
its `IO` action, which `Eff.runIO` already hands out publicly, so it grants
nothing new; flagging it would fail every proof-carrying `def` that cases on an
`Eff`. The forging direction (an `IO` into a smaller `Eff`) is the attack, and
that needs the constructor.
-/
syntax (name := auditNoForging) "#audit_no_forging " ident : command

/-- The constructors whose application outside their own module is a forgery:
`Eff`, `ReadHandle` and `Grant` (always present, `Effects.Core`), and
`Registration` when the audited environment has it (`Effects.Registry`,
a forged registration attaches arbitrary `IO` to a primitive's
reviewed kinds, past the `#uses Effects.Registration.register` pin). Named
with a single backtick: this module does not import `Effects.Registry`, and
the lookup is in the environment being audited. -/
private meta def forgeTargets (env : Environment) : Array Name :=
  #[``Effects.Eff, ``Effects.Eff.ReadHandle, ``Effects.Eff.Grant, `Effects.Registration].filterMap
    fun t => (getStructureInfo? env t).map fun _ =>
      (Formality.Mints.ctorsOf env t)[0]!

@[command_elab auditNoForging]
meta def elabAuditNoForging : CommandElab := fun stx => do
  Formality.ModuleView.refuseInModule "#audit_no_forging" hiddenInModule
  let ns := stx[1].getId
  let env ← getEnv
  let ctors := forgeTargets env
  if ctors.size < 3 then
    throwError "audit could not find the three capability constructors ({ctors}); \
refusing to report a clean result from a check that is not looking"
  let mut bad : Array String := #[]
  for n in declsUnder env ns do
    let some ci := env.find? n | continue
    for c in Formality.Mints.valueConstants ci do
      if ctors.contains c then
        bad := bad.push s!"  {Formality.Mints.display n} builds a capability with \
{Formality.Mints.display c}"
      else if Formality.Mints.eliminatedType? env c == some ``Effects.Eff.ReadHandle then
        bad := bad.push s!"  {Formality.Mints.display n} takes a ReadHandle apart with {c}"
  if bad.isEmpty then
    logInfo s!"audit: no capability forged or unwrapped under `{ns}`"
  else
    throwError "audit FAILED: {bad.size} forging/unwrapping use(s) under `{ns}` — \
`private` stops term notation only (`formality-core/Mints.lean`):\n\
{String.intercalate "\n" bad.toList}"

/--
`#audit_report Ns` — informational: list every declaration under `Ns` whose type
mentions `Eff`, with nothing asserted. Useful for eyeballing what a module's
capability surface actually is, which is the thing the discipline is *for*.
-/
syntax (name := auditReport) "#audit_report " ident : command

@[command_elab auditReport]
meta def elabAuditReport : CommandElab := fun stx => do
  Formality.ModuleView.refuseInModule "#audit_report" hiddenInModule
  let ns := stx[1].getId
  let env ← getEnv
  let mut lines : Array String := #[]
  for n in declsUnder env ns do
    if let some info := env.find? n then
      if info.type.getUsedConstants.contains ``Effects.Eff then
        lines := lines.push s!"  {n}"
  logInfo s!"Eff surface of `{ns}`:\n{String.intercalate "\n" lines.toList}"

end Effects.Audit
