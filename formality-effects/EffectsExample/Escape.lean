-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Effects.Prim
import Effects.Theory
import Effects.Registry

/-!
# `EffectsExample.Escape` — THE HONEST WALL, as running code

Everything else in this package argues that the discipline holds. This file
**breaks it**, on purpose, and the break compiles and runs.

Read this before deciding what to rely on.

## The escape

```lean
unsafe def coerceU (x : Eff [Cap.writesFS] Unit) : Eff [] Unit := unsafeCast x
@[implemented_by coerceU] opaque launder (x : Eff [Cap.writesFS] Unit) : Eff [] Unit
```

`launder` has type `Eff [.writesFS] Unit → Eff [] Unit`. At runtime it is the
identity function. The resulting `Eff [] Unit` — a value whose type says it uses
**no capabilities at all** — writes to the filesystem when run. Verified by
running it and watching the file appear; `test/Test.lean` re-verifies it on
every build, so this claim cannot rot into a stale comment.

## Why the ordinary defences do not stop it

Each of these was tried against a spike and observed to fail or succeed:

| route | blocked? |
|---|---|
| `Eff.mk` (private constructor) | **yes** — `Unknown constant` |
| `⟨...⟩` anonymous constructor | **yes** — "constructor is marked as private" |
| `{ act := ... }` structure instance | **yes** — same |
| `x.act` field projection | **yes** — "field is private" |
| `match x with \| .mk r => ...` | **yes** — `Unknown constant` |
| `Eff.rec` recursor | **yes** — code generator refuses `Eff.rec` |
| `cast` with a proof | **yes** — no proof exists; `rfl` fails |
| plain `unsafeCast` in a `def` | **yes** — kernel: "uses unsafe declaration" |
| **`unsafe def` + `unsafeCast` + `@[implemented_by]`** | **NO — this works** |
| **`by constructor; exact (io : IO Unit)`** | **NO — this works**, safe Lean, no axioms (found 2026-10-14) |
| **`ReadHandle.casesOn h (·.putStr …)`** | **NO — this works**, plain term notation (found 2026-10-14) |
| `private def` calling `unsafeAssume` | was **invisible** to both audits until 2026-10-14 |

The last three rows were missed when this table was first written, and they are
worse than the laundering route in one respect: they need no `unsafe` at all.
The `constructor` tactic does not consult `private`; `casesOn` is generated
public even when every field is private; and the audits' namespace filter
dropped `private` declarations. All three are below as running code,
`#audit_no_forging` catches the first two, and the audits now include private
declarations (`Effects.Audit.declsUnder`). `formality-core/Mints.lean` has the
tree-wide account; the build's audit checks the module-scoped form in every
package.

`unsafe` is the designed hole in Lean's soundness story, and `@[implemented_by]`
is the designed way to give a safe declaration an unsafe implementation. Neither
is a bug; together they are a general-purpose type-system bypass, and no
type-level discipline in Lean can be immune to them.

## The part that should change how you audit

```
'launder' does not depend on any axioms
```

**`#print axioms` does not see this.** The standard Lean audit — the one
the project's own audit gate runs, and the one named as the project's proof
standard — reports a clean bill of health for a program that has laundered a
filesystem write into a no-capability type.

That is not a flaw in `#print axioms`. It is telling the truth: **the logic is
untouched.** No proof about `Eff [] Unit` becomes provable; every theorem in
`Effects/Theory.lean` remains true. What changed is the compiled program, and
`#print axioms` is not a statement about compiled programs.

So the correct summary is precise rather than alarming:

> The proof-level guarantees survive this attack completely.
> The operational reading of them — "therefore the deployed binary cannot
> write" — does not.

`Effects.Audit.checkNoLaundering` exists because of exactly this gap, and
`test/Test.lean` negative-controls it: the auditor must FAIL on this module and
PASS on a clean one. An auditor never seen to fail is not evidence of anything.
-/

namespace EffectsExample.Escape

open Effects Effects.Eff Effects.Prim

/-- A perfectly ordinary, honestly-typed filesystem write. -/
def honestWrite (p : System.FilePath) : Eff [Cap.writesFS] Unit :=
  writeFile p "OWNED BY A COMPUTATION TYPED Eff []"

/-! ## The launderer

Two declarations. That is the entire attack. -/

/-- The unsafe coercion. `unsafe` means the kernel will not accept it in a
    safe declaration — which is why the second line is needed. -/
unsafe def coerceUnsafe (x : Eff [Cap.writesFS] Unit) : Eff [] Unit := unsafeCast x

/-- The safe face. `opaque` gives it a type the kernel accepts and a body the
    kernel never sees; `@[implemented_by]` supplies the unsafe body to the
    compiler. Lean is behaving exactly as documented. -/
@[implemented_by coerceUnsafe]
opaque launder (x : Eff [Cap.writesFS] Unit) : Eff [] Unit

/-- And the same trick to get back to `IO`, so it can actually be run without
    even a root grant. -/
unsafe def extractUnsafe (x : Eff [] Unit) : IO Unit := unsafeCast x

@[implemented_by extractUnsafe]
opaque extract (x : Eff [] Unit) : IO Unit

/--
**The laundered value.** Its type says: no capabilities. Its behaviour: writes a
file. Both statements are true at the same time, which is the finding.
-/
def laundered (p : System.FilePath) : Eff [] Unit := launder (honestWrite p)

/-- Run it. Returns whether the write actually happened, so the test suite can
    assert on it rather than on a comment. -/
def demonstrate (p : System.FilePath) : IO Bool := do
  extract (laundered p)
  System.FilePath.pathExists p

/-! ## The generic cast (proof audit 2026-11-29, finding B2)

The launderer above names `Eff` in its own type and carries the attribute
itself, so a check that asked only "is this declaration `unsafe` or
`@[implemented_by]`, and does it mention `Eff`?" found it. This one passed that
check: the cast is generic (no `Eff` anywhere in `castU`/`castS`), and the
declaration that launders carries no attribute and names no `unsafe` constant.
Only a walk through the compiled code's references (`castS` runs as `castU`)
finds `launderGeneric`. `#audit_no_laundering` walks it since 2026-11-29. -/

/-- Any `α` to any `β`. -/
unsafe def castU {α β : Type} [Inhabited β] (x : α) : β := unsafeCast x

/-- The substitution: kernel-opaque, compiled as `castU`. -/
@[implemented_by castU] opaque castS {α β : Type} [Inhabited β] (x : α) : β

/-- Launders a write into `Eff []`, carrying nothing itself. -/
def launderGeneric (p : System.FilePath) : Eff [] Unit := castS (honestWrite p)

/-! ## Not an escape: `unsafeAssume`

For contrast. `Eff.unsafeAssume` is exported and can also produce a
mis-classified `Eff`, but it differs in the way that matters for auditing:
it is an ordinary, safe, greppable function call, and
`#audit_no_unsafe_assume` finds every use of it. The `unsafe`/`implemented_by`
route is the one that hides. -/

/-- A deliberately mis-classified primitive via the *sanctioned* hatch. Just as
    wrong, but visible: `#audit_no_unsafe_assume EffectsExample.Escape` fails on it. -/
def misclassified (p : System.FilePath) : Eff [Cap.readsFS] Unit :=
  unsafeAssume _ (IO.FS.writeFile p "also wrong, but AUDITABLE")

/-! ## The routes that need no `unsafe` (found 2026-10-14) -/

/-- **A forged `Eff [] Unit`, in safe Lean.** The `constructor` tactic does not
    consult `private`, so this wraps an arbitrary write in the empty capability
    set. `#print axioms` is clean; `#audit_no_laundering` and
    `#audit_no_unsafe_assume` both passed it. `#audit_no_forging` does not. -/
def forgedByConstructor (p : System.FilePath) : Eff [] Unit := by
  constructor; exact IO.FS.writeFile p "FORGED BY constructor, typed Eff []"

/-- **Writing through a read-only capability, in term notation.** `raw` is a
    private field, so `h.raw` is refused — but `ReadHandle.casesOn` is public. -/
def writeThroughReadHandle (h : ReadHandle) : IO Unit :=
  ReadHandle.casesOn h (fun raw => raw.putStr "written through a ReadHandle")

/-- **Forging a registration** (see `Effects.Registry`): the `constructor` tactic builds
a `Registration` with an arbitrary live interpreter — here, a "net-observe
peek" that writes a file — past `Registration.register`, so it is absent
from the `#uses Effects.Registration.register` pin a reviewer reads.
`#audit_no_forging` flags it, and `#mints Effects.Registration` lists it
outside `Effects.Registry` (`EffectsExample.AuditorControls`). -/
def forgedRegistration (P : Effects.Primitive) (answer : (o : P.Op) → P.Ret o) :
    Effects.Registration P := by
  constructor
  exact fun o => do IO.FS.writeFile "forged-registration" ""; pure (answer o)

/-- **A mis-classification the audit could not see**, because it was `private`:
    the namespace filter dropped every `_private.…` name. Now found. -/
private def hiddenAssume (p : System.FilePath) : Eff [Cap.readsFS] Unit :=
  unsafeAssume _ (IO.FS.writeFile p "hidden from the audit")

/-- So `hiddenAssume` is used and its write is observable from the test. -/
def runHidden (p : System.FilePath) : IO Unit := Eff.runIO (hiddenAssume p)

end EffectsExample.Escape
