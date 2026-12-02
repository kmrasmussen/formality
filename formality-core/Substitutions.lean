-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Compiler.ImplementedByAttr

public section

/-!
# `Substitutions` — where the compiled program is not the kernel's term

## The gap

`@[implemented_by impl] def d` (or `opaque d`) tells the compiler to run `impl`
wherever `d` is called. The kernel never learns that `d` and `impl` agree; it
checks `d`'s own term (or, for an `opaque`, nothing). `impl` may be `unsafe`,
and an `unsafe` declaration may `unsafeCast` anything to anything. So

```lean
unsafe def castU {α β : Type} [Inhabited β] (x : α) : β := unsafeCast x
@[implemented_by castU] opaque castS {α β : Type} [Inhabited β] (x : α) : β
def launder (p : System.FilePath) : Eff [] Unit := castS (honestWrite p)
```

compiles, rests on no axiom, and at run time hands out a value of a type whose
only mint is private (an `Eff [] Unit` that writes; a `VerifiedJwt` that was
never verified). `#print axioms` is silent, and so is every check that reads
kernel terms: the forgery is in the compiled program, not in the logic.
(A downstream effect-discipline example runs one and watches the file
appear.)

An `unsafe` term block (`unsafe e`) is the same thing: Lean 4.35 elaborates it
to an auxiliary `unsafe def` and a safe twin `@[implemented_by]` it
(`d.unsafe_impl_N`). A `partial def`, measured on 4.35, is NOT one: it carries
no `implemented_by`, and its `_unsafe_rec` twin is a safe definition.

## The rule this module states

Safe code reaches unsafe code only through a **substitution**: a constant with
`@[implemented_by]`. (`@[extern]` is the other door, into C; `Trust` counts
those.) So

* a package's substitutions are a finite, nameable list — `declaredIn` — and an
  audit can require each to be named on purpose;
* whether a declaration's compiled code passes through one is a reachability
  question over values — `reaching` — and it is **transitive**: the
  `launder` above mentions no `unsafe` constant and carries no attribute; only
  the walk through `castS` finds it. The check it replaces
  (`#audit_no_laundering` before 2026-11-29) asked only whether a declaration
  was itself `unsafe` or itself carried the attribute, and passed `launder`
  (a cast behind a substitution, reached transitively).

The walk stops at the toolchain (`Init`, `Std`, `Lean`, `Lake`): Lean's own
library substitutes everywhere (`Array.foldl` runs `Array.foldlMUnsafe`), and
counting that per package is noise that would bury the signal. A substitution
inside the toolchain is trusted with the compiler.

## What this cannot see, stated

* **`@[extern]`.** A C body can return anything; `Trust` counts and ratchets
  them, by module, per package.
* **Meta code.** An elaborator that runs `unsafe` code at elaboration time
  (`evalConst`) produces terms the kernel then checks; nothing is substituted in
  the program that ships. Not a laundering route, and not reported.
* **A `.olean` edited after the build.** Out of reach of any Lean-level check.

TheoDD-comment-required: not provable — "the compiled program of `d` is the
code of `impl`" is a fact about Lean's compiler, outside the logic. Covered by
`selfCheck` over the planted `Substitutions.Control` (the cast-laundering shape, with an
honest neighbour), which every caller runs before it reports.
-/

namespace Formality.Substitutions

open Lean

/-- The toolchain's module roots. A substitution inside them is the compiler's
own, trusted with it, and the walk does not descend into them. -/
def toolchainRoots : Array Name := #[`Init, `Std, `Lean, `Lake]

/-- Is constant `n` declared in a toolchain module? A constant of the module
being elaborated (no module index) is not. -/
def inToolchain (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => match env.header.moduleNames[i.toNat]? with
    | some m => toolchainRoots.contains m.getRoot
    | none => false
  | none => false

/-- One substitution: `decl` runs as `impl`. -/
structure Substitution where
  decl : Name
  impl : Name
deriving Inhabited, BEq, Repr

/-- The constants a declaration's COMPILED code can run: its value's constants
(a `def`'s or an `opaque`'s; a theorem is never run) and its substitution.
An `opaque`'s value is only its `Inhabited` witness, but it is walked anyway:
over-approximating reachability can only report more. -/
def compiledRefs (env : Environment) (n : Name) (ci : ConstantInfo) : Array Name :=
  let vs := match ci with
    | .defnInfo v   => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | _             => #[]
  match Compiler.getImplementedBy? env n with
  | some i => vs.push i
  | none   => vs

/-- The substitutions declared in the modules `mods` (by module index; the
module being elaborated is `none`, admitted when `includeCurrent`). -/
def declaredIn (env : Environment) (mods : Array ModuleIdx) (includeCurrent := false) :
    Array Substitution := Id.run do
  let mut out := #[]
  for (n, _) in env.constants.toList do
    let mine := match env.getModuleIdxFor? n with
      | some i => mods.contains i
      | none => includeCurrent
    unless mine do continue
    if let some i := Compiler.getImplementedBy? env n then
      out := out.push { decl := n, impl := i }
  return out.qsort (·.decl.toString < ·.decl.toString)

/-- **Transitive reachability.** Every constant outside the toolchain whose
compiled code reaches a substitution outside the toolchain, mapped to one
substitution it reaches (a witness for the report). A substitution reaches
itself.

Computed backwards, once: the substitutions are the seeds, and each step adds
every constant whose `compiledRefs` name one already reached. Linear in the
references of the environment's non-toolchain constants. -/
def reaching (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut seeds : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if inToolchain env n then continue
    if (Compiler.getImplementedBy? env n).isSome then seeds := seeds.push n
    for r in compiledRefs env n ci do
      if inToolchain env r then continue
      rev := rev.insert r (((rev.get? r).getD #[]).push n)
  let mut reached : Std.HashMap Name Name := {}
  let mut todo : Array Name := #[]
  for s in seeds do
    reached := reached.insert s s
    todo := todo.push s
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    let w := (reached.get? n).getD n
    for c in (rev.get? n).getD #[] do
      unless reached.contains c do
        reached := reached.insert c w
        todo := todo.push c
  return reached

/-! ## The control

`Substitutions.Control` plants the cast-laundering shape: `castU` (unsafe), `castS`
(`implemented_by castU`, generic), `launder` (calls `castS`, carries nothing
itself), `launderTwice` (calls `launder`: two steps away), an `unsafe` term
block, and `honest`/`honestPartial`, which must not be reported. -/

/-- The control module's name. -/
def controlModule : Name := `Substitutions.Control

/-- Everything wrong with the analysis on the planted control, in `env`, which
must contain `controlModule`. Empty means the analysis may be used. -/
def selfCheck (env : Environment) : Array String := Id.run do
  let some idx := env.getModuleIdx? controlModule
    | return #[s!"{controlModule} is not in the environment: the substitution analysis has \
nothing to be tested against, so it is not a check"]
  let mut bad := #[]
  let c (s : String) : Name := `Formality.Substitutions.Control ++ s.toName
  let declared := (declaredIn env #[idx]).map (·.decl)
  unless declared.contains (c "castS") do
    bad := bad.push s!"MISSED the planted substitution {c "castS"}: `declaredIn` does not list it"
  -- `unsafe e` elaborates to `unsafeBlock.unsafe_impl_N`, N Lean's counter.
  unless declared.any (fun x => (c "unsafeBlock").isPrefixOf x) do
    bad := bad.push s!"MISSED the substitution an `unsafe` term block generates under \
{c "unsafeBlock"}: `declaredIn` does not list it"
  if declared.any (fun x => (c "honestPartial").isPrefixOf x) then
    bad := bad.push s!"FALSE POSITIVE: a `partial def` ({c "honestPartial"}) was listed as a \
substitution; on Lean 4.35 it carries no `implemented_by`"
  let r := reaching env
  for d in [c "launder", c "launderTwice", c "unsafeBlock"] do
    unless r.contains d do
      bad := bad.push s!"MISSED {d}: its compiled code reaches `castS` (transitively), and \
`reaching` does not say so — the cast-laundering route"
  for d in [c "honest", c "honestPartial"] do
    if r.contains d then
      bad := bad.push s!"FALSE POSITIVE on {d}: a reachability that reports everything \
passes every plant"
  return bad

end Formality.Substitutions
