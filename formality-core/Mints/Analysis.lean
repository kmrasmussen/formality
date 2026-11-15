-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Meta.Match.MatcherInfo
public import Lean.Structure

public section

/-!
# `Mints` — who can construct a value of this type, read from the kernel's terms

## The finding this exists for

This tree has ~30 `structure … where private mk ::` declarations, and a dozen
`TheoDD-comment-required: made unrepresentable — … private mk ::` verdicts that
rest on them. In Lean 4.33 **`private mk ::` is not airtight across modules**
(found 2026-10-11 by `agent-principal`; re-measured here, `test/MintsForge.lean`):

| form, written in ANOTHER module | outcome |
|---|---|
| `⟨…⟩`, `{ f := … }`, `{ x with … }`, `T.mk …` | refused |
| `default` (when the type has no `Inhabited`) | refused |
| **`by constructor; exact …`** | **accepted**, runs, no axioms |
| **`structure W extends T`, then `{ f := …, … }`** | **accepted** |
| `x.f` for a `private` field `f` | refused |
| **`T.casesOn x (fun f => …)`** for a `private` field | **accepted** — term mode |

So "has no inhabitant outside this module" is false for any type whose only
protection is `private mk ::`. What *is* true is narrower: **no term outside the
module can be written in term-mode notation**, and — the fact this module turns
into a check — **every value of `T` that any declaration builds is, in the
kernel term of that declaration, an application of `T`'s constructor.** There
is no other way to build a structure value. A tactic block, a structure
extension, meta code: they all elaborate to a term, and the term names the
constructor.

That makes "who can mint a `T`?" a question about *elaborated terms*, not about
surface syntax — answerable exactly, with no heuristic, by reading
`getUsedConstants` of every declaration's value. This module answers it.

## Two uses

* **`#mints T`** prints the complete set of declarations in the current
  environment whose value applies `T`'s constructor. Pinned under
  `#guard_msgs`, it states a type's mint set as a build-checked fact: a new
  mint anywhere in what that file imports — including a `by constructor`
  forgery — changes the output and stops the build. That is what the "the only
  mint is `parse?`" sentences in this tree were trying to say.
* **`crossModule`** is the tree-wide form, run by `fl-audit` over every
  package: any declaration in the package whose value applies a `private`
  constructor declared in a *different* module is a finding. Term notation
  cannot produce one, so each finding is a `constructor` tactic, a structure
  extension, or meta code — a bypass of `private`, by construction of the rule.

## What is excluded, and why each exclusion is not a hole

* **Theorems.** A proof cannot produce a value of a non-`Prop` type that a
  program can use; proving `∃ x : T, P x` by `constructor` mints nothing.
  (A `def` of `Prop` type is NOT excluded — cheap to include, and the audit
  population rule in `Audit.lean` records what excluding `def`s once cost.)
* **Auxiliary recursors, `noConfusion`, matchers.** Compiler-generated
  eliminators: they take a `T` apart, they do not build one. Exempted by
  `isAuxRecursor`/`isNoConfusion`/`isMatcherCore` — asked of the environment,
  not guessed from the name.

## What this cannot see, stated plainly

* **Only what is in the environment.** `#mints` sees what its file imports;
  `fl-audit` sees what a package's root imports. A forgery in a module nobody
  imports is not a program anybody runs, but it is also not checked.
* **Anything reliable, inside a `module`, so both commands refuse there**
  (FP-196). A
  `module` file is elaborated at the exported level, where imported theorems
  and unexposed `def`s have no value to walk: the listing would come out short
  and read like a pass. `ModuleView` holds the rule; `Mints.SelfTest` §5 runs
  both commands against an environment Lean built at that level from real
  `module` fixtures, and pins the refusal and the gap it prevents. `crossModule`
  in `fl-audit` is unaffected: fl-audit imports at the private level and
  refuses an environment that is not (`ModuleView.requireFullView`).
* **`unsafe` + `@[implemented_by]` + `unsafeCast`.** The kernel term of an
  `opaque` with `implemented_by` does not mention the constructor — that is the
  point of the trick (`formality-effects/EffectsExample/Escape.lean`). It is a
  different bypass with a different audit (`Trust` counts `opaque`s; effects
  has `#audit_no_laundering`). This module does not claim it.
* **A private field is not private from `casesOn` either** — measured while
  building this (`Mints.SelfTest` §1): `s.inner` is refused, but
  `Sealed.casesOn s (fun inner => inner)` is plain term notation and compiles
  from any module, because Lean 4.33 generates `T.casesOn`/`T.rec` public even
  when every field is private. So `crossModule` also reports `.unwrap`: a
  declaration eliminating a structure, from another module, that has a private
  field. This is not a heuristic either — reading the field needs the
  eliminator in the term — but it is a different claim from forging, and the
  report says which.

TheoDD-comment-required: not provable — "no declaration outside module M
constructs a `T`" is a property of an environment, not of any term, so there is
no theorem to state about it inside Lean's logic. Covered instead by this
exact environment walk, with a planted forgery (`test/MintsForge.lean`) that
the walk must find before `fl-audit` will report on a package.
-/

open Lean

namespace Formality.Mints

/-- The module a constant was declared in. A constant of the module currently
being elaborated has no module index; it belongs to `env.mainModule`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

/-- The constants a declaration's VALUE mentions, for the declarations that can
build a value: definitions and `opaque`s with a body. Matches on the
constructor rather than calling `ConstantInfo.value?`, which returns `none` for
`opaque` by default (`Trust.usedConstants` records the same trap). Theorems
return nothing — see the module header. -/
def valueConstants : ConstantInfo → Array Name
  | .defnInfo v   => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | _             => #[]

/-- Compiler-generated eliminators: they consume a `T`, they never build one. -/
def isEliminator (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n

/-- `T.mk._flat_ctor`: Lean 4.33 generates this beside every structure
constructor, with the constructor's own visibility. It is the constructor in
another shape, not a second mint, so listing it beside `T.mk` is noise.
Exempted ONLY for its own constructor: `W.mk._flat_ctor` for a `W extends T`
applies `T.mk` from W's module and is a real cross-module mint — it is how the
`extends` bypass shows up — so it is still reported against `T`. -/
def isOwnFlatCtor (ctor n : Name) : Bool :=
  n == ctor ++ `_flat_ctor

/-- A declaration name as a reader would write it, marked when it is private.
The mangled `_private.M.0.` prefix is noise in a pinned listing. -/
def display (n : Name) : String :=
  match privateToUserName? n with
  | some u => s!"{u} (private)"
  | none => n.toString

/-- How a declaration gets past `private`. -/
inductive Kind where
  /-- It applies a private constructor: it BUILDS a value past the type's mints. -/
  | forge
  /-- It applies an eliminator (`casesOn`, `rec`, …) of a type with a private
  field: it READS a field the type's author kept private. `private` on a field
  hides the projection, not `T.casesOn`, which Lean 4.33 generates public —
  so `T.casesOn x (fun f => …)` is plain term notation, no tactic needed. -/
  | unwrap
  deriving Inhabited, BEq, Repr

def Kind.label : Kind → String
  | .forge => "forge"
  | .unwrap => "unwrap"

/-- One declaration that applies a constructor (or, for `.unwrap`, an
eliminator of a type with a private field). -/
structure Mint where
  decl       : Name
  declModule : Name
  /-- The constructor applied, or for `.unwrap` the eliminator. -/
  ctor       : Name
  ctorModule : Name
  kind       : Kind := .forge
  deriving Inhabited, BEq

/-- Is this mint in a different module from the constructor it applies? For a
`private` constructor, term notation cannot produce such a mint, so it is a
bypass by construction. -/
def Mint.crossModule (m : Mint) : Bool := m.declModule != m.ctorModule

/-- Does the structure `t` have a field whose projection is `private`? -/
def hasPrivateField (env : Environment) (t : Name) : Bool :=
  match getStructureInfo? env t with
  | some info => info.fieldInfo.any (isPrivateName ·.projFn)
  | none => false

/-- If `c` is an eliminator — `T.rec` or one of the auxiliary recursors
(`casesOn`, `recOn`, `brecOn`, …) — the type it eliminates. -/
def eliminatedType? (env : Environment) (c : Name) : Option Name :=
  match env.find? c with
  | some (.recInfo _) => some c.getPrefix
  | some _ => if isAuxRecursor env c then some c.getPrefix else none
  | none => none

/-- Every constant in `env` declared in module index `≥ from`, plus the
current module's own. A constant in an earlier module cannot mention one
declared later, so this is complete for a constructor in module `from`, and it
avoids walking all of `Lean` for every query. -/
def constantsFrom (env : Environment) (from_ : Nat) : Array ConstantInfo := Id.run do
  let mut out : Array ConstantInfo := #[]
  let data := env.header.moduleData
  for i in [from_:data.size] do
    out := out ++ data[i]!.constants
  for (_, ci) in env.constants.map₂.toList do
    out := out.push ci
  return out

/-- Every declaration in `env` whose value applies `ctor`. Sorted by name, so
a `#guard_msgs` pin is stable. -/
def mintsOf (env : Environment) (ctor : Name) : Array Mint := Id.run do
  let ctorModule := moduleOf env ctor
  let from_ := match env.getModuleIdxFor? ctor with
    | some idx => idx.toNat
    | none => env.header.moduleData.size
  let mut out : Array Mint := #[]
  for ci in constantsFrom env from_ do
    let n := ci.name
    if n == ctor || isEliminator env n || isOwnFlatCtor ctor n then continue
    if (valueConstants ci).contains ctor then
      out := out.push { decl := n, declModule := moduleOf env n, ctor, ctorModule }
  return out.qsort (fun a b => a.decl.toString < b.decl.toString)

/-- The constructors of an inductive type (a structure has exactly one). -/
def ctorsOf (env : Environment) (t : Name) : Array Name :=
  match env.find? t with
  | some (.inductInfo i) => i.ctors.toArray
  | _ => #[]

/-- **The tree-wide check.** Every declaration declared in one of `modules`
that gets past another module's `private`:

* `.forge` — its value applies a `private` constructor declared elsewhere;
* `.unwrap` — its value applies an eliminator of a structure declared
  elsewhere that has a `private` field.

Theorems are not examined (`valueConstants`): proving something about a value
by `cases` neither builds nor leaks one. A matcher IS examined for `.unwrap` —
a `match` on such a type in another module is a read of its private field —
but exempt for `.forge`, since a matcher only takes values apart.

`modules` is a list of MODULE names, not a namespace prefix, for the reason
`Trust.modulesUnder` records: a private declaration's name begins with
`_private`, so a prefix rule silently drops exactly the declarations most
likely to be doing something they should not. -/
def crossModule (env : Environment) (modules : Array Name) : Array Mint := Id.run do
  let mut out : Array Mint := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | continue
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let n := ci.name
      -- A type's own generated eliminators (`T.casesOn` is defined via `T.rec`)
      -- live in T's module and are never cross-module; skipping them keeps a
      -- package's audit about its own code.
      if isAuxRecursor env n || isNoConfusion env n then continue
      for c in valueConstants ci do
        if isPrivateName c then
          if let some (.ctorInfo _) := env.find? c then
            let cm := moduleOf env c
            if cm != m && !isOwnFlatCtor c n && !Meta.isMatcherCore env n then
              out := out.push { decl := n, declModule := m, ctor := c, ctorModule := cm }
        if let some t := eliminatedType? env c then
          let tm := moduleOf env t
          if tm != m && hasPrivateField env t then
            out := out.push { decl := n, declModule := m, ctor := c, ctorModule := tm,
                              kind := .unwrap }
  return out.qsort (fun a b => a.decl.toString < b.decl.toString)

/-! ## The negative control

`Mints.ControlForge` plants one declaration per known bypass — two forgeries
of `Mints.Control.Minted`, one read of `Mints.Control.Sealed`'s private field —
and one honest use. `fl-audit` runs this before judging any
package and refuses to speak if it fails. -/

/-- The control's planted forgeries, which `crossModule` MUST report. -/
def plantedForgeries : Array Name :=
  #[`Formality.Mints.ControlForge.viaConstructor, `Formality.Mints.ControlForge.viaExtends,
    `Formality.Mints.ControlForge.viaCasesOn]

/-- The control's honest caller, which `crossModule` must NOT report. -/
def plantedHonest : Name := `Formality.Mints.ControlForge.honest

/-- Problems with the cross-module check, measured against the planted
control. Empty means the check found every forgery and flagged nothing
honest. Requires `Mints.ControlForge` to be in `env`; its absence is itself a
problem, never a pass. -/
def selfCheck (env : Environment) : Array String := Id.run do
  if (env.getModuleIdx? `Mints.ControlForge).isNone then
    return #["Mints.ControlForge is not in the environment: the forgery check has \
nothing to be tested against, so it is not a check"]
  let found := (crossModule env #[`Mints.ControlForge]).map (·.decl)
  let mut bad : Array String := #[]
  for f in plantedForgeries do
    unless found.contains f do
      bad := bad.push s!"planted forgery {f} was NOT found: the check cannot see this bypass"
  if found.contains plantedHonest then
    bad := bad.push s!"honest caller {plantedHonest} was flagged: the check flags uses, not mints"
  return bad

/-- The lines `#mints` prints for one constructor. -/
def describe (env : Environment) (t ctor : Name) : Array String := Id.run do
  let ctorModule := moduleOf env ctor
  let header :=
    if isPrivateName ctor then
      s!"mints of {t} (constructor private to {ctorModule}):"
    else
      s!"mints of {t} (constructor PUBLIC: any module may apply it, so this list \
is not a closed set):"
  let mut out := #[header]
  let ms := mintsOf env ctor
  if ms.isEmpty then out := out.push "  (none)"
  for m in ms do
    let tag := if m.crossModule then s!"  -- CROSS-MODULE, from {m.declModule}" else ""
    out := out.push s!"  {display m.decl}{tag}"
  return out

/-- The lines `#uses` prints. -/
def describeUses (env : Environment) (c : Name) : Array String := Id.run do
  let mut out := #[s!"uses of {display c} (declarations whose value applies it; theorems excluded):"]
  let ms := mintsOf env c
  if ms.isEmpty then out := out.push "  (none)"
  for m in ms do
    out := out.push s!"  {display m.decl}  [{m.declModule}]"
  return out

/-- What `#mints` and `#uses` would miss inside a `module`. -/
def hiddenInModule : String :=
  "every imported theorem, and every imported `def` that is not `@[expose]`d, \
is an axiom with no value, and a mint or a call inside such a body is invisible \
to the walk"

end Formality.Mints
