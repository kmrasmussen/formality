-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean -- shake: keep (open Lean Elab Command; Name.isPrefixOf)

public section

/-!
# `ImportGuard` — a layering rule, checked against the import closure

## What it is for

A package DAG is a statement about *packages*: "`formality-oauth` does not
depend on `formality-oidc`". Lake checks the half of it that is about
`require`s — a module cannot import from a package that is not in the
workspace. It does not check the half that matters once the workspace is
shared: inside one build, every package's modules are on `LEAN_PATH`, so a
module in `formality-oauth` can `import Oidc.Spec.Core1` the moment any dependent
has built it. Nothing fails; the layering is gone.

`#forbid_imports R₁ R₂ …` turns the rule into a build-time fact. It fails the
elaboration of the file it sits in if **any** module in that file's import
closure (`Environment.header.moduleNames` — every module transitively loaded,
not only the direct imports) has one of the given roots as a name prefix.

Name prefixes are compared component-wise (`Name.isPrefixOf`), so `Oauth`
forbids `Oauth.State` but not `OauthAs.Db`, and `Auth` does not forbid
`Authz.Pdp`.

## Where to put it

In the module whose closure *is* the package's surface — the package root
(`Oauth.lean` imports every `Oauth.*` module), so the guard sees everything a
downstream `import Oauth` would.

## What it cannot see, stated

* **Only what the file imports.** A module the root does not import is outside
  the closure — the same limit `#mints` has. Package roots here import every
  module of their library, and `fl-audit` already fails a package whose root
  leaves modules out of its census.
* **Inside a `module`, private imports — so it refuses there** (FP-196). A
  `module` file is elaborated at the exported level, where a module's
  non-`public` imports are not loaded and so are not in `moduleNames`: a
  private `import Oidc…` deep in the closure would pass. `ModuleView` holds the
  rule; `ImportGuard.SelfTest` pins the refusal against an environment Lean
  built at that level from real `module` fixtures, and the gap beside it.
  Lifting the refusal means reading each module's header imports instead.
* **It is a check on imports, not on `require`s.** A lakefile can still
  `require` a forbidden package without any module importing it; that edge
  costs a build but carries no code. `check-composition` reads lakefiles.

The self-test (`ImportGuard/SelfTest.lean`) pins both directions: a closure
that contains a forbidden root is refused with the module named, and one that
does not is accepted.
-/

namespace ImportGuard

open Lean Elab Command

/-- The modules in `mods` that sit under one of `roots`. -/
def offenders (mods : Array Name) (roots : Array Name) : Array Name :=
  mods.filter fun m => roots.any (·.isPrefixOf m)

/-- What `#forbid_imports` would miss inside a `module`. -/
def hiddenInModule : String :=
  "a module's non-`public` imports are not loaded, so they are not in \
`moduleNames` and a forbidden module reached through one would pass"

/-! ## The run-time closure (`#forbid_runtime_imports`, 2026-11-11)

`#forbid_imports` reads `moduleNames`: every module loaded, `meta` imports
included. That is the right set for a package's place in the DAG, and the
wrong one for "this module does not need the server at run time": one
`meta import` of a metaprogram (`JsonSchema.Derive.Schema` is `public import
Lean`) puts all of `Lean`, and through `Lean.Util.ProfilerServer` all of
`Std.Http`, into `moduleNames`, though none of it runs. So the run-time rule
walks the import GRAPH, from one module, along the edges the compiler treats
as run time: a `meta import` is compile-time (Lean 4.35, `EmitUtil.lean`'s
`usesModuleFrom`; `LeanFree.lean` reads the same rule), a plain, `public` or
private import is not, and neither is anything reached through one. -/

/-- **What a walk of the import graph found.** -/
structure Walk where
  /-- Every module reached, with the module it was first reached from
  (`none` for the root), in the order reached (breadth-first). -/
  reached : Array (Name × Option Name)
  /-- Reached, but its header was not available: its imports were not
  walked. A check must refuse on any, not treat them as leaves. -/
  unseen : Array Name := #[]
  /-- The fuel ran out with modules left to expand. -/
  exhausted : Bool := false
deriving Inhabited

/-- **The run-time import closure of `root`**: `root` and every module
reached from it through an import that is not `meta`. `edges m` is `m`'s
header imports (`ModuleData.imports`), or `none` when the header is not
available. `fuel` bounds the rounds; each round that does not finish adds a
module, so the number of modules known plus one always suffices, and running
out is recorded (`exhausted`) rather than returned as a smaller closure. -/
def runtimeClosure (edges : Name → Option (Array Import)) (root : Name) (fuel : Nat) : Walk :=
  go fuel #[root] (NameSet.empty.insert root) { reached := #[(root, none)] }
where
  go : Nat → Array Name → NameSet → Walk → Walk
    | n, frontier, seen, w =>
      if frontier.isEmpty then w else
      match n with
      | 0 => { w with exhausted := true }
      | n + 1 =>
        let (next, seen, w) := frontier.foldl (init := (#[], seen, w))
          fun (next, seen, w) m =>
            match edges m with
            | none => (next, seen, { w with unseen := w.unseen.push m })
            | some imps => imps.foldl (init := (next, seen, w)) fun (next, seen, w) i =>
                if i.isMeta || seen.contains i.module then (next, seen, w)
                else (next.push i.module, seen.insert i.module,
                      { w with reached := w.reached.push (i.module, some m) })
        go n next seen w

/-- How `m` was reached: the root first, `m` last (empty if not reached).
Bounded by the walk's length, so a malformed parent map cannot loop. -/
def Walk.path (w : Walk) (m : Name) : List Name :=
  let parent (x : Name) : Option (Option Name) := (w.reached.find? (·.1 == x)).map (·.2)
  let rec up : Nat → Name → List Name → List Name
    | 0, _, acc => acc
    | k + 1, x, acc =>
      match parent x with
      | none => []
      | some none => x :: acc
      | some (some p) => up k p (x :: acc)
  up w.reached.size m []

/-- What `#forbid_runtime_imports` would miss inside a `module`. -/
def hiddenInModuleRuntime : String :=
  "a module's non-`public` imports are not loaded, so their headers are not \
here to walk and the closure could not be followed through them"

end ImportGuard
