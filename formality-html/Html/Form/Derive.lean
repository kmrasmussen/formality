-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean
-- `derive_form_for` emits syntax naming `Html.Form.*`; its users need them. shake: keep
public import Html.Form.Core -- shake: keep
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- This module's `Lean` imports are `meta` only, so its initializer does not
-- call `lean_initialize()`. `derive_form_for` runs only at compile time. Until
-- 2026-11-11 this module also had a run-time `public import Lean` beside its
-- `meta` one, which linked libLean into every executable with a derived form.
-- The check below is the compiler's own rule, run on this module's environment
-- (formality-core/LeanFree.lean); a run-time `Lean*` import fails it here.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `Html.Form.Derive` — the form of an input type, one slot per field

`derive_form_for In` reads the declaration of the structure `In` and writes

```lean
structure In.FormFor (params…) (ε : Type) where
  field₁ : Html.Form.Slot ε τ₁ (Html.Form.Ident.ofLit "field₁")
  …
def In.FormFor.toForm (f : In.FormFor params… ε) : Html.Form.Form ε (In params…)
```

So the input type is the ONE place the form's field names and types come
from: a form for `In` is a value of `In.FormFor`, and Lean's own structure
elaboration rejects one with a field missing ("fields missing: 'decision'"),
one with a field `In` does not have, and one whose control has the wrong type.
`toForm` assembles the slots under their names and builds an `In` from what
they read (`Form.conv`, whose law is the structure's eta rule).

A field's name is its wire name, so it must be an `Ident`
(`[a-z][A-Za-z0-9_]*`): a field named otherwise does not elaborate here
(`decide` fails on `Ident.ofLit`).

**Parameters are allowed; dependent FIELDS are not.** `In` may take
parameters, and its field types may mention them — that is how an input type
is computed from a value (`ConsentInput r`: one narrowing per entry of `r`).
A field whose type mentions an EARLIER FIELD (`n : Nat`, `xs : Vector α n`) has
no slot type independent of the user's input — the form would have to change
shape as the user types — and `derive_form_for` refuses it.
-/

namespace Html.Form.Derive

open Lean Elab Command Meta Term
open Lean.Parser.Term (bracketedBinderF)

syntax (name := deriveFormFor) "derive_form_for " ident : command

@[command_elab deriveFormFor] meta def elabDeriveFormFor : CommandElab := fun stx => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let env ← getEnv
  unless isStructure env declName do
    throwError "derive_form_for: `{declName}` is not a structure"
  let indVal ← getConstInfoInduct declName
  let ctorName := indVal.ctors.head!
  let ctorInfo ← getConstInfoCtor ctorName
  let (paramBinders, implicitBinders, paramIds, fieldInfo) ← liftTermElabM do
    forallBoundedTelescope indVal.type indVal.numParams fun params _ => do
     let ctorTy ← instantiateForall ctorInfo.type params
     forallTelescopeReducing ctorTy fun fields _ => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut implicits : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut ids : Array Term := #[]
      for p in params do
        let ld ← p.fvarId!.getDecl
        let ty ← PrettyPrinter.delab ld.type
        let id := mkIdent ld.userName
        ids := ids.push ⟨id.raw⟩
        implicits := implicits.push (← match ld.binderInfo with
          | .instImplicit => `(bracketedBinderF| [$id : $ty])
          | _ => `(bracketedBinderF| {$id : $ty}))
        match ld.binderInfo with
        | .instImplicit => binders := binders.push (← `(bracketedBinderF| [$id : $ty]))
        | .implicit | .strictImplicit => binders := binders.push (← `(bracketedBinderF| {$id : $ty}))
        | _ => binders := binders.push (← `(bracketedBinderF| ($id : $ty)))
      let mut info : Array (Name × Term) := #[]
      for f in fields do
        let ld ← f.fvarId!.getDecl
        if fields.any (fun g => ld.type.containsFVar g.fvarId!) then
          throwError "derive_form_for: the type of field `{ld.userName}` depends on another field; \
            a form's shape cannot depend on what the user types"
        info := info.push (ld.userName, ← PrettyPrinter.delab ld.type)
      return (binders, implicits, ids, info)
  let formFor := mkIdent (`_root_ ++ declName ++ `FormFor)
  let toForm := mkIdent (`_root_ ++ declName ++ `FormFor ++ `toForm)
  let inTy ← `($(mkIdent (`_root_ ++ declName)) $paramIds*)
  let eps := mkIdent `ε
  let fieldIds := fieldInfo.map fun (n, _) => mkIdent n
  let fieldTys ← fieldInfo.mapM fun (n, ty) => do
    let lit := Syntax.mkStrLit n.toString
    `(Html.Form.Slot $eps $ty (Html.Form.Ident.ofLit $lit))
  elabCommand (← `(command|
    /-- One slot per field of the input type: how the browser constructs each. -/
    structure $formFor $paramBinders* ($eps : Type) where
      $[$fieldIds:ident : $fieldTys]*))
  let f := mkIdent `f
  let x := mkIdent `x
  let p := mkIdent `p
  -- The slots, paired right-nested; `to` and `of` convert between that tuple
  -- and the structure.
  let n := fieldInfo.size
  let parts ← fieldInfo.mapM fun (nm, _) => `(($f).$(mkIdent nm):ident |>.part)
  let projs ← fieldInfo.mapM fun (nm, _) => `(($x).$(mkIdent nm):ident)
  let body ← if n == 0 then
      `(Html.Form.Form.conv (fun _ => ⟨⟩) (fun _ => some ()) (fun _ _ _ => rfl) Html.Form.Form.unit)
    else do
      let mut pairs := parts[n-1]!
      let mut tuple := projs[n-1]!
      for i in [0:n-1] do
        let j := n - 2 - i
        pairs ← `(Html.Form.Form.pair $(parts[j]!) $pairs)
        tuple ← `(($(projs[j]!), $tuple))
      -- `to`: take the nested pair apart by projections.
      let mut accessors : Array Term := #[]
      let mut cur : Term ← `($p)
      for i in [0:n] do
        if i == n - 1 then accessors := accessors.push cur
        else
          accessors := accessors.push (← `(($cur).1))
          cur ← `(($cur).2)
      `(Html.Form.Form.conv (fun $p => ⟨$accessors,*⟩) (fun $x => some $tuple)
          (by intro a b h; simp only [Option.some.injEq] at h; subst h; rfl) $pairs)
  elabCommand (← `(command|
    /-- The input type's form: every slot under its field's name. -/
    def $toForm $implicitBinders* {$eps : Type} ($f : $formFor $paramIds* $eps) : Html.Form.Form $eps $inTy :=
      $body:term))

end Html.Form.Derive
