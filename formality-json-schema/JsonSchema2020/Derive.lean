-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
The schema half is lean4-json-schema's `JsonSchema/Derive/Schema.lean` and the
proof half its `JsonSchema/Derive/SchemaValid.lean`, Copyright (c) 2026
Predictable Machines, MIT licence (LICENSE-MIT) — rewritten for formality-json's
wire form and proof rules. README.md, "Provenance and licence".
-/
module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
public meta import Json.Derive
public meta import JsonSchema2020.Attr
-- The generated code names `Json.Schema.*`, `Json.Schema.HasSchema` and the `Fits`
-- rules: its users need them at run time. shake: keep
public import JsonSchema2020.Conforms
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- Every `Lean*` import of this module is `meta`: the handler runs at compile
-- time, and what it writes references only run-time modules of this package,
-- formality-json and formality-parse. So a module that says
-- `deriving Json.Schema.HasSchema` adds nothing to its executable's start-up.
#lean_free_at_runtime

/-!
# `deriving Json.Schema.HasSchema, Json.Schema.Conforms`

```lean
structure Point where
  x : Int
  label : Option String
  deriving Json.Encode, Json.Schema.HasSchema, Json.Schema.Conforms
```

## The schema (`deriving Json.Schema.HasSchema`)

It describes exactly formality-json's derived wire form, and takes every name
from formality-json's own `Json.Derive.fieldWireName` (fields, `@[json_snake_case]`
included) and `Json.Derive.tagName` (constructor tags), so a property and the member
it describes cannot be spelt differently:

* **A structure** is `Schema.object` (closed; `Schema.openObject` under
  `@[open_world]`), one property per field in field order, each property's
  schema its field type's member schema (`Field.schema`), and **`required`
  only the fields whose member is always written** (`requiredOf`: not an
  `Option`). The fork marked every field required; Ndugueo's handler
  corrected that by testing the field's type syntactically; here it is the
  member codec's own class value, so the schema and the encoder decide it in
  one place.
* **An inductive type** whose constructors have no fields is a string `enum`
  of their tags; otherwise `anyOf` of that enum (when there are field-less
  constructors) and, per constructor with fields, the closed object
  `{"tag": {payload}}` requiring `tag` — Lean's `ToJson` form, which is
  formality-json's.

## The proof (`deriving Json.Schema.Conforms`)

`validate (schemaOf T) (encode x) = .ok ()`, for every `x`: per structure the
`Fits` rules in field order (`Fits.nil`, `Fits.field`, `Fits.appendNamed`,
each side condition — this field's name is not an earlier one's — closed by
`decide` on the literal names), concluded by `Fits.validate`; per constructor
`validateJson_stringEnum_mem` (its tag is in the enum, by `decide`) or
`Fits.tagged` over the payload's `Fits`, under `validateJson_anyOf_correct`.
The lemmas are proved once (`JsonSchema2020.Bridge`, `.Soundness`); the
handler only arranges them. **No `native_decide`** (the fork closed enum cases
with it).

It proves the *derived* encoder: it needs `deriving Json.Encode` (formality-
json) on the same type, and every field type's `Conforms`.

## Refused

* **Recursive, nested and mutual types**: formality-json derives their codecs,
  but their schema needs `$ref`/`$defs` positions and the proof a well-founded
  induction; not yet (NOTES.md, the honest wall). No `ApiType` in the tree is
  recursive (formality-json NOTES, surveyed 2026-11-11).
* Unnamed or dependent constructor fields, indexed families: formality-json's
  `ctorFields`/`checkSupported`, so the refusals are the codec's own.
-/

public meta section

namespace Json.Schema.Derive

open Lean Elab Command Term Meta
open Json.Derive (tagName ctorFields structWires checkSupported isRecursive)

/-- The type's parameters as the user named them, and which are types. The
binders of a generated instance use these names, so a field type delaborated
inside the constructor's telescope refers to them. -/
def params (indVal : InductiveVal) : MetaM (Array (Name × Bool)) :=
  forallBoundedTelescope indVal.type indVal.numParams fun xs _ =>
    xs.mapM fun x => return ((← x.fvarId!.getUserName), (← inferType x).isSort)

/-- `{α} [C₁ α] …`: formality-json's `binders` (Lean's own
`mkImplicitBinders`/`mkInstImplicitBinders`), over the parameters' own names. -/
def binders (indVal : InductiveVal) (ps : Array (Name × Bool)) (classes : List Name) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :=
  Json.Derive.binders indVal (ps.map (·.1)) classes

/-- `@T α …`. -/
def appliedType (indVal : InductiveVal) (ps : Array (Name × Bool)) : TermElabM Term :=
  `(@$(mkCIdent indVal.name) $(ps.map (mkIdent ·.1)):ident*)

/-- A constructor's fields: wire names and types (delaborated in the
constructor's telescope, so they name the parameters as `params` does). -/
def ctorFieldTypes (cls : Name) (indVal : InductiveVal) (ctor : Name) :
    TermElabM (Array (String × Term)) := do
  let cf ← ctorFields cls indVal ctor
  let ctorInfo ← getConstInfoCtor ctor
  forallTelescopeReducing ctorInfo.type fun xs _ => do
    let fs := xs[indVal.numParams:].toArray
    let mut out := #[]
    for h : i in [:fs.size] do
      let t ← PrettyPrinter.delab (← inferType fs[i])
      out := out.push (cf.wires[i]!, ⟨t.raw⟩)
    return out

/-! ## Objects: properties, `required`, members, and their `Fits` -/

/-- `(([] ++ [("a", s_a)]) ++ [("b", s_b)])`, from `(name, schema term)`s. -/
def propsTerm (ps : Array (String × Term)) : TermElabM Term := do
  let mut acc ← `(([] : List (String × Json.Schema)))
  for (k, s) in ps do
    acc ← `($acc ++ [($(Syntax.mkStrLit k), $s)])
  return acc

/-- `(([] ++ r_a) ++ r_b)`. -/
def requiredTerm (rs : Array Term) : TermElabM Term := do
  let mut acc ← `(([] : List String))
  for r in rs do
    acc ← `($acc ++ $r)
  return acc

/-- `Fits.appendNamed ["a"] ["b"] (… Fits.nil (Fits.field "a" a) …) rfl rfl
(by decide)` over `(name, value)`s: the members formality-json's
`membersTerm` writes. Each side condition — this name is not an earlier one —
is `decide` on the literal names. -/
def fitsTerm (kvs : Array (String × Term)) : TermElabM Term := do
  let mut acc ← `(Json.Schema.Fits.nil)
  let mut seen : Array String := #[]
  for (k, v) in kvs do
    let earlier := seen.map Syntax.mkStrLit
    acc ← `(Json.Schema.Fits.appendNamed [$earlier,*] [$(Syntax.mkStrLit k)] $acc
      (Json.Schema.Fits.field $(Syntax.mkStrLit k) $v) rfl rfl (by decide))
    seen := seen.push k
  return acc

/-! ## Structures -/

def schemaStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let (fields, wires) ← structWires ``Json.Schema.HasSchema indVal
  let ps ← params indVal
  let ty ← appliedType indVal ps
  let bs ← binders indVal ps [``Json.Schema.HasSchema]
  let proj (f : Name) : TermElabM Term := `(fun (x : $ty) => x.$(mkIdent f):ident)
  let named := fields.zip wires
  let props ← propsTerm (← named.mapM fun (f, w) => do
    return (w, ← `(Json.Schema.fieldOf $(← proj f))))
  let req ← requiredTerm (← named.mapM fun (f, w) => do
    `(Json.Schema.requiredOfField $(Syntax.mkStrLit w) $(← proj f)))
  let ctor ← if ← isOpenWorld declName then `(Json.Schema.openObject) else `(Json.Schema.object)
  return #[← `(command| instance $bs:bracketedBinder* : Json.Schema.HasSchema $ty := ⟨$ctor $props $req⟩)]

def conformsStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let (fields, wires) ← structWires ``Json.Schema.Conforms indVal
  let ps ← params indVal
  let ty ← appliedType indVal ps
  let bs ← binders indVal ps [``Json.Schema.HasSchema, ``Json.Encode, ``Json.Schema.Conforms]
  let x := mkIdent `x
  let fits ← fitsTerm ((fields.zip wires).map fun (f, w) => (w, Unhygienic.run `($x.$(mkIdent f):ident)))
  let close ← if ← isOpenWorld declName then `(Json.Schema.Fits.validateOpen)
    else `(Json.Schema.Fits.validate)
  return #[← `(command| instance $bs:bracketedBinder* : Json.Schema.Conforms $ty :=
    ⟨fun $x:ident => $close $fits⟩)]

/-! ## Inductive types: tagged -/

/-- One constructor: its tag, and its fields' wire names and types (empty for
a field-less constructor). -/
structure Ctor where
  ctor : Name
  tag : String
  fields : Array (String × Term)

def ctors (cls : Name) (indVal : InductiveVal) : TermElabM (Array Ctor) :=
  indVal.ctors.toArray.mapM fun c => do
    return { ctor := c, tag := tagName c, fields := ← ctorFieldTypes cls indVal c }

/-- The string enum of the field-less constructors' tags. -/
def enumTerm (tags : Array String) : TermElabM Term :=
  `(Json.Schema.string (enum := some [$(tags.map Syntax.mkStrLit),*]))

/-- `{"tag": {payload}}`, requiring `tag`. -/
def taggedTerm (c : Ctor) : TermElabM Term := do
  let payload ← `(Json.Schema.object $(← propsTerm (← c.fields.mapM fun (k, t) => do
      return (k, ← `(Json.Schema.Field.schema $t))))
    $(← requiredTerm (← c.fields.mapM fun (k, t) => `(Json.Schema.requiredOf $(Syntax.mkStrLit k) $t))))
  let tag := Syntax.mkStrLit c.tag
  `(Json.Schema.object [($tag, $payload)] [$tag])

/-- The `anyOf` alternatives: the enum (when there are field-less
constructors), then one tagged object per constructor with fields. -/
def altsOf (cs : Array Ctor) : TermElabM (Array Term) := do
  let nullary := cs.filter (·.fields.isEmpty)
  let mut alts := #[]
  unless nullary.isEmpty do alts := alts.push (← enumTerm (nullary.map (·.tag)))
  for c in cs do
    unless c.fields.isEmpty do alts := alts.push (← taggedTerm c)
  return alts

def schemaInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let cs ← ctors ``Json.Schema.HasSchema indVal
  let ps ← params indVal
  let ty ← appliedType indVal ps
  let bs ← binders indVal ps [``Json.Schema.HasSchema]
  let schema ← if cs.all (·.fields.isEmpty) then enumTerm (cs.map (·.tag))
    else `(Json.Schema.anyOfSchemas [$(← altsOf cs),*])
  return #[← `(command| instance $bs:bracketedBinder* : Json.Schema.HasSchema $ty := ⟨$schema⟩)]

/-- `List.Mem.tail _ (… (List.Mem.head _))`: position `i` of a list. -/
def memTerm (i : Nat) : TermElabM Term := do
  let mut t ← `(List.Mem.head _)
  for _ in [:i] do t ← `(List.Mem.tail _ $t)
  return t

def conformsInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let cs ← ctors ``Json.Schema.Conforms indVal
  let ps ← params indVal
  let ty ← appliedType indVal ps
  let bs ← binders indVal ps [``Json.Schema.HasSchema, ``Json.Encode, ``Json.Schema.Conforms]
  let pure_ := cs.all (·.fields.isEmpty)
  let nullaryTags := (cs.filter (·.fields.isEmpty)).map (·.tag)
  let tagsStx := nullaryTags.map Syntax.mkStrLit
  -- the position of each constructor with fields among the alternatives
  let offset := if nullaryTags.isEmpty then 0 else 1
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut j := 0
  for c in cs do
    let wild ← (List.replicate indVal.numParams ()).toArray.mapM fun _ => `(_)
    let tag := Syntax.mkStrLit c.tag
    if c.fields.isEmpty then
      let inEnum ← `(Json.Schema.validateJson_stringEnum_mem [$tagsStx,*] $tag (by decide))
      let proof ← if pure_ then pure inEnum
        else `(Json.Schema.validateJson_anyOf_correct _ _ _ (List.Mem.head _) $inEnum none)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | @$(mkCIdent c.ctor):ident $wild:term* => $proof))
    else
      let vars ← c.fields.mapM fun (k, _) => return mkIdent (← mkFreshUserName (Name.mkSimple k))
      let fits ← fitsTerm (← (c.fields.zip vars).mapM fun ((k, _), v) => return (k, ⟨v.raw⟩))
      let proof ← `(Json.Schema.validateJson_anyOf_correct _ _ _ $(← memTerm (j + offset))
        (Json.Schema.Fits.tagged $tag _ _ (Json.Schema.Fits.validate $fits)) none)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr|
        | @$(mkCIdent c.ctor):ident $wild:term* $vars:ident* => $proof))
      j := j + 1
  return #[← `(command| instance $bs:bracketedBinder* : Json.Schema.Conforms $ty :=
    ⟨fun x => match x with $alts:matchAlt*⟩)]

/-! ## The handlers -/

def handler (cls : Name) (forStruct forInd : InductiveVal → TermElabM (Array Command))
    (declNames : Array Name) : CommandElabM Bool := do
  unless ← declNames.allM (fun n => liftCoreM (isInductive n)) do return false
  for n in declNames do
    let indVal ← getConstInfoInduct n
    liftTermElabM <| checkSupported cls indVal
    if isRecursive indVal then
      throwError "deriving {cls}: `{privateToUserName n}` is recursive, nested or mutual. \
        Its codec is derivable (formality-json), but its schema needs `$ref`/`$defs` and its \
        conformance proof a well-founded induction: not yet (formality-json-schema NOTES.md, \
        the honest wall). Write the instance by hand."
    let cmds ← liftTermElabM <|
      if isStructure (← getEnv) n then forStruct indVal else forInd indVal
    cmds.forM elabCommand
  return true

initialize
  registerDerivingHandler ``Json.Schema.HasSchema
    (handler ``Json.Schema.HasSchema schemaStructure schemaInductive)
  registerDerivingHandler ``Json.Schema.Conforms
    (handler ``Json.Schema.Conforms conformsStructure conformsInductive)

end Json.Schema.Derive
