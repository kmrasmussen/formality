-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util
-- `@[json_snake_case]`, read by `fieldWireName`: compile time only.
public meta import Json.Attr
-- The generated code names `Json.memberOf`, `Json.Reader`, `Json.Agree`,
-- `Json.Alt`, … : its users need them at run time. shake: keep
public import Json.Tagged
public import Json.Recursive
-- `deriving Json.EncodeDepth` writes `Json.EncodeDepth.ofMembers`,
-- `Json.fieldDepthOf`, `Json.depthMembers_*`. shake: keep
public import Json.Depth
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Json.Tagged
import all Json.Recursive

-- This module's `Lean` imports are `meta` only: the handler runs at compile
-- time, and the code it writes references only run-time modules of this
-- package, formality-rfc8259 and formality-parse. So an executable that uses derived codecs
-- does not link libLean (`jsontest` is such an executable). The check below is the compiler's own rule, run on
-- this module's environment (formality-core/LeanFree.lean).
#lean_free_at_runtime

/-!
# `deriving Encode, Decode, LawfulCodec`

```lean
structure Point where
  x : Int
  y : Int
  label : Option String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec
```

## What is written

**A structure** is an object, one member per field, **in field order**, under
the field's name; an `Option` field that is `none` is absent (its member codec,
`Json.Codec`). The handler writes

```lean
def Point.jsonMembers (x : Point) : Json.Members :=
  (([] ++ Json.memberOf "x" x.x) ++ Json.memberOf "y" x.y) ++ Json.memberOf "label" x.label
def Point.jsonReader : Json.Reader Point :=
  ((Json.Reader.pure fun x y label => {x, y, label}).ap (.field "x")).ap (.field "y") |>.ap (.field "label")
instance : Json.Encode Point := ⟨fun x => .obj (Point.jsonMembers x)⟩
instance : Json.Decode Point := ⟨Json.decodeObject Point.jsonReader⟩   -- repeats refused
```

**An inductive type** is tagged, in Lean's `ToJson` convention (`Json.Tagged`):
a constructor without fields is its name, `"red"`; one with named fields is
`{"rgb": {"r": …, "g": …, "b": …}}`, the payload written and read exactly as a
structure's members.

**A recursive, nested or `mutual` type** (`| node (kids : List Tree)`) is
written in the same wire form, by well-founded recursion — the encoder on
`sizeOf` of the value, the decoder on `sizeOf` of the `JsonValue`, with the
recursive call passed to a bounded reader (`Json.Recursive`, and the section
"Recursive, nested and mutual types" below). Nothing is `partial`.

**`deriving LawfulCodec`** writes the round trip, `decode (encode x) = .ok x`,
as a proof: the `Json.Agree` rules applied in field order (`Agree.nil`,
`Agree.field`, `Agree.seq`), each side condition — this field's name is not an
earlier field's — closed by `decide`, and per constructor the lookup of its
alternative closed by `rfl`. Every lemma it uses is proved once, in
`Json.Object` and `Json.Tagged`; the handler only arranges them. It needs a
`LawfulCodec` for every field type (and `NeverNull` beneath an `Option`
field), and fails with Lean's own "failed to synthesize" naming the field
type that has none. It proves the *derived* codec: it refuses a type whose
`Encode`/`Decode` were not derived here.

`deriving Encode` also writes `NeverNull` (a structure is an object, a
constructor a string or an object: never `null`), so a derived type can sit
under an `Option`.

## What is refused, and why

* **A recursive type mentioning itself other than through `List`, `Array` and
  `Option`** (`Nat × T`, `Except E T`, a user structure holding one, a
  non-uniform parameter `T (List α)`), `Option` directly under `Option` around
  it, and a recursive structure that `extends` another. Each is named in the
  refusal (README.md, "The honest wall": a general answer needs a class of
  traversable containers, which this handler does not have).
* **Constructors with unnamed fields** (`| c : Nat → T`). Lean writes them as
  `{"c": x}` or `{"c": [x, y]}`; supporting that is a positional reader with
  its own `Agree`. Name the fields.
* **Dependent fields** (`n : Nat`, `v : Vector α n`) and **indexed families**:
  a field's type must not mention another field, or the reader cannot be built
  field by field.

## Why the handler is meta-only

Everything below is in a `meta section`, and every `Lean*` import of this
module is `meta`: the handler exists at compile time only. The commands it
writes name `Json.*` and `Rfc8259.*` — run-time modules with no `Lean*`
import — so a module that says `deriving Json.Encode` adds nothing to its
executable's start-up but formality-rfc8259's and this package's own code.
Lean's `deriving ToJson` is the model for the shapes; unlike it, nothing here
is `partial` — recursive types included — and the law is generated, not
assumed.
-/

public meta section

namespace Json.Derive

open Lean Elab Command Term Meta
open Lean.Elab.Deriving (mkInductArgNames mkInductiveApp mkImplicitBinders mkInstImplicitBinders)

/-- A **constructor's tag** on the wire: its last component, as written (Lean's
`ToJson` convention). Never a field's member name: that is `fieldWireName`,
which reads the type's renaming. The two are separate functions, and this one
is deliberately not called wireName, so a handler cannot take a field's name from the
function that ignores `@[json_snake_case]` without saying so. -/
def tagName (n : Name) : String :=
  n.eraseMacroScopes.getString!

/-- The projection a structure's *flattened* field is read and written through:
its own, or a subobject parent's. A structure that extends another has no
projection of its own for an inherited field; the parent's projection is the
one the field notation uses, so a field attribute is marked there and applies
to every structure that inherits the field. A constructor's named field has no
projection at all (`none`). A parent chain deeper than 256 (Lean refuses
cycles, so this is unreachable in practice) is an error, not a silent "not
marked": silence here would write the member the attributes did not name. -/
def projectionOf? (env : Environment) (struct field : Name) : MetaM (Option Name) :=
  let rec go (fuel : Nat) (s : Name) : MetaM (Option Name) :=
    match fuel with
    | 0 =>
      throwError "Json.Derive: `{field}` of `{struct}`: its `extends` chain is deeper than \
256; the search for the field's projection (and so for a field attribute such as \
`@[json_name]` or `@[json_omit_default]`) stopped. Write the codec by hand."
    | n + 1 =>
      match getProjFnForField? env s field with
      | some p => pure (some p)
      | none =>
        match getStructureInfo? env s with
        | none => pure none
        | some info =>
          info.parentInfo.findSomeM? fun par =>
            if par.subobject then go n par.structName else pure none
  go 256 struct

/-- **A field's member name on the wire** — the one place it is computed.

1. The member name `@[json_name]` gives the field's projection (`Json.Attr`),
   if it has one. It **wins over the type's renaming**: an explicit wire name
   is not a transform of the field's.
2. Otherwise the field's own name, as written, unless its type `declName` is
   `@[json_snake_case]`, then that name in snake_case.

Every handler here and in formality-json-schema takes member names from this
function (through `CtorFields.wires`), so the encoder, the decoder, the
round-trip proof, the schema and its conformance proof rename together.

A constructor's named fields have no projection, so they cannot carry
`@[json_name]`; `@[json_snake_case]` is the renaming for those. -/
def fieldWireName (declName field : Name) : MetaM String := do
  let s := field.eraseMacroScopes.getString!
  match ← projectionOf? (← getEnv) declName field with
  | some proj =>
    if let some wire ← Json.jsonNameOf? proj then return wire
  | none => pure ()
  if ← Json.isSnakeCase declName then return Json.toSnakeCase s else return s

/-- The name of an auxiliary declaration of `declName` (`Point.jsonMembers`),
as written by the user: a private type's auxiliaries are declared `private`
under the type's user-facing name, never under its `_private` mangling. -/
def auxName (declName aux : Name) : Name :=
  privateToUserName declName ++ aux

/-- The identifier declaring an auxiliary: from the root, so a `deriving`
inside `namespace N` does not declare `N.N.Point.jsonMembers`. -/
def auxDeclId (declName aux : Name) : Ident :=
  mkIdent (`_root_ ++ auxName declName aux)

/-- The identifier referring to an auxiliary. -/
def auxRefId (declName aux : Name) : Ident :=
  mkIdent (auxName declName aux)

/-- `private` for the auxiliaries of a private type (a public declaration may
not mention a private type), nothing otherwise. -/
def visibility (declName : Name) : CoreM (Option (TSyntax ``Lean.Parser.Command.visibility)) := do
  if isPrivateName declName then return some (← `(Lean.Parser.Command.visibility| private))
  else return none

/-- One constructor's fields: their names, and their member names on the
wire. -/
structure CtorFields where
  /-- The constructor. -/
  ctor : Name
  /-- Its fields' names (user names), in order. -/
  fields : Array Name
  /-- Their member names on the wire (`fieldWireName`), in the same order,
  pairwise distinct. -/
  wires : Array String

/-- Refuse what the handler cannot write a total codec and a proof for. (A
recursive, nested or mutual type is not refused here: `recCtors` refuses the
shapes it has no total codec for.) -/
def checkSupported (cls : Name) (indVal : InductiveVal) : MetaM Unit := do
  let name := privateToUserName indVal.name
  if indVal.numIndices > 0 then
    throwError "deriving {cls}: `{name}` is an indexed family; not supported."

/-- The member names of fields `names` of `owner` (a constructor, or a
structure), in order: `fieldWireName` of each. **Two fields on one member
name** (`fooBar : Nat` and `foo_bar : Nat` under `@[json_snake_case]`, or two
`@[json_name]`s naming one member) would be one member written twice: refused
here, naming both, rather than by a `decide` deep in the derived proof. -/
def wiresOf (cls declName owner : Name) (names : Array Name) : MetaM (Array String) := do
  let wires ← names.mapM (fieldWireName declName)
  for h : i in [:wires.size] do
    for j in [:i] do
      if wires[j]! == wires[i] then
        throwError "deriving {cls}: fields `{names[j]!}` and `{names[i]!}` of \
          `{privateToUserName owner}` are both the member \"{wires[i]}\" on the wire \
          (`@[json_snake_case]` or `@[json_name]` gave both that name). Rename one."
  return wires

/-- The fields of a constructor, refusing unnamed and dependent ones. -/
def ctorFields (cls : Name) (indVal : InductiveVal) (ctor : Name) : MetaM CtorFields := do
  let ctorInfo ← getConstInfoCtor ctor
  forallTelescopeReducing ctorInfo.type fun xs _ => do
    let fs := xs[indVal.numParams:].toArray
    let mut names := #[]
    for h : i in [:fs.size] do
      let decl ← fs[i].fvarId!.getDecl
      if decl.userName.hasMacroScopes then
        throwError "deriving {cls}: constructor `{privateToUserName ctor}` has an unnamed field (#{i + 1}). \
          Name its fields (`| {tagName ctor} (x : …)`): a named field is a member \
          `{tagName ctor}: \{\"x\": …}`."
      let earlier := fs[:i].toArray
      if (← inferType fs[i]).hasAnyFVar (fun f => earlier.any (·.fvarId! == f)) then
        throwError "deriving {cls}: field `{decl.userName}` of `{privateToUserName ctor}` has a type that \
          depends on an earlier field; a codec reads fields independently."
      names := names.push decl.userName
    return { ctor, fields := names, wires := ← wiresOf cls indVal.name ctor names }

/-- A structure's fields and member names: its *flattened* fields (`extends`
included), which are its members — not its constructor's binders, which name a
parent as one field (`extends Point` gives the constructor one binder, toPoint).
The constructor is checked by `ctorFields`
(unnamed, dependent fields refused). -/
def structWires (cls : Name) (indVal : InductiveVal) : MetaM (Array Name × Array String) := do
  let fields := getStructureFieldsFlattened (← getEnv) indVal.name (includeSubobjectFields := false)
  discard <| ctorFields cls indVal indVal.ctors[0]!
  return (fields, ← wiresOf cls indVal.name indVal.name fields)

/-- `(([] ++ Json.memberOf "a" a) ++ Json.memberOf "b" b)` over the given
value terms. -/
def membersTerm (wires : Array String) (vals : Array Term) : TermElabM Term := do
  let mut acc ← `(([] : Json.Members))
  for h : i in [:wires.size] do
    let k := Syntax.mkStrLit wires[i]
    acc ← `($acc ++ Json.memberOf $k $(vals[i]!))
  return acc

/-! ## Omitted-default members (`@[json_omit_default]`)

A field marked on its projection is written by `Json.memberOfDefault` and read
by `Json.Reader.fieldDefault`: the member is absent when the value equals the
field's declared default, and absence reads as it (`Json.Object`, "Omitted-default
members"). The default is the one the field declares, found through Lean's own
`getEffectiveDefaultFnForField?`; the member's proof is `Json.Agree.fieldDefault`.

Nothing is emitted differently for a type with no marked field: the term
builders below take `none` for `default?` and write the same `Json.memberOf` /
`Json.Reader.field` / `Json.Agree.field` as before, and the `[DecidableEq]`
binders (`bindersWith`) are empty. -/

/-- A structure's member, as the derived codec writes it. -/
structure StructMember where
  /-- The field (its user name). -/
  field : Name
  /-- Its member name on the wire (`fieldWireName`). -/
  wire : String
  /-- The default term, when `@[json_omit_default]` omits the member at it. -/
  default? : Option Term

/-- The default term of `field`, when its projection is marked
`@[json_omit_default]`, and the parameters (by index) its type mentions. `none`
when the field does not opt in.

The term is the default's **value**, reduced at compile time, not a reference
to Lean's `<proj>_default` auxiliary: in this Lean release that declaration
does not compile (`external-bug-reports/`), and the wire rule needs the value
anyway. The reduction happens in the default declaration's parameter telescope;
its parameters are renamed to this handler's binders (`mkInductArgNames`) so
the term the generated code receives names them. -/
def fieldDefault? (cls : Name) (indVal : InductiveVal) (field : Name) :
    TermElabM (Option Term × Array Nat) := do
  let env ← getEnv
  let omitted ← match ← projectionOf? env indVal.name field with
    | some p => isOmitDefault p
    | none => pure false
  unless omitted do return (none, #[])
  let some d := getEffectiveDefaultFnForField? env indVal.name field
    | throwError "deriving {cls}: field `{field}` of `{privateToUserName indVal.name}` is \
marked `@[json_omit_default]` but has no declared default value. Give it one \
(`{field} : … := …`), or remove the attribute."
  let argNames ← mkInductArgNames indVal
  let dty ← inferType (← mkConstWithFreshMVarLevels d)
  forallBoundedTelescope dty indVal.numParams fun xs body => do
    let mut mentions : Array Nat := #[]
    for h : j in [:xs.size] do
      if body.hasAnyFVar (fun id => id == xs[j].fvarId!) then mentions := mentions.push j
    let reduced ← whnf (mkAppN (← mkConstWithFreshMVarLevels d) xs)
    let mut lctx ← getLCtx
    for h : j in [:xs.size] do
      if h2 : j < argNames.size then
        lctx := lctx.setUserName xs[j].fvarId! argNames[j]!
    let term ← withLCtx lctx (← getLocalInstances) do PrettyPrinter.delab reduced
    return (some term, mentions)

/-- The structure's members, in field order, and the parameters (by index) that
an omitted-default field's type mentions — the `[DecidableEq]` binders the
comparison with the default needs. Empty when no field opts in. -/
def structMembers (cls : Name) (indVal : InductiveVal) :
    TermElabM (Array StructMember × Array Nat) := do
  let env ← getEnv
  let fields := getStructureFieldsFlattened env indVal.name (includeSubobjectFields := false)
  discard <| ctorFields cls indVal indVal.ctors[0]!  -- unnamed, dependent fields refused
  let wires ← wiresOf cls indVal.name indVal.name fields
  let mut ms : Array StructMember := #[]
  let mut decEq : Array Nat := #[]
  for i in [:fields.size] do
    let f := fields[i]!
    let (default?, mentions) ← fieldDefault? cls indVal f
    for j in mentions do
      unless decEq.contains j do decEq := decEq.push j
    ms := ms.push { field := f, wire := wires[i]!, default? }
  return (ms, decEq)

/-- The `[DecidableEq]` parameters a derived codec needs: those an
omitted-default structure field's type mentions. An inductive type's
constructor fields have no defaults, so it needs none. -/
def decEqOf (cls : Name) (indVal : InductiveVal) : TermElabM (Array Nat) := do
  if isStructure (← getEnv) indVal.name then
    return (← structMembers cls indVal).2
  else
    return #[]

/-- `(([] ++ Json.memberOf "a" a) ++ Json.memberOfDefault "b" d b)` over the
given value terms: the member each field writes, by its wire name. -/
def membersTermOf (members : Array (String × Option Term)) (vals : Array Term) : TermElabM Term := do
  let mut acc ← `(([] : Json.Members))
  for i in [:members.size] do
    let (w, d?) := members[i]!
    let k := Syntax.mkStrLit w
    acc ← match d? with
      | some d => `($acc ++ Json.memberOfDefault $k $d $(vals[i]!))
      | none => `($acc ++ Json.memberOf $k $(vals[i]!))
  return acc

/-- `((Json.Reader.pure f).ap (Json.Reader.field "a")).ap
(Json.Reader.fieldDefault "b" d)`. -/
def readerTermOf (members : Array (String × Option Term)) (f : Term) : TermElabM Term := do
  let mut acc ← `(Json.Reader.pure $f)
  for (w, d?) in members do
    let k := Syntax.mkStrLit w
    acc ← match d? with
      | some d => `(Json.Reader.ap $acc (Json.Reader.fieldDefault $k $d))
      | none => `(Json.Reader.ap $acc (Json.Reader.field $k))
  return acc

/-- The `Agree` proof term for members and the reader over `fields`. -/
def agreeTermOf (members : Array (String × Option Term)) (vals : Array Term) : TermElabM Term := do
  let mut acc ← `(Json.Agree.nil _)
  for i in [:members.size] do
    let (w, d?) := members[i]!
    let k := Syntax.mkStrLit w
    acc ← match d? with
      | some d => `(Json.Agree.seq $acc (Json.Agree.fieldDefault $k $d $(vals[i]!)) (by decide))
      | none => `(Json.Agree.seq $acc (Json.Agree.field $k $(vals[i]!)) (by decide))
  return acc

/-- `((Json.Reader.pure f).ap (Json.Reader.field "a")).ap (Json.Reader.field "b")`. -/
def readerTerm (wires : Array String) (f : Term) : TermElabM Term := do
  let mut acc ← `(Json.Reader.pure $f)
  for w in wires do
    let k := Syntax.mkStrLit w
    acc ← `(Json.Reader.ap $acc (Json.Reader.field $k))
  return acc

/-- The `Agree` proof term for members `vals` and the reader over `fields`. -/
def agreeTerm (wires : Array String) (vals : Array Term) : TermElabM Term := do
  let mut acc ← `(Json.Agree.nil _)
  for h : i in [:wires.size] do
    let k := Syntax.mkStrLit wires[i]
    acc ← `(Json.Agree.seq $acc (Json.Agree.field $k $(vals[i]!)) (by decide))
  return acc

/-- `(([] ++ ["a"]) ++ ["b"])`, the keys `agreeTerm` builds. -/
def keysTerm (wires : Array String) : TermElabM Term := do
  let mut acc ← `(([] : List String))
  for w in wires do
    acc ← `($acc ++ [$(Syntax.mkStrLit w)])
  return acc

/-- The binders of a generated declaration: the type's parameters implicit,
and an instance of each class in `classes` for every parameter it applies to. -/
def binders (indVal : InductiveVal) (argNames : Array Name) (classes : List Name) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) :=
    (← mkImplicitBinders argNames).map (⟨·.raw⟩)
  for c in classes do
    bs := bs ++ (← mkInstImplicitBinders c indVal argNames).map (⟨·⟩)
  return bs

/-- `[DecidableEq p]` for each parameter index `ids` — what comparing an
opted-in field with its default needs. A binder is emitted only where the
class applies (a type parameter), and none is emitted for a type with no
opted-in field. -/
def decEqBinders (indVal : InductiveVal) (argNames : Array Name) (ids : Array Nat) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  forallBoundedTelescope indVal.type indVal.numParams fun xs _ => do
    let mut bs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    for h : i in [:xs.size] do
      if ids.contains i && (← whnf (← inferType xs[i])).isSort then
        let a := mkIdent argNames[i]!
        bs := bs.push (⟨(← `(Lean.Parser.Term.bracketedBinderF| [DecidableEq $a])).raw⟩)
    return bs

/-- `binders` for a class, then the `[DecidableEq]` binders an omitted-default
field needs. -/
def bindersWith (indVal : InductiveVal) (argNames : Array Name) (classes : List Name)
    (decEq : Array Nat) : TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  return (← binders indVal argNames classes) ++ (← decEqBinders indVal argNames decEq)

/-- The type parameters (by index) that some constructor field holds directly
under `Option` — `label : Option α`. The member codec of `Option α` is lawful
only when `α`'s encoder never writes `null` (`Json.NeverNull`: otherwise `none`
and `some a` with `encode a = null` are one member), so a round-trip proof
over such a field needs `[NeverNull α]`, and nothing else does: `Option (List
α)` and `Option (Box α)` carry their own. -/
def optionParams (indVal : InductiveVal) : MetaM (Array Nat) := do
  let mut out : Array Nat := #[]
  for ctor in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctor
    out ← forallTelescopeReducing ctorInfo.type fun xs _ => do
      let ps := xs[:indVal.numParams].toArray
      let mut acc := out
      for x in xs[indVal.numParams:].toArray do
        let ty ← instantiateMVars (← inferType x)
        for h : i in [:ps.size] do
          let hit := ty.find? fun e =>
            e.isAppOfArity ``Option 1 && e.appArg! == ps[i]
          if hit.isSome && !acc.contains i then acc := acc.push i
      return acc
  return out

/-- The binders of a round-trip proof: `binders` for `Encode`, `Decode`,
`LawfulCodec`, and `[Json.NeverNull α]` for each parameter a field holds under
`Option` (`optionParams`). Without the last, `deriving LawfulCodec` failed on
`structure Box (α) where label : Option α` with Lean's "failed to synthesize
`Json.LawfulField (Option α)`" — found by formality-json-schema, fixed
here. -/
def lawfulBinders (indVal : InductiveVal) (argNames : Array Name) (decEq : Array Nat := #[]) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let bs ← binders indVal argNames [``Json.Encode, ``Json.Decode, ``Json.LawfulCodec]
  let nn ← (← optionParams indVal).mapM fun i =>
    `(Lean.Parser.Term.bracketedBinderF| [Json.NeverNull $(mkIdent argNames[i]!)])
  return bs ++ nn.map (⟨·.raw⟩) ++ (← decEqBinders indVal argNames decEq)

/-! ## Structures -/

def encodeStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let (ms, decEq) ← structMembers ``Json.Encode indVal
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← bindersWith indVal argNames [``Json.Encode] decEq
  let x := mkIdent `x
  let members ← membersTermOf (ms.map fun m => (m.wire, m.default?))
    (ms.map fun m => (Unhygienic.run `($x.$(mkIdent m.field):ident)))
  let membersFn := auxDeclId declName `jsonMembers
  let membersRef := auxRefId declName `jsonMembers
  let vis ← visibility declName
  return #[
    ← `(command| $[$vis:visibility]? def $membersFn $bs:bracketedBinder* ($x : $ty) : Json.Members := $members),
    ← `(command| instance $bs:bracketedBinder* : Json.Encode $ty := ⟨fun x => .obj ($membersRef x)⟩),
    ← `(command| instance $bs:bracketedBinder* : Json.NeverNull $ty :=
          ⟨fun x => Json.obj_ne_null ($membersRef x)⟩)]

def decodeStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let (ms, decEq) ← structMembers ``Json.Decode indVal
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← bindersWith indVal argNames [``Json.Decode] decEq
  let vars ← ms.mapM fun m => return mkIdent (← mkFreshUserName m.field)
  let fieldIds := ms.map fun m => mkIdent m.field
  let mk ← `(fun $vars:ident* => ({ $[$fieldIds:ident := $vars],* } : $ty))
  let reader ← readerTermOf (ms.map fun m => (m.wire, m.default?)) mk
  let readerFn := auxDeclId declName `jsonReader
  let readerRef := auxRefId declName `jsonReader
  let vis ← visibility declName
  return #[
    ← `(command| $[$vis:visibility]? def $readerFn $bs:bracketedBinder* : Json.Reader $ty := $reader),
    ← `(command| instance $bs:bracketedBinder* : Json.Decode $ty := ⟨Json.decodeObject $readerRef⟩)]

def lawfulStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let (ms, decEq) ← structMembers ``Json.LawfulCodec indVal
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← lawfulBinders indVal argNames decEq
  let x := mkIdent `x
  let vals := ms.map fun m => (Unhygienic.run `($x.$(mkIdent m.field):ident))
  let agree ← agreeTermOf (ms.map fun m => (m.wire, m.default?)) vals
  let keys ← keysTerm (ms.map (·.wire))
  let agreeFn := auxDeclId declName `jsonAgree
  let agreeRef := auxRefId declName `jsonAgree
  let membersFn := auxRefId declName `jsonMembers
  let readerFn := auxRefId declName `jsonReader
  let vis ← visibility declName
  return #[
    ← `(command| $[$vis:visibility]? theorem $agreeFn $bs:bracketedBinder* ($x : $ty) :
          Json.Agree $keys ($membersFn $x) $readerFn $x := $agree),
    ← `(command| instance $bs:bracketedBinder* : Json.LawfulCodec $ty :=
          ⟨fun x => ($agreeRef x).decodeObject⟩)]

/-! ## Inductive types: tagged -/

/-- The match pattern `@C _ … _ a b` for a constructor with
`InductiveVal.numParams` parameters and fields bound to `vars`. -/
def ctorPattern (indVal : InductiveVal) (ctor : Name) (vars : Array Ident) : TermElabM Term := do
  let ps ← (List.replicate indVal.numParams ()).toArray.mapM fun _ => `(_)
  `(@$(mkCIdent ctor):ident $ps:term* $vars:term*)

def encodeInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← binders indVal argNames [``Json.Encode]
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  let mut nnAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for ctor in indVal.ctors do
    let cf ← ctorFields ``Json.Encode indVal ctor
    let tag := Syntax.mkStrLit (tagName ctor)
    let vars ← cf.fields.mapM fun f => return mkIdent (← mkFreshUserName f)
    let pat ← ctorPattern indVal ctor vars
    let payload ← if cf.fields.isEmpty then `(none)
      else `(some (.obj $(← membersTerm cf.wires (vars.map (⟨·.raw⟩)))))
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => Json.encodeTag $tag $payload))
    nnAlts := nnAlts.push
      (← `(Lean.Parser.Term.matchAltExpr| | $pat => Json.encodeTag_ne_null $tag $payload))
  let encFn := auxDeclId declName `jsonEncode
  let encRef := auxRefId declName `jsonEncode
  let vis ← visibility declName
  let x := mkIdent `x
  return #[
    ← `(command| $[$vis:visibility]? def $encFn $bs:bracketedBinder* ($x : $ty) : Rfc8259.JsonValue :=
          match $x:ident with $alts:matchAlt*),
    ← `(command| instance $bs:bracketedBinder* : Json.Encode $ty := ⟨$encRef⟩),
    ← `(command| instance $bs:bracketedBinder* : Json.NeverNull $ty :=
          ⟨fun x => match x with $nnAlts:matchAlt*⟩)]

def decodeInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← binders indVal argNames [``Json.Decode]
  let params := argNames.map mkIdent
  let mut alts : Array Term := #[]
  for ctor in indVal.ctors do
    let cf ← ctorFields ``Json.Decode indVal ctor
    let tag := Syntax.mkStrLit (tagName ctor)
    let c ← `(@$(mkCIdent ctor):ident $params:ident*)
    alts := alts.push <| ← if cf.fields.isEmpty then `(Json.Alt.nullary $tag $c)
      else `(Json.Alt.fields $tag $(← readerTerm cf.wires c))
  let altsFn := auxDeclId declName `jsonAlts
  let altsRef := auxRefId declName `jsonAlts
  let vis ← visibility declName
  return #[
    ← `(command| $[$vis:visibility]? def $altsFn $bs:bracketedBinder* : List (Json.Alt $ty) := [$alts,*]),
    ← `(command| instance $bs:bracketedBinder* : Json.Decode $ty := ⟨Json.decodeTagged $altsRef⟩)]

def lawfulInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let declName := indVal.name
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← lawfulBinders indVal argNames
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for ctor in indVal.ctors do
    let cf ← ctorFields ``Json.LawfulCodec indVal ctor
    let vars ← cf.fields.mapM fun f => return mkIdent (← mkFreshUserName f)
    let pat ← ctorPattern indVal ctor vars
    let rhs ← if cf.fields.isEmpty then `(Json.decodeTagged_nullary rfl)
      else `(Json.decodeTagged_fields rfl $(← agreeTerm cf.wires (vars.map (⟨·.raw⟩))))
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs))
  let thmFn := auxDeclId declName `jsonDecodeEncode
  let thmRef := auxRefId declName `jsonDecodeEncode
  let vis ← visibility declName
  let x := mkIdent `x
  return #[
    ← `(command| $[$vis:visibility]? theorem $thmFn $bs:bracketedBinder* ($x : $ty) :
          Json.decode (Json.encode $x) = .ok $x := match $x:ident with $alts:matchAlt*),
    ← `(command| instance $bs:bracketedBinder* : Json.LawfulCodec $ty := ⟨$thmRef⟩)]

/-! ## Recursive, nested and mutual types

A type whose fields mention it — directly (`l r : Tree`), through `List`,
`Array` or `Option` (`kids : List Tree`, `best : Option Tree`, in any nesting of
the three), or through another type of its `mutual` block — gets a codec by
well-founded recursion (`Json.Recursive`): the encoder on `sizeOf` of the value,
the decoder on `sizeOf` of the `JsonValue`, and the round trip by
well-founded induction, from the laws of `Json.Recursive` arranged per field.
The wire form is the flat one's (`Json.Recursive`, coherence). -/

/-- How a field's type mentions the types being derived. -/
inductive Shape where
  /-- It does not: the field uses its type's own codec. -/
  | plain
  /-- It is the `i`-th type of the block, at the block's own parameters. -/
  | self (i : Nat)
  | list (s : Shape)
  | array (s : Shape)
  | option (s : Shape)
  deriving Inhabited

/-- The shape of a field type, or `none` when it mentions the block other
than through `List`, `Array`, `Option` (refused). -/
def shapeOf (mentions : Expr → Bool) (selfIdx : Expr → Option Nat) : Expr → Option Shape
  | .mdata _ e => shapeOf mentions selfIdx e
  | e =>
    if !mentions e then some .plain else
    match selfIdx e with
    | some i => some (.self i)
    | none =>
      match e with
      | .app (.const ``List _) s => (shapeOf mentions selfIdx s).map .list
      | .app (.const ``Array _) s => (shapeOf mentions selfIdx s).map .array
      | .app (.const ``Option _) s => (shapeOf mentions selfIdx s).map .option
      | _ => none

/-- `Option` directly under `Option`: `none` and `some none` would both be
`null`. -/
def Shape.optionOption : Shape → Bool
  | .option (.option _) => true
  | .option s | .list s | .array s => s.optionOption
  | _ => false

/-- Is this inductive type derived by the recursive path? -/
def isRecursive (indVal : InductiveVal) : Bool :=
  indVal.isRec || indVal.isNested || indVal.all.length > 1

/-- One constructor of a recursive type: its fields and their shapes. -/
structure RecCtor where
  ctor : Name
  fields : Array Name
  /-- The fields' member names (`fieldWireName`). -/
  wires : Array String
  shapes : Array Shape
  /-- The default term of each field marked `@[json_omit_default]`
  (`Json.Object`, "Omitted-default members"), or `none`. -/
  defaults : Array (Option Term)
  /-- The parameters an opted-in field's type mentions (`[DecidableEq]`). -/
  decEq : Array Nat
  deriving Inhabited

/-- The constructors of `indVal` with the shapes of their fields relative to
the block `group`, refusing what has no total codec. -/
def recCtors (cls : Name) (group : Array Name) (indVal : InductiveVal) : TermElabM (Array RecCtor) := do
  let name := privateToUserName indVal.name
  if isStructure (← getEnv) indVal.name then
    let flat := getStructureFieldsFlattened (← getEnv) indVal.name (includeSubobjectFields := false)
    let direct := getStructureFields (← getEnv) indVal.name
    if flat != direct then
      throwError "deriving {cls}: `{name}` is recursive and extends another structure; \
        a recursive structure's codec is derived from its own fields only. Write the \
        parent's fields in it, or the instances by hand."
  indVal.ctors.toArray.mapM fun ctor => do
    let cf ← ctorFields cls indVal ctor
    let ctorInfo ← getConstInfoCtor ctor
    forallTelescopeReducing ctorInfo.type fun xs _ => do
      let params := xs[:indVal.numParams].toArray
      let mentions (e : Expr) : Bool := (e.find? fun s => s.isConst && group.contains s.constName!).isSome
      let selfIdx (e : Expr) : Option Nat :=
        match e.getAppFn.constName? with
        | some c => if e.getAppArgs == params then group.idxOf? c else none
        | none => none
      let fs := xs[indVal.numParams:].toArray
      let mut shapes := #[]
      let mut defaults : Array (Option Term) := #[]
      let mut decEq : Array Nat := #[]
      for h : i in [:fs.size] do
        let ty ← instantiateMVars (← inferType fs[i])
        match shapeOf mentions selfIdx ty with
        | none =>
          throwError "deriving {cls}: field `{cf.fields[i]!}` of `{privateToUserName ctor}` contains \
            a type of its own `mutual` block other than as that type (at its own parameters) \
            under `List`, `Array` and `Option`:{indentExpr ty}\nA total codec is derived only \
            through those (formality-json's README, \"The honest wall\"). Write the instances by hand."
        | some s =>
          if s.optionOption then
            throwError "deriving {cls}: field `{cf.fields[i]!}` of `{privateToUserName ctor}` has \
              `Option` directly under `Option`, which has no lawful codec (`none` and `some none` \
              are both `null`):{indentExpr ty}"
          shapes := shapes.push s
        let (default?, ds) ← fieldDefault? cls indVal cf.fields[i]!
        for j in ds do
          unless decEq.contains j do decEq := decEq.push j
        defaults := defaults.push default?
      return { ctor, fields := cf.fields, wires := cf.wires, shapes, defaults, decEq }

/-- `Json.Rec.EncBelow` of a nested shape; `n` is the bound of the value being encoded. -/
def encTerm (encs : Array Ident) (n : Term) : Shape → TermElabM Term
  | .self i => `(fun c (_ : sizeOf c < $n) => $(encs[i]!) c)
  | .list s => do `(Json.Rec.EncBelow.list $(← encTerm encs n s))
  | .array s => do `(Json.Rec.EncBelow.array $(← encTerm encs n s))
  | .option s => do `(Json.Rec.EncBelow.optionValue $(← encTerm encs n s))
  | .plain => throwError "Json.Derive: a plain shape below a container (unreachable)"

/-- `Json.Rec.EncFieldBelow` of a field. -/
def encFieldTerm (encs : Array Ident) (n : Term) : Shape → TermElabM Term
  | .plain => `(Json.Rec.EncFieldBelow.plain)
  | .option s => do `(Json.Rec.EncBelow.option $(← encTerm encs n s))
  | s => do `(Json.Rec.EncBelow.required $(← encTerm encs n s))

/-- `Within n` of a field's shape: its bound, from its being smaller than `n`. -/
def withinTerm (n : Term) : Shape → TermElabM Term
  | .plain => `(Json.Rec.Within.plain (n := $n))
  | .self _ => `(Json.Rec.Within.self (n := $n))
  | .list s => do `(Json.Rec.Within.list $(← withinTerm n s))
  | .array s => do `(Json.Rec.Within.array $(← withinTerm n s))
  | .option s => do `(Json.Rec.Within.option $(← withinTerm n s))

/-- `Json.Rec.Below` of a nested shape. -/
def decTerm (recs : Array Ident) : Shape → TermElabM Term
  | .self i => pure recs[i]!
  | .list s => do `(Json.Rec.Below.list $(← decTerm recs s))
  | .array s => do `(Json.Rec.Below.array $(← decTerm recs s))
  | .option s => do `(Json.Rec.Below.optionValue $(← decTerm recs s))
  | .plain => throwError "Json.Derive: a plain shape below a container (unreachable)"

/-- `Json.Rec.FieldBelow` of a field. -/
def decFieldTerm (recs : Array Ident) : Shape → TermElabM Term
  | .plain => `(Json.Rec.FieldBelow.plain)
  | .option s => do `(Json.Rec.Below.option $(← decTerm recs s))
  | s => do `(Json.Rec.Below.required $(← decTerm recs s))

/-- The encoder of a field whose member is omitted at its default: the
*shape's value* encoder (`encTerm`, `Option` as `null` not absence), so that
the value decoded from an absent member is the one the encoder would elide. -/
def encFieldTermOmit (encs : Array Ident) (n d : Term) : Shape → TermElabM Term
  | .plain =>
    -- `P := fun _ => True`: a non-recursive field needs no bound.
    `(Json.Rec.EncFieldBelow.omitDefault (P := fun _ => True) (fun c _ => Json.encode c) $d)
  | .option s => do
    `(Json.Rec.EncFieldBelow.omitDefault (Json.Rec.EncBelow.optionValue $(← encTerm encs n s)) $d)
  | s => do `(Json.Rec.EncFieldBelow.omitDefault $(← encTerm encs n s) $d)

/-- The decoder of a field whose member is omitted at its default: absence is
the default, presence is the shape's value decoder. -/
def decFieldTermOmit (recs : Array Ident) (d : Term) : Shape → TermElabM Term
  | .plain => `(Json.Rec.FieldBelow.omitDefault (Json.Rec.Below.ofDecode) $d)
  | .option s => do `(Json.Rec.FieldBelow.omitDefault (Json.Rec.Below.optionValue $(← decTerm recs s)) $d)
  | s => do `(Json.Rec.FieldBelow.omitDefault $(← decTerm recs s) $d)

/-- `Json.Rec.NonNull` of a nested shape's encoder. -/
def nonNullTerm (nes : Array Ident) : Shape → TermElabM Term
  | .self i => `(Json.Rec.NonNull.self $(nes[i]!))
  | .list _ => `(Json.Rec.NonNull.list _)
  | .array _ => `(Json.Rec.NonNull.array _)
  | _ => throwError "Json.Derive: no NonNull for this shape (unreachable: refused by `recCtors`)"

/-- `Json.Rec.Lawful` of a nested shape, from the induction hypotheses `ihs`. -/
def lawTerm (ihs nes : Array Ident) : Shape → TermElabM Term
  | .self i => `(Json.Rec.Lawful.self $(ihs[i]!))
  | .list s => do `(Json.Rec.Lawful.list $(← lawTerm ihs nes s))
  | .array s => do `(Json.Rec.Lawful.array $(← lawTerm ihs nes s))
  | .option s => do `(Json.Rec.Lawful.optionValue $(← lawTerm ihs nes s) $(← nonNullTerm nes s))
  | .plain => throwError "Json.Derive: a plain shape below a container (unreachable)"

/-- `Json.Rec.LawfulF` of a field. -/
def lawFieldTerm (ihs nes : Array Ident) : Shape → TermElabM Term
  | .plain => `(Json.Rec.LawfulF.plain)
  | .option s => do `(Json.Rec.LawfulF.option $(← lawTerm ihs nes s) $(← nonNullTerm nes s))
  | s => do `(Json.Rec.LawfulF.required $(← lawTerm ihs nes s))

/-- `Json.Rec.LawfulF` of a field whose member is omitted at its default: the
shape's bounded law under `LawfulF.omitDefault`. A plain field is its type's own
`LawfulCodec` (`Lawful.codec`). -/
def lawFieldTermOmit (ihs nes : Array Ident) (d : Term) : Shape → TermElabM Term
  | .plain => `(Json.Rec.LawfulF.omitDefault (Json.Rec.Lawful.codec) $d)
  | s => do `(Json.Rec.LawfulF.omitDefault $(← lawTerm ihs nes s) $d)

/-- The block a recursive type belongs to: its types' `InductiveVal`s, in
declaration order. -/
def groupOf (indVal : InductiveVal) : MetaM (Array InductiveVal) :=
  indVal.all.toArray.mapM getConstInfoInduct

/-- A declaration of the block, or a `mutual` block of them. -/
def mutualCmd (cmds : Array Command) : TermElabM Command := do
  if h : cmds.size = 1 then return cmds[0]
  `(command| mutual $cmds* end)

def recEncoders (cls : Name) (group : Array InductiveVal) : TermElabM (Array Command) := do
  let names := group.map (·.name)
  let encs := names.map (auxRefId · `jsonEncode)
  let mut defs := #[]
  for indVal in group do
    let argNames ← mkInductArgNames indVal
    let ty ← mkInductiveApp indVal argNames
    let ctors ← recCtors cls names indVal
    let mut decEq : Array Nat := #[]
    for rc in ctors do
      for j in rc.decEq do
        unless decEq.contains j do decEq := decEq.push j
    let bs ← bindersWith indVal argNames [``Json.Encode] decEq
    let isStruct := isStructure (← getEnv) indVal.name
    let x := mkIdent `x
    let h := mkIdent (← mkFreshUserName `h)
    let n ← `(sizeOf $x)
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for rc in ctors do
      let vars ← rc.fields.mapM fun f => return mkIdent (← mkFreshUserName f)
      let pat ← ctorPattern indVal rc.ctor vars
      let spec := mkCIdent (rc.ctor ++ `sizeOf_spec)
      let mut ms ← `(([] : Json.Members))
      for i in [:rc.fields.size] do
        let fe ← match rc.defaults[i]! with
          | some d => encFieldTermOmit encs n d rc.shapes[i]!
          | none => encFieldTerm encs n rc.shapes[i]!
        let w ← withinTerm n rc.shapes[i]!
        let k := Syntax.mkStrLit rc.wires[i]!
        ms ← `($ms ++ Json.Rec.memberOfVal $k
          ($fe $(vars[i]!) ($w $(vars[i]!) (by subst $h:ident; simp only [$spec:ident]; omega))))
      let rhs ← if isStruct then `(Rfc8259.JsonValue.obj $ms)
        else if rc.fields.isEmpty then `(Json.encodeTag $(Syntax.mkStrLit (tagName rc.ctor)) none)
        else `(Json.encodeTag $(Syntax.mkStrLit (tagName rc.ctor)) (some (.obj $ms)))
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs))
    let vis ← visibility indVal.name
    defs := defs.push (← `(command|
      $[$vis:visibility]? def $(auxDeclId indVal.name `jsonEncode) $bs:bracketedBinder* ($x : $ty) :
          Rfc8259.JsonValue :=
        match $h:ident : $x:ident with $alts:matchAlt*
      termination_by sizeOf $x
      decreasing_by all_goals (subst_vars; assumption)))
  return defs

def recNeverNull (cls : Name) (group : Array InductiveVal) : TermElabM (Array Command) :=
  group.mapM fun indVal => do
    let argNames ← mkInductArgNames indVal
    let ty ← mkInductiveApp indVal argNames
    let bs ← bindersWith indVal argNames [``Json.Encode] (← decEqOf cls indVal)
    let enc := auxRefId indVal.name `jsonEncode
    let vis ← visibility indVal.name
    `(command| $[$vis:visibility]? theorem $(auxDeclId indVal.name `jsonEncode_ne_null) $bs:bracketedBinder*
        (x : $ty) : $enc x ≠ .null := by
      cases x <;> (rw [$enc:ident]; first | exact Json.encodeTag_ne_null _ _ | exact Json.obj_ne_null _))

def recEncodeInstances (cls : Name) (indVal : InductiveVal) : TermElabM (Array Command) := do
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← bindersWith indVal argNames [``Json.Encode] (← decEqOf cls indVal)
  return #[
    ← `(command| instance $bs:bracketedBinder* : Json.Encode $ty := ⟨$(auxRefId indVal.name `jsonEncode)⟩),
    ← `(command| instance $bs:bracketedBinder* : Json.NeverNull $ty :=
          ⟨$(auxRefId indVal.name `jsonEncode_ne_null)⟩)]

def recDecoders (cls : Name) (group : Array InductiveVal) : TermElabM (Array Command) := do
  let names := group.map (·.name)
  let mut readers := #[]
  let mut decs := #[]
  for indVal in group do
    let argNames ← mkInductArgNames indVal
    let ty ← mkInductiveApp indVal argNames
    let bs ← bindersWith indVal argNames [``Json.Decode] (← decEqOf cls indVal)
    let params := argNames.map mkIdent
    let isStruct := isStructure (← getEnv) indVal.name
    let b := mkIdent `P
    let recs ← names.mapM fun _ => return mkIdent (← mkFreshUserName `rec)
    let recBs ← (group.zip recs).mapM fun (iv, r) => do
      `(Lean.Parser.Term.bracketedBinderF| ($r : Json.Rec.Below $b $(← mkInductiveApp iv argNames)))
    let boundBs : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[
      ← `(Lean.Parser.Term.bracketedBinderF| {$b : Nat → Prop}),
      ← `(Lean.Parser.Term.bracketedBinderF| [Json.Rec.Down $b])]
    let ctors ← recCtors cls names indVal
    let readerOf (rc : RecCtor) : TermElabM Term := do
      let mut acc ← `(Json.Rec.RReader.pure (@$(mkCIdent rc.ctor):ident $params:ident*))
      for i in [:rc.fields.size] do
        let k := Syntax.mkStrLit rc.wires[i]!
        let df ← match rc.defaults[i]! with
          | some d => decFieldTermOmit recs d rc.shapes[i]!
          | none => decFieldTerm recs rc.shapes[i]!
        acc ← `(Json.Rec.RReader.ap $acc (Json.Rec.RReader.field $k $df))
      return acc
    let vis ← visibility indVal.name
    let readerFn := auxDeclId indVal.name `jsonReaderRec
    if isStruct then
      readers := readers.push (← `(command|
        $[$vis:visibility]? def $readerFn $bs:bracketedBinder* $boundBs:bracketedBinder* $recBs:bracketedBinder* :
            Json.Rec.RReader $b $ty := $(← readerOf ctors[0]!)))
    else
      let alts ← ctors.mapM fun rc => do
        let tag := Syntax.mkStrLit (tagName rc.ctor)
        if rc.fields.isEmpty then `(Json.Rec.AltLe.nullary $tag (@$(mkCIdent rc.ctor):ident $params:ident*))
        else `(Json.Rec.AltLe.fields $tag $(← readerOf rc))
      readers := readers.push (← `(command|
        $[$vis:visibility]? def $readerFn $bs:bracketedBinder* $boundBs:bracketedBinder* $recBs:bracketedBinder* :
            List (Json.Rec.AltLe $b $ty) := [$alts,*]))
    let v := mkIdent `v
    let recArgs ← names.mapM fun nm => `(fun w => $(auxRefId nm `jsonDecode) w.1)
    let readerRef := auxRefId indVal.name `jsonReaderRec
    let body ← if isStruct then
        `(Json.Rec.decodeObjectLe ($readerRef (P := (· < sizeOf $v)) $recArgs*) $v (fun _ h => h))
      else `(Json.Rec.decodeTaggedLe ($readerRef (P := (· < sizeOf $v)) $recArgs*) $v (fun _ h => h))
    decs := decs.push (← `(command|
      $[$vis:visibility]? def $(auxDeclId indVal.name `jsonDecode) $bs:bracketedBinder*
          ($v : Rfc8259.JsonValue) : Except Json.DecodeError $ty := $body
      termination_by sizeOf $v
      decreasing_by all_goals exact (‹Json.Rec.Sub _›).2))
  return readers.push (← mutualCmd decs)

def recDecodeInstance (cls : Name) (indVal : InductiveVal) : TermElabM (Array Command) := do
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← bindersWith indVal argNames [``Json.Decode] (← decEqOf cls indVal)
  return #[← `(command| instance $bs:bracketedBinder* : Json.Decode $ty :=
    ⟨$(auxRefId indVal.name `jsonDecode)⟩)]

/-- The `Json.Rec.AgreeLe` proof of one constructor's members. -/
def agreeLeTerm (ihs nes : Array Ident) (rc : RecCtor) (vars : Array Ident) : TermElabM Term := do
  let mut acc ← `(Json.Rec.AgreeLe.nil _)
  for i in [:rc.fields.size] do
    let k := Syntax.mkStrLit rc.wires[i]!
    let law ← match rc.defaults[i]! with
      | some d => lawFieldTermOmit ihs nes d rc.shapes[i]!
      | none => lawFieldTerm ihs nes rc.shapes[i]!
    acc ← `(Json.Rec.AgreeLe.seq $acc
      (Json.Rec.AgreeLe.field $k $law $(vars[i]!) _) (by decide))
  return acc

def recLawful (cls : Name) (group : Array InductiveVal) : TermElabM (Array Command) := do
  let names := group.map (·.name)
  let nes := names.map (auxRefId · `jsonEncode_ne_null)
  let mut thms := #[]
  for indVal in group do
    let argNames ← mkInductArgNames indVal
    let ty ← mkInductiveApp indVal argNames
    let bs ← lawfulBinders indVal argNames (← decEqOf cls indVal)
    let isStruct := isStructure (← getEnv) indVal.name
    let x := mkIdent `x
    let ihs ← names.mapM fun _ => return mkIdent (← mkFreshUserName `ih)
    let mut haves : Array (Ident × Term × Term) := #[]
    for hi : i in [:group.size] do
      let iv := group[i]
      let tyI ← mkInductiveApp iv argNames
      let encI := auxRefId iv.name `jsonEncode
      let decI := auxRefId iv.name `jsonDecode
      haves := haves.push (ihs[i]!,
        ← `(∀ c : $tyI, sizeOf c < sizeOf $x → $decI ($encI c) = .ok c),
        ← `(fun c _ => $(auxRefId iv.name `jsonDecodeEncode) c))
    let enc := auxRefId indVal.name `jsonEncode
    let dec := auxRefId indVal.name `jsonDecode
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for rc in ← recCtors cls names indVal do
      let vars ← rc.fields.mapM fun f => return mkIdent (← mkFreshUserName f)
      let pat ← ctorPattern indVal rc.ctor vars
      let rhs ← if isStruct then
          `(Json.Rec.decodeObjectLe_agree $(← agreeLeTerm ihs nes rc vars) (by rw [$enc:ident]) _)
        else if rc.fields.isEmpty then
          `(Json.Rec.decodeTaggedLe_nullary (by rw [$enc:ident]) _ rfl)
        else
          `(Json.Rec.decodeTaggedLe_fields (by rw [$enc:ident]) _ rfl $(← agreeLeTerm ihs nes rc vars))
      let pats : Array Term := #[pat] ++ ihs.map (⟨·.raw⟩)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $[$pats],* => $rhs))
    let vis ← visibility indVal.name
    let discrs ← (#[x] ++ ihs).mapM fun d => `(Lean.Parser.Term.matchDiscr| $d:term)
    let mut body ← `(match $[$discrs],* with $alts:matchAlt*)
    for (ih, t, v) in haves.reverse do
      body ← `(have $ih : $t := $v; $body)
    thms := thms.push (← `(command|
      $[$vis:visibility]? theorem $(auxDeclId indVal.name `jsonDecodeEncode) $bs:bracketedBinder*
          ($x : $ty) : $dec ($enc $x) = .ok $x := by
        rw [$dec:ident]
        exact $body
      termination_by sizeOf $x
      decreasing_by all_goals assumption))
  return #[← mutualCmd thms]

def recLawfulInstance (cls : Name) (indVal : InductiveVal) : TermElabM (Array Command) := do
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← lawfulBinders indVal argNames (← decEqOf cls indVal)
  return #[← `(command| instance $bs:bracketedBinder* : Json.LawfulCodec $ty :=
    ⟨$(auxRefId indVal.name `jsonDecodeEncode)⟩)]

/-- Derive `cls` for a recursive type `n`: the block's declarations (once per
block: a `mutual` block's types arrive together, and the first writes them for
all), then `n`'s instances. -/
def recursiveFor (marker : Name) (n : Name)
    (block : Array InductiveVal → TermElabM (Array Command))
    (inst : InductiveVal → TermElabM (Array Command)) : CommandElabM Unit := do
  let indVal ← getConstInfoInduct n
  let group ← liftTermElabM <| groupOf indVal
  let first := group[0]!.name
  let env ← getEnv
  let a := auxName first marker
  unless env.contains a || env.contains (mkPrivateName env a) do
    (← liftTermElabM <| block group).forM elabCommand
  (← liftTermElabM <| inst indVal).forM elabCommand

/-! ## The handlers -/

/-- What a class writes for a recursive type: the declarations of its block
(written once, recognised by `marker`), and one type's instances. -/
structure RecGen where
  marker : Name
  block : Array InductiveVal → TermElabM (Array Command)
  inst : InductiveVal → TermElabM (Array Command)

/-- Run `gen` for each declaration, structure or inductive; a recursive type
goes to `rec`. -/
def handler (cls : Name) (forStruct forInd : InductiveVal → TermElabM (Array Command))
    (rec : RecGen) (declNames : Array Name) : CommandElabM Bool := do
  unless ← declNames.allM (fun n => liftCoreM (isInductive n)) do return false
  for n in declNames do
    let indVal ← getConstInfoInduct n
    liftTermElabM <| checkSupported cls indVal
    if isRecursive indVal then
      recursiveFor rec.marker n rec.block rec.inst
    else
      let cmds ← liftTermElabM <|
        if isStructure (← getEnv) n then forStruct indVal else forInd indVal
      cmds.forM elabCommand
  return true

def encodeRec : RecGen where
  marker := `jsonEncode
  block group := do
    let es ← recEncoders ``Json.Encode group
    return #[← mutualCmd es] ++ (← recNeverNull ``Json.Encode group)
  inst := recEncodeInstances ``Json.Encode

def decodeRec : RecGen where
  marker := `jsonDecode
  block group := recDecoders ``Json.Decode group
  inst := recDecodeInstance ``Json.Decode

def lawfulRec : RecGen where
  marker := `jsonDecodeEncode
  block group := recLawful ``Json.LawfulCodec group
  inst := recLawfulInstance ``Json.LawfulCodec

/-- `deriving LawfulCodec` proves the derived codec, so it needs it. -/
def requireDerivedFor (cls n : Name) (aux : Name) (what why : String) : CommandElabM Unit := do
  let env ← getEnv
  let a := auxName n aux
  unless env.contains a || env.contains (mkPrivateName env a) do
    throwError "deriving {cls}: `{privateToUserName n}` has no derived {what} (`{a}`). \
      {why}; derive those first, in the same clause or before."

def requireDerived (n : Name) (aux : Name) (what : String) : CommandElabM Unit :=
  requireDerivedFor ``Json.LawfulCodec n aux what
    "`deriving LawfulCodec` proves the codec `deriving Encode, Decode` writes"

def lawfulHandler (declNames : Array Name) : CommandElabM Bool := do
  for n in declNames do
    if (← liftCoreM (isInductive n)) && isRecursive (← getConstInfoInduct n) then
      requireDerived n `jsonEncode "Encode"; requireDerived n `jsonDecode "Decode"
    else if isStructure (← getEnv) n then
      requireDerived n `jsonMembers "Encode"; requireDerived n `jsonReader "Decode"
    else
      requireDerived n `jsonEncode "Encode"; requireDerived n `jsonAlts "Decode"
  handler ``Json.LawfulCodec lawfulStructure lawfulInductive lawfulRec declNames

/-! ## `deriving EncodeDepth`: the type's nesting bound, computed

`deriving Json.EncodeDepth` writes `instance : Json.EncodeDepth T D` where the
bound D is a term built from the fields: for a structure `max (… (max 0 B₁) …) Bₙ + 1`,
`Bᵢ = Json.fieldDepthOf (fun x : T => x.fᵢ)` — the bound of the i-th field's
member codec, found by instance search on the projection's type, so the
handler never writes a type. For a tagged inductive, `max` over the
constructors of `1` (a bare tag) or the members' bound `+ 2` (`{"C": {…}}`),
a constructor field's bound being `Json.argDepthOf (fun a => fun … => C … a …)`.
The proof is the members' chain `Json.depthMembers_append` /
`Json.depthMembers_memberOf`, the same order as the encoder's `memberOf`
chain, so it is checked by unfolding the derived encoder and nothing else.

A parameter `α` gets `{dα : Nat} [Json.EncodeDepth α dα]`: `Box α` is
`Json.EncodeDepth (Box α) (max 0 dα + 1)`.

**Refused: a recursive type.** Its depth grows with the value; there is no
bound to write. The refusal names the honest path (`Rfc8259.JsonValue.Bounded.check?`). -/

/-- The binders of a depth instance: the parameters implicit, `[Json.Encode α]`
for each, and `{dα : Nat} [Json.EncodeDepth α dα]` for each type parameter. -/
def depthBinders (indVal : InductiveVal) (argNames : Array Name) :
    TermElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let mut bs ← binders indVal argNames [``Json.Encode]
  let isType ← forallBoundedTelescope indVal.type indVal.numParams fun xs _ =>
    xs.mapM fun x => return (← whnf (← inferType x)).isSort
  for h : i in [:argNames.size] do
    if isType[i]?.getD false then
      let a := mkIdent argNames[i]
      let d := mkIdent (argNames[i].appendAfter "_depth")
      bs := bs.push ⟨(← `(Lean.Parser.Term.bracketedBinderF| {$d : Nat})).raw⟩
      bs := bs.push ⟨(← `(Lean.Parser.Term.bracketedBinderF| [Json.EncodeDepth $a $d])).raw⟩
  return bs

/-- The members' bound `max (… (max 0 B₁) …) Bₙ` and its proof, over the bound
terms `bounds` and the member values `vals`. -/
def membersDepth (wires : Array String) (bounds vals : Array Term) : TermElabM (Term × Term) := do
  let mut b ← `(0)
  let mut p ← `(Json.depthMembers_nil)
  for h : i in [:wires.size] do
    let k := Syntax.mkStrLit wires[i]
    b ← `(max $b $(bounds[i]!))
    p ← `(Json.depthMembers_append $p (Json.depthMembers_memberOf $k $(vals[i]!)))
  return (b, p)

def depthStructure (indVal : InductiveVal) : TermElabM (Array Command) := do
  let (fields, wires) ← structWires ``Json.EncodeDepth indVal
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  -- `jsonMembers` takes `[DecidableEq]` for an omitted-default field's type
  -- parameters, so this instance takes them too.
  let bs := (← depthBinders indVal argNames) ++ (← decEqBinders indVal argNames (← decEqOf ``Json.EncodeDepth indVal))
  let x := mkIdent `x
  let bounds ← fields.mapM fun f => `(Json.fieldDepthOf (fun ($x : $ty) => $x.$(mkIdent f):ident))
  let vals := fields.map fun f => (Unhygienic.run `($x.$(mkIdent f):ident))
  let (bound, proof) ← membersDepth wires bounds vals
  let membersRef := auxRefId indVal.name `jsonMembers
  return #[← `(command| instance $bs:bracketedBinder* : Json.EncodeDepth $ty ($bound + 1) :=
    Json.EncodeDepth.ofMembers $membersRef (fun _ => rfl) (fun $x => $proof))]

def depthInductive (indVal : InductiveVal) : TermElabM (Array Command) := do
  let argNames ← mkInductArgNames indVal
  let ty ← mkInductiveApp indVal argNames
  let bs ← depthBinders indVal argNames
  -- Per constructor: its bound and the proof for one of its values.
  let mut ctorBounds : Array Term := #[]
  let mut alts : Array (Term × Array Ident × Term) := #[]
  for ctor in indVal.ctors do
    let cf ← ctorFields ``Json.EncodeDepth indVal ctor
    let tag := Syntax.mkStrLit (tagName ctor)
    let vars ← cf.fields.mapM fun f => return mkIdent (← mkFreshUserName f)
    let pat ← ctorPattern indVal ctor vars
    if cf.fields.isEmpty then
      ctorBounds := ctorBounds.push (← `(1))
      alts := alts.push (pat, vars, ← `(Json.depth_encodeTag_none $tag))
    else
      let ps ← (List.replicate indVal.numParams ()).toArray.mapM fun _ => `(_)
      let app ← `(@$(mkCIdent ctor):ident $ps:term* $vars:ident*)
      let fieldBounds ← (List.range vars.size).toArray.mapM fun j => do
        let others := (vars.toList.eraseIdx j).toArray
        let inner ← if others.isEmpty then pure app else `(fun $others:ident* => $app)
        `(Json.argDepthOf (fun $(vars[j]!):ident => $inner))
      let (mb, mp) ← membersDepth cf.wires fieldBounds (vars.map (⟨·.raw⟩))
      ctorBounds := ctorBounds.push (← `($mb + 2))
      alts := alts.push (pat, vars, ← `(Json.depth_encodeTag_obj $tag $mp))
  -- The type's bound: `max (… (max 0 D₁) …) Dₙ`; constructor `i` steps in
  -- with `le_max_of_le_right`, then out past each later one.
  let mut bound ← `(0)
  for b in ctorBounds do bound ← `(max $bound $b)
  let n := ctorBounds.size
  let mut matchAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for i in [:n] do
    let (pat, _, p) := alts[i]!
    let mut q ← `(Json.le_max_of_le_right $p)
    for _ in [i + 1:n] do q ← `(Json.le_max_of_le_left $q)
    matchAlts := matchAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $q))
  let x := mkIdent `x
  return #[← `(command| instance $bs:bracketedBinder* : Json.EncodeDepth $ty $bound :=
    ⟨fun $x => match $x:ident with $matchAlts:matchAlt*⟩)]

/-- A recursive type has no static bound: refused, with the path that exists. -/
def depthRec : RecGen where
  marker := `jsonDepth
  block group := do
    throwError "deriving Json.EncodeDepth: `{privateToUserName group[0]!.name}` is recursive, so \
      its JSON nests as deep as the value does and no type-level bound exists. Hold the encoded \
      value as `Rfc8259.JsonValue.Bounded d` from `Bounded.check? d (Json.encode v)` — the one \
      run-time check, whose refusal the caller answers — or bound the recursion in the type."
  inst _ := return #[]

def depthWhy : String :=
  "`deriving EncodeDepth` bounds the encoder `deriving Encode` writes"

def depthHandler (declNames : Array Name) : CommandElabM Bool := do
  for n in declNames do
    if (← liftCoreM (isInductive n)) && isRecursive (← getConstInfoInduct n) then
      pure ()
    else if isStructure (← getEnv) n then
      requireDerivedFor ``Json.EncodeDepth n `jsonMembers "Encode" depthWhy
    else
      requireDerivedFor ``Json.EncodeDepth n `jsonEncode "Encode" depthWhy
  handler ``Json.EncodeDepth depthStructure depthInductive depthRec declNames

initialize
  registerDerivingHandler ``Json.Encode (handler ``Json.Encode encodeStructure encodeInductive encodeRec)
  registerDerivingHandler ``Json.Decode (handler ``Json.Decode decodeStructure decodeInductive decodeRec)
  registerDerivingHandler ``Json.LawfulCodec lawfulHandler
  registerDerivingHandler ``Json.EncodeDepth depthHandler

end Json.Derive
