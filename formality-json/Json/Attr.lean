-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.EnvExtension
import Lean.Attributes
import Lean.Structure

public section

/-!
# `@[json_snake_case]` — a type's member names on the wire, in snake_case

```lean
@[json_snake_case]
structure ResponseMessage where
  toolCalls : Option (List ToolCall)      -- on the wire: "tool_calls"
  finishReason : String                   -- on the wire: "finish_reason"
  deriving Json.Encode, Json.Decode, Json.LawfulCodec,
    Json.Schema.HasSchema, Json.Schema.Conforms
```

Lean field names are camelCase; most JSON wire formats are snake_case. Without
a renaming, a type is written with wire-shaped field names (`tool_calls : List ToolCall`) — or
the typed layer is abandoned. The attribute lives with the codecs because the
wire name is the *codec's* fact, and a renaming that the encoder, the decoder
and the schema did not all read from one place is a worse defect than the one
it fixes (a snake_case encoder paired with a camelCase decoder).

**One place reads it**: `Json.Derive.fieldWireName`. Every derived encoder,
decoder, round-trip proof (formality-json) and schema and conformance proof
(formality-json-schema) takes a field's member name from there, so the five
cannot disagree. Two fields that map to one wire name (`fooBar : Nat` and
`foo_bar : Nat`, both `"foo_bar"`)
are refused by the handler, naming both — the derived proof's side conditions
would refuse them too, less legibly.

**What is renamed:** every *field* of the type — a structure's fields, and the
named fields of an inductive type's constructors. Constructor *tags* are not
(they are Lean's `ToJson` convention, a constructor's own name).

**Compile time only.** The attribute is read by the deriving handlers, never by
running code; every importer imports this module `meta` (`Json.Derive`). It is
its own module because an `initialize` that registers an extension must be
elaborated before the code that reads it.
-/

open Lean

namespace Json

/-- The types marked `@[json_snake_case]`. -/
initialize snakeCaseExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es =>
      es.foldl (fun s arr => arr.foldl (fun s n => s.insert n) s) {}
  }

initialize registerBuiltinAttribute {
  name := `json_snake_case
  descr := "the JSON codecs and schema derived for this type name its fields in snake_case \
            (`toolCalls` is the member \"tool_calls\")"
  add := fun decl _stx _kind => do
    modifyEnv fun env => snakeCaseExt.addEntry env decl
}

/-- Was this type marked `@[json_snake_case]`? -/
def isSnakeCase {m : Type → Type} [Monad m] [MonadEnv m] (n : Name) : m Bool := do
  return snakeCaseExt.getState (← getEnv) |>.contains n

/-- `"toolCalls"` → `"tool_calls"`. An upper-case letter starts a new word (and is
lowered); digits attach to the preceding run, so `"topP"` → `"top_p"` and
`"maxTokens2"` → `"max_tokens2"`. -/
def toSnakeCase (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    if c.isUpper && !acc.isEmpty then acc ++ "_" ++ c.toLower.toString
    else acc ++ c.toLower.toString

-- The docstring's three examples, as checks.
#guard toSnakeCase "toolCalls" == "tool_calls"
#guard toSnakeCase "topP" == "top_p"
#guard toSnakeCase "maxTokens2" == "max_tokens2"

/-! ## `@[json_omit_default]` — a field whose default is left off the wire

```lean
structure Config where
  name : String
  retries : Nat := 3

attribute [json_omit_default] Config.retries

deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Config
```

Lean allows no attributes on structure *fields*, so the attribute goes on the
field's **projection** (`Config.retries`), and it must come before the codec is
derived (`deriving instance`, not a `deriving` clause in the `structure`
command, whose handlers run before a command-level attribute is applied).

**The default is the field's own**, the value its `:=` declares — not a second
term written in the attribute, which could disagree with it. The attribute
therefore takes no argument, is global (the wire form is a fact about the type,
which every importer's codec derives from), and checks where it is applied that
the field has a default and that the default does not depend on another field;
the derive handler (`Json.Derive.structMembers`) reads the same declaration. -/

/-- The structure field projections marked `@[json_omit_default]`. -/
initialize omitDefaultExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es =>
      es.foldl (fun s arr => arr.foldl (fun s n => s.insert n) s) {}
  }

/-- Was this field's projection marked `@[json_omit_default]`? -/
def isOmitDefault {m : Type → Type} [Monad m] [MonadEnv m] (proj : Name) : m Bool := do
  return omitDefaultExt.getState (← getEnv) |>.contains proj

/-- The first `n` binders of `e` — `forallE` or `lam` — bodies only (a
dependence test, not a type). -/
private def peelBinders (e : Expr) : Nat → Expr
  | 0 => e
  | n + 1 =>
    match e with
    | .forallE _ _ b _ => peelBinders b n
    | .lam _ _ b _ => peelBinders b n
    | _ => e

/-- Does the default declaration `d` abstract over a field? Lean's structure
elaborator builds the value behind an identity-function marker and wraps a
lambda around it per *field the value depends on*, so after the `numParams`
parameter lambdas a remaining lambda is such an abstraction — the default is a
function of another field, not a value of the field's type. (The default's own
value, if it is a function, sits *inside* the marker, not at the head.) -/
private def dependsOnField (env : Environment) (d : Name) (numParams : Nat) : Bool :=
  match env.find? d with
  | some (.defnInfo v) => (peelBinders v.value numParams).isLambda
  | _ => true

/-- The structure and field a projection names, or why it cannot carry
`@[json_omit_default]`. Checked where the attribute is applied, so a mistake is
reported there and not deep inside a later `deriving`. -/
def omitDefaultTarget? (env : Environment) (decl : Name) : Except String (Name × Name) := do
  let info ←
    match env.getProjectionFnInfo? decl with
    | some i => pure i
    | none =>
      throw s!"`{decl}` is not a structure field's projection. Lean allows no attributes \
on structure fields, so `@[json_omit_default]` is applied to the field's projection, after \
the structure and before the codec is derived:\n  attribute [json_omit_default] Config.retries\n  \
deriving instance Json.Encode for Config"
  let induct ←
    match env.find? info.ctorName with
    | some (.ctorInfo c) => pure c.induct
    | _ => throw s!"`{decl}`: its constructor `{info.ctorName}` is not in the environment"
  let fields := getStructureFields env induct
  let field ←
    match fields[info.i]? with
    | some f => pure f
    | none => throw s!"`{decl}`: not field #{info.i + 1} of `{induct}`"
  let some d := getEffectiveDefaultFnForField? env induct field
    | throw s!"`{decl}`: field `{field}` of `{privateToUserName induct}` has no default \
value. `@[json_omit_default]` omits the member when it equals the field's declared default, so \
the field needs one (`{field} : … := …`)."
  if dependsOnField env d info.numParams then
    throw s!"`{decl}`: the default value of `{field}` depends on another field \
(`{privateToUserName induct}.{field} := … {field} …`). An omitted-default member must be a value \
of the field's type, so that absence can be read as it without the other fields; write the \
default as a closed term."
  return (induct, field)

initialize registerBuiltinAttribute {
  name := `json_omit_default
  descr := "the derived JSON codec omits this field's member when its value equals the \
field's declared default, and reads absence as that default"
  add := fun decl stx kind => do
    if kind != .global then
      throwError "@[json_omit_default] is global: the field's wire form is a fact about the \
type, which every importer's codec derives from. Remove `local`/`scoped`."
    if let some args := stx.getArgs[1]? then
      unless args.getArgs.isEmpty do
        throwError "@[json_omit_default] takes no argument: the default is the field's own \
(`x : Nat := 3`), so there is no second copy of it that could disagree."
    let env ← getEnv
    match omitDefaultTarget? env decl with
    | .ok _ => modifyEnv fun env => omitDefaultExt.addEntry env decl
    | .error msg => throwError "{msg}"
}

end Json
