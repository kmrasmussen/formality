-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.EnvExtension
import Lean.Attributes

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

end Json
