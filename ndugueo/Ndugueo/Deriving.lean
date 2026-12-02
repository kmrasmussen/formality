-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Deriving.Basic
public import Ndugueo.Route -- shake: keep (every `deriving ApiType` site needs the class)
-- The handlers `mkApiTypeInstances` elaborates (`deriving instance Json.Encode, …,
-- Json.Schema.Conforms`), registered by these two modules' `initialize`s, and the
-- run-time modules the code they write names (`Json.Tagged`, `Json.Recursive`,
-- `JsonSchema2020.Conforms`: their public imports). Stated here, where `deriving`
-- is used, rather than inherited through `Ndugueo.Route`'s re-export of the whole
-- `JsonSchema2020` aggregator, which every route module paid for.
-- Lean records no use of a deriving handler's module, hence `shake: keep`.
public import Json.Derive -- shake: keep (the codec handlers, and the run-time modules their code names)
public import JsonSchema2020.Derive -- shake: keep (the schema handlers, and the run-time modules their code names)
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The handler runs at elaboration time: the whole file is meta, and its one
-- `Lean*` import is `meta`. What it writes names only formality-json's and
-- formality-json-schema's run-time modules.
#lean_free_at_runtime

public meta section

/-!
# `deriving ApiType`

```lean
@[json_snake_case]          -- formality-json: member names in snake_case
@[open_world]               -- formality-json-schema: additionalProperties: true
structure ChatRequest where
  model : String
  maxTokens : Option Nat
  deriving ApiType
```

is exactly

```lean
deriving instance Json.Encode, Json.Decode, Json.LawfulCodec,
  Json.Schema.HasSchema, Json.Schema.Conforms for ChatRequest
```

and the type is an `ApiType` by the low-priority instance (`Ndugueo.Route`).
Five instances, three of them data and two of them proofs: the codec's round
trip (`LawfulCodec`) and the schema's truth about the encoder (`Conforms`), which
`Route.outConforms` requires of every output.

## What this handler used to be, and where each part went

Until, `deriving ApiType` called Lean's `FromJson` deriver,
post-processed Lean's `ToJson` with `omitNones`, wrote `@[json_snake_case]`
codecs field by field, and derived the schema with a JSON-Schema deriving
fork's handler, corrected in four places. Each
correction is now a rule of the layer that owns it, stated once:

| was here | now |
|---|---|
| `Option` fields not `required` (`isOptionType`, a `whnf` of the field type) | the member codec's class value (`Json.Schema.Field.required`), so schema and encoder decide it in one place |
| `none` absent, not `null` (`omitNones`) | formality-json's member codec (`memberOf_none`) |
| absent or `null` reads `none` (`optFieldFromJson?`) | `decodeField_option_null` |
| `@[json_snake_case]`: three generators sharing `wireName` | formality-json's `Json.Derive.fieldWireName`, read by all five handlers |
| `@[open_world]` as a marker in `description` | the schema's `additionalProperties` (formality-json-schema's attribute, same name) |

Every `Lean.Json` and `Lean.ToJson` is gone from what the handler writes, so a
module that says `deriving ApiType` adds nothing of `Lean` to its executable.

## What it refuses

What the five handlers refuse — recursive types for the schema (formality-json
derives their codecs; a schema needs `$ref`),
unnamed and dependent constructor fields, two fields on one wire name — each
with the handler's own message. And a type whose field has no lawful codec (a
`JsonValue` field: its decoder refuses repeated names its encoder writes; an
`Option (Option α)`) fails at `Json.LawfulCodec` with Lean's "failed to
synthesize": such a type is not an `ApiType` by `deriving`, and says which
classes it has instead (`deriving Json.Encode, Json.Decode,
Json.Schema.HasSchema, Json.Schema.Conforms`).
-/

open Lean Elab Command

namespace Ndugueo

/-- **`deriving ApiType`**: the stack's codec and schema, with their proofs. -/
def mkApiTypeInstances (declNames : Array Name) : CommandElabM Bool := do
  let ids := declNames.map mkIdent
  elabCommand (← `(command|
    deriving instance Json.Encode, Json.Decode, Json.LawfulCodec,
      Json.Schema.HasSchema, Json.Schema.Conforms for $ids,*))
  return true

initialize
  registerDerivingHandler ``ApiType mkApiTypeInstances

end Ndugueo
