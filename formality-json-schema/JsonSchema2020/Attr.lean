-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.EnvExtension
import Lean.Attributes

public section

/-!
# `@[open_world]` — an object schema that admits members it does not model

```lean
@[open_world]
structure ChatRequest where
  model : String
  messages : List Message
  deriving Json.Encode, Json.Schema.HasSchema, Json.Schema.Conforms
```

The derived schema is `Schema.openObject`: `additionalProperties: true`, the
modelled members still typed and the non-`Option` ones still required. Closed
is the default, because a closed schema catches a misspelt member. Ndugueo's
attribute of the same name and meaning (`Ndugueo.Attr`), moved here; FP-vbepsh2c
deletes Ndugueo's when it switches (two registrations of one attribute name
refuse to load together, loudly).

**Compile time only.** The attribute is read by the deriving handler, never by
running code, so every importer imports this module `meta`
(`JsonSchema2020.Derive`); a plain import would put `Lean.Attributes` in an
executable's run-time closure. It is its own module because an `initialize`
that registers an extension must be elaborated before the code that reads it.
-/

open Lean

namespace Json.Schema

/-- The types marked `@[open_world]`. -/
initialize openWorldExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es =>
      es.foldl (fun s arr => arr.foldl (fun s n => s.insert n) s) {}
  }

initialize registerBuiltinAttribute {
  name := `open_world
  descr := "the JSON Schema derived for this structure accepts members it does not \
            model (additionalProperties: true). Closed is the default."
  add := fun decl _stx _kind => do
    modifyEnv fun env => openWorldExt.addEntry env decl
}

/-- Was this type marked `@[open_world]`? -/
def isOpenWorld {m : Type → Type} [Monad m] [MonadEnv m] (n : Name) : m Bool := do
  return openWorldExt.getState (← getEnv) |>.contains n

end Json.Schema
