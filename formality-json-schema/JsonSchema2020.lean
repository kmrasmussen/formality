-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Keywords
public import JsonSchema2020.Validate
public import JsonSchema2020.Semantics
public import JsonSchema2020.Refusal
public import JsonSchema2020.Emit
public import JsonSchema2020.Opened
public import JsonSchema2020.Vocabulary
public import JsonSchema2020.Read
public import JsonSchema2020.ReadTheory
public import JsonSchema2020.Soundness
public import JsonSchema2020.Completeness
public import JsonSchema2020.Bridge
public import JsonSchema2020.Conforms
public import JsonSchema2020.Derive
-- formality-json at run time: a type deriving `HasSchema` derives its codec too.
public import Json
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The run-time umbrella: the schema, the validator, the emitter, the proofs,
-- the codec bridge and the (meta-only) deriving handler. No `Lean*` module at
-- run time; `JsonSchema2020.All` adds the audits.
#lean_free_at_runtime
