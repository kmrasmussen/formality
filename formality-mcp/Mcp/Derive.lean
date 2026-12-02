-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The handlers behind `deriving Json.Encode, Json.Decode, Json.LawfulCodec,
-- Json.Schema.HasSchema, Json.Schema.Conforms`, registered by these two modules'
-- `initialize`s, and the run-time modules the code they write names. Lean records
-- no use of a deriving handler's module, hence `shake: keep`.
public import Json.Derive -- shake: keep (the codec handlers, and the run-time modules their code names)
public import JsonSchema2020.Derive -- shake: keep (the schema handlers, and the run-time modules their code names)
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

#lean_free_at_runtime

/-!
# `Mcp.Derive` — the neutral deriving handlers

MCP's message types derive the stack's **neutral** codec and schema classes —
formality-json's `Json.Encode`/`Json.Decode`/`Json.LawfulCodec` and
formality-json-schema's `Json.Schema.HasSchema`/`Json.Schema.Conforms` — and
nothing of a web framework. A framework that wants its own wire
class over them (Ndugueo's `ApiType`, whose low-priority instance needs exactly
`Encode`, `Decode` and `HasSchema`) supplies it at its own binding; the types
here are `ApiType`s there without having said so.

That is exactly what `deriving Ndugueo.ApiType` expanded to
(`Ndugueo.Deriving.mkApiTypeInstances`), so the schema, the codec and the two
proofs are the same five instances the wire has always carried.

FRAMEWORK GAP: the five names are written at every site because the bundle
that would say them once (`Json.Wire`?) does not exist below Ndugueo.
`Ndugueo.ApiType` is that bundle plus two web-only fields. Proposed: the
bundle and its handler in formality-json-schema, `Ndugueo.ApiType extends` it.
-/
