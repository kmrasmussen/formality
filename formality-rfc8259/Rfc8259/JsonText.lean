-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The `@[csimp]` that compiles `JsonValue.print?` to its fast twin must be in
-- scope where `jsonText` is compiled — here.
import Rfc8259.ValueFastEq
-- `print?_isSome_of_depth_le`: the printer succeeds at a value's own depth.
import Rfc8259.ValueRoundTrip
public import Rfc8259.Value
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.ContainerRT
import all Rfc8259.Lexical
import all Rfc8259.Number
import all Rfc8259.RoundTrip
import all Rfc8259.StringRT
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq
import all Rfc8259.ValueRoundTrip

public section

/-!
# `jsonText` — the compact text of a JSON value, at any depth

`JsonValue.print` declines (`none`) a value nested deeper than the parser's
bound (`defaultMaxDepth`, 512): such a text would be refused by our own
reader, so the printer does not offer it. A writer that is never read back by
us — a response body, a log line, a hash key — still has to write something,
and `printD`'s fallback (`"null"`) would write a text that says something
else. `jsonText` writes such a value at its own depth instead
(`print? (depth v) v`, which succeeds: `print?_isSome_of_depth_le`), so it is
total and never substitutes.

**Moved here from Ndugueo** (`Ndugueo/JsonText.lean`, FP-c86c59zs,
2026-11-12), unchanged, so its bytes are the same by construction. Ndugueo
re-exported it as `Ndugueo.jsonText` until FP-5rptb5z3, which moved every
caller here by name and deleted the alias. It was in
the web framework only because the framework was its first writer; formality-mcp
reached into Ndugueo for it, and any package that prints a value for a peer
wants it without a web framework.

No `Lean*` module is imported here at any phase.
-/

namespace Rfc8259
open Parse

/-- **The compact text of a JSON value**, total: the printer's text, at the
default depth when the value fits in it and at its own depth when it does not. -/
def jsonText (v : JsonValue) : String :=
  match JsonValue.print v with
  | some s => s
  | none => (JsonValue.print? (JsonValue.depth v) v).getD "null"

/-- Whenever the printer writes `v`, `jsonText` is that text. -/
theorem jsonText_eq_print {v : JsonValue} {s : String} (h : JsonValue.print v = some s) :
    jsonText v = s := by
  simp [jsonText, h]

/-- **`jsonText` never falls back to `null`**: it is the printer's text at the
value's own depth. -/
theorem jsonText_print? (v : JsonValue) :
    JsonValue.print? (JsonValue.depth v) v = some (jsonText v) ∨ JsonValue.print v = some (jsonText v) := by
  unfold jsonText
  cases h : JsonValue.print v with
  | some s => exact Or.inr rfl
  | none =>
    left
    have hs := JsonValue.print?_isSome_of_depth_le (JsonValue.depth v) v (Nat.le_refl _)
    cases h' : JsonValue.print? (JsonValue.depth v) v with
    | none => rw [h'] at hs; cases hs
    | some s => rfl

end Rfc8259
