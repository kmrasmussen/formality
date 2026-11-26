-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- The `@[csimp]` that compiles `JsonValue.print?` to its fast twin must be in
-- scope where `jsonText` is compiled — here.
import Rfc8259.ValueFastEq
-- `print?_isSome_of_depth_le`: the printer succeeds at a value's own depth.
import Rfc8259.ValueRoundTrip
-- `parse_print?`: the printer's text reads back (`jsonText_parsed`).
import Rfc8259.Depth
public import Rfc8259.Value
-- This package's own proofs see its own implementation (an importer sees a
-- body only where it is interface): the sibling bodies these proofs unfold
-- or evaluate.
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

**There is no substitute in the definition to fall back to.** The `none`
branch of `print` takes `print?`'s text, with the depth theorem as the
`Option.get` proof, so no literal appears there that a value's text could be
replaced with — the string `jsonText` returns is always one `print?` produced
(`jsonText_print?`), it parses back to the value (`jsonText_parsed`), and it
is `null` exactly when the value is (`jsonText_eq_null_iff`). The last is the
rule the schema emitter's depth defect violated: it printed a *deep*
document as `null`, which reads back as the null value.

**Moved here from a web framework** (2026-11-12), unchanged, so its bytes
are the same by construction. It was in the framework only because the
framework was its first writer; any package that prints a value for a peer
wants it without a web framework.

No `Lean*` module is imported here at any phase.
-/

namespace Rfc8259
open Parse

/-- **The compact text of a JSON value**, total: the printer's text, at the
default depth when the value fits in it and at its own depth when it does not.
The second branch takes the printer's text with the depth theorem as its
proof and holds no fallback string: a value's text is never substituted. -/
def jsonText (v : JsonValue) : String :=
  match JsonValue.print v with
  | some s => s
  | none =>
    -- `print? (depth v) v` succeeds (`print?_isSome_of_depth_le`), so this
    -- `get` is the printer's text — the branch has no text of its own.
    (JsonValue.print? (JsonValue.depth v) v).get
      (JsonValue.print?_isSome_of_depth_le (JsonValue.depth v) v (Nat.le_refl _))

/-- Whenever the printer writes `v`, `jsonText` is that text. -/
theorem jsonText_eq_print {v : JsonValue} {s : String} (h : JsonValue.print v = some s) :
    jsonText v = s := by
  simp [jsonText, h]

/-- **`jsonText` is the printer's text**: at the value's own depth, or at the
default depth when the value fits in it — never a substitute. -/
theorem jsonText_print? (v : JsonValue) :
    JsonValue.print? (JsonValue.depth v) v = some (jsonText v) ∨ JsonValue.print v = some (jsonText v) := by
  cases h : JsonValue.print v with
  | some s =>
    exact Or.inr (by rw [jsonText_eq_print h])
  | none =>
    refine Or.inl ?_
    rw [show jsonText v = (JsonValue.print? (JsonValue.depth v) v).get
          (JsonValue.print?_isSome_of_depth_le (JsonValue.depth v) v (Nat.le_refl _)) by
      unfold jsonText; rw [h]]
    exact Option.eq_some_of_isSome _

/-- **`jsonText` reads back as the value.** The text is a JSON text of exactly
`v`, at a depth `v` fits in — which is what a substitute would break: the old
fallback `"null"` parses to the null value, not to the document it stood in
for. -/
theorem jsonText_parsed (v : JsonValue) :
    ∃ d, JsonValue.depth v ≤ d ∧ JsonValue.parse (jsonText v) d = .ok v := by
  rcases jsonText_print? v with h | h
  · exact ⟨_, Nat.le_refl _, JsonValue.parse_print? h⟩
  · exact ⟨defaultMaxDepth, JsonValue.parse_depth_le (JsonValue.parse_print? h),
      JsonValue.parse_print? h⟩

/-- **`jsonText` writes `null` exactly for the null value.** A printed text is
`"null"` only when the value is `.null`: every other value's text begins with
`true`/`false`/a quote/a digit/a minus sign/a bracket/a brace
(`print?_head?`). This is the fact a substituting printer violates — it writes
`"null"` for a value that is not null, and the text then reads back as the
wrong value. -/
theorem jsonText_eq_null_iff (v : JsonValue) : jsonText v = "null" ↔ v = .null := by
  constructor
  · intro h
    obtain ⟨d, hd, hp⟩ := jsonText_parsed v
    have hpos : 1 ≤ JsonValue.depth v := by cases v <;> simp [JsonValue.depth] <;> omega
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [h] at hp
    rw [JsonValue.parse_print? (JsonValue.print?_null e)] at hp
    exact (Except.ok.inj hp).symm
  · intro h
    rw [h]
    exact jsonText_eq_print (JsonValue.print?_null 511)

end Rfc8259
