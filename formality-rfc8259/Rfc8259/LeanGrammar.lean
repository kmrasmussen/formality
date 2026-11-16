-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc8259.Sound
import Rfc8259.Generator
import Rfc8259.LeanBridge

/-!
# The `Lean.Json` view's grammar theorems, derived

`Complete.lean` and `Sound.lean` prove RFC 8259 §9 for the stack's parser,
`JsonValue.parse`, and import no `Lean*` module. The `Lean.Json`-valued parser
every unmigrated caller still runs (`Rfc8259.parse`, `LeanJson.lean`) is that
parser followed by `JsonValue.toLean` (`JsonValue.toLean_parse`,
`LeanBridge.lean`): same texts accepted, same errors. So its grammar theorems
are **derived**, each in a few lines, rather than proved a second time:

| `Lean.Json` view (here) | from |
|---|---|
| `LeanJson.parse_ok_iff` — the language is exactly `JsonText within d` | `JsonValue.parse_ok_iff` |
| `LeanJson.parse_sound`, `parse_grammatical` | `JsonValue.parse_sound` |
| `LeanJson.parse_complete`, `parse_complete_default` | `JsonValue.parse_complete` |
| `LeanJson.parse_bom_rejected` | `JsonValue.parse_bom_rejected` |
| `LeanJson.parse_printD_ok` — the printer's output always parses | `printD_jsonText` (§10, `Generator.lean`) and the above |

**Why `LeanJson.`, not `Rfc8259.`.** Until 2026-11-11 these were
`Rfc8259.parse_complete` and friends, declared in `Complete.lean` and
`Sound.lean`, and the workspace's RFC 8259 requirement matrix cites those
names at those files. Those files are now Lean-free, so they cannot state a theorem
about `Lean.Json`; they keep the cited names as deprecated aliases of the
`JsonValue` theorems, and the `Lean.Json` statements live here under
`LeanJson`. When the matrix is re-pointed, the aliases go, and the whole
`Lean.Json` view — this file with it — goes when its last consumer migrates
to `JsonValue`.

The derivation direction is the point of this arrangement: a change to `Value.lean`
rebuilds the grammar theory once, over `JsonValue`, and this file; the
`Lean.Json` round-trip theory (`Array`, `Object`, …) does not import `Value`
at all.
-/

open Lean (Json JsonNumber)

namespace Rfc8259
open Parse

open Grammar

namespace LeanJson

/-- Success transfers both ways across `toLean_parse`. -/
theorem parse_ok_iff_value (s : String) (d : Nat) :
    (∃ j, Rfc8259.parse s d = .ok j) ↔ (∃ v, JsonValue.parse s d = .ok v) := by
  rw [JsonValue.toLean_parse]
  constructor
  · rintro ⟨j, hj⟩
    cases h : JsonValue.parse s d with
    | ok v => exact ⟨v, rfl⟩
    | error e => rw [h] at hj; cases hj
  · rintro ⟨v, hv⟩; exact ⟨JsonValue.toLean v, by rw [hv]; rfl⟩

/-- **The `Lean.Json` view's language, exactly**: `Rfc8259.parse s d`
succeeds if and only if `s` is a `JSON-text` of the grammar under the limits
§9 permits. -/
theorem parse_ok_iff (s : String) (d : Nat) :
    (∃ j, Rfc8259.parse s d = .ok j) ↔ JsonText within d s.toList :=
  (parse_ok_iff_value s d).trans (JsonValue.parse_ok_iff s d)

/-- RFC 8259 §9, declined universally, for the `Lean.Json` view. -/
theorem parse_sound {s : String} {maxDepth : Nat} {j : Json}
    (h : Rfc8259.parse s maxDepth = .ok j) : JsonText within maxDepth s.toList :=
  (parse_ok_iff s maxDepth).mp ⟨j, h⟩

/-- … hence RFC 8259's grammar. -/
theorem parse_grammatical {s : String} {maxDepth : Nat} {j : Json}
    (h : Rfc8259.parse s maxDepth = .ok j) : Grammatical s.toList :=
  within_sub_rfc (parse_sound h)

/-- RFC 8259 §9's MUST, for the `Lean.Json` view. -/
theorem parse_complete (s : String) (maxDepth : Nat) (h : JsonText within maxDepth s.toList) :
    ∃ j, Rfc8259.parse s maxDepth = .ok j :=
  (parse_ok_iff s maxDepth).mpr h

/-- At the default nesting limit (512). -/
theorem parse_complete_default (s : String) (h : JsonText within defaultMaxDepth s.toList) :
    ∃ j, Rfc8259.parse s = .ok j :=
  parse_complete s defaultMaxDepth h

/-- **Every text `printD` emits is accepted** — for every `Lean.Json`, objects
nested in objects included: §10 (`printD_jsonText`) composed with §9. -/
theorem parse_printD_ok (j : Json) : ∃ j', Rfc8259.parse (printD j) = .ok j' :=
  parse_complete_default _ (printD_jsonText j)

/-- RFC 8259 §8.1's MAY (ignore a byte order mark), declined, for the
`Lean.Json` view: the same error as `JsonValue.parse`'s. -/
theorem parse_bom_rejected (s : String) (maxDepth : Nat) :
    ∃ e, Rfc8259.parse ("﻿" ++ s) maxDepth = .error e := by
  obtain ⟨e, he⟩ := JsonValue.parse_bom_rejected s maxDepth
  exact ⟨e, by rw [JsonValue.toLean_parse, he]; rfl⟩

/-- RFC 8259 §3 for the `Lean.Json` view's output: a `Lean.Json` is one of the
seven kinds — the type has no other constructor. -/
theorem json_kinds (j : Json) :
    j = .null ∨ j = .bool false ∨ j = .bool true ∨ (∃ kvs, j = .obj kvs) ∨ (∃ a, j = .arr a) ∨
      (∃ n, j = .num n) ∨ (∃ s, j = .str s) := by
  cases j with
  | null => exact Or.inl rfl
  | bool b => cases b <;> simp
  | num n => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩)))))
  | str s => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rfl⟩)))))
  | arr a => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  | obj kvs => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨kvs, rfl⟩)))

end LeanJson

end Rfc8259
