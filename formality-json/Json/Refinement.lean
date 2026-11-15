-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Json.Text
import Json.Object
import Rfc8259.Sound

/-!
# The refinement: what `decodeText` accepts, RFC 8259 permits

The declared strengthening `json-unique-names` (NOTES.md) must **narrow** what
RFC 8259 allows, never contradict it (CLAUDE.md, "A strengthening must refine
the standard"). Stated here as theorems:

* `decodeText_grammatical` — every text any decoder of this package accepts
  is an RFC 8259 JSON text (`Grammatical`: the §2 grammar, formality-rfc8259's
  `Grammar.lean`), through the parser's soundness (`JsonValue.parse_sound`).
* `decodeText_object_refines` — for a type read by `decodeObject` (every
  derived structure), the text is a JSON text whose value is an object with
  **pairwise distinct names** (RFC 7493 §2.3), so every RFC 8259 reader —
  first-wins or last-wins — reads each member as we do
  (`member?_reverse_of_nodup`).

**A plain (legacy) file, not a `module`**, because formality-parse's grammar
development (`Grammar`, `Accept`, `Complete`, `Sound`) is not yet a module and a
module cannot import a plain file. So this is in `Json.All` (the gate's audit
root), not in the run-time `Json` umbrella; nothing at run time needs it.
-/

namespace Json

open Rfc8259
open Rfc8259.Grammar (Grammatical)

universe u

/-- **Every text `decodeText` accepts is an RFC 8259 JSON text.** -/
theorem decodeText_grammatical {α : Type u} [Decode α] {s : String} {a : α}
    (h : decodeText s = .ok a) : Grammatical s.toList := by
  obtain ⟨v, hv, _⟩ := decodeText_ok h
  exact JsonValue.parse_grammatical hv

/-- **For a type read as an object, the refinement in full**: the text is an
RFC 8259 JSON text, its value is an object, its names are pairwise distinct,
and the first-wins and last-wins readings of every name coincide. -/
theorem decodeText_object_refines {α : Type u} [Decode α] {r : Reader α}
    (hd : ∀ v, decode (α := α) v = decodeObject r v) {s : String} {a : α}
    (h : decodeText s = .ok a) :
    Grammatical s.toList ∧ ∃ ms, JsonValue.parse s = .ok (.obj ms) ∧ (names ms).Nodup ∧
      ∀ k, member? ms.reverse k = member? ms k := by
  refine ⟨decodeText_grammatical h, ?_⟩
  obtain ⟨v, hv, hdec⟩ := decodeText_ok h
  rw [hd] at hdec
  obtain ⟨ms, rfl, hn⟩ := decodeObject_ok_nodup hdec
  exact ⟨ms, hv, hn, member?_reverse_of_nodup hn⟩

end Json
