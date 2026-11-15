-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Rfc8259.ValueFastEq
public import Rfc8259.ValueFast
public import Rfc8259.ListJson
public import Parse.Theory
-- This package's own proofs see its own implementation (NOTES.md, "What is
-- exposed, and why"): the sibling bodies these proofs unfold or evaluate.
import all Rfc8259.Lexical
import all Rfc8259.ListJson
import all Rfc8259.Value
import all Rfc8259.ValueFast
import all Rfc8259.ValueFastEq

public section

/-!
# A parsed JSON value is no deeper than its budget

**The theorem every JSON consumer's stack safety rests on** (FP-rgaey7e4):

```
theorem parse_depth_le (h : parse s d = .ok v) : depth v ≤ d
theorem parse_depth_le_default (h : parse s = .ok v) : depth v ≤ defaultMaxDepth
```

formality-json's recursive decoders, Jose's claim readers, Ndugueo's bodies
and every other reader of untrusted text recurse over the `JsonValue` the
parser returns, with no limit of their own. They are stack-safe on hostile
input because that value is at most `defaultMaxDepth` (512) levels deep —
which, until this file, was a reading of how `parseValue` was written plus
tests, not a theorem.

## The convention

`depth` (`Value.lean`) counts a scalar as `1`, so `[[1]]` is 3 — the parser's
own count: `parseValue d` spends one unit on every value it reads, and
`parseValue 0` refuses before looking at the input. The bound is therefore
`≤ d`, tight in both directions: `parse_print?` (`ValueRoundTrip.lean`) reads
back every value with `depth ≤ d`, and this file refuses every deeper one.

## Which entry points it covers

| entry point | produces | covered by |
|---|---|---|
| `JsonValue.parseValue d` (the grammar rule, any cursor) | `JsonValue` | `parseValue_depth_le` |
| `JsonValue.parse s d` (the specification) | `JsonValue` | `parse_depth_le`, `parse_depth_le_default` |
| `JsonValue.Fast.parse s d` (**the code that runs**) | `JsonValue` | `Fast.parse_depth_le`, through `Fast.parse_eq` |
| `ListJson.parse s d` (the as-written view JOSE reads) | `ListJson` | `ListJson.parse_depth_le`, of its `toValue`, through `parse_eq_listJson` |
| formality-json's `Json.decodeText` | a decoded `α` | `Json.decodeText_depth` (formality-json `Json/Text.lean`) |
| Jose's `Json.parse` (`= (JsonValue.parse s).toOption`, `Jose.Json.parse_eq`) | `Option JsonValue` | `parse_depth_le_default`, by that equation |

Every *compiled* call of `JsonValue.parse` runs `Fast.parse` (`@[csimp]
parse_eq_fast`), and the theorem is about `JsonValue.parse`; `parse_eq` makes
it a theorem about the code that runs, stated separately here so that a
reader of the fast parser finds it by name.

Not covered: the `Lean.Json` view (`Rfc8259.parse`, `= (JsonValue.parse s
d).map toLean`) has no `depth` of its own to state the bound in; its callers
are migrating to `JsonValue`.

## How

`Parse.Theory.Yields p P` — every value `p` returns satisfies `P` — composes
through `bind`, `map`, `orElse`, `label`, `many` and the rest, so the proof is
one lemma per rule of the mutual group, by induction on the budget, with no
reasoning about cursors at all. `parseValue (d + 1)` reads its containers
through `parseArray d` / `parseObject d`, which read their elements through
`parseValue d`: the induction hypothesis is exactly the elements' bound, and
the container adds one.

## Teeth

`depthSpec` (`Rfc8259/DepthSpec.lean`, a plain file because its rejection is
`kernel_decide`) states the bound as a property of parsers, with the plausible
slip as the counter: a parser that reads an array in a member's value at the
member's budget, without the level the array costs.
-/

namespace Rfc8259
open Parse
namespace JsonValue

open Parse Parse.Parser Parse.Theory

/-! ## `depth` of a list, from its elements -/

theorem depthItems_le_of {items : List JsonValue} {d : Nat} (h : ∀ x ∈ items, depth x ≤ d) :
    depthItems items ≤ d := by
  induction items with
  | nil => simp [depthItems]
  | cons y ys ih =>
    simp only [depthItems, Nat.max_le]
    exact ⟨h y (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem depthMembers_le_of {ms : List (String × JsonValue)} {d : Nat}
    (h : ∀ kv ∈ ms, depth kv.2 ≤ d) : depthMembers ms ≤ d := by
  induction ms with
  | nil => simp [depthMembers]
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    simp only [depthMembers, Nat.max_le]
    exact ⟨h (k, v) (by simp), ih (fun kv hkv => h kv (by simp [hkv]))⟩

/-- A container one level up from elements all within `d`. -/
theorem depth_arr_le {first : JsonValue} {rest : Array JsonValue} {d : Nat}
    (hf : depth first ≤ d) (hr : ∀ x ∈ rest, depth x ≤ d) :
    depth (.arr (first :: rest.toList)) ≤ d + 1 := by
  have := depthItems_le_of (items := first :: rest.toList) (d := d) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hf
    · exact hr x (Array.mem_toList_iff.mp hx))
  simp only [depth]
  omega

theorem depth_obj_le {first : String × JsonValue} {rest : Array (String × JsonValue)} {d : Nat}
    (hf : depth first.2 ≤ d) (hr : ∀ kv ∈ rest, depth kv.2 ≤ d) :
    depth (.obj (first :: rest.toList)) ≤ d + 1 := by
  have := depthMembers_le_of (ms := first :: rest.toList) (d := d) (by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hkv
    · exact hf
    · exact hr kv (Array.mem_toList_iff.mp hkv))
  simp only [depth]
  omega

/-! ## The rules of the group, one each -/

/-- The three literals are scalars. -/
theorem literal_depth : Yields literal (fun v => depth v = 1) := by
  unfold literal
  refine yields_orElse (yields_map (yields_true _) (fun _ _ => rfl))
    (yields_orElse (yields_map (yields_true _) (fun _ _ => rfl))
      (yields_map (yields_true _) (fun _ _ => rfl)))

/-- `, value` returns a value from `parseValue d`. -/
theorem arrayTail_depth_le {d : Nat} (ih : Yields (parseValue d) (fun v => depth v ≤ d)) :
    Yields (arrayTail d) (fun v => depth v ≤ d) := by
  rw [arrayTail]
  exact yields_cast rfl (yields_seqRight ih)

/-- **An array is one level above its elements.** -/
theorem parseArray_depth_le {d : Nat} (ih : Yields (parseValue d) (fun v => depth v ≤ d)) :
    Yields (parseArray d) (fun v => depth v ≤ d + 1) := by
  rw [parseArray]
  refine yields_weaken (yields_seqRight (yields_orElse ?_ ?_))
  · exact yields_bind (yields_true _) (fun _ _ => yields_pure (by simp [depth, depthItems]))
  · exact yields_bind ih fun first hf =>
      yields_bind (yields_seqRight (yields_many (arrayTail_depth_le ih)))
        fun _ hr => yields_bind (yields_true _) fun _ _ => yields_pure (depth_arr_le hf hr)

/-- `member` returns a value from `parseValue d`. -/
theorem member_depth_le {d : Nat} (ih : Yields (parseValue d) (fun v => depth v ≤ d)) :
    Yields (member d) (fun kv => depth kv.2 ≤ d) := by
  rw [member]
  exact yields_cast rfl (yields_bind (yields_true _) fun _ _ =>
    yields_bind (yields_seqRight ih) fun _ hv => yields_pure hv)

/-- `, member` likewise. -/
theorem memberTail_depth_le {d : Nat} (ih : Yields (parseValue d) (fun v => depth v ≤ d)) :
    Yields (memberTail d) (fun kv => depth kv.2 ≤ d) := by
  rw [memberTail]
  exact yields_cast rfl (yields_seqRight (member_depth_le ih))

/-- **An object is one level above its member values.** -/
theorem parseObject_depth_le {d : Nat} (ih : Yields (parseValue d) (fun v => depth v ≤ d)) :
    Yields (parseObject d) (fun v => depth v ≤ d + 1) := by
  rw [parseObject]
  refine yields_weaken (yields_seqRight (yields_orElse ?_ ?_))
  · exact yields_bind (yields_true _) (fun _ _ => yields_pure (by simp [depth, depthMembers]))
  · exact yields_bind (member_depth_le ih) fun first hf =>
      yields_bind (yields_seqRight (yields_many (memberTail_depth_le ih)))
        fun _ hr => yields_bind (yields_true _) fun _ _ => yields_pure (depth_obj_le hf hr)

/-! ## The bound -/

/-- **`parseValue d` returns only values at most `d` deep**, from any cursor:
the grammar rule itself, so the bound holds wherever the rule is used, not
only at the top level. -/
theorem parseValue_depth_le : ∀ d, Yields (parseValue d) (fun v => depth v ≤ d)
  | 0 => by
    rw [parseValue]
    exact yields_fail _ _
  | d + 1 => by
    have ih := parseValue_depth_le d
    rw [parseValue]
    refine yields_label _ (yields_orElse ?_ (yields_orElse ?_ (yields_orElse ?_
      (yields_orElse (parseArray_depth_le ih) (parseObject_depth_le ih)))))
    · exact yields_weaken (literal_depth.mono fun _ h => by omega)
    · exact yields_weaken (yields_map (yields_true _) fun _ _ => by simp [depth])
    · exact yields_weaken (yields_map (yields_true _) fun _ _ => by simp [depth])

/-- **A parsed JSON text is at most `d` deep** (FP-rgaey7e4). -/
theorem parse_depth_le {s : String} {d : Nat} {v : JsonValue} (h : parse s d = .ok v) :
    depth v ≤ d :=
  parseCompleteStr_yields (yields_seqLeft (yields_seqRight (parseValue_depth_le d))) h

/-- **At the default budget: a parsed JSON text is at most `defaultMaxDepth`
(512) deep.** The fact the stack's recursive readers of untrusted input rest on. -/
theorem parse_depth_le_default {s : String} {v : JsonValue} (h : parse s = .ok v) :
    depth v ≤ defaultMaxDepth :=
  parse_depth_le h

/-- **The code that runs**: the fast parser, which every compiled call of
`JsonValue.parse` is (`@[csimp] parse_eq_fast`), returns only values at most
`d` deep. -/
theorem Fast.parse_depth_le {s : String} {d : Nat} {v : JsonValue}
    (h : Fast.parse s d = .ok v) : depth v ≤ d :=
  JsonValue.parse_depth_le (by rw [Fast.parse_eq]; exact h)

end JsonValue

/-- **The as-written view** is bounded too: the `ListJson` it returns, with its
spellings forgotten, is at most `d` deep (`parse_eq_listJson`). -/
theorem ListJson.parse_depth_le {s : String} {d : Nat} {l : ListJson}
    (h : ListJson.parse s d = .ok l) : JsonValue.depth (ListJson.toValue l) ≤ d :=
  JsonValue.parse_depth_le (by rw [JsonValue.parse_eq_listJson, h]; rfl)

end Rfc8259
