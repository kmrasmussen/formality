-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Lean.Data.Json.FromToJson.Basic
public import Rfc8259.LeanBridge
public import Json.Instances
import Std.Data.DTreeMap.Internal.WF.Lemmas
-- `import all`: this package's own proofs see its own bodies; no other package does (FP-cgdv0as7).
import all Json.Instances

public section

/-!
# `Json.LeanBridge` — TRANSITIONAL: `Lean.ToJson`/`FromJson` ↔ `Encode`/`Decode`

**This module imports `Lean.Data.Json` at run time, and is the only one in
the package that does.** It is not a root of the `Json` library's run-time
umbrella (`Json`), no run-time module imports it, and an executable that does
is not slim — which the gate's SlimCheck refuses for every executable
declared slim. It exists for one purpose: so that the tree can move from
`Lean.Json` to `JsonValue` **one type at a time** (Ndugueo's `deriving
ApiType` first, FP-vbepsh2c), with each half able to talk to the other while
the migration is in progress. When the last caller is migrated, it is deleted.

Nothing here is an `instance`. A blanket `instance [Lean.ToJson α] :
Json.Encode α` would apply to every type with a Lean codec — `Nat`, `List`,
every derived structure — and silently compete with the real instances, so a
derived codec could pick Lean's encoding for a field without anyone choosing
it. Each bridge is a `def` a type opts into, by name:

```lean
instance : Json.Encode Legacy := Json.LeanBridge.encodeOfToJson
instance : Lean.ToJson Migrated := Json.LeanBridge.toJsonOfEncode
```

## What crosses, and what is lost

* `JsonValue → Lean.Json` is formality-rfc8259's `JsonValue.toLean`. A
  `Lean.Json` object is a sorted map: **member order is lost, and a repeated
  name keeps its last value** — exactly the ambiguity `json-unique-names`
  refuses. So `decodeOfFromJson` refuses a value with a repeated name
  *before* handing it to Lean's decoder (`decodeOfFromJson_ok_noRepeat`): the
  strengthening holds across the bridge, not only beside it.
* `Lean.Json → JsonValue` is `ofLean`, total (well-founded on `sizeOf`,
  through `TreeMap.Raw.toList`; no `partial`). Members come out in the map's
  order — sorted by name — which is the order `Lean.Json.compress` writes, so
  a migrated encoder through this bridge writes the same text as before.
* **There is no round-trip law across the bridge**, and none is claimed:
  `Lean.Json`'s equality is structural on a balanced tree, so `toLean (ofLean
  j) = j` fails whenever two trees with the same contents are shaped
  differently (formality-parse NOTES, `Equiv.lean`: 606 counterexamples).
  A type that needs `LawfulCodec` derives its codec; the bridge is for the
  ones that have not yet.
-/

namespace Json.LeanBridge

open Rfc8259 (JsonValue Decimal)
open Std.DTreeMap.Internal (Impl)

universe u

/-! ## `Lean.Json → JsonValue`, total -/

theorem sizeOf_lt_of_mem_toListModel {t : Impl String (fun _ => Lean.Json)}
    {e : (_ : String) × Lean.Json} (h : e ∈ t.toListModel) : sizeOf e.2 < sizeOf t := by
  induction t with
  | leaf => simp [Impl.toListModel] at h
  | inner sz k v l r ihl ihr =>
    simp only [Impl.toListModel_inner, List.mem_append, List.mem_cons] at h
    simp only [Impl.inner.sizeOf_spec]
    rcases h with h | h | h
    · have := ihl h; omega
    · subst h; simp; omega
    · have := ihr h; omega

/-- A member's value is smaller than its object. -/
theorem sizeOf_lt_of_mem_toList {kvs : Std.TreeMap.Raw String Lean.Json} {k : String}
    {v : Lean.Json} (h : (k, v) ∈ kvs.toList) : sizeOf v < sizeOf (Lean.Json.obj kvs) := by
  simp only [Std.TreeMap.Raw.toList, Std.DTreeMap.Raw.Const.toList,
    Impl.Const.toList_eq_toListModel_map, List.mem_map] at h
  obtain ⟨e, he, heq⟩ := h
  have := sizeOf_lt_of_mem_toListModel he
  cases heq
  cases kvs with | mk inner => cases inner with | mk impl =>
  simp at this ⊢
  omega

/-- An element is smaller than its array. -/
theorem sizeOf_lt_of_mem_arr {a : Array Lean.Json} {v : Lean.Json} (h : v ∈ a.toList) :
    sizeOf v < sizeOf (Lean.Json.arr a) := by
  have := List.sizeOf_lt_of_mem h
  cases a; simp_all; omega

/-- **`Lean.Json` as a `JsonValue`**: arrays in order, an object's members in
the map's (sorted) order, numbers exactly. -/
def ofLean : Lean.Json → JsonValue
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (Decimal.ofLean n)
  | .str s => .str s
  | .arr a => .arr (a.toList.attach.map fun ⟨v, _⟩ => ofLean v)
  | .obj kvs => .obj (kvs.toList.attach.map fun ⟨(k, v), _⟩ => (k, ofLean v))
termination_by j => sizeOf j
decreasing_by
  · exact sizeOf_lt_of_mem_arr ‹_›
  · exact sizeOf_lt_of_mem_toList ‹_›

/-- `JsonValue` as `Lean.Json` (formality-parse's view: sorted, last-wins). -/
abbrev toLean : JsonValue → Lean.Json := JsonValue.toLean

/-! ## The four bridges -/

/-- `Encode` from Lean's `ToJson`: the value Lean writes, members sorted. -/
@[instance_reducible] def encodeOfToJson {α : Type u} [Lean.ToJson α] : Encode α :=
  ⟨fun a => ofLean (Lean.toJson a)⟩

/-- `Decode` from Lean's `FromJson` — **refusing a repeated name first**,
which `toLean` would otherwise collapse to its last value unseen. -/
@[instance_reducible] def decodeOfFromJson {α : Type u} [Lean.FromJson α] : Decode α where
  decode v :=
    match repeatIn v with
    | some (p, k) => .error { path := p, reason := .duplicate k }
    | none =>
      match Lean.fromJson? (toLean v) with
      | .ok a => .ok a
      | .error msg => .error (.here (.other msg))

/-- Lean's `ToJson` from `Encode`: formality-parse's view of the value. -/
@[instance_reducible] def toJsonOfEncode {α : Type u} [Encode α] : Lean.ToJson α :=
  ⟨fun a => toLean (encode a)⟩

/-- Lean's `FromJson` from `Decode`, through `ofLean`. -/
@[instance_reducible] def fromJsonOfDecode {α : Type u} [Decode α] : Lean.FromJson α :=
  ⟨fun j => match decode (ofLean j) with
    | .ok a => .ok a
    | .error e => .error (toString e)⟩

/-- **The strengthening survives the bridge**: what `decodeOfFromJson`
accepts has no repeated member name anywhere. -/
theorem decodeOfFromJson_ok_noRepeat {α : Type u} [Lean.FromJson α] {v : JsonValue} {a : α}
    (h : (decodeOfFromJson (α := α)).decode v = .ok a) : repeatIn v = none := by
  change (match repeatIn v with
    | some (p, k) => (Except.error ({ path := p, reason := .duplicate k } : DecodeError) :
        Except DecodeError α)
    | none => _) = _ at h
  split at h
  · cases h
  · assumption

end Json.LeanBridge
