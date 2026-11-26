-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Instances
public import Json.Tagged
public import Json.Text
public import Rfc8259.Bounded
public import Rfc8259.Depth
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Json.Codec
import all Json.Object
import all Json.Instances
import all Json.Text
import all Json.Tagged

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.EncodeDepth α d` — how deep a type's JSON can be, as a type

```lean
class EncodeDepth (α : Type u) [Encode α] (d : outParam Nat) : Prop where
  depth_le : ∀ a : α, (encode a).depth ≤ d

def encodeBounded [EncodeDepth α d] (a : α) : JsonValue.Bounded d
def encodeTextTotal [EncodeDepth α d] (a : α) (h : d ≤ defaultMaxDepth := by decide) : String
```

The printer refuses (`none`) a value nested deeper than the parser's bound,
512 (`Rfc8259.JsonValue.Bounded` explains why that refusal exists and who
pays for it). For a typed value the depth is usually a fact about the
**type**: a `List (Nat × String)` is three deep whatever the list holds. This
class states that fact, and instance search computes `d` — it is an
`outParam` — so the bound is *in the elaborated type* (`EncodeDepth Point
(max (max 0 1) 1 + 1)`), where `by decide` reads it without unfolding any
instance body.

## Where the bound comes from

| type | bound |
|---|---|
| `Bool`, `String`, `Decimal`, the integer types | `1` |
| `Option α` (as a value) | `max 1 d` (`none` is `null`) |
| `List α`, `Array α` | `d + 1` |
| `α × β` | `max dα dβ + 1` |
| `α ⊕ β` | `max dα dβ + 1` (`{"inl": a}`) |
| `JsonValue.Bounded d` | `d` (the escape hatch: the bound carried by the value) |
| a derived structure | `max` of its members' bounds `+ 1` (`deriving Json.EncodeDepth`) |
| a derived tagged inductive | `max` over constructors: `1` for a bare tag, members `+ 2` |
| `JsonValue`, `Json.Raw` | **none** — no static bound exists |
| a recursive type | **none** — its depth grows with the value |

The two "none" rows are not omissions. A `JsonValue` field can hold anything,
so its depth is a property of the value: hold a `JsonValue.Bounded k`
instead (from `Bounded.parse`, whose bound is the parser's, or from
`Bounded.check?`, the named run-time check). A recursive type's depth is
unbounded by construction — a value of a tree type can be as deep as memory allows — and
`deriving EncodeDepth` refuses it, naming `Bounded.check?` as the honest path.

## Member level

Inside an object, a field is a *member*, absent for `none`
(`EncodeField`, `Json.Codec`). `EncodeFieldDepth α d` bounds a present
member's value; it follows from `EncodeDepth` for the default member codec,
and for an `Option α` member it is `α`'s bound (an absent member contributes
nothing). A derived structure's bound is computed from its fields' member
bounds.
-/

namespace Json

universe u v

open Rfc8259 (JsonValue Decimal)
open Rfc8259.JsonValue (depth depthItems depthMembers Bounded BoundedObject)

/-- **Every value of `α` encodes to JSON at most `d` deep** — `d` computed by
instance search, so it is part of the elaborated type. -/
class EncodeDepth (α : Type u) [Encode α] (d : outParam Nat) : Prop where
  /-- The bound. -/
  depth_le : ∀ a : α, (encode a).depth ≤ d

/-- **Every present member of type `α` is at most `d` deep.** -/
class EncodeFieldDepth (α : Type u) [EncodeField α] (d : outParam Nat) : Prop where
  /-- The bound, on a present member. -/
  depth_le : ∀ (a : α) (v : JsonValue), encodeField a = some v → v.depth ≤ d

/-- A type's bound, as a term: `depthOf Point` reduces to the `d` of
`EncodeDepth Point d` — for stating `depthOf Point + 2 ≤ 512` by name.
`@[expose]`d: its body is the instance's index, which `decide` must see. -/
@[expose, reducible] def depthOf (α : Type u) [Encode α] {d : Nat} [EncodeDepth α d] : Nat := d

/-- A member's bound, from a projection of the type that holds it: the
deriving handler writes `fieldDepthOf (fun x : Point => x.x)` for field `x`,
which elaborates to the bound of `x`'s type without naming it. `@[expose]`d,
as `depthOf` is: its body is an instance's index, which `decide` must see. -/
@[expose, reducible] def fieldDepthOf {σ : Sort v} {α : Type u} (_ : σ → α) [EncodeField α]
    {d : Nat} [EncodeFieldDepth α d] : Nat := d

/-! ## Members -/

/-- The default member codec: a present member is the value. -/
instance (priority := low) instEncodeFieldDepthOfEncodeDepth {α : Type u} [Encode α] {d : Nat}
    [EncodeDepth α d] : EncodeFieldDepth α d :=
  ⟨fun a v h => by cases h; exact EncodeDepth.depth_le a⟩

/-- An `Option` member: absent for `none`, so its bound is `α`'s. -/
instance instEncodeFieldDepthOption {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] :
    EncodeFieldDepth (Option α) d :=
  ⟨fun a v h => by
    cases a with
    | none => cases h
    | some a => cases h; exact EncodeDepth.depth_le a⟩

theorem depthMembers_nil : depthMembers ([] : Members) ≤ 0 := Nat.le_refl _

theorem depthMembers_append {a b : Members} {d e : Nat} (ha : depthMembers a ≤ d)
    (hb : depthMembers b ≤ e) : depthMembers (a ++ b) ≤ max d e := by
  induction a with
  | nil => simp only [depthMembers, List.nil_append] at *; omega
  | cons m ms ih =>
    obtain ⟨k, v⟩ := m
    simp only [depthMembers, List.cons_append, Nat.max_le] at *
    have := ih ha.2
    omega

theorem depthMembers_memberOf {α : Type u} [EncodeField α] {d : Nat} [EncodeFieldDepth α d]
    (k : String) (a : α) : depthMembers (memberOf k a) ≤ d := by
  unfold memberOf
  split
  · simp [depthMembers]
  · rename_i v h
    simp only [depthMembers]
    have := EncodeFieldDepth.depth_le a v h
    omega

/-- **An object one level above its members**: the shape of a derived
structure's encoder (`encode x = .obj (members x)`). -/
theorem EncodeDepth.ofMembers {α : Type u} [Encode α] (f : α → Members)
    (hf : ∀ a, encode a = .obj (f a)) {d : Nat} (h : ∀ a, depthMembers (f a) ≤ d) :
    EncodeDepth α (d + 1) :=
  ⟨fun a => by rw [hf]; simp only [depth]; have := h a; omega⟩

/-- A bare tag is a string: one level. -/
theorem depth_encodeTag_none (tag : String) : (encodeTag tag none).depth ≤ 1 := by
  simp [encodeTag, depth]

/-- A tag holding an object of members within `d`: `{"tag": {…}}`, two levels
above them. -/
theorem depth_encodeTag_obj (tag : String) {ms : Members} {d : Nat}
    (h : depthMembers ms ≤ d) : (encodeTag tag (some (.obj ms))).depth ≤ d + 2 := by
  simp only [encodeTag, depth, depthMembers]
  omega

/-- `a ≤ b → a ≤ max b c`: the derived proof's step into an earlier
constructor's bound. -/
theorem le_max_of_le_left {a b c : Nat} (h : a ≤ b) : a ≤ max b c := by omega

/-- `a ≤ c → a ≤ max b c`: the derived proof's step into this constructor's
bound. -/
theorem le_max_of_le_right {a b c : Nat} (h : a ≤ c) : a ≤ max b c := by omega

/-- A constructor field's bound, from a function whose FIRST binder is the
field: the handler writes `argDepthOf (fun a => fun b => C a b)` for the
first field of `C a b`, so the binder's type is inferred from the constructor and never
written. `@[expose]`d, as `depthOf` is: its body is an instance's index. -/
@[expose, reducible] def argDepthOf {α : Type u} {β : Sort v} (_ : α → β) [EncodeField α]
    {d : Nat} [EncodeFieldDepth α d] : Nat := d

/-! ## The base instances -/

instance : EncodeDepth Bool 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth String 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Decimal 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Int 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Nat 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth UInt8 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth UInt16 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth UInt32 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth UInt64 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Int8 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Int16 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Int32 1 := ⟨fun _ => Nat.le_refl _⟩
instance : EncodeDepth Int64 1 := ⟨fun _ => Nat.le_refl _⟩

/-- `none` is `null` (depth 1), `some a` is `a`. -/
instance {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] :
    EncodeDepth (Option α) (max 1 d) :=
  ⟨fun a => by
    cases a with
    | none => show depth JsonValue.null ≤ _; simp only [depth]; omega
    | some a => have := EncodeDepth.depth_le a; show (encode a).depth ≤ _; omega⟩

theorem depthItems_map_le {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (as : List α) :
    depthItems (as.map encode) ≤ d :=
  Rfc8259.JsonValue.depthItems_le_of (by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact EncodeDepth.depth_le a)

instance {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] : EncodeDepth (List α) (d + 1) :=
  ⟨fun as => by
    show depth (.arr (as.map encode)) ≤ _
    have := depthItems_map_le as
    simp only [depth]; omega⟩

instance {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] : EncodeDepth (Array α) (d + 1) :=
  ⟨fun as => EncodeDepth.depth_le (α := List α) as.toList⟩

instance {α : Type u} {β : Type v} [Encode α] [Encode β] {d e : Nat} [EncodeDepth α d]
    [EncodeDepth β e] : EncodeDepth (α × β) (max d e + 1) :=
  ⟨fun (a, b) => by
    show depth (.arr [encode a, encode b]) ≤ _
    have := EncodeDepth.depth_le a; have := EncodeDepth.depth_le b
    simp only [depth, depthItems]; omega⟩

instance {α : Type u} {β : Type v} [Encode α] [Encode β] {d e : Nat} [EncodeDepth α d]
    [EncodeDepth β e] : EncodeDepth (α ⊕ β) (max d e + 1) :=
  ⟨fun x => by
    cases x with
    | inl a =>
      show depth (encodeTagged "inl" (encode a)) ≤ _
      have := EncodeDepth.depth_le a
      simp only [encodeTagged, depth, depthMembers]; omega
    | inr b =>
      show depth (encodeTagged "inr" (encode b)) ≤ _
      have := EncodeDepth.depth_le b
      simp only [encodeTagged, depth, depthMembers]; omega⟩

/-! ## `JsonValue.Bounded d`: the bound carried by the value

The escape hatch for a field whose depth no type knows: hold the value with
its bound. It encodes as itself. Decoding checks the bound (a value parsed at
a larger budget may exceed it) and, as `Decode JsonValue` does, refuses a
repeated member name; so, like `JsonValue`, it has no `LawfulCodec`.
`bounded_decode_ok` and `bounded_decode_of` say the decoder accepts **exactly**
the values within `d` that name no member twice — the two directions, stated
beside the instance that owes them. -/

instance {d : Nat} : Encode (Bounded d) := ⟨Bounded.val⟩
instance {d : Nat} : EncodeDepth (Bounded d) d := ⟨Bounded.depth_le⟩
instance {d : Nat} : Decode (Bounded d) := ⟨fun v => do
  let w ← decode (α := JsonValue) v
  match Bounded.check? d w with
  | some b => .ok b
  | none => .error (.here (.tooDeep d))⟩

/-- **What `Decode (Bounded d)` reads is within `d`**, names no member twice
(`Decode JsonValue`'s refusal), and is the value itself. The decoder is
`Decode JsonValue` followed by `Bounded.check?`, so all three are facts about
what it can return — what a consumer holding a `Bounded d` may take from it. -/
theorem bounded_decode_ok {d : Nat} {v : JsonValue} {b : Bounded d}
    (h : decode v = .ok b) : b.val = v ∧ v.depth ≤ d ∧ repeatIn v = none := by
  change (do
    let w ← decode (α := JsonValue) v
    match Bounded.check? d w with
    | some b => (.ok b : Except DecodeError (Bounded d))
    | none => .error (.here (.tooDeep d))) = .ok b at h
  cases hw : decode (α := JsonValue) v with
  | error e => rw [hw] at h; cases h
  | ok w =>
    obtain ⟨hr, hwv⟩ := decode_jsonValue_ok hw
    subst hwv
    rw [hw] at h
    change (match Bounded.check? d w with
      | some b => (.ok b : Except DecodeError (Bounded d))
      | none => .error (.here (.tooDeep d))) = .ok b at h
    by_cases hd : w.depth ≤ d
    · rw [Bounded.check?_eq_some hd] at h
      cases h
      exact ⟨rfl, hd, hr⟩
    · rw [(Bounded.check?_eq_none_iff.mpr (by omega) : Bounded.check? d w = none)] at h
      cases h

/-- **…and it reads every such value**: within `d` and naming no member
twice, `decode` returns it with its bound. With `bounded_decode_ok`, the
decoder accepts exactly the refinement the bound states — nothing wider, and
nothing narrower. -/
theorem bounded_decode_of {d : Nat} {v : JsonValue} (hr : repeatIn v = none)
    (hd : v.depth ≤ d) : decode (α := Bounded d) v = .ok ⟨v, hd⟩ := by
  have hv : decode (α := JsonValue) v = .ok v := decode_encode_jsonValue hr
  change (do
    let w ← decode (α := JsonValue) v
    match Bounded.check? d w with
    | some b => (.ok b : Except DecodeError (Bounded d))
    | none => .error (.here (.tooDeep d))) = _
  rw [hv]
  change (match Bounded.check? d v with
    | some b => (.ok b : Except DecodeError (Bounded d))
    | none => .error (.here (.tooDeep d))) = _
  rw [Bounded.check?_eq_some hd]

/-! ## `BoundedObject d`: a bounded value that is an object

The codec is `Bounded d`'s, plus the object and distinct-name refinements. The
decoder refuses a value that is not an object (`.expected .object`), names a
member twice (`.duplicate`, the stack's `json-unique-names`), or nests past
`d` (`.tooDeep`). -/

instance {d : Nat} : Encode (BoundedObject d) := ⟨BoundedObject.val⟩
instance {d : Nat} : EncodeDepth (BoundedObject d) d := ⟨BoundedObject.depth_le⟩
instance {d : Nat} : Decode (BoundedObject d) := ⟨fun v => do
  let b ← decode (α := Bounded d) v
  match b with
  | ⟨.obj ms, hd⟩ =>
    match hn : Parse.firstRepeated (ms.map (·.1)) with
    | some n => .error (.here (.duplicate n))
    | none =>
      .ok ⟨.obj ms, hd, ⟨ms, rfl⟩, by
        rw [JsonValue.duplicateName?_eq, JsonValue.names_obj]
        exact hn⟩
  | ⟨_, _⟩ => .error (.here (.expected .object (kindOf b.val)))⟩

/-! ## A typed value, with its bound -/

/-- **Encode with the type's bound attached**: what a writer that needs a
`Bounded` (a line-framed transport) takes from a typed value. `@[expose]`d:
a builder of a `Bounded`, whose meaning is what it builds (`encodeBounded_val`
is its `rfl` equation), as formality-rfc8259's `Bounded` builders are. -/
@[expose] def encodeBounded {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (a : α) : Bounded d :=
  ⟨encode a, EncodeDepth.depth_le a⟩

@[simp] theorem encodeBounded_val {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (a : α) :
    (encodeBounded a).val = encode a := rfl

/-- **Write `a` as a compact JSON text — total.** The obligation `d ≤ 512` is
about the *type* and is discharged where the call is written, by `decide`
on the index instance search computed; there is no `none` to handle. -/
def encodeTextTotal {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (a : α)
    (h : d ≤ Rfc8259.defaultMaxDepth := by decide) : String :=
  (encodeBounded a |>.weaken h).print

/-- It is `encodeText`'s text. -/
theorem encodeText_eq_some_total {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (a : α)
    (h : d ≤ Rfc8259.defaultMaxDepth) : encodeText a = some (encodeTextTotal a h) := by
  unfold encodeText encodeTextTotal
  exact Bounded.print_eq (Bounded.weaken h (encodeBounded a))

/-- **The round trip, with no hypothesis left**: a lawful codec and a bounded
type read back what they wrote. -/
theorem decodeText_encodeTextTotal {α : Type u} [Encode α] [Decode α] [LawfulCodec α]
    {d : Nat} [EncodeDepth α d] (a : α) (h : d ≤ Rfc8259.defaultMaxDepth) :
    decodeText (encodeTextTotal a h) = .ok a :=
  decodeText_encodeText (encodeText_eq_some_total a h)

/-- One line: no control character. -/
theorem encodeTextTotal_noControl {α : Type u} [Encode α] {d : Nat} [EncodeDepth α d] (a : α)
    (h : d ≤ Rfc8259.defaultMaxDepth) : Rfc8259.NoControl (encodeTextTotal a h) :=
  Bounded.print_noControl _

end Json
