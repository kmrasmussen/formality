-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
`Json.Schema.HasSchema` is lean4-json-schema's `HasJSONSchema`, and `Conforms` its
`ValidatesAgainstSchema` (`JsonSchema/Correctness/ValidatesAgainstSchema.lean`),
Copyright (c) 2026 Predictable Machines, MIT licence (LICENSE-MIT) — restated
against formality-json's `Encode` rather than `Lean.ToJson`. The member level
(`Field`, `ConformsField`, `Fits.field`) is new. README.md, "Provenance and licence".
-/
module

public import JsonSchema2020.Bridge
-- `validateJson_type_object_complete`: the cookbook's own reading of
-- `"type":"object"`, for `BoundedObject`'s schema (`boundedObject_schema_only_objects`).
public import JsonSchema2020.Completeness
public import Json.Codec
-- `JsonValue.Bounded d`'s codec (`Encode`, `Decode`), for its instances below.
public import Json.Depth
-- `import all`: the base instances' proofs reason about the
-- validator's body, which no other package sees (README.md, "What is
-- exposed, and why").
import all JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# The schema a type publishes, and the proof that its encoder keeps to it

* `Json.Schema.HasSchema α` — the schema of `α`'s JSON form.
* `Json.Schema.Conforms α` — **every value the encoder writes validates
  against that schema**: `validateJson (schemaOf α) (encode a) = .ok ()` (the two-valued core; `validate` agrees on every value that repeats no name, `validate_of_unique`). What a
  server publishes for a response is then a true statement about every
  response it can send. (The other direction — the schema admits only what the
  decoder reads — is not stated; README.md, "The honest wall".)

## The member level: what `required` means

A structure's field is a *member*, which may be absent: formality-json's
`EncodeField` writes `none` as no member at all. So whether a property is
`required` is not the field type's schema but its **member codec's**
behaviour, and it is a class value here (`Schema.Field.required`), not a
syntactic test of the field's type:

| field type | `Field.schema` | `Field.required` |
|---|---|---|
| `α` (any `HasSchema`) | `schemaOf α` | `true` |
| `Option α` | `anyOf [schemaOf α, null]` | **`false`** |

This is a correction to the fork, which marks EVERY field `required`,
`Option` included, so that `Option` was unusable for input. It is made by the
instance that also writes the member, not by a syntactic test of the field's
type in a deriving handler (a `whnf` of the field type), which is where it
was first made. `ConformsField.present`
is the law that keeps them together: a property is `required` only when its
member codec always writes it.

The base instances are here; `deriving Json.Schema.HasSchema, Json.Schema.Conforms`
(`JsonSchema2020.Derive`) writes a structure's and an inductive type's.
-/

namespace Json.Schema

universe u v

/-! ### What is exposed here

**A published schema is a value, and every definition that computes one is
exposed**: `requiredOf` and `integerBetween` by `@[expose]`, and each
`HasSchema` and `Field` instance as every instance is, by default (an
`@[expose]` on an instance has no effect, and the module linter says so).
The schema a type publishes is the interface itself — what a web framework
writes into an OpenAPI document — and a client states facts about it by unfolding:
`(schemaOf Point).required = ["x", "y"]` by `rfl`
(`JsonSchemaTest.point_required`), `option_not_required`, `nat_minimum`.
`schemaOf`, `fieldOf` and `requiredOfField` are `abbrev`s, exposed as such.
The `Conforms` and `ConformsField` instances are proofs: no statement
depends on their bodies. -/

open Rfc8259 (JsonValue Decimal)

/-- **The JSON Schema of `α`'s encoding.** -/
class HasSchema (α : Type u) where
  /-- The schema. -/
  schema : Schema

/-- The schema of `α`. -/
abbrev schemaOf (α : Type u) [HasSchema α] : Schema := HasSchema.schema (α := α)

/-- **Every encoded value validates** against the published schema. -/
class Conforms (α : Type u) [HasSchema α] [Encode α] : Prop where
  /-- `validate (schemaOf α) (encode a) = .ok ()`. -/
  valid : ∀ a : α, validateJson (schemaOf α) (encode a) = .ok ()

/-- How a field of type `α` appears in an object's schema: the property's
schema, and whether it is `required`. -/
class Field (α : Type u) where
  /-- The property's schema. -/
  schema : Schema
  /-- Whether the member is always present. -/
  required : Bool

/-- The member level of `Conforms`: a present member validates, and a
`required` property's member is always present. -/
class ConformsField (α : Type u) [Field α] [EncodeField α] : Prop where
  /-- A written member validates against the property's schema. -/
  valid : ∀ (a : α) v, encodeField a = some v → validateJson (Field.schema α) v = .ok ()
  /-- A required property's member is written for every value. -/
  present : Field.required α = true → ∀ a : α, (encodeField a).isSome

/-- A value field: the type's schema, required.
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance (priority := low) instFieldOfHasSchema {α : Type u} [HasSchema α] : Field α :=
  ⟨schemaOf α, true⟩

instance (priority := low) instConformsFieldOfConforms {α : Type u} [HasSchema α] [Encode α]
    [Conforms α] : ConformsField α where
  valid a v h := by
    simp only [encodeField, Option.some.injEq] at h
    subst h; exact Conforms.valid a
  present _ _ := rfl

/-- `[k]` when the member is required, nothing otherwise.
`@[expose]`d: the `required` rule, which a derived schema's `required` list
computes through (`JsonSchemaTest.point_required`, by `rfl`). -/
@[expose] def requiredOf (k : String) (α : Type u) [Field α] : List String :=
  if Field.required α then [k] else []

/-- The property schema of a field, named by its projection (`fun x : T =>
x.f`): what a derived structure schema writes, so the handler never has to
spell a field's type. -/
abbrev fieldOf {σ : Sort v} {α : Type u} [Field α] (_ : σ → α) : Schema := Field.schema α

/-- `requiredOf`, for a field named by its projection. -/
abbrev requiredOfField {σ : Sort v} {α : Type u} [Field α] (k : String) (_ : σ → α) :
    List String :=
  requiredOf k α

/-- **One field's member fits its property** (`Fits.member`, at a field). -/
theorem Fits.field {α : Type u} [Field α] [EncodeField α] [ConformsField α] (k : String) (a : α) :
    Fits [(k, Field.schema α)] (requiredOf k α) (memberOf k a) := by
  have h := Fits.member k (Field.schema α) (Field.required α) (encodeField a)
    (fun v hv => ConformsField.valid a v hv) (fun hr => ConformsField.present hr a)
  have : memberOf k a = Fits.opt k (encodeField a) := by
    unfold memberOf; cases encodeField a <;> rfl
  rw [this]; exact h

/-! ## Base instances -/

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Bool := ⟨Schema.boolean⟩
instance : Conforms Bool := ⟨fun b => validateJson_boolean b⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema String := ⟨Schema.string⟩
instance : Conforms String := ⟨fun s => validateJson_string s⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Decimal := ⟨Schema.number⟩
instance : Conforms Decimal := ⟨fun d => validateJson_number d⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Int := ⟨Schema.integer⟩
instance : Conforms Int := ⟨fun i => validateJson_integer i⟩

/-- An integer within inclusive integer bounds validates. -/
theorem validateJson_integer_between {lo hi : Option Int} {i : Int}
    (h₁ : ∀ l, lo = some l → l ≤ i) (h₂ : ∀ h, hi = some h → i ≤ h) :
    validateJson (Schema.integer (lo.map (⟨·, 0⟩)) (hi.map (⟨·, 0⟩))) (.num ⟨i, 0⟩) = .ok () := by
  apply validateJson_integer_range _ _ _ (integral?_int i)
  cases lo <;> cases hi <;>
    simp_all [validateRange, decimalLt] <;> omega

/-- **`Nat` publishes `minimum: 0`**: `Int`'s
schema would claim the encoder may write `-1`, and a compatibility checker
could not tell the two apart. `nat_minimum` pins it.
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Nat := ⟨Schema.integer (some ⟨0, 0⟩)⟩
instance : Conforms Nat :=
  ⟨fun n => validateJson_integer_between (lo := some 0) (hi := none)
    (by simp) (by simp)⟩

/-- `Nat`'s schema says it is non-negative. -/
theorem nat_minimum : (schemaOf Nat).minimum = some ⟨0, 0⟩ := rfl

/-- The schema of an integer type with these bounds.
`@[expose]`d: the published schema of a bounded integer type, a value. -/
@[expose] def integerBetween (lo hi : Int) : Schema := Schema.integer (some ⟨lo, 0⟩) (some ⟨hi, 0⟩)

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema UInt8 := ⟨integerBetween 0 (UInt8.size - 1)⟩
instance : Conforms UInt8 :=
  ⟨fun n => validateJson_integer_between (lo := some 0) (hi := some (UInt8.size - 1))
    (by simp) (by have := n.toNat_lt; simp; omega)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema UInt16 := ⟨integerBetween 0 (UInt16.size - 1)⟩
instance : Conforms UInt16 :=
  ⟨fun n => validateJson_integer_between (lo := some 0) (hi := some (UInt16.size - 1))
    (by simp) (by have := n.toNat_lt; simp; omega)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema UInt32 := ⟨integerBetween 0 (UInt32.size - 1)⟩
instance : Conforms UInt32 :=
  ⟨fun n => validateJson_integer_between (lo := some 0) (hi := some (UInt32.size - 1))
    (by simp) (by have := n.toNat_lt; simp; omega)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Int8 := ⟨integerBetween (-2 ^ 7) (2 ^ 7 - 1)⟩
instance : Conforms Int8 :=
  ⟨fun n => validateJson_integer_between (lo := some (-2 ^ 7)) (hi := some (2 ^ 7 - 1))
    (by have := n.le_toInt; simp; omega) (by have := n.toInt_lt; simp; omega)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Int16 := ⟨integerBetween (-2 ^ 15) (2 ^ 15 - 1)⟩
instance : Conforms Int16 :=
  ⟨fun n => validateJson_integer_between (lo := some (-2 ^ 15)) (hi := some (2 ^ 15 - 1))
    (by have := n.le_toInt; simp; omega) (by have := n.toInt_lt; simp; omega)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Int32 := ⟨integerBetween (-2 ^ 31) (2 ^ 31 - 1)⟩
instance : Conforms Int32 :=
  ⟨fun n => validateJson_integer_between (lo := some (-2 ^ 31)) (hi := some (2 ^ 31 - 1))
    (by have := n.le_toInt; simp; omega) (by have := n.toInt_lt; simp; omega)⟩

/-- `UInt64` and `Int64` are written as strings holding the number (RFC 7493
§2.2, formality-json), so their schema is `string`. 2020-12's `pattern`
would say which strings; this subset has no `pattern` (README.md, "The dialect").
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema UInt64 :=
  ⟨Schema.string (desc := some "An unsigned 64-bit integer, as a decimal string.")⟩
instance : Conforms UInt64 := ⟨fun _ => by
  simp only [schemaOf, HasSchema.schema, encode, encodeIntString]; exact validateJson_string_desc _ _⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Int64 :=
  ⟨Schema.string (desc := some "A signed 64-bit integer, as a decimal string.")⟩
instance : Conforms Int64 := ⟨fun _ => by
  simp only [schemaOf, HasSchema.schema, encode, encodeIntString]; exact validateJson_string_desc _ _⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {α : Type u} [HasSchema α] : HasSchema (List α) := ⟨Schema.array (schemaOf α)⟩
instance {α : Type u} [HasSchema α] [Encode α] [Conforms α] : Conforms (List α) :=
  ⟨fun as => validateJson_array_correct _ _ (validateArrayItems_of_forall _ _ (fun v hv => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv; exact Conforms.valid a) 0)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {α : Type u} [HasSchema α] : HasSchema (Array α) := ⟨Schema.array (schemaOf α)⟩
instance {α : Type u} [HasSchema α] [Encode α] [Conforms α] : Conforms (Array α) :=
  ⟨fun as => Conforms.valid (α := List α) as.toList⟩

/-- `Option α` as a *value*: `anyOf [α, null]` (`null` is `none`). As a
member it is also optional (`instFieldOption`).
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {α : Type u} [HasSchema α] : HasSchema (Option α) :=
  ⟨Schema.anyOfSchemas [schemaOf α, Schema.null]⟩
instance {α : Type u} [HasSchema α] [Encode α] [Conforms α] : Conforms (Option α) :=
  ⟨fun
    | none => validateJson_anyOf_correct _ _ Schema.null (by simp) validateJson_null none
    | some a => validateJson_anyOf_correct _ _ (schemaOf α) (by simp) (Conforms.valid a) none⟩

/-- **An `Option` field is not required**, and its present member is the
value's encoding — the correction to the fork, as an instance.
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance instFieldOption {α : Type u} [HasSchema α] : Field (Option α) :=
  ⟨schemaOf (Option α), false⟩

instance {α : Type u} [HasSchema α] [Encode α] [Conforms α] : ConformsField (Option α) where
  valid
    | none, _, h => nomatch h
    | some a, v, h => by
      simp only [encodeField, Option.some.injEq] at h
      subst h; exact Conforms.valid (some a)
  present h := nomatch h

/-- An `Option` field is optional. -/
theorem option_not_required {α : Type u} [HasSchema α] : Field.required (Option α) = false := rfl

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {α : Type u} {β : Type v} [HasSchema α] [HasSchema β] : HasSchema (α × β) :=
  ⟨Schema.tuple [schemaOf α, schemaOf β]⟩
instance {α : Type u} {β : Type v} [HasSchema α] [Encode α] [Conforms α] [HasSchema β] [Encode β]
    [Conforms β] : Conforms (α × β) :=
  ⟨fun (a, b) => validateJson_tuple_pair _ _ _ _ (Conforms.valid a) (Conforms.valid b)⟩

/-- Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {α : Type u} {β : Type v} [HasSchema α] [HasSchema β] : HasSchema (α ⊕ β) :=
  ⟨Schema.anyOfSchemas
    [Schema.object [("inl", schemaOf α)] ["inl"], Schema.object [("inr", schemaOf β)] ["inr"]]⟩
instance {α : Type u} {β : Type v} [HasSchema α] [Encode α] [Conforms α] [HasSchema β] [Encode β]
    [Conforms β] : Conforms (α ⊕ β) :=
  ⟨fun
    | .inl a => validateJson_anyOf_correct _ _ _ (List.Mem.head _)
        (Fits.validate (Fits.field (α := α) "inl" a)) none
    | .inr b => validateJson_anyOf_correct _ _ _ (List.Mem.tail _ (List.Mem.head _))
        (Fits.validate (Fits.field (α := β) "inr" b)) none⟩

/-- A `JsonValue` field is unconstrained: `{}`.
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema JsonValue := ⟨Schema.any⟩
instance : Conforms JsonValue := ⟨fun v => validateJson_any none v⟩

/-- `Json.Raw` (formality-json's carried-as-is opt-in) is unconstrained.
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance : HasSchema Raw := ⟨Schema.any⟩
instance : Conforms Raw := ⟨fun v => validateJson_any none v.value⟩

/-! ## `JsonValue.Bounded d`: a refinement 2020-12 cannot state

`Bounded d` is a JSON value with a proof that it nests at most `d` deep —
the type an MCP tool result's `"structuredContent"` will carry, so that a reply
is printable by construction (formality-rfc8259, `Rfc8259.Bounded`). 2020-12
has no keyword for nesting depth, so **its schema is `{}`, and the bound
lives in the type, not in the schema**: the schema over-approximates, by
exactly the bound. Two alternatives were rejected. An exact schema must
unroll the bound, which this dialect cannot do for objects
(`additionalProperties` is a boolean here, not a schema) and which no reader
in the stack could read back at `d = 509` (the reader's nesting bound is 64).
An arrays-only unroll is true and tighter than `{}`, but bounds arrays and
leaves objects open: a partial bound a consumer would misread as the bound.

What is stated, so that "over-approximates by exactly the bound" is a
theorem and not a comment:

* `bounded_schema_admits_all` — the schema admits **every** value: it says
  nothing, and a consumer may take nothing from it;
* `conformsBounded` — so every value of the type validates (the package's
  one direction, as for every type);
* `bounded_schema_forgets` — the schema does not depend on `d`: there is no
  bound in it to state wrongly;
* `bounded_encodes_iff` — what the type can write is **exactly** the values
  within `d`: the type adds the bound and nothing else, so between the schema
  (everything) and the type, the depth is the whole gap;
* `bounded_schema_incomplete` — and the gap is real, for every `d`: a value
  one level too deep validates and is no `Bounded d`'s encoding;
* `bounded_decode_ok`, `bounded_decode_of` — the reading side closes the
  gap: formality-json's decoder accepts exactly the values within `d` (that
  name no member twice, as for `JsonValue`). -/

open Rfc8259.JsonValue (Bounded) in
/-- **`Bounded d`'s schema is `{}`** — every JSON value
(`bounded_schema_admits_all`). True of the type (`conformsBounded`); the
bound, which no 2020-12 keyword states, is the type's (`bounded_encodes_iff`).
Exposed, as every instance is by default — rightly: a published schema is a
value ("What is exposed here"). -/
instance {d : Nat} : HasSchema (Bounded d) := ⟨Schema.any⟩

open Rfc8259.JsonValue (Bounded depth depthItems)

/-- **The schema of `Bounded d` admits every value.** What the published
`{}` means, stated: it carries no information about the bound, nor anything
else. -/
theorem bounded_schema_admits_all (d : Nat) (v : JsonValue) :
    validateJson (schemaOf (Bounded d)) v = .ok () :=
  validateJson_any none v

/-- Every `Bounded d` validates against `{}`. Named, so that what refuses a
wrong schema is a declaration a reader can find (the mutation table, B1). -/
instance conformsBounded {d : Nat} : Conforms (Bounded d) :=
  ⟨fun b => bounded_schema_admits_all d b.val⟩

/-- **The schema of `Bounded d` does not mention `d`.** Whatever the bound,
the published document is the same `{}` — so no consumer can be told a wrong
bound, and none may take what it reads there to carry one. -/
theorem bounded_schema_forgets (d e : Nat) : schemaOf (Bounded d) = schemaOf (Bounded e) := rfl

/-- **What `Bounded d` can write is exactly the values within `d`.** The
type refines "any JSON value" by the bound and by nothing else: with
`bounded_schema_admits_all`, the depth is the whole of the gap between the
type and its schema. -/
theorem bounded_encodes_iff {d : Nat} {v : JsonValue} :
    (∃ b : Bounded d, encode b = v) ↔ v.depth ≤ d := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.depth_le
  · intro h
    exact ⟨⟨v, h⟩, rfl⟩

/-- `n + 1` levels of arrays, `[[…[null]…]]`: the witness that a bound is
exceeded. -/
private def nestedArrays : Nat → JsonValue
  | 0 => .null
  | n + 1 => .arr [nestedArrays n]

private theorem depth_nestedArrays (n : Nat) : (nestedArrays n).depth = n + 1 := by
  induction n with
  | zero => simp [nestedArrays, depth]
  | succ n ih =>
    simp only [nestedArrays, depth, depthItems, ih]
    omega

/-- **The schema is not complete for `Bounded d`, for any `d`**: a value
nested `d + 1` deep validates against it and is no `Bounded d`'s encoding.
What a consumer must not assume away: that a value which validates against a
published schema containing `Bounded d` fits the type. The bound is the
type's, and the reader checks it (`bounded_decode_ok`), not the schema. -/
theorem bounded_schema_incomplete (d : Nat) :
    ∃ v : JsonValue, validateJson (schemaOf (Bounded d)) v = .ok () ∧
      ∀ b : Bounded d, encode b ≠ v := by
  refine ⟨nestedArrays d, bounded_schema_admits_all d _, fun b hb => ?_⟩
  have := bounded_encodes_iff.mp ⟨b, hb⟩
  rw [depth_nestedArrays] at this
  omega

/-- **What the decoder reads as `Bounded d` is within `d`**, names no member
twice (`Decode JsonValue`'s refusal), and is the value itself. -/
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
decoder accepts exactly the refinement the schema `{}` leaves out. -/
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

/-! ## `JsonValue.BoundedObject d`: a bounded object

`BoundedObject d` is `Bounded d` refined to objects that name no member twice.
Its schema is therefore the one MCP's `"structuredContent"` is declared with in
the 2026-07-28 schema, `{"type":"object"}` open — not `{}`. The schema and the
type agree in the direction that matters (every value validates,
`conformsBoundedObject`), and the schema has the object rule the type has
(`boundedObject_schema_only_objects`). 2020-12 still cannot state the depth,
so the bound is the type's, exactly as for `Bounded`. -/

open Rfc8259.JsonValue (BoundedObject) in
/-- **`BoundedObject d`'s schema is an open object.** -/
instance {d : Nat} : HasSchema (BoundedObject d) := ⟨Schema.openObject []⟩

open Rfc8259.JsonValue (BoundedObject) in
/-- **The published schema says `type: object`** — the refinement
`BoundedObject` makes, stated where a consumer reads it. -/
theorem boundedObject_schema_type (d : Nat) :
    (schemaOf (BoundedObject d)).type = [.object] := rfl

open Rfc8259.JsonValue (BoundedObject) in
/-- **Every `BoundedObject` validates against its schema.** -/
theorem boundedObject_schema_admits {d : Nat} (b : BoundedObject d) :
    validateJson (schemaOf (BoundedObject d)) b.val = .ok () := by
  obtain ⟨ms, hms⟩ := b.isObject
  rw [hms]
  change validateJson (Schema.openObject []) (.obj ms) = .ok ()
  apply validateJson_openObject_correct [] [] ms
  · have hd := b.distinct
    rw [hms, JsonValue.duplicateName?_eq, JsonValue.names_obj] at hd
    exact (Parse.firstRepeated_eq_none_iff _).mp hd
  · simp [checkRequired]
  · simp [validateProps]

open Rfc8259.JsonValue (BoundedObject) in
/-- Every `BoundedObject d` validates against `{"type":"object"}`. -/
instance conformsBoundedObject {d : Nat} : Conforms (BoundedObject d) :=
  ⟨fun b => boundedObject_schema_admits b⟩

open Rfc8259.JsonValue (BoundedObject) in
/-- **What the schema admits is an object**: the object rule the type carries
is also the schema's. This is what `{}` lacks, and what refutes it as the
schema of a bounded object (`JsonSchemaTest.boundedObjectTruthSpec`). -/
theorem boundedObject_schema_only_objects {d : Nat} {v : JsonValue}
    (h : validateJson (schemaOf (BoundedObject d)) v = .ok ()) :
    ∃ ms, v = .obj ms :=
  validateJson_type_object_complete rfl h

end Json.Schema
