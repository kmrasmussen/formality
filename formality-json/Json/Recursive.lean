-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Tagged
public import Json.Instances
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Json.Tagged
import all Json.Instances

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Codecs for recursive types: total, by well-founded recursion

A decoder for `inductive Tree | leaf | node (kids : List Tree)` must call
itself on the JSON values inside the one it reads. Lean's own `deriving
FromJson` writes a `partial def` for that — an opaque constant, about which
nothing can be proved. This module is what lets `deriving Json.Decode` write an
ordinary `def` instead, by **well-founded recursion on `sizeOf` of the
`JsonValue`**, and `deriving Json.LawfulCodec` prove its round trip.

## A decoder is handed only values inside its root

`Sub P` is a JSON value whose size satisfies `P`, a downward-closed set of
sizes (`Down`), and `Below P α` a decoder of such values. The derived decoder
of a recursive type, `inductive Tree | leaf | node (l r : Tree)`, is

```lean
def Tree.jsonDecode (v : JsonValue) : Except DecodeError Tree :=
  Json.Rec.decodeTaggedLe (Tree.jsonReaderRec (P := (· < sizeOf v)) fun w => Tree.jsonDecode w.1)
    v (fun _ h => h)
termination_by sizeOf v
decreasing_by all_goals exact (‹Json.Rec.Sub _›).2
```

where `Tree.jsonReaderRec rec` is the decoder with the recursive call **taken
as a parameter** `rec : Below P Tree`. The combinators here (`RReader.field`,
`Below.list`, `decodeObjectLe`, `untagLe`, …) only ever hand `rec` a value
they found *inside* the one being read, and say so in its type: `memberLe`
returns a member's value as a `Sub P` because it was found in a member list
whose size is in `P`; `Below.list` hands each element of an array on under the
array's bound. So the recursive call `Tree.jsonDecode w.1` carries its own
proof `w.2 : sizeOf w.1 < sizeOf v`, and the definition is well-founded.

## Nothing is measured at run time

The bound is a **predicate** (`P : Nat → Prop` for JSON values, `P : α → Prop`
for encoded values) and every proof about it a `Prop`, so the compiler erases
all of it: no `sizeOf` is computed while encoding or decoding, and none
*could* be — `sizeOf` has no compiled code. That is a requirement, not an
optimisation: an earlier draft of this module carried the bound as a `Nat`
(`sizeOf v`), and whether the compiler could drop it depended on its arity
reduction; for a parametric type (`Rose α`) it could not, and the derived
decoder failed to compile. A predicate cannot be computed, so the question does
not arise. `sizeOf` appears only in lemmas (`Within`).

## Encoders, the same way

`EncBelow P α` encodes the values of `α` satisfying `P`. The derived encoder
of that tree type passes each field with the proof that it satisfies its shape's
predicate — `Within` turns "this field is smaller than the constructor it came
from" into it — and the container encoders (`EncBelow.list`, `.array`,
`.optionValue`) hand the elements on with theirs.

## The proof, once

`AgreeLe` is `Json.Agree` (`Json.Object`) for bounded readers, with the same
three rules; `Lawful e d` says a bounded decoder inverts a bounded encoder on
every value the bound admits. The containers' laws (`Lawful.list`,
`Lawful.array`, `Lawful.optionValue`, `LawfulF.required`, `LawfulF.option`,
`LawfulF.plain`) compose, so `List (Option Tree)` needs no lemma of its own.
A derived recursive `LawfulCodec` proof is: an induction hypothesis for every
smaller value (`Lawful.self`), the containers' laws over it, the `AgreeLe`
rules in field order, and `decodeObjectLe_agree` / `decodeTaggedLe_fields`.

## The same wire form, and the same refusals, as a flat type

A recursive type is written exactly as a flat one would be (a structure an
object, a constructor tagged, `List` an array, an absent `Option` member
absent), and refused with exactly the same `DecodeError` (path and reason).
That is not left to inspection: each bounded combinator is **proved equal to
its unbounded counterpart** when handed the unbounded codec — decoders
(`memberLe_val`, `Below.list_coherent`, `Below.array_coherent`,
`Below.option_coherent`, `Below.required_coherent`, `RReader.field_coherent`,
`decodeObjectLe_coherent`, `decodeTaggedLe_coherent`) and encoders
(`EncBelow.list_coherent`, `.array_coherent`, `.optionValue_coherent`,
`.option_coherent`, `.required_coherent`). So a field's bytes and a refusal's
JSON Pointer do not depend on whether its type is recursive.
-/

namespace Json.Rec

universe u

open Rfc8259 (JsonValue)

/-! ## Bounds -/

/-- **A size bound for JSON values**: a set of sizes closed downwards, so what
is inside a value within the bound is within it too. A `Prop`, so erased. -/
class Down (P : Nat → Prop) : Prop where
  down : ∀ {m k : Nat}, m < k → P k → P m

/-- The bound of a decoder's root `v`: everything strictly smaller. -/
instance (n : Nat) : Down (· < n) := ⟨fun h hk => Nat.lt_trans h hk⟩

/-- Everything strictly inside `v` is within `P`: what a reader needs of the
value it is handed (the root itself need not be within `P`).

`@[expose]`d: a specification, and the derive handler's interface — a
derived recursive decoder, written into the deriving module, discharges
`Inside` by unfolding it. Measured: hidden, no package in the
tree failed (none outside this one derives a recursive type), and this
package's client `test/JsonDeriveClient.lean` did. -/
@[expose] def Inside (P : Nat → Prop) (v : JsonValue) : Prop := ∀ m, m < sizeOf v → P m

/-- A JSON value within the bound `P`. -/
abbrev Sub (P : Nat → Prop) : Type := { v : JsonValue // P (sizeOf v) }

/-- A decoder of the values within `P`. -/
abbrev Below (P : Nat → Prop) (α : Type u) : Type u := Sub P → Except DecodeError α

/-- A member decoder (`none`: the member is absent) of values within `P`. -/
abbrev FieldBelow (P : Nat → Prop) (α : Type u) : Type u :=
  Option (Sub P) → Except DecodeError α

/-- An encoder of the values of `α` satisfying `P`. -/
abbrev EncBelow {α : Type u} (P : α → Prop) : Type u := (a : α) → P a → JsonValue

/-- A member encoder (`none`: leave the member out) of the values satisfying
`P`. -/
abbrev EncFieldBelow {α : Type u} (P : α → Prop) : Type u := (a : α) → P a → Option JsonValue

theorem Sub.inside {P : Nat → Prop} [Down P] (w : Sub P) : Inside P w.1 :=
  fun _ h => Down.down h w.2

/-! ## Members, found with their bound -/

/-- The value of the first member named `k`, with the bound of the member
list it was found in. `member?`, carrying a proof (`memberLe_val`). -/
def memberLe {P : Nat → Prop} [Down P] : (ms : Members) → P (sizeOf ms) → String → Option (Sub P)
  | [], _, _ => none
  | (k', v) :: ms, h, k =>
    if k' = k then some ⟨v, Down.down (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega) h⟩
    else memberLe ms (Down.down (by simp only [List.cons.sizeOf_spec]; omega) h) k

/-- **`memberLe` finds what `member?` finds.** -/
theorem memberLe_val {P : Nat → Prop} [Down P] (ms : Members) (h : P (sizeOf ms)) (k : String) :
    (memberLe ms h k).map Subtype.val = member? ms k := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    rw [member?_cons]
    unfold memberLe
    split <;> simp_all

/-! ## Bounded readers -/

/-- A reader of member lists within `P` (`Json.Reader`, bounded).
`@[expose]`d: a type alias must reduce for a client's derived reader to
typecheck against it. -/
@[expose] def RReader (P : Nat → Prop) (α : Type u) : Type u :=
  (ms : Members) → P (sizeOf ms) → Except DecodeError α

namespace RReader

/-- Read nothing, return `a`. -/
@[inline] def pure {P : Nat → Prop} {α : Type u} (a : α) : RReader P α := fun _ _ => .ok a

/-- Read a function and an argument, apply. The first refusal wins. -/
@[inline] def ap {P : Nat → Prop} {α β : Type u} (rf : RReader P (α → β)) (ra : RReader P α) :
    RReader P β :=
  fun ms h =>
    match rf ms h with
    | .error e => .error e
    | .ok f =>
      match ra ms h with
      | .error e => .error e
      | .ok a => .ok (f a)

/-- Read the member named `k` with `d`. A refusal is located at `k`. -/
@[inline] def field {P : Nat → Prop} [Down P] {α : Type u} (k : String) (d : FieldBelow P α) :
    RReader P α :=
  fun ms h => (d (memberLe ms h k)).mapError (DecodeError.within (.member k))

end RReader

/-- **Read an object** with `r`, refusing one that names a member twice
(`json-unique-names`, as `Json.decodeObject`). -/
def decodeObjectLe {P : Nat → Prop} {α : Type u} (r : RReader P α) :
    (v : JsonValue) → Inside P v → Except DecodeError α
  | .obj ms, h =>
    match Parse.firstRepeated (names ms) with
    | some k => .error (.here (.duplicate k))
    | none => r ms (h _ (by simp only [JsonValue.obj.sizeOf_spec]; omega))
  | v, _ => mismatch .object v

/-! ## Bounded field decoders: the containers -/

namespace Below

/-- A required member: absent is `Reason.missing`. -/
@[inline] def required {P : Nat → Prop} {α : Type u} (d : Below P α) : FieldBelow P α
  | none => .error (.here .missing)
  | some w => d w

/-- An `Option` value: `null` is `none`. -/
@[inline] def optionValue {P : Nat → Prop} {α : Type u} (d : Below P α) : Below P (Option α)
  | ⟨.null, _⟩ => .ok none
  | w => some <$> d w

/-- An `Option` member: absent, or `null`, is `none`. -/
@[inline] def option {P : Nat → Prop} {α : Type u} (d : Below P α) : FieldBelow P (Option α)
  | none => .ok none
  | some w => optionValue d w

/-- The items of an array from position `i` (`Json.decodeItems`, bounded). -/
def items {P : Nat → Prop} [Down P] {α : Type u} (d : Below P α) (i : Nat) :
    (vs : List JsonValue) → P (sizeOf vs) → Except DecodeError (List α)
  | [], _ => .ok []
  | v :: vs, h =>
    match d ⟨v, Down.down (by simp only [List.cons.sizeOf_spec]; omega) h⟩ with
    | .error e => .error (e.within (.index i))
    | .ok a =>
      match items d (i + 1) vs (Down.down (by simp only [List.cons.sizeOf_spec]; omega) h) with
      | .error e => .error e
      | .ok as => .ok (a :: as)

/-- A `List`: an array, each element read under the array's bound. -/
@[inline] def list {P : Nat → Prop} [Down P] {α : Type u} (d : Below P α) : Below P (List α)
  | ⟨.arr vs, h⟩ => items d 0 vs (Down.down (by simp only [JsonValue.arr.sizeOf_spec]; omega) h)
  | ⟨v, _⟩ => mismatch .array v

/-- An `Array`: as a `List`. -/
@[inline] def array {P : Nat → Prop} [Down P] {α : Type u} (d : Below P α) : Below P (Array α) :=
  fun w => List.toArray <$> list d w

end Below

/-- A member read by its type's own (unbounded) member decoder: a field that is
not recursive. -/
@[inline] def FieldBelow.plain {P : Nat → Prop} {α : Type u} [DecodeField α] : FieldBelow P α :=
  fun w => decodeField (w.map Subtype.val)

/-- A type's own decoder, bounded (`Json.decode`, on the value inside the
bound). -/
@[inline] def Below.ofDecode {P : Nat → Prop} {α : Type u} [Decode α] : Below P α :=
  fun w => decode w.1

/-! ## An omitted-default member (`@[json_omit_default]`), bounded

The same rule as the flat one (`Json.memberOfDefault`, `Json.Reader.fieldDefault`):
a value equal to its field's default writes no member, and absence reads the
default. The encoder is the *value* encoder (`encode`, not `encodeField`), so a
`none : Option α` defaulted to something other than `none` is still written —
otherwise an absent member would decode to a value the encoding never produced.
-/

/-- **An omitted-default member's encoder**: the value equal to the default
writes no member. -/
def EncFieldBelow.omitDefault {α : Type u} {P : α → Prop} [DecidableEq α] (e : EncBelow P) (d : α) :
    EncFieldBelow P :=
  fun a h => if a = d then none else some (e a h)

/-- **An omitted-default member's decoder**: absence is the default, presence is
the shape's own bounded decoder. -/
@[inline] def FieldBelow.omitDefault {P : Nat → Prop} {α : Type u} (d : Below P α) (dflt : α) :
    FieldBelow P α
  | none => .ok dflt
  | some w => d w

/-! ## Bounded tagged values -/

/-- How one constructor is read, its payload bounded (`Json.Alt`, bounded). -/
structure AltLe (P : Nat → Prop) (α : Type u) where
  /-- The constructor's name on the wire. -/
  tag : String
  /-- Read the payload. -/
  read : Option (Sub P) → Except DecodeError α

namespace AltLe

/-! `nullary` and `fields` are `@[expose]`d for the reason `Json.Alt`'s are:
the recursive derive handler's proofs, written into the deriving module, close
"this constructor's alternative is the one `List.find?` returns" by `rfl`
through them (`decodeTaggedLe_nullary`'s hypothesis). Measured:
hidden, the tree built — no module outside this package derives a recursive
type with tagged constructors — and `test/JsonDeriveClient.lean` failed. -/

/-- A constructor without fields: the string form only. -/
@[expose] def nullary {P : Nat → Prop} {α : Type u} (tag : String) (a : α) : AltLe P α :=
  ⟨tag, fun | none => .ok a | some _ => .error (.here .badTag)⟩

/-- A constructor with named fields: an object payload, read by `r`. -/
@[expose] def fields {P : Nat → Prop} [Down P] {α : Type u} (tag : String) (r : RReader P α) : AltLe P α :=
  ⟨tag, fun | some p => decodeObjectLe r p.1 p.inside | none => .error (.here .badTag)⟩

end AltLe

/-- The tag and payload of a tagged value, the payload with its bound
(`Json.untag`, bounded). -/
def untagLe {P : Nat → Prop} : (v : JsonValue) → Inside P v →
    Except DecodeError (String × Option (Sub P))
  | .str t, _ => .ok (t, none)
  | .obj [(t, p)], h =>
    .ok (t, some ⟨p, h _ (by
      simp only [JsonValue.obj.sizeOf_spec, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)⟩)
  | _, _ => .error (.here .badTag)

/-- **Read a tagged value** (`Json.decodeTagged`, bounded). -/
def decodeTaggedLe {P : Nat → Prop} {α : Type u} (alts : List (AltLe P α)) (v : JsonValue)
    (hv : Inside P v) : Except DecodeError α :=
  match untagLe v hv with
  | .error e => .error e
  | .ok (t, p) =>
    match alts.find? (·.tag == t) with
    | none => .error (.here (.unknownTag t))
    | some alt =>
      match p with
      | none => alt.read none
      | some _ => (alt.read p).mapError (DecodeError.within (.member t))

/-! ## Bounded encoders -/

/-- The member `k` of an encoded value (`none`: absent). `Json.memberOf k a`
is `memberOfVal k (encodeField a)` (`memberOf_eq`). -/
def memberOfVal (k : String) : Option JsonValue → Members
  | none => []
  | some v => [(k, v)]

theorem memberOf_eq {α : Type u} [EncodeField α] (k : String) (a : α) :
    memberOf k a = memberOfVal k (encodeField a) := (rfl)

namespace EncBelow

/-- A `List`: an array, each element encoded with its own bound. -/
def list {α : Type u} {P : α → Prop} (e : EncBelow P) :
    EncBelow (fun l : List α => ∀ c ∈ l, P c) :=
  fun l h => .arr (l.attach.map fun ⟨c, hc⟩ => e c (h c hc))

/-- An `Array`: as a `List`. -/
def array {α : Type u} {P : α → Prop} (e : EncBelow P) :
    EncBelow (fun a : Array α => ∀ c ∈ a.toList, P c) :=
  fun a h => list e a.toList h

/-- An `Option` value: `none` is `null`. -/
def optionValue {α : Type u} {P : α → Prop} (e : EncBelow P) :
    EncBelow (fun o : Option α => ∀ c, o = some c → P c)
  | none, _ => .null
  | some a, h => e a (h a rfl)

/-- A required member: always present. -/
def required {α : Type u} {P : α → Prop} (e : EncBelow P) : EncFieldBelow P :=
  fun a h => some (e a h)

/-- An `Option` member: `none` is absent. -/
def option {α : Type u} {P : α → Prop} (e : EncBelow P) :
    EncFieldBelow (fun o : Option α => ∀ c, o = some c → P c)
  | none, _ => none
  | some a, h => some (e a (h a rfl))

end EncBelow

/-- A member written by its type's own member encoder: a field that is not
recursive, so it needs no bound. -/
@[inline] def EncFieldBelow.plain {α : Type u} [EncodeField α] : EncFieldBelow (fun _ : α => True) :=
  fun a _ => encodeField a

/-! ## `Within`: from "smaller than the constructor" to a shape's bound -/

/-- Every value of `α` smaller than `n` satisfies `P`.

`@[expose]`d: a specification, and the derive handler's interface — the
derived recursive encoder applies `Within.self`, `Within.list`, … to a
constructor's fields, which typechecks only if `Within` unfolds to its `∀`
(measured by `test/JsonDeriveClient.lean`). -/
@[expose] def Within {α : Type u} [SizeOf α] (n : Nat) (P : α → Prop) : Prop := ∀ a, sizeOf a < n → P a

namespace Within

/-- The recursive field itself: smaller than `n`. -/
theorem self {α : Type u} [SizeOf α] {n : Nat} : Within (α := α) n (fun c => sizeOf c < n) :=
  fun _ h => h

theorem list {α : Type u} [SizeOf α] {n : Nat} {P : α → Prop} (h : Within n P) :
    Within n (fun l : List α => ∀ c ∈ l, P c) :=
  fun _ hl c hc => h c (Nat.lt_trans (List.sizeOf_lt_of_mem hc) hl)

theorem array {α : Type u} [SizeOf α] {n : Nat} {P : α → Prop} (h : Within n P) :
    Within n (fun a : Array α => ∀ c ∈ a.toList, P c) := by
  intro a ha c hc
  apply h c
  have := List.sizeOf_lt_of_mem hc
  cases a; simp only [Array.mk.sizeOf_spec] at ha; simp only at this; omega

theorem option {α : Type u} [SizeOf α] {n : Nat} {P : α → Prop} (h : Within n P) :
    Within n (fun o : Option α => ∀ c, o = some c → P c) := by
  intro o ho c hc
  subst hc
  apply h c
  simp only [Option.some.sizeOf_spec] at ho; omega

/-- A field that is not recursive needs no bound. -/
theorem plain {α : Type u} [SizeOf α] {n : Nat} : Within (α := α) n (fun _ => True) :=
  fun _ _ => trivial

end Within

/-! ## Laws -/

/-! `DecodesTo`, `Lawful` and `NonNull` are `@[expose]`d as specifications: a
`Prop`'s body is its meaning, and a client states the bounded round trip in
them. No client unfolds them today (measured); `FieldDecodesTo`
and `LawfulF`, the member-level forms, are internal to the handler's proofs
and stay hidden. -/

/-- `d` reads `v` as `a`, whatever bound `v` is handed on with. -/
@[expose] def DecodesTo {P : Nat → Prop} {α : Type u} (d : Below P α) (v : JsonValue) (a : α) : Prop :=
  ∀ w : Sub P, w.1 = v → d w = .ok a

/-- `d` reads the member `e` (`none`: absent) as `a`. -/
def FieldDecodesTo {P : Nat → Prop} {α : Type u} (d : FieldBelow P α) (e : Option JsonValue)
    (a : α) : Prop :=
  ∀ w : Option (Sub P), w.map Subtype.val = e → d w = .ok a

/-- **The bounded round trip**: `d` reads back what `e` writes, for every
value `e` admits. -/
@[expose] def Lawful {Q : Nat → Prop} {α : Type u} {P : α → Prop} (e : EncBelow P) (d : Below Q α) : Prop :=
  ∀ a (h : P a), DecodesTo d (e a h) a

/-- The bounded round trip at member level. -/
def LawfulF {Q : Nat → Prop} {α : Type u} {P : α → Prop} (e : EncFieldBelow P)
    (d : FieldBelow Q α) : Prop :=
  ∀ a (h : P a), FieldDecodesTo d (e a h) a

/-- `e` never writes `null`: what makes `Option`'s `null` unambiguous. -/
@[expose] def NonNull {α : Type u} {P : α → Prop} (e : EncBelow P) : Prop :=
  ∀ a (h : P a), e a h ≠ .null

namespace Lawful

/-- **The induction hypothesis, as a law**: a decoder that inverts an encoder
on every smaller value. -/
theorem self {Q : Nat → Prop} {α : Type u} [SizeOf α] {n : Nat} {enc : α → JsonValue}
    {dec : JsonValue → Except DecodeError α}
    (ih : ∀ c : α, sizeOf c < n → dec (enc c) = .ok c) :
    Lawful (Q := Q) (P := fun c => sizeOf c < n) (fun c _ => enc c) (fun w => dec w.1) :=
  fun c hc w hw => by show dec w.1 = _; rw [hw]; exact ih c hc

theorem items {Q : Nat → Prop} [Down Q] {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) (i : Nat) (l : List α) (hb : ∀ c ∈ l, P c)
    (hs : Q (sizeOf (l.attach.map fun x => e x.1 (hb x.1 x.2)))) :
    Below.items d i (l.attach.map fun x => e x.1 (hb x.1 x.2)) hs = .ok l := by
  induction l generalizing i with
  | nil => rfl
  | cons c l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map] at hs ⊢
    unfold Below.items
    rw [hl c (hb c List.mem_cons_self) _ rfl]
    simp only
    have := ih (i + 1) (fun x hx => hb x (List.mem_cons_of_mem c hx))
      (Down.down (by simp only [List.cons.sizeOf_spec, Function.comp_def]; omega) hs)
    simp only [Function.comp_def] at this ⊢
    rw [this]

theorem list {Q : Nat → Prop} [Down Q] {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) : Lawful (EncBelow.list e) (Below.list d) := by
  intro l h w hw
  obtain ⟨v, hv⟩ := w
  subst hw
  exact items hl 0 l h _

theorem array {Q : Nat → Prop} [Down Q] {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) : Lawful (EncBelow.array e) (Below.array d) := by
  intro a h w hw
  show List.toArray <$> Below.list d w = _
  rw [list hl a.toList h w hw]
  rfl

theorem optionValue {Q : Nat → Prop} {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) (hn : NonNull e) :
    Lawful (EncBelow.optionValue e) (Below.optionValue d) := by
  intro a h w hw
  cases a with
  | none =>
    obtain ⟨v, hv⟩ := w
    simp only [EncBelow.optionValue] at hw; subst hw; rfl
  | some c =>
    have hne := hn c (h c rfl)
    simp only [EncBelow.optionValue] at hw
    have hd := hl c (h c rfl) w hw
    obtain ⟨v, hv⟩ := w
    simp only at hw; subst hw
    unfold Below.optionValue
    split
    · rename_i heq; simp only [Subtype.mk.injEq] at heq; exact absurd heq hne
    · rw [hd]; rfl

/-- A field that is not recursive, under the bound `True`: its type's own
decoder inverts its own encoder (the flat `LawfulCodec`). -/
theorem codec {Q : Nat → Prop} {α : Type u} [Encode α] [Decode α] [LawfulCodec α] :
    Lawful (Q := Q) (P := fun _ : α => True) (fun a _ => encode a) (Below.ofDecode) :=
  fun a _ w hw => by
    show decode w.1 = .ok a
    rw [hw, LawfulCodec.decode_encode]

end Lawful

namespace NonNull

theorem list {α : Type u} {P : α → Prop} (e : EncBelow P) : NonNull (EncBelow.list e) :=
  fun _ _ h => nomatch h

theorem array {α : Type u} {P : α → Prop} (e : EncBelow P) : NonNull (EncBelow.array e) :=
  fun _ _ h => nomatch h

/-- The recursive type's own encoder never writes `null` (its `NeverNull`). -/
theorem self {α : Type u} {P : α → Prop} {enc : α → JsonValue} (h : ∀ a, enc a ≠ .null) :
    NonNull (P := P) (fun c _ => enc c) :=
  fun a _ => h a

end NonNull

namespace LawfulF

theorem required {Q : Nat → Prop} {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) : LawfulF (EncBelow.required e) (Below.required d) := by
  intro a h w hw
  match w, hw with
  | some w, hw =>
    simp only [Option.map_some, EncBelow.required, Option.some.injEq] at hw
    exact hl a h w hw

theorem option {Q : Nat → Prop} {α : Type u} {P : α → Prop} {e : EncBelow P}
    {d : Below Q α} (hl : Lawful e d) (hn : NonNull e) :
    LawfulF (EncBelow.option e) (Below.option d) := by
  intro a h w hw
  cases a with
  | none =>
    match w, hw with
    | none, _ => rfl
  | some c =>
    match w, hw with
    | some w, hw =>
      simp only [Option.map_some, EncBelow.option, Option.some.injEq] at hw
      exact Lawful.optionValue hl hn (some c) h w hw

/-- A field that is not recursive: its type's own member law. -/
theorem plain {Q : Nat → Prop} {α : Type u} [EncodeField α] [DecodeField α] [LawfulField α] :
    LawfulF (Q := Q) (α := α) EncFieldBelow.plain FieldBelow.plain := by
  intro a _ w hw
  simp only [FieldBelow.plain, EncFieldBelow.plain] at hw ⊢
  rw [hw]; exact LawfulField.decodeField_encodeField a

/-- **An omitted-default member's law**: a bounded encoder and decoder round
trip through the omission. Away from the default it is the underlying law; at
the default the encoder writes nothing and the decoder returns it. -/
theorem omitDefault {Q : Nat → Prop} {α : Type u} {P : α → Prop} [DecidableEq α]
    {e : EncBelow P} {d : Below Q α} (hl : Lawful e d) (dflt : α) :
    LawfulF (EncFieldBelow.omitDefault e dflt) (FieldBelow.omitDefault d dflt) := by
  intro a h w hw
  by_cases hda : a = dflt
  · subst hda
    have : EncFieldBelow.omitDefault e a a h = none := by simp [EncFieldBelow.omitDefault]
    rw [this] at hw
    cases w with
    | none => rfl
    | some w => simp at hw
  · have : EncFieldBelow.omitDefault e dflt a h = some (e a h) := by
      simp [EncFieldBelow.omitDefault, hda]
    rw [this] at hw
    cases w with
    | none => simp at hw
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hw
      exact hl a h w hw

end LawfulF

/-! ## `AgreeLe`: a writer and a bounded reader that fit -/

/-- **The members `ms` and the bounded reader `r` fit, at `a`** (`Json.Agree`,
bounded): `ms` names only `keys`, which are distinct, and `r` returns `a` from
every member list within the bound that agrees with `ms` on `keys`. -/
structure AgreeLe {P : Nat → Prop} {α : Type u} (keys : List String) (ms : Members)
    (r : RReader P α) (a : α) : Prop where
  names_sub : (names ms).Sublist keys
  nodup : keys.Nodup
  reads : ∀ ms' : Members, ∀ h : P (sizeOf ms'),
    (∀ k ∈ keys, member? ms' k = member? ms k) → r ms' h = .ok a

namespace AgreeLe

theorem nil {P : Nat → Prop} {α : Type u} (a : α) : AgreeLe (P := P) [] [] (RReader.pure a) a :=
  ⟨List.Sublist.slnil, List.nodup_nil, fun _ _ _ => rfl⟩

/-- One member, from its bounded member law. -/
theorem field {Q : Nat → Prop} [Down Q] {α : Type u} {P : α → Prop} {e : EncFieldBelow P}
    {d : FieldBelow Q α} (k : String) (hl : LawfulF e d) (a : α) (h : P a) :
    AgreeLe [k] (memberOfVal k (e a h)) (RReader.field k d) a := by
  have hm : member? (memberOfVal k (e a h)) k = e a h := by
    unfold memberOfVal
    cases e a h <;> simp [member?_cons, member?_nil]
  refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  · unfold memberOfVal
    cases e a h <;> simp [names]
  · intro ms' hs hk
    have := hk k (by simp)
    simp only [RReader.field]
    rw [hl a h (memberLe ms' hs k) (by rw [memberLe_val, this, hm])]
    rfl

/-- Two groups of members with no name in common. -/
theorem seq {P : Nat → Prop} {α β : Type u} {ks₁ ks₂ : List String} {m₁ m₂ : Members}
    {r₁ : RReader P (α → β)} {r₂ : RReader P α} {f : α → β} {a : α}
    (h₁ : AgreeLe ks₁ m₁ r₁ f) (h₂ : AgreeLe ks₂ m₂ r₂ a) (hd : ∀ k ∈ ks₂, k ∉ ks₁) :
    AgreeLe (ks₁ ++ ks₂) (m₁ ++ m₂) (r₁.ap r₂) (f a) := by
  have out₁ : ∀ k, k ∉ ks₁ → member? m₁ k = none := fun k hk =>
    member?_eq_none (fun hm => hk (h₁.names_sub.subset hm))
  have out₂ : ∀ k, k ∉ ks₂ → member? m₂ k = none := fun k hk =>
    member?_eq_none (fun hm => hk (h₂.names_sub.subset hm))
  refine ⟨?_, ?_, ?_⟩
  · simp only [names, List.map_append]
    exact h₁.names_sub.append h₂.names_sub
  · exact List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup,
      fun x hx y hy hxy => hd y hy (hxy ▸ hx)⟩
  · intro ms' hs h
    have e₁ : r₁ ms' hs = .ok f := h₁.reads ms' hs fun k hk => by
      rw [h k (List.mem_append_left _ hk), member?_append]
      have : k ∉ ks₂ := fun h2 => hd k h2 hk
      rw [out₂ k this]; cases member? m₁ k <;> rfl
    have e₂ : r₂ ms' hs = .ok a := h₂.reads ms' hs fun k hk => by
      rw [h k (List.mem_append_right _ hk), member?_append, out₁ k (hd k hk)]; rfl
    simp only [RReader.ap, e₁, e₂]

theorem names_nodup {P : Nat → Prop} {α : Type u} {keys : List String} {ms : Members}
    {r : RReader P α} {a : α} (h : AgreeLe keys ms r a) : (names ms).Nodup :=
  h.names_sub.nodup h.nodup

end AgreeLe

/-- **An object of fitting members decodes**, whatever bound it is read
under. The equation `hv` states the object's shape without rewriting the
bound's proof. -/
theorem decodeObjectLe_agree {P : Nat → Prop} {α : Type u} {keys : List String} {ms : Members}
    {r : RReader P α} {a : α} {v : JsonValue} (h : AgreeLe keys ms r a) (hv : v = .obj ms)
    (hb : Inside P v) : decodeObjectLe r v hb = .ok a := by
  subst hv
  have hn : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr h.names_nodup
  simp only [decodeObjectLe, hn]
  exact h.reads ms _ fun _ _ => rfl

theorem decodeTaggedLe_nullary {P : Nat → Prop} {α : Type u} {alts : List (AltLe P α)}
    {t : String} {a : α} {v : JsonValue} (hv : v = encodeTag t none) (hb : Inside P v)
    (h : alts.find? (·.tag == t) = some (AltLe.nullary t a)) :
    decodeTaggedLe alts v hb = .ok a := by
  subst hv
  simp only [decodeTaggedLe, encodeTag, untagLe, h]
  rfl

theorem decodeTaggedLe_fields {P : Nat → Prop} [Down P] {α : Type u} {alts : List (AltLe P α)}
    {t : String} {keys : List String} {ms : Members} {r : RReader P α} {a : α} {v : JsonValue}
    (hv : v = encodeTag t (some (.obj ms))) (hb : Inside P v)
    (h : alts.find? (·.tag == t) = some (AltLe.fields t r)) (ha : AgreeLe keys ms r a) :
    decodeTaggedLe alts v hb = .ok a := by
  subst hv
  simp only [decodeTaggedLe, encodeTag, untagLe, h, AltLe.fields]
  rw [decodeObjectLe_agree ha rfl]
  rfl

/-! ## Coherence: bounded is unbounded, on the wire and in every refusal -/

theorem Below.items_coherent {P : Nat → Prop} [Down P] {α : Type u} [Decode α] (i : Nat)
    (vs : List JsonValue) (h : P (sizeOf vs)) :
    Below.items (Below.ofDecode (α := α)) i vs h = decodeItems i vs := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    unfold Below.items decodeItems
    simp only [Below.ofDecode, ih]
    rfl

/-- **The bounded `List` decoder is `Decode (List α)`**, refusals included. -/
theorem Below.list_coherent {P : Nat → Prop} [Down P] {α : Type u} [Decode α] (w : Sub P) :
    Below.list (Below.ofDecode (α := α)) w = decode (α := List α) w.1 := by
  obtain ⟨v, h⟩ := w
  cases v
  case arr vs => exact Below.items_coherent 0 _ _
  all_goals rfl

theorem Below.array_coherent {P : Nat → Prop} [Down P] {α : Type u} [Decode α] (w : Sub P) :
    Below.array (Below.ofDecode (α := α)) w = decode (α := Array α) w.1 := by
  show List.toArray <$> _ = List.toArray <$> _
  rw [Below.list_coherent]

theorem Below.optionValue_coherent {P : Nat → Prop} {α : Type u} [Decode α] (w : Sub P) :
    Below.optionValue (Below.ofDecode (α := α)) w = decode (α := Option α) w.1 := by
  obtain ⟨v, h⟩ := w
  cases v <;> rfl

/-- **The bounded `Option` member decoder is `DecodeField (Option α)`.** -/
theorem Below.option_coherent {P : Nat → Prop} {α : Type u} [Decode α] (w : Option (Sub P)) :
    Below.option (Below.ofDecode (α := α)) w = decodeField (α := Option α) (w.map Subtype.val) := by
  cases w with
  | none => rfl
  | some w => exact Below.optionValue_coherent w

theorem Below.required_coherent {P : Nat → Prop} {α : Type u} [Decode α] (w : Option (Sub P)) :
    Below.required (Below.ofDecode (α := α)) w = decodeField (α := α) (w.map Subtype.val) := by
  cases w <;> rfl

/-- **A bounded field reads what `Reader.field` reads.** -/
theorem RReader.field_coherent {P : Nat → Prop} [Down P] {α : Type u} [DecodeField α]
    (k : String) (ms : Members) (h : P (sizeOf ms)) :
    RReader.field k (FieldBelow.plain (P := P) (α := α)) ms h = Reader.field k ms := by
  simp only [RReader.field, FieldBelow.plain, Reader.field, memberLe_val]

/-- **A bounded object read is `decodeObject`**, for a bounded reader that
reads as an unbounded one. -/
theorem decodeObjectLe_coherent {P : Nat → Prop} {α : Type u} {r' : RReader P α} {r : Reader α}
    (hr : ∀ ms h, r' ms h = r ms) (v : JsonValue) (hv : Inside P v) :
    decodeObjectLe r' v hv = decodeObject r v := by
  cases v
  case obj ms =>
    unfold decodeObjectLe decodeObject decodeObjectWith
    simp only [hr]
    rfl
  all_goals rfl

theorem untagLe_coherent {P : Nat → Prop} (v : JsonValue) (hv : Inside P v) :
    (untagLe v hv).map (fun p => (p.1, p.2.map Subtype.val)) = untag v := by
  match v, hv with
  | .str _, _ => rfl
  | .obj [(_, _)], _ => rfl
  | .null, _ | .bool _, _ | .num _, _ | .arr _, _ | .obj [], _ | .obj (_ :: _ :: _), _ => rfl

/-- An unbounded alternative, read with a bound (its payload's bound forgotten). -/
def AltLe.ofAlt {P : Nat → Prop} {α : Type u} (a : Alt α) : AltLe P α :=
  ⟨a.tag, fun p => a.read (p.map Subtype.val)⟩

theorem AltLe.nullary_coherent {P : Nat → Prop} {α : Type u} (t : String) (a : α) :
    AltLe.nullary (P := P) t a = AltLe.ofAlt (Alt.nullary t a) := by
  simp only [AltLe.nullary, AltLe.ofAlt, Alt.nullary, AltLe.mk.injEq, true_and]
  funext p; cases p <;> rfl

theorem AltLe.fields_coherent {P : Nat → Prop} [Down P] {α : Type u} {r' : RReader P α}
    {r : Reader α} (hr : ∀ ms h, r' ms h = r ms) (t : String) :
    AltLe.fields t r' = AltLe.ofAlt (Alt.fields t r) := by
  simp only [AltLe.fields, AltLe.ofAlt, Alt.fields, AltLe.mk.injEq, true_and]
  funext p
  cases p with
  | none => rfl
  | some p => exact decodeObjectLe_coherent hr p.1 _

/-- **A bounded tagged read is `decodeTagged`**, for alternatives that read as
unbounded ones. -/
theorem decodeTaggedLe_coherent {P : Nat → Prop} {α : Type u} (alts : List (Alt α))
    (v : JsonValue) (hv : Inside P v) :
    decodeTaggedLe (alts.map AltLe.ofAlt) v hv = decodeTagged alts v := by
  have hu := untagLe_coherent v hv
  unfold decodeTaggedLe decodeTagged
  cases h : untagLe v hv with
  | error e => rw [h] at hu; simp only [Except.map] at hu; rw [← hu]
  | ok tp =>
    obtain ⟨t, p⟩ := tp
    rw [h] at hu; simp only [Except.map] at hu; rw [← hu]
    simp only [List.find?_map]
    have : ((·.tag == t) ∘ (AltLe.ofAlt (P := P) : Alt α → AltLe P α)) = (·.tag == t) := rfl
    rw [this]
    cases alts.find? (·.tag == t) with
    | none => rfl
    | some a => cases p <;> rfl

/-- **The bounded `List` encoder is `Encode (List α)`.** -/
theorem EncBelow.list_coherent {α : Type u} [Encode α] (l : List α) (h : ∀ c ∈ l, True) :
    EncBelow.list (P := fun _ => True) (fun c _ => encode c) l h = encode l := by
  show JsonValue.arr _ = JsonValue.arr _
  congr 1
  exact List.map_attach_eq_pmap .. |>.trans (by simp)

theorem EncBelow.array_coherent {α : Type u} [Encode α] (a : Array α) (h : ∀ c ∈ a.toList, True) :
    EncBelow.array (P := fun _ => True) (fun c _ => encode c) a h = encode a :=
  EncBelow.list_coherent a.toList h

theorem EncBelow.optionValue_coherent {α : Type u} [Encode α] (o : Option α)
    (h : ∀ c, o = some c → True) :
    EncBelow.optionValue (P := fun _ => True) (fun c _ => encode c) o h = encode o := by
  cases o <;> rfl

theorem EncBelow.option_coherent {α : Type u} [Encode α] (o : Option α)
    (h : ∀ c, o = some c → True) :
    EncBelow.option (P := fun _ => True) (fun c _ => encode c) o h = encodeField o := by
  cases o <;> rfl

theorem EncBelow.required_coherent {α : Type u} [Encode α] (a : α) :
    EncBelow.required (P := fun _ => True) (fun c _ => encode c) a trivial = encodeField a := (rfl)

/-- **A bounded omitted-default member writes what the flat one writes**: the
same member list, whatever the bound the type is encoded under. -/
theorem EncFieldBelow.omitDefault_coherent {α : Type u} [Encode α] [DecidableEq α] (k : String)
    (d a : α) :
    memberOfVal k
        (EncFieldBelow.omitDefault (P := fun _ : α => True) (fun c _ => encode c) d a trivial) =
      memberOfDefault k d a := by
  unfold EncFieldBelow.omitDefault memberOfDefault memberOfVal
  by_cases h : a = d <;> simp [h]

/-- **A bounded omitted-default member reads what the flat one reads**, the
location aside: the same default for absence, the same decoder for presence. -/
theorem FieldBelow.omitDefault_coherent {P : Nat → Prop} {α : Type u} [Decode α] (d : α)
    (w : Option (Sub P)) :
    FieldBelow.omitDefault (P := P) (Below.ofDecode (α := α)) d w =
      decodeFieldDefault d (w.map Subtype.val) := by
  cases w <;> rfl

end Json.Rec
