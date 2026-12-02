-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Json.Codec
public import Parse.Distinct
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)
-- `import all`: this package's own proofs see its own bodies; no other package does.
import all Json.Codec

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# Objects: members written in field order, read by name, repeats refused

An object codec is a **writer** (a value's members, in field order, an absent
`Option` left out) and a **reader** (a value from members looked up by name).
`deriving Encode, Decode` builds both from the same field list
(`Json.Derive`); a hand-written codec builds them from the same combinators.

## Repeated names are refused — the declared strengthening `json-unique-names`

RFC 8259 §4: "The names within an object SHOULD be unique", and when they are
not, "the behavior of software that receives such an object is
unpredictable" — some readers keep the first, most (JavaScript's
`JSON.parse`, Python's `json`) the last. That divergence is an attack: two
components that read `{"role":"user","role":"admin"}` differently (a
validator and a handler, a proxy and a server) disagree about what was sent.
I-JSON (RFC 7493 §2.3) makes uniqueness a MUST.

So `decodeObject` refuses an object that names a member twice, **before** any
member is read (`Reason.duplicate`). A reader that must accept such objects for
interoperability says so, and says which reading it takes:
`decodeObjectWith .firstWins` or `.lastWins` — greppable, and never the default.

**The refinement theorem** (`decodeObject_ok_nodup`): every object
`decodeObject` accepts has pairwise distinct names, so every RFC 8259 reader —
first-wins or last-wins — reads each of its members as we do
(`member?_reverse_of_nodup`). Our decoder only *narrows* what RFC 8259 permits;
on what it accepts, it agrees with every reading the RFC allows.

## The proof of a derived object's round trip, once

`Agree keys ms r a` says: the members `ms` name only `keys`, which are
distinct, and the reader `r` returns `a` from **any** member list that agrees
with `ms` on `keys`. It is built by three rules — `Agree.nil`, `Agree.field`
(one member, from `LawfulField`), `Agree.seq` (two disjoint groups of
members) — and concluded by `Agree.decodeObject` (an object of `ms` decodes to
`a`). A derived `LawfulCodec` instance is these rules applied in field order,
with each side condition (a field's name is not an earlier field's) closed by
`decide`. So the generated proof is the same few lemmas every time, and the
lemmas are proved here, once.
-/

namespace Json

universe u

open Rfc8259 (JsonValue)

/-- An object's members, in document order. -/
abbrev Members := List (String × JsonValue)

/-- The value of the first member named `k`.

`@[expose]`d with `names`: the two words of the object
vocabulary; `formality-json-schema`'s `JsonSchema2020.Bridge` and
`JsonSchema2020.Completeness` reason through their bodies (a `List.find?` and
a `List.map`). -/
@[expose] def member? (ms : Members) (k : String) : Option JsonValue :=
  (ms.find? (·.1 == k)).map (·.2)

/-- The names of `ms`, in order. -/
@[expose] def names (ms : Members) : List String := ms.map (·.1)

/-- How a reader treats an object that names a member twice. -/
inductive Repeats where
  /-- **The default**: refuse the object (`Reason.duplicate`). -/
  | refuse
  /-- Read the first member of each name (an interoperability opt-in). -/
  | firstWins
  /-- Read the last member of each name, as JavaScript's `JSON.parse` does
  (an interoperability opt-in). -/
  | lastWins
  deriving @[expose] DecidableEq, Repr, Inhabited
  -- `@[expose]` on the derived equality: a client deciding an equation of these
  -- values by kernel evaluation unfolds it (a derived body hides nothing).

/-! ## Writers -/

/-- An object is not `null`: what makes a derived structure `NeverNull`. -/
theorem obj_ne_null (ms : Members) : JsonValue.obj ms ≠ .null := nofun

/-- The member `k` of a value `a`: one member, or none when `a` is an absent
`Option`.

`@[expose]`d: a WIRE FORM, the JSON shape the codec writes;
`formality-json-schema`'s conformance proofs are statements about it. -/
@[expose] def memberOf {α : Type u} [EncodeField α] (k : String) (a : α) : Members :=
  match encodeField a with
  | none => []
  | some v => [(k, v)]

/-- **A `none` field writes no member**: an absent `Option` is absent on the
wire, never `"k": null`. -/
theorem memberOf_none {α : Type u} [Encode α] (k : String) :
    memberOf k (none : Option α) = [] := (rfl)

/-! ## Omitted-default members (`@[json_omit_default]`)

A field whose value **equals its declared default** is left out of the object,
and the decoder reads absence back as that default. It is how a data file keeps
reading after the type gains a defaulted field, and how the canonical text of a
value stays one spelling:

```lean
structure Config where
  name : String
  retries : Nat := 3

attribute [json_omit_default] Config.retries
deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Config
```

`{"name":"x"}` is the encoding of every value of that type whose retries
field is 3 — the canonical form **omits** the member — and it reads back with
retries 3, which is what makes an older file (written before the field
existed) still read. A text that spells the member out decodes to the same
value but is not the encoding (`memberOfDefault_eq_nil_iff`), so the canonical
reader (`Json.readCanonical`) refuses it: one value, one text.

The comparison is `=` on the field's type, so an opted-in field's type needs
`DecidableEq`, and the derived codec takes it for the type parameters the
field's type mentions. The default is the one the field already declares
(`retries : Nat := 3`): the codec and the structure's own default argument
read one value, not two.

Unlike `Option`'s absent member, this is **opt-in per field**, and it is
applied to the field's projection before the codec is derived (Lean allows no
attributes on structure fields):

```lean
attribute [json_omit_default] Config.retries
deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Config
```

A default that depends on another field (`b : Nat := a + 1`), or a
function-typed field (no `DecidableEq`), is refused when the attribute is
applied, naming the field. -/

/-- **An omitted-default member**: `a = d` writes no member, any other value
the member `k` holding `encode a`. -/
def memberOfDefault {α : Type u} [Encode α] [DecidableEq α] (k : String) (d a : α) :
    Members :=
  if a = d then [] else [(k, encode a)]

/-- **The canonical form omits the default**: a member list is empty exactly
when the value is the default. (`[]` is the encoding of `a` iff `a = d`; the
`←` direction is `memberOfDefault`'s `if`, the `→` direction the fact that a
non-default value writes the member `k`, whatever its value.) -/
theorem memberOfDefault_eq_nil_iff {α : Type u} [Encode α] [DecidableEq α]
    (k : String) (d a : α) : memberOfDefault k d a = [] ↔ a = d := by
  unfold memberOfDefault
  by_cases h : a = d <;> simp [h]

/-- A non-default value is written as the member `k`, exactly as the default
member codec would write it. -/
theorem memberOfDefault_of_ne {α : Type u} [Encode α] [DecidableEq α]
    (k : String) (d a : α) (h : a ≠ d) : memberOfDefault k d a = [(k, encode a)] := by
  unfold memberOfDefault; simp [h]

/-- **A default-valued field writes no member**, in the same shape as
`memberOf_none`: the canonical text omits it. -/
theorem memberOfDefault_of_eq {α : Type u} [Encode α] [DecidableEq α]
    (k : String) (d a : α) (h : a = d) : memberOfDefault k d a = [] := by
  unfold memberOfDefault; simp [h]

/-! ## Readers -/

/-- A reader: a value from an object's members. `@[expose]`d: a type alias
must reduce for a client's code to typecheck against it (a derived decoder's
`Reader` term is written in the client's module). -/
@[expose] def Reader (α : Type u) : Type u := Members → Except DecodeError α

/-- **An omitted-default member's decoder**: the raw rule, without a location:
absence is `d`, presence is `α`'s value decoder. `Reader.fieldDefault` is this
composed with the member's location. -/
def decodeFieldDefault {α : Type u} [Decode α] (d : α) : Option JsonValue → Except DecodeError α
  | none => .ok d
  | some v => decode v

/-- **An absent omitted-default member is its default.** -/
theorem decodeFieldDefault_none {α : Type u} [Decode α] (d : α) :
    decodeFieldDefault d none = .ok d := (rfl)

/-- A present member is read by the value decoder, not by the default. -/
theorem decodeFieldDefault_some {α : Type u} [Decode α] (d : α) (v : JsonValue) :
    decodeFieldDefault d (some v) = decode v := (rfl)

namespace Reader

/-- Read nothing, return `a`. -/
@[inline] def pure {α : Type u} (a : α) : Reader α := fun _ => .ok a

/-- Read a function and an argument, apply. The first refusal wins. -/
@[inline] def ap {α β : Type u} (rf : Reader (α → β)) (ra : Reader α) : Reader β :=
  fun ms =>
    match rf ms with
    | .error e => .error e
    | .ok f =>
      match ra ms with
      | .error e => .error e
      | .ok a => .ok (f a)

/-- Read the member named `k` (absent: what `α`'s member decoder says). A
refusal is located at `k`. -/
@[inline] def field {α : Type u} [DecodeField α] (k : String) : Reader α :=
  fun ms => (decodeField (member? ms k)).mapError (DecodeError.within (.member k))

/-- **A member whose default reads absence**: absent is `d`; present is `α`'s
value decoder (an explicitly written default reads as itself too, so a
lenient producer's text is read — but it is not the encoding,
`memberOfDefault_eq_nil_iff`). A refusal is located at `k`. -/
@[inline] def fieldDefault {α : Type u} [Decode α] (k : String) (d : α) : Reader α :=
  fun ms => (decodeFieldDefault d (member? ms k)).mapError (DecodeError.within (.member k))

end Reader

/-- **Read an object** with `r`, under the repeated-name policy `rep`. -/
def decodeObjectWith {α : Type u} (rep : Repeats) (r : Reader α) :
    JsonValue → Except DecodeError α
  | .obj ms =>
    match rep with
    | .refuse =>
      match Parse.firstRepeated (names ms) with
      | some k => .error (.here (.duplicate k))
      | none => r ms
    | .firstWins => r ms
    | .lastWins => r ms.reverse
  | v => mismatch .object v

/-- **Read an object** with `r`, refusing one that names a member twice: the
default, and what every derived decoder does. -/
def decodeObject {α : Type u} (r : Reader α) : JsonValue → Except DecodeError α :=
  decodeObjectWith .refuse r

/-! ## The member lemmas -/

theorem member?_nil (k : String) : member? [] k = none := (rfl)

theorem member?_cons (k' : String) (v : JsonValue) (ms : Members) (k : String) :
    member? ((k', v) :: ms) k = if k' = k then some v else member? ms k := by
  unfold member?
  by_cases h : k' = k
  · subst h; simp
  · simp [h]

theorem member?_append (a b : Members) (k : String) :
    member? (a ++ b) k = (member? a k).or (member? b k) := by
  induction a with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    rw [List.cons_append, member?_cons, member?_cons]
    split <;> simp [ih]

theorem member?_eq_none {ms : Members} {k : String} (h : k ∉ names ms) :
    member? ms k = none := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    simp only [names, List.map_cons, List.mem_cons, not_or] at h
    rw [member?_cons]; simp only [Ne.symm h.1, ite_false]
    exact ih h.2

/-- On an object whose names are distinct, the last member of a name is the
first: first-wins and last-wins readers agree. -/
theorem member?_reverse_of_nodup {ms : Members} (h : (names ms).Nodup) (k : String) :
    member? ms.reverse k = member? ms k := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨k', v⟩ := m
    simp only [names, List.map_cons, List.nodup_cons] at h
    rw [List.reverse_cons, member?_append, ih h.2, member?_cons, member?_cons, member?_nil]
    by_cases hk : k' = k
    · subst hk
      rw [member?_eq_none h.1]
      simp
    · simp [hk]

/-- **The member an omitted-default value writes**: `none` at the default, the
field's encoding otherwise. The wire form of the canonical omission rule. -/
theorem member?_memberOfDefault {α : Type u} [Encode α] [DecidableEq α]
    (k : String) (d a : α) :
    member? (memberOfDefault k d a) k = if a = d then none else some (encode a) := by
  unfold memberOfDefault
  by_cases h : a = d <;> simp [h, member?_cons, member?_nil]

/-! ## The refinement: what `decodeObject` accepts has distinct names -/

/-- **Every object the default decoder accepts names each member once**
(RFC 7493 §2.3), whatever the reader. -/
theorem decodeObject_ok_nodup {α : Type u} {r : Reader α} {v : JsonValue} {a : α}
    (h : decodeObject r v = .ok a) : ∃ ms, v = .obj ms ∧ (names ms).Nodup := by
  cases v with
  | obj ms =>
    simp only [decodeObject, decodeObjectWith] at h
    cases hr : Parse.firstRepeated (names ms) with
    | some k => rw [hr] at h; cases h
    | none => exact ⟨ms, rfl, (Parse.firstRepeated_eq_none_iff _).mp hr⟩
  | _ => simp [decodeObject, decodeObjectWith, mismatch] at h

/-- **…and so every RFC 8259 reading of it is ours**: on what the default
decoder accepts, the first-wins and the last-wins reading of every name agree,
and `decodeObject` reads it as `decodeObjectWith` under either opt-in would. -/
theorem decodeObject_ok_unambiguous {α : Type u} {r : Reader α} {v : JsonValue} {a : α}
    (h : decodeObject r v = .ok a) :
    ∃ ms, v = .obj ms ∧ ∀ k, member? ms.reverse k = member? ms k := by
  obtain ⟨ms, rfl, hn⟩ := decodeObject_ok_nodup h
  exact ⟨ms, rfl, member?_reverse_of_nodup hn⟩

/-- An object that names a member twice is refused, naming the first repeat. -/
theorem decodeObject_duplicate {α : Type u} (r : Reader α) {ms : Members} {k : String}
    (h : Parse.firstRepeated (names ms) = some k) :
    decodeObject r (.obj ms) = .error (.here (.duplicate k)) := by
  simp [decodeObject, decodeObjectWith, h]

/-! ## `Agree`: a writer and a reader that fit -/

/-- **The members `ms` and the reader `r` fit, at `a`**: `ms` names only
`keys`, which are distinct, and `r` returns `a` from every member list that
agrees with `ms` on `keys`. -/
structure Agree {α : Type u} (keys : List String) (ms : Members) (r : Reader α) (a : α) :
    Prop where
  names_sub : (names ms).Sublist keys
  nodup : keys.Nodup
  reads : ∀ ms' : Members, (∀ k ∈ keys, member? ms' k = member? ms k) → r ms' = .ok a

namespace Agree

/-- No members, a constant reader. -/
theorem nil {α : Type u} (a : α) : Agree [] [] (Reader.pure a) a :=
  ⟨List.Sublist.slnil, List.nodup_nil, fun _ _ => rfl⟩

/-- One member, from the member law. -/
theorem field {α : Type u} [EncodeField α] [DecodeField α] [LawfulField α]
    (k : String) (a : α) : Agree [k] (memberOf k a) (Reader.field k) a := by
  have hm : member? (memberOf k a) k = encodeField a := by
    unfold memberOf
    cases encodeField a <;> simp [member?_cons, member?_nil]
  refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  · unfold memberOf
    cases encodeField a <;> simp [names]
  · intro ms' h
    have := h k (by simp)
    simp only [Reader.field, this, hm, LawfulField.decodeField_encodeField]
    rfl

/-- One omitted-default member: from the round-trip law of its type (the
comparison is `=` on the value, so `DecidableEq`). -/
theorem fieldDefault {α : Type u} [Encode α] [Decode α] [LawfulCodec α] [DecidableEq α]
    (k : String) (d a : α) :
    Agree [k] (memberOfDefault k d a) (Reader.fieldDefault k d) a := by
  have hm := member?_memberOfDefault (α := α) k d a
  refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
  · unfold memberOfDefault
    by_cases h : a = d <;> simp [names, h]
  · intro ms' h
    have hk := h k (by simp)
    rw [hm] at hk
    simp only [Reader.fieldDefault, hk]
    by_cases h : a = d
    · subst h
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h]
      simp only [decodeFieldDefault, LawfulCodec.decode_encode]
      rfl

/-- Two groups of members with no name in common. -/
theorem seq {α β : Type u} {ks₁ ks₂ : List String} {m₁ m₂ : Members}
    {r₁ : Reader (α → β)} {r₂ : Reader α} {f : α → β} {a : α}
    (h₁ : Agree ks₁ m₁ r₁ f) (h₂ : Agree ks₂ m₂ r₂ a) (hd : ∀ k ∈ ks₂, k ∉ ks₁) :
    Agree (ks₁ ++ ks₂) (m₁ ++ m₂) (r₁.ap r₂) (f a) := by
  have out₁ : ∀ k, k ∉ ks₁ → member? m₁ k = none := fun k hk =>
    member?_eq_none (fun hm => hk (h₁.names_sub.subset hm))
  have out₂ : ∀ k, k ∉ ks₂ → member? m₂ k = none := fun k hk =>
    member?_eq_none (fun hm => hk (h₂.names_sub.subset hm))
  refine ⟨?_, ?_, ?_⟩
  · simp only [names, List.map_append]
    exact h₁.names_sub.append h₂.names_sub
  · exact List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup,
      fun x hx y hy hxy => hd y hy (hxy ▸ hx)⟩
  · intro ms' h
    have e₁ : r₁ ms' = .ok f := h₁.reads ms' fun k hk => by
      rw [h k (List.mem_append_left _ hk), member?_append]
      have : k ∉ ks₂ := fun h2 => hd k h2 hk
      rw [out₂ k this]; cases member? m₁ k <;> rfl
    have e₂ : r₂ ms' = .ok a := h₂.reads ms' fun k hk => by
      rw [h k (List.mem_append_right _ hk), member?_append, out₁ k (hd k hk)]; rfl
    simp only [Reader.ap, e₁, e₂]

/-- The names of fitting members are distinct. -/
theorem names_nodup {α : Type u} {keys : List String} {ms : Members} {r : Reader α} {a : α}
    (h : Agree keys ms r a) : (names ms).Nodup :=
  h.names_sub.nodup h.nodup

/-- **An object of fitting members decodes** — under the default policy. -/
theorem decodeObject {α : Type u} {keys : List String} {ms : Members} {r : Reader α} {a : α}
    (h : Agree keys ms r a) : Json.decodeObject r (.obj ms) = .ok a := by
  have hn : Parse.firstRepeated (names ms) = none :=
    (Parse.firstRepeated_eq_none_iff _).mpr h.names_nodup
  simp only [Json.decodeObject, decodeObjectWith, hn]
  exact h.reads ms fun _ _ => rfl

/-- …and under either opt-in: an object we wrote reads the same whichever
policy the reader chose. -/
theorem decodeObjectWith {α : Type u} {keys : List String} {ms : Members} {r : Reader α}
    {a : α} (h : Agree keys ms r a) (rep : Repeats) :
    Json.decodeObjectWith rep r (.obj ms) = .ok a := by
  cases rep with
  | refuse => exact h.decodeObject
  | firstWins => exact h.reads ms fun _ _ => rfl
  | lastWins =>
    exact h.reads ms.reverse fun k _ => member?_reverse_of_nodup h.names_nodup k

end Agree

end Json
