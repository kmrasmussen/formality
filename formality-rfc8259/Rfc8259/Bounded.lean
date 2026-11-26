-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc8259.Value
public import Rfc8259.NoControl
public import Rfc8259.JsonText
import Rfc8259.Depth
import Rfc8259.ValueRoundTrip

public section

/-!
# `JsonValue.Bounded d` — a JSON value whose nesting is in its type

```
structure JsonValue.Bounded (d : Nat) where
  val : JsonValue
  depth_le : val.depth ≤ d

def Bounded.print (b : Bounded defaultMaxDepth) : String      -- total
theorem Bounded.print_noControl : NoControl b.print            -- one line
theorem Bounded.parse_print : JsonValue.parse b.print = .ok b.val
def Bounded.parse (s : String) (d := defaultMaxDepth) : Except Parse.Error (Bounded d)
```

## Why

`JsonValue.print` is partial in exactly one way: `none` for a value nested
deeper than `defaultMaxDepth` (512), the depth our parser would refuse to read
back. Every value the *parser* produced is within it (`parse_depth_le`), so
the `none` is reachable only for values built by Lean code — and until now
each writer that cannot afford a `none` (a line-framed transport, a response
body) either re-checked at run time and grew an error path for a case nobody
could name (a line-framed message transport's framer did) or substituted
something (`printD`'s `"null"`). (`jsonText` is the third answer and no
substitute at all: it writes the value at its own depth, `jsonText_parsed`,
and writes `null` only for the null value, `jsonText_eq_null_iff`.)

`Bounded d` moves the bound into the type, so that the obligation is
discharged where the value is *built*, at compile time:

* **Fixed shapes are automatic.** The constructors below compute the index:
  `Bounded.arr (xs : List (Bounded d)) : Bounded (d + 1)`, a scalar is
  `Bounded (d + 1)` for every `d`, so a record of scalars in a list in an
  envelope has its bound written by the elaborator. A typed value gets the
  same from formality-json's `Json.EncodeDepth` (its bound computed by
  instance search, derived with the codec), and `Json.encodeBounded`.
* **Input-dependent shapes are justified from the parser.** `Bounded.parse`
  returns `Bounded d` (by `parse_depth_le`), so a value echoed from a request
  carries the bound the parser enforced; nesting it under `k` levels of
  envelope gives `Bounded (d + k)`, and the author shows `d + k ≤ 512` by
  choosing the parse budget `d` — `512 - k` — at the read.
* **What has no static bound gets a run-time check, by name.** A value whose
  depth depends on data that did not come through our parser (a tree built by
  recursion, a value from an untyped store) is `Bounded.check?`'d — the one
  place a refusal is honest, because the bound is genuinely unknown until run
  time — and the refusal is the caller's to answer, typed.

`Bounded.print` is then total: no `Option`, no fallback, and its text has no
control character (`print_noControl`) and reads back (`parse_print`).
-/

namespace Rfc8259
namespace JsonValue

/-- **A JSON value nested at most `d` deep**: the value, and the proof. -/
structure Bounded (d : Nat) where
  /-- The value. -/
  val : JsonValue
  /-- Its depth is within the index (`depth`'s convention: a scalar is 1). -/
  depth_le : val.depth ≤ d

namespace Bounded

instance {d : Nat} : CoeOut (Bounded d) JsonValue := ⟨Bounded.val⟩

/-- Two bounded values are equal when their values are: the proof is
irrelevant. -/
@[ext] theorem ext {d : Nat} {a b : Bounded d} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance {d : Nat} : DecidableEq (Bounded d) := fun a b =>
  if h : a.val = b.val then isTrue (ext h) else isFalse (fun e => h (e ▸ rfl))

/-- A looser bound. -/
@[expose] def weaken {d e : Nat} (h : d ≤ e := by decide) (b : Bounded d) : Bounded e :=
  ⟨b.val, Nat.le_trans b.depth_le h⟩

/-! ## Constructors that compute the bound

A scalar is `Bounded (d + 1)` for every `d`, so it fits wherever a value one
level deep or more is expected; a container is one more than its elements.
`d` is implicit, solved from the expected type or the elements.
`@[expose]`d: what each builds is its meaning (the `val_*` equations), and a
client's `decide`/`rfl` about a built value must see it. -/

@[expose] def null {d : Nat} : Bounded (d + 1) := ⟨.null, by simp [depth]⟩
@[expose] def bool {d : Nat} (b : Bool) : Bounded (d + 1) := ⟨.bool b, by simp [depth]⟩
@[expose] def num {d : Nat} (n : Decimal) : Bounded (d + 1) := ⟨.num n, by simp [depth]⟩
@[expose] def str {d : Nat} (s : String) : Bounded (d + 1) := ⟨.str s, by simp [depth]⟩

/-- An array of values within `d` is within `d + 1`. -/
@[expose] def arr {d : Nat} (xs : List (Bounded d)) : Bounded (d + 1) :=
  ⟨.arr (xs.map (·.val)), by
    have : depthItems (xs.map (·.val)) ≤ d :=
      depthItems_le_of (by intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact b.depth_le)
    simp only [depth]; omega⟩

/-- An object whose member values are within `d` is within `d + 1`. -/
@[expose] def obj {d : Nat} (ms : List (String × Bounded d)) : Bounded (d + 1) :=
  ⟨.obj (ms.map fun kv => (kv.1, kv.2.val)), by
    have : depthMembers (ms.map fun kv => (kv.1, kv.2.val)) ≤ d :=
      depthMembers_le_of (by
        intro kv hkv; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hkv; exact m.2.depth_le)
    simp only [depth]; omega⟩

@[simp] theorem val_null {d : Nat} : (null : Bounded (d + 1)).val = .null := rfl
@[simp] theorem val_bool {d : Nat} (b : Bool) : (bool b : Bounded (d + 1)).val = .bool b := rfl
@[simp] theorem val_num {d : Nat} (n : Decimal) : (num n : Bounded (d + 1)).val = .num n := rfl
@[simp] theorem val_str {d : Nat} (s : String) : (str s : Bounded (d + 1)).val = .str s := rfl
@[simp] theorem val_arr {d : Nat} (xs : List (Bounded d)) :
    (arr xs).val = .arr (xs.map (·.val)) := rfl
@[simp] theorem val_obj {d : Nat} (ms : List (String × Bounded d)) :
    (obj ms).val = .obj (ms.map fun kv => (kv.1, kv.2.val)) := rfl
@[simp] theorem val_weaken {d e : Nat} (h : d ≤ e) (b : Bounded d) : (weaken h b).val = b.val := rfl

/-! ## Reading inside: one level down, one unit of bound

What a decoder reads out of a `Bounded (d + 1)` container is `Bounded d`: an
echo of a request's member (a progress token, a cursor, a client's
`_meta`) carries, in its type, the depth the parser guaranteed for the whole
request minus the levels above it — so an author re-nesting it under `k`
levels of a reply checks `d + k ≤ 512` against the *path* it came from. -/

private theorem depth_of_obj {d : Nat} {ms : List (String × JsonValue)}
    (h : (JsonValue.obj ms).depth ≤ d + 1) : ∀ kv ∈ ms, kv.2.depth ≤ d :=
  depthMembers_le (by simp only [depth] at h; omega)

private theorem depth_of_arr {d : Nat} {xs : List JsonValue}
    (h : (JsonValue.arr xs).depth ≤ d + 1) : ∀ x ∈ xs, x.depth ≤ d :=
  depthItems_le (by simp only [depth] at h; omega)

/-- An object's members, each one level shallower; `none` for a non-object. -/
def members? {d : Nat} (b : Bounded (d + 1)) : Option (List (String × Bounded d)) :=
  match b with
  | ⟨.obj ms, h⟩ => some (ms.attach.map fun ⟨kv, hm⟩ => (kv.1, ⟨kv.2, depth_of_obj h kv hm⟩))
  | _ => none

/-- An array's items, each one level shallower; `none` for a non-array. -/
def items? {d : Nat} (b : Bounded (d + 1)) : Option (List (Bounded d)) :=
  match b with
  | ⟨.arr xs, h⟩ => some (xs.attach.map fun ⟨x, hm⟩ => ⟨x, depth_of_arr h x hm⟩)
  | _ => none

/-- The value of the first member named `key` (`JsonValue.lookup`), one level
shallower. -/
def lookup {d : Nat} (b : Bounded (d + 1)) (key : String) : Option (Bounded d) :=
  (b.members?.bind fun ms => ms.find? (·.1 == key)).map (·.2)

theorem members?_val {d : Nat} (b : Bounded (d + 1)) :
    b.members?.map (·.map fun kv => (kv.1, kv.2.val)) =
      match b.val with | .obj ms => some ms | _ => none := by
  rcases b with ⟨v, h⟩
  cases v <;> simp [members?, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map]

theorem items?_val {d : Nat} (b : Bounded (d + 1)) :
    b.items?.map (·.map (·.val)) = match b.val with | .arr xs => some xs | _ => none := by
  rcases b with ⟨v, h⟩
  cases v <;> simp [items?, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map]

/-- `lookup` is `JsonValue.lookup`, with the bound attached. -/
theorem lookup_val {d : Nat} (b : Bounded (d + 1)) (key : String) :
    (b.lookup key).map (·.val) = b.val.lookup key := by
  have hm := members?_val b
  rcases b with ⟨v, h⟩
  cases v with
  | obj ms =>
    cases hb : members? ⟨.obj ms, h⟩ with
    | none => simp [members?] at hb
    | some ms' =>
      rw [hb] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      subst hm
      simp only [lookup, hb, Option.bind_some, JsonValue.lookup_obj, List.find?_map,
        Option.map_map]
      rfl
  | _ => simp [lookup, members?]

/-! ## From a value -/

/-- A value at its own depth: always possible, and says nothing static. -/
@[expose] def ofValue (j : JsonValue) : Bounded j.depth := ⟨j, Nat.le_refl _⟩

/-- **The run-time refinement**, for a value whose depth no type knows (a tree
built by recursion, a value from an untyped store): `some` exactly when it is
within `d`. The one place a bound is checked rather than carried; its `none`
is the caller's to answer. -/
def check? (d : Nat) (j : JsonValue) : Option (Bounded d) :=
  if h : j.depth ≤ d then some ⟨j, h⟩ else none

theorem check?_eq_some {d : Nat} {j : JsonValue} (h : j.depth ≤ d) : check? d j = some ⟨j, h⟩ := by
  simp [check?, h]

theorem check?_eq_none_iff {d : Nat} {j : JsonValue} : check? d j = none ↔ d < j.depth := by
  unfold check?; split <;> simp_all <;> omega

/-! ## Reading: the parser's bound, as a type -/

/-- **Parse into a bounded value**: what `parse s d` returns is within `d`
(`parse_depth_le`), and now says so in its type. -/
def parse (s : String) (d : Nat := defaultMaxDepth) : Except Parse.Error (Bounded d) :=
  match h : JsonValue.parse s d with
  | .ok v => .ok ⟨v, parse_depth_le h⟩
  | .error e => .error e

/-- `Bounded.parse` is `JsonValue.parse`, with the bound attached. -/
theorem parse_val {s : String} {d : Nat} :
    (Bounded.parse s d).map (·.val) = JsonValue.parse s d := by
  unfold Bounded.parse
  split <;> rename_i h <;> simp [h, Except.map]

/-! ## Writing: total, one line, and read back -/

/-- **The compact text of a value within the parser's bound** — total: such a
value always prints (`print_isSome_of_depth_le`). -/
def print (b : Bounded defaultMaxDepth) : String :=
  (JsonValue.print b.val).get (print_isSome_of_depth_le b.depth_le)

/-- `Bounded.print` is `JsonValue.print`'s text. -/
theorem print_eq (b : Bounded defaultMaxDepth) : JsonValue.print b.val = some b.print := by
  simp [Bounded.print]

/-- …and `jsonText`'s, and `printD`'s. -/
theorem jsonText_eq (b : Bounded defaultMaxDepth) : jsonText b.val = b.print :=
  jsonText_eq_print (print_eq b)

theorem printD_eq (b : Bounded defaultMaxDepth) : JsonValue.printD b.val = b.print := by
  rw [JsonValue.printD_eq, print_eq]; rfl

/-- **One line**: no character below U+0020, so no LF and no CR
(`print?_noControl`). -/
theorem print_noControl (b : Bounded defaultMaxDepth) : NoControl b.print :=
  JsonValue.print_noControl (print_eq b)

theorem print_no_eol (b : Bounded defaultMaxDepth) :
    '\n' ∉ b.print.toList ∧ '\r' ∉ b.print.toList :=
  (print_noControl b).no_eol

/-- **It reads back** as the same value (`parse_print`). -/
theorem parse_print (b : Bounded defaultMaxDepth) : JsonValue.parse b.print = .ok b.val :=
  JsonValue.parse_print (print_eq b)

/-- …as the same *bounded* value. -/
theorem parse_print_bounded (b : Bounded defaultMaxDepth) : Bounded.parse b.print = .ok b := by
  unfold Bounded.parse
  split
  · rename_i v h; rw [parse_print] at h; cases h; rfl
  · rename_i e h; rw [parse_print] at h; cases h

end Bounded

/-! ## `JsonValue.BoundedObject d`: a bounded value that is an object

MCP's `structuredContent` is declared as an object (`{ [key: string]: unknown }`
in the 2026-07-28 schema), while a bare `Bounded d` admits arrays and scalars.
`BoundedObject d` is that refinement: a JSON value within `d`, known to be an
object whose member names are distinct. The name distinction is the stack's
declared `json-unique-names` strengthening (RFC 7493 §2.3): a value a
first-wins reader and a last-wins reader would read differently is not a
`BoundedObject`.

It carries the proof rather than a member list so that a value decoded from
the wire is the value the peer sent, and its members are available one level
down through `toBounded` (`Bounded.members?`, `Bounded.lookup`). -/
structure BoundedObject (d : Nat) where
  /-- The value. -/
  val : JsonValue
  /-- It is within the index (`depth`'s convention: a scalar is 1). -/
  depth_le : val.depth ≤ d
  /-- It is an object. -/
  isObject : ∃ ms, val = .obj ms
  /-- Its member names are distinct (the stack's `json-unique-names`). -/
  distinct : val.duplicateName? = none

namespace BoundedObject

instance {d : Nat} : CoeOut (BoundedObject d) JsonValue := ⟨BoundedObject.val⟩

/-- As a bounded value: the same value, the same bound. `@[expose]`d: a
client's `decide`/`rfl` about a value read through it must see it, as for
`Bounded`'s constructors. -/
@[expose] def toBounded {d : Nat} (b : BoundedObject d) : Bounded d := ⟨b.val, b.depth_le⟩

@[simp] theorem toBounded_val {d : Nat} (b : BoundedObject d) : b.toBounded.val = b.val := rfl

/-- The members of a bounded object, each one level shallower: what a reader
of a `BoundedObject (d + 1)` may inspect. `none` only when the value is not an
object, which cannot happen for a `BoundedObject` constructed here. -/
def members? {d : Nat} (b : BoundedObject (d + 1)) : Option (List (String × Bounded d)) :=
  b.toBounded.members?

/-- The value of the first member named `key`, one level shallower. -/
def lookup {d : Nat} (b : BoundedObject (d + 1)) (key : String) : Option (Bounded d) :=
  b.toBounded.lookup key

/-- **An object whose members are within `d` is within `d + 1`.** `@[expose]`d
as `Bounded.obj`: the value it builds is its meaning. -/
@[expose] def ofMembers {d : Nat} (ms : List (String × Bounded d))
    (hn : (ms.map (·.1)).Nodup) : BoundedObject (d + 1) where
  val := .obj (ms.map fun kv => (kv.1, kv.2.val))
  depth_le := by
    have h : depthMembers (ms.map fun kv => (kv.1, kv.2.val)) ≤ d :=
      depthMembers_le_of (by
        intro kv hkv
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hkv
        exact m.2.depth_le)
    simp only [depth]; omega
  isObject := ⟨_, rfl⟩
  distinct := by
    rw [duplicateName?_eq, names_obj]
    simp only [List.map_map, Function.comp_def]
    exact (Parse.firstRepeated_eq_none_iff _).mpr hn

@[simp] theorem ofMembers_val {d : Nat} (ms : List (String × Bounded d))
    (hn : (ms.map (·.1)).Nodup) :
    (ofMembers ms hn).val = .obj (ms.map fun kv => (kv.1, kv.2.val)) := rfl

/-- **The run-time refinement**, for an object whose depth no type knows: `some`
exactly when it is within `d`, is an object, and names no member twice. Its
`none` is the caller's to answer, as `Bounded.check?`'s. -/
def check? (d : Nat) (j : JsonValue) : Option (BoundedObject d) :=
  match j with
  | .obj ms =>
    if hd : (JsonValue.obj ms).depth ≤ d then
      if hn : (JsonValue.obj ms).duplicateName? = none then
        some ⟨.obj ms, hd, ⟨ms, rfl⟩, hn⟩
      else none
    else none
  | _ => none

theorem check?_eq_some {d : Nat} {ms : List (String × JsonValue)}
    (hd : (JsonValue.obj ms).depth ≤ d) (hn : (JsonValue.obj ms).duplicateName? = none) :
    check? d (.obj ms) = some ⟨.obj ms, hd, ⟨ms, rfl⟩, hn⟩ := by
  simp [check?, hd, hn]

theorem check?_none_of_not_obj {d : Nat} {j : JsonValue} (h : ∀ ms, j ≠ .obj ms) :
    check? d j = none := by
  cases j <;> simp [check?] at h ⊢

theorem check?_none_of_deep {d : Nat} {ms : List (String × JsonValue)}
    (h : ¬ (JsonValue.obj ms).depth ≤ d) : check? d (.obj ms) = none := by
  simp [check?, h]

/-- **Refine a bounded value to a bounded OBJECT**, checking only what the
type did not: object-ness and the distinct-name rule. For a value whose depth
is already proved (a tool output with `Json.EncodeDepth`), this is the whole
obligation `structuredContent` adds — the depth is not re-examined. `@[expose]`d:
what it builds is its meaning, as `check?`'s. -/
@[expose] def ofBounded? {d : Nat} (b : Bounded d) : Option (BoundedObject d) :=
  match b with
  | ⟨.obj ms, hd⟩ =>
    if hn : (JsonValue.obj ms).duplicateName? = none then
      some ⟨.obj ms, hd, ⟨ms, rfl⟩, hn⟩
    else none
  | _ => none

theorem ofBounded?_eq_some {d : Nat} {ms : List (String × JsonValue)}
    (hd : (JsonValue.obj ms).depth ≤ d) (hn : (JsonValue.obj ms).duplicateName? = none) :
    ofBounded? (⟨.obj ms, hd⟩ : Bounded d) = some ⟨.obj ms, hd, ⟨ms, rfl⟩, hn⟩ := by
  simp [ofBounded?, hn]

theorem ofBounded?_val {d : Nat} {b : Bounded d} {o : BoundedObject d}
    (h : ofBounded? b = some o) : o.val = b.val := by
  rcases b with ⟨v, hd⟩
  cases v with
  | obj ms =>
    by_cases hn : (JsonValue.obj ms).duplicateName? = none
    · simp [ofBounded?, hn] at h; subst h; rfl
    · simp [ofBounded?, hn] at h
  | _ => simp [ofBounded?] at h

/-- **What the type can write is exactly the objects within `d` that name no
member twice.** The object-ness and the distinct-name rule are the refinement;
the depth is the type's, as for `Bounded`. -/
theorem encodes_iff {d : Nat} {v : JsonValue} :
    (∃ b : BoundedObject d, b.val = v) ↔
      (∃ ms, v = .obj ms) ∧ v.depth ≤ d ∧ v.duplicateName? = none := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.isObject, b.depth_le, b.distinct⟩
  · rintro ⟨ho, hd, hn⟩
    exact ⟨⟨v, hd, ho, hn⟩, rfl⟩

/-! ### Writing: total at the parser's bound, one line, and read back -/

/-- **The compact text of an object within the parser's bound** — total. -/
def print (b : BoundedObject defaultMaxDepth) : String := b.toBounded.print

/-- `BoundedObject.print` is `JsonValue.print`'s text. -/
theorem print_eq (b : BoundedObject defaultMaxDepth) :
    JsonValue.print b.val = some b.print :=
  Bounded.print_eq b.toBounded

/-- **One line**: no character below U+0020, so no LF and no CR. -/
theorem print_noControl (b : BoundedObject defaultMaxDepth) : NoControl b.print :=
  Bounded.print_noControl b.toBounded

theorem print_no_eol (b : BoundedObject defaultMaxDepth) :
    '\n' ∉ b.print.toList ∧ '\r' ∉ b.print.toList :=
  Bounded.print_no_eol b.toBounded

/-- **It reads back** as the same value. -/
theorem parse_print (b : BoundedObject defaultMaxDepth) :
    JsonValue.parse b.print = .ok b.val :=
  Bounded.parse_print b.toBounded

end BoundedObject
end JsonValue
end Rfc8259
