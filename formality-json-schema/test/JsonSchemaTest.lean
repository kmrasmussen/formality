-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import JsonSchema2020
import Spec
import Check
-- This module imports only what a client may: every derived instance below
-- is elaborated against the library's exposed surface, so the suite is also
-- the witness that `deriving Json.Schema.Conforms` needs no hidden body. The
-- kernel-evaluated reader facts are the plain library `JsonSchemaEvaluated`.
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- The suite is the slim witness: derived schemas, their conformance proofs,
-- the validator and the emitter at run time, and no `Lean*` module in this
-- module's run-time closure (its emitted C calls
-- `lean_initialize_runtime_module()`, never `lean_initialize()`).
#lean_free_at_runtime

/-!
# `lake exe jsonschematest` — derived schemas, the validator compiled, the reader, five Specs

The conformance of every derived type is a theorem (`deriving
Json.Schema.Conforms` proves it). This suite adds the compiled validator on
concrete documents (every refusal, with its message), the exact emitted
documents, and the two `Formality.Spec`s that give the validator's object rules
their teeth:

* `uniqueNamesSpec` — "an object that validates names each member once". The
  counter is **the fork's pipeline**: `Lean.Json.parse` collapses a repeated
  name last-wins, and the validator then sees one member. On
  `{"role":"admin","role":"user"}` against `role: enum ["user"]` it accepts,
  while a first-wins reader of the same bytes sees `"admin"`.
* `closedWorldSpec` — "a closed object that validates names no member its
  `properties` does not" (`additionalProperties: false`). The counter opens
  every schema — what a web framework's validation schema once did to an open
  type, applied to all types, a one-line refactor — and accepts `{"role":"user","admin":true}`.
* `unimplementedKeywordSpec` — "an object schema naming a keyword 2020-12
  defines and this package does not implement is refused". The counter is
  the reader that drops every name it does not implement, which reads
  `{"type":"string","pattern":"^[a-z]+$"}` as every string.
* `unknownAnnotationSpec` — "a member no 2020-12 vocabulary defines changes
  nothing" (2020-12 §6.5). The counter is this package's reader until
  2026-11, which refused `{"type":"string","x-vendor":1}`.
* `exactlyOneSpec` — "a `oneOf` that validates has exactly one
  alternative that does". The counter is **the fork's `oneOf`**, validated as
  `anyOf`, which accepts `null` against `Option Json.Raw`'s `[{}, null]`.
* `boundedTruthSpec` — "every `JsonValue.Bounded d` validates
  against the schema published for `d`". The counter is the object schema
  MCP's own type for `"structuredContent"` suggests, false of `null` at `d = 1`.

The reader's checks: every refusal with its message and location, the
2020-12 meanings it reads (open `"additionalProperties"`, type arrays, `"enum"`
with `null`, `"const"`, boolean schemas), references and the bounds; and the
round trip, as a theorem on derived schemas and compiled.
-/

open Json Json.Schema Check
open Rfc8259 (JsonValue Decimal)

namespace JsonSchemaTest

/-! ## Derived types: every shape the handler writes -/

structure Point where
  x : Int
  y : Nat
  label : Option String
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

inductive Color where
  | red
  | green
  | rgb (r g b : UInt8)
  | named (name : String) (alpha : Option Nat)
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- Only field-less constructors: a string enum. -/
inductive Shade where
  | light | dark
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- A parameter, under `Option` too: `LawfulCodec` since formality-json's
handler adds the `NeverNull α` the `Option α` field needs (found here,
fixed in formality-json). -/
structure Box (α : Type) where
  item : α
  items : List α
  spare : Option α
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- `@[json_snake_case]`: the schema's property names are the codec's, from
the one function both handlers read (`Json.Derive.fieldWireName`). -/
@[json_snake_case]
structure ToolMessage where
  toolCalls : List String
  finishReason : Option String
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- `@[json_name]`: **one** property's name, for a wire key that is not a Lean
identifier. Both handlers take it from `Json.Derive.fieldWireName`, so the
emitted property and the encoded member cannot be spelt differently; the
conformance proof below closes `Fits.appendNamed`'s side condition on this
literal. -/
structure VersionAnnotations where
  workersMessage : String
  migrationTag : Option String

attribute [json_name "workers/message"] VersionAnnotations.workersMessage
deriving instance Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms
  for VersionAnnotations

/-- Fixed-width integers, 64-bit as strings, a nested derived type, a pair. -/
structure Account where
  id : UInt64
  delta : Int8
  shade : Shade
  corner : Int × Nat
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- `extends`: the flattened fields, as formality-json writes them. -/
structure Labelled extends Point where
  tag : String
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- Open world: unmodelled members admitted, modelled ones still checked. -/
@[open_world]
structure ChatRequest where
  model : String
  temperature : Option Decimal
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-- A private type: the instances are written for it too. -/
private structure Secret where
  value : String
  deriving Encode, HasSchema, Schema.Conforms

/-- A grant, the uniqueness Spec's example. -/
structure Grant where
  role : String
  deriving Encode, Decode, LawfulCodec, HasSchema, Schema.Conforms

/-! ## The corrections to the fork, pinned -/

/-- **An `Option` field is not required** (a correction to the fork, which
marked every field required). -/
theorem point_required : (schemaOf Point).required = ["x", "y"] := rfl

/-- Every field is a property, in field order. -/
theorem point_properties :
    (schemaOf Point).properties.map (·.1) = ["x", "y", "label"] := rfl

/-- The renamed properties, and `required` under the renamed name. -/
theorem toolMessage_properties :
    (schemaOf ToolMessage).properties.map (·.1) = ["tool_calls", "finish_reason"] ∧
      (schemaOf ToolMessage).required = ["tool_calls"] := ⟨rfl, rfl⟩

/-- The per-field name reaches the schema: the property is `workers/message`,
which is not a Lean identifier, and only the non-`Option` field is required. -/
theorem versionAnnotations_properties :
    (schemaOf VersionAnnotations).properties.map (·.1) = ["workers/message", "migrationTag"] ∧
      (schemaOf VersionAnnotations).required = ["workers/message"] := ⟨rfl, rfl⟩

/-- A derived structure is closed unless it opts out. -/
theorem point_closed : (schemaOf Point).additionalProperties = some Schema.nothing := rfl

/-- **`@[open_world]` opens it** — the keyword, not a marker in `description`. -/
theorem chat_open : (schemaOf ChatRequest).additionalProperties = some {} := rfl

/-- `Nat` publishes `minimum: 0`. -/
example : (schemaOf Nat).minimum = some ⟨0, 0⟩ := nat_minimum

/-! ## `uniqueNamesSpec` -/

/-- A validator: a schema and a value to a verdict. -/
abbrev Validator := Schema → JsonValue → Except ValidationError Unit

/-- Every object that validates against a schema that constrains objects
names each member once. -/
def AcceptsOnlyUnique (V : Validator) : Prop :=
  ∀ (s : Schema) (ms : Members), s.constrainsObjects = true → V s (.obj ms) = .ok () →
    (names ms).Nodup

/-- A repeated name collapsed to its last member: what `Lean.Json`'s parser
(a `TreeMap`) did to every object before the fork's validator saw it. -/
def collapseLast : Members → Members
  | [] => []
  | (k, v) :: rest => if (names rest).contains k then collapseLast rest else (k, v) :: collapseLast rest

/-- **The fork's pipeline**: collapse repeats last-wins, then validate. -/
def forkPipeline : Validator := fun s v =>
  match v with
  | .obj ms => validateJson s (.obj (collapseLast ms))
  | v => validateJson s v

/-- The escalation: an `"admin"` that a first-wins reader sees. -/
def escalation : Members := [("role", .str "admin"), ("role", .str "user")]

/-- The grant schema: `"role"` must be `"user"`. -/
def userOnly : Schema := Schema.object [("role", Schema.string (enum := some ["user"]))] ["role"]

/-- The fork's pipeline accepts the escalation. Kernel-checked. -/
theorem forkPipeline_escalation : forkPipeline userOnly (.obj escalation) = .ok () := by
  show validateJson userOnly (.obj (collapseLast escalation)) = .ok ()
  have : collapseLast escalation = [("role", .str "user")] := by decide
  rw [this]
  exact Fits.tagged "role" _ _ (validateJson_stringEnum_mem _ _ (by decide))

/-- **`json-unique-names` at the schema layer, with teeth.** -/
def uniqueNamesSpec : Formality.Spec Validator where
  prop := AcceptsOnlyUnique
  impl := validateJson
  satisfies := fun _ _ hk h => validateJson_object_nodup hk h
  counter := forkPipeline
  rejects := fun h => absurd (h userOnly escalation rfl forkPipeline_escalation) (by decide)

/-! ## `closedWorldSpec` -/

/-- A closed object that validates names only its properties. -/
def ClosedWorld (V : Validator) : Prop :=
  ∀ (props : List (String × Schema)) (req : List String) (ms : Members),
    V (Schema.object props req) (.obj ms) = .ok () → ∀ n ∈ names ms, n ∈ props.map (·.1)

/-- **Every schema opened**: what a web framework's validation schema once did
to an open type, applied to all. -/
def openEverything : Validator := fun s v => validateJson { s with additionalProperties := some {} } v

/-- An extra `"admin"` member. -/
def extraMember : Members := [("role", .str "user"), ("admin", .bool true)]

/-- The schema with only `role`. -/
def roleOnly : Schema := Schema.object [("role", Schema.string)] ["role"]

/-- The opened validator accepts the extra member. Kernel-checked. -/
theorem openEverything_extra : openEverything roleOnly (.obj extraMember) = .ok () :=
  validateJson_openObject_correct [("role", Schema.string)] ["role"] extraMember (by decide)
    (checkRequired_of_mem _ _ (by decide))
    (validateProps_of_valid _ _ fun name s hm v hv => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have : v = .str "user" := by
        have h : member? extraMember "role" = some (.str "user") := by decide
        rw [h] at hv; exact (Option.some.inj hv).symm
      subst this; exact validateJson_string "user")

/-- **`additionalProperties: false`, with teeth.** -/
def closedWorldSpec : Formality.Spec Validator where
  prop := ClosedWorld
  impl := validateJson
  satisfies := fun _ _ _ h => validateJson_object_closed rfl h
  counter := openEverything
  rejects := fun h => absurd (h _ _ extraMember openEverything_extra "admin" (by decide)) (by decide)

/-! `unimplementedKeywordSpec`, `unknownAnnotationSpec` and the reader's
2020-12 meanings evaluate the
reader in the kernel, which needs its body: they are in
`JsonSchemaEvaluated`, a plain (non-`module`) file that sees every body. -/

/-! ## The round trip, on the derived schemas -/

theorem point_roundTrip : ofValue (toValue (schemaOf Point)) = .ok (schemaOf Point) :=
  ofValueWith_toValue {} _ (by decide)

theorem color_roundTrip : ofValue (toValue (schemaOf Color)) = .ok (schemaOf Color) :=
  ofValueWith_toValue {} _ (by decide)

theorem account_roundTrip : ofValue (toValue (schemaOf Account)) = .ok (schemaOf Account) :=
  ofValueWith_toValue {} _ (by decide)

theorem chat_roundTrip : ofValue (toValue (schemaOf ChatRequest)) = .ok (schemaOf ChatRequest) :=
  ofValueWith_toValue {} _ (by decide)

theorem box_roundTrip : ofValue (toValue (schemaOf (Box Nat))) = .ok (schemaOf (Box Nat)) :=
  ofValueWith_toValue {} _ (by decide)

/-- A pair reads back as itself: its arity (`minItems`, `maxItems`, `items:
false`) included — `false` written as the boolean schema and read back as
`Schema.nothing`. -/
theorem pair_roundTrip : ofValue (toValue (schemaOf (Int × Nat))) = .ok (schemaOf (Int × Nat)) :=
  ofValueWith_toValue {} _ (by decide)

/-- A number schema with the numeric keywords added after the first release. -/
def numberKeywords : Schema :=
  { type := [.number], multipleOf := some ⟨1, 1⟩, exclusiveMinimum := some ⟨0, 0⟩,
    exclusiveMaximum := some ⟨15, 1⟩ }

/-- An object schema with the counts and a dependency. -/
def objectKeywords : Schema :=
  { type := [.object], additionalProperties := some {},
    minProperties := some 1, maxProperties := some 3,
    dependentRequired := [("a", ["b", "c"])] }

/-- The keywords added after the first release read back as themselves. -/
theorem keywords_roundTrip : ofValue (toValue numberKeywords) = .ok numberKeywords :=
  ofValueWith_toValue {} _ (by decide)

/-- …and the object counts and dependencies. -/
theorem objectKeywords_roundTrip : ofValue (toValue objectKeywords) = .ok objectKeywords :=
  ofValueWith_toValue {} _ (by decide)

/-- `false` reads back as itself, through the document `false`. -/
theorem nothing_roundTrip : ofValue (toValue Schema.nothing) = .ok Schema.nothing :=
  ofValueWith_toValue {} _ (by decide)

/-- A hand-built `oneOf` reads back as itself: the emitter writes it, the
reader reads it as `oneOf`, never as `anyOf`. -/
theorem oneOf_roundTrip :
    ofValue (toValue (Schema.oneOfSchemas [Schema.string, Schema.null])) =
      .ok (Schema.oneOfSchemas [Schema.string, Schema.null]) :=
  ofValueWith_toValue {} _ (by decide)

/-! ## `exactlyOneSpec` -/

/-- A `oneOf` that validates has **exactly one** alternative that does
(2020-12 §10.2.1.3). -/
def ExactlyOne (V : Validator) : Prop :=
  ∀ (alts : List Schema) (v : JsonValue), V (Schema.oneOfSchemas alts) v = .ok () →
    alts.countP (accepts · v) = 1

/-- **The fork's `oneOf`**: the keyword published, `anyOf` validated — what
every server in the tree still publishes for an `Option` field. -/
def oneOfAsAnyOf : Validator := fun s v => validateJson { s with anyOf := s.oneOf, oneOf := [] } v

/-- `{}` or `null`: `Option Json.Raw`, as the fork publishes it — the case
where `oneOf` and `anyOf` part: `null` matches both alternatives. -/
def rawOrNull : List Schema := [Schema.any, Schema.null]

/-- The fork's reading accepts `null`, which both alternatives match. -/
theorem oneOfAsAnyOf_null : oneOfAsAnyOf (Schema.oneOfSchemas rawOrNull) .null = .ok () :=
  validateJson_anyOf_correct rawOrNull _ Schema.null (by simp [rawOrNull]) validateJson_null none

/-- Both alternatives accept `null`. -/
theorem rawOrNull_two : rawOrNull.countP (accepts · .null) = 2 := by
  have h1 : accepts Schema.any .null = true := by simp [accepts]
  have h2 : accepts Schema.null .null = true := by simp [accepts, validateJson_null]
  simp [rawOrNull, h1, h2]

/-- **`oneOf` is exactly one, with teeth**: the validator satisfies it; the
fork's `oneOf`-as-`anyOf` does not, on `null` against `Option Json.Raw`'s
alternatives. -/
def exactlyOneSpec : Formality.Spec Validator where
  prop := ExactlyOne
  impl := validateJson
  satisfies := fun alts v h => by
    cases alts with
    | nil => exact absurd h (validateJson_nothing v)
    | cons a rest => exact (validateJson_oneOf_iff (by simp) v).mp h
  counter := oneOfAsAnyOf
  rejects := fun h => by
    have := h rawOrNull .null oneOfAsAnyOf_null
    rw [rawOrNull_two] at this
    cases this

/-! ## `boundedTruthSpec`

The property is over the schema a family of types publishes, one per bound:
**every value of `Bounded d` validates against the schema for `d`** — the
schema is true. `{}` satisfies it. The counter is the schema a reader of the
MCP specification would write for `"structuredContent"`, which MCP declares
as an object (`{ [key: string]: unknown }`): `{"type":"object"}`, open. It is
false of `Bounded d`, which may hold an array or a scalar — `null`, at
`d = 1`. (A schema claiming the depth itself, a `"maxDepth"`, cannot be
written: `Json.Schema` has no field for it, and 2020-12 no keyword, so the
reader reads the name as an annotation that asserts nothing — checked in
`bounded`, below.) -/

open Rfc8259.JsonValue (Bounded) in
/-- The published schema is true of every bounded value, at every bound. -/
def TrueOfBounded (schemaFor : Nat → Schema) : Prop :=
  ∀ (d : Nat) (b : Bounded d), validateJson (schemaFor d) (encode b) = .ok ()

open Rfc8259.JsonValue (Bounded) in
/-- **`Bounded d`'s schema is true, with teeth**: `{}` satisfies it; the
object schema MCP's own type for `"structuredContent"` suggests does not. -/
def boundedTruthSpec : Formality.Spec (Nat → Schema) where
  prop := TrueOfBounded
  impl := fun d => schemaOf (Bounded d)
  satisfies := fun _ b => Conforms.valid b
  counter := fun _ => Schema.openObject []
  rejects := fun h => by
    obtain ⟨_, hms⟩ := validateJson_type_object_complete rfl (h 1 Bounded.null)
    cases hms

/-! ## `boundedObjectTruthSpec`

`BoundedObject d` is a bounded value that is an object (MCP's
`"structuredContent"` shape). Its schema is `{"type":"object"}`, open; the
property is that the schema is true of every value *and* admits only objects.
`{}` satisfies the first half and fails the second on `[]` — exactly the
counter `boundedTruthSpec` uses for `Bounded d`, now on the other side of the
refinement. -/

open Rfc8259.JsonValue (BoundedObject) in
/-- The two things a bounded object's schema must say. -/
def AcceptsOnlyObjects (s : Schema) : Prop :=
  (∀ (d : Nat) (b : BoundedObject d), validateJson s b.val = .ok ()) ∧
    (∀ v : JsonValue, validateJson s v = .ok () → ∃ ms, v = .obj ms)

open Rfc8259.JsonValue (BoundedObject) in
/-- **`BoundedObject d`'s schema is true and has the object rule**: the open
object schema satisfies it; `{}` — which admits an array — does not. -/
def boundedObjectTruthSpec : Formality.Spec Schema where
  prop := AcceptsOnlyObjects
  impl := Schema.openObject []
  satisfies :=
    ⟨fun _ b => boundedObject_schema_admits b,
     fun _ h => boundedObject_schema_only_objects (d := 0) h⟩
  counter := Schema.any
  rejects := by
    rintro ⟨_, hOnly⟩
    obtain ⟨ms, hms⟩ := hOnly (.arr []) (validateJson_any none (.arr []))
    cases hms

/-! ## The compiled validator -/

/-- Parse a JSON text (formality-rfc8259's parser), for the checks. -/
def parse! (s : String) : JsonValue :=
  match JsonValue.parse s with
  | .ok v => v
  | .error _ => .str s!"<unparsed: {s}>"

/-- The verdict's message, `ok` when it validates. -/
def verdict (s : Schema) (text : String) : String :=
  match validate s (parse! text) with
  | .ok () => "ok"
  | .error e => toString e

def validator : CheckM Unit := do
  -- integers: a value test, formality-json's own
  checkEq "Nat accepts 3" (verdict (schemaOf Nat) "3") "ok"
  checkEq "Nat accepts 1.0 (an integer value)" (verdict (schemaOf Nat) "1.0") "ok"
  checkEq "Nat refuses 1.5 (the fork accepted it)" (verdict (schemaOf Nat) "1.5")
    "Not an integer: 1.5"
  checkEq "Nat refuses -1" (verdict (schemaOf Nat) "-1")
    "Value -1 out of range (expected min=0 )"
  checkEq "UInt8 refuses 256" (verdict (schemaOf UInt8) "256")
    "Value 256 out of range (expected min=0 max=255)"
  checkEq "Int8 accepts -128" (verdict (schemaOf Int8) "-128") "ok"
  -- decimal bounds: cross-multiplied at each other's scale
  checkEq "2 is above maximum 1.5" (verdict (Schema.number none (some ⟨15, 1⟩)) "2")
    "Value 2 out of range (expected  max=1.5)"
  checkEq "1.25 is within maximum 1.5" (verdict (Schema.number none (some ⟨15, 1⟩)) "1.25") "ok"
  checkEq "0.5 is below minimum 1" (verdict (Schema.number (some ⟨1, 0⟩) none) "0.5")
    "Value 0.5 out of range (expected min=1 )"
  -- objects
  checkEq "a derived structure validates its own encoding"
    (verdict (schemaOf Point) "{\"x\":-1,\"y\":2,\"label\":\"p\"}") "ok"
  checkEq "an absent Option member is fine" (verdict (schemaOf Point) "{\"x\":-1,\"y\":2}") "ok"
  checkEq "an explicit null Option member is fine (the decoder reads none)"
    (verdict (schemaOf Point) "{\"x\":-1,\"y\":2,\"label\":null}") "ok"
  checkEq "a missing required member" (verdict (schemaOf Point) "{\"x\":1}")
    "Missing required field: y"
  checkEq "an unknown member, closed world" (verdict (schemaOf Point) "{\"x\":1,\"y\":2,\"z\":3}")
    "Unknown property: z"
  checkEq "a repeated name is refused before any member is read"
    (verdict (schemaOf Grant) "{\"role\":\"admin\",\"role\":\"user\"}")
    "Member named more than once: role"
  checkEq "a nested refusal is located"
    (verdict (schemaOf Account) "{\"id\":\"1\",\"delta\":200,\"shade\":\"light\",\"corner\":[1,2]}")
    "Invalid property 'delta': Value 200 out of range (expected min=-128 max=127)"
  checkEq "UInt64 is a string" (verdict (schemaOf Account) "{\"id\":1,\"delta\":0,\"shade\":\"dark\",\"corner\":[1,2]}")
    "Invalid property 'id': Type mismatch: expected string, got number"
  -- open world
  checkEq "open world admits an unmodelled member"
    (verdict (schemaOf ChatRequest) "{\"model\":\"m\",\"top_p\":0.9}") "ok"
  checkEq "…and still checks a modelled one (a schema opened by dropping its properties does not)"
    (verdict (schemaOf ChatRequest) "{\"model\":\"m\",\"temperature\":\"hot\"}")
    "Invalid property 'temperature': No schema in anyOf matched"
  checkEq "…and still requires one" (verdict (schemaOf ChatRequest) "{\"top_p\":0.9}")
    "Missing required field: model"
  -- tagged values
  checkEq "an enum tag" (verdict (schemaOf Color) "\"red\"") "ok"
  checkEq "a tagged payload" (verdict (schemaOf Color) "{\"rgb\":{\"r\":1,\"g\":2,\"b\":3}}") "ok"
  checkEq "an unknown tag" (verdict (schemaOf Color) "\"blue\"") "No schema in anyOf matched"
  checkEq "a pure enum refuses another string" (verdict (schemaOf Shade) "\"grey\"")
    "Invalid enum value 'grey'. Allowed: [light, dark]"
  -- arrays
  checkEq "a pair needs two items: its minItems" (verdict (schemaOf (Int × Nat)) "[1]")
    "Array of 1 items out of range (expected min=2 max=2)"
  checkEq "…and no third: its maxItems" (verdict (schemaOf (Int × Nat)) "[1,2,3]")
    "Array of 3 items out of range (expected min=2 max=2)"
  checkEq "a pair validates" (verdict (schemaOf (Int × Nat)) "[-1,2]") "ok"
  checkEq "prefixItems does not constrain the length: [] validates (2020-12 §10.3.1.1)"
    (verdict { type := [.array], prefixItems := [Schema.string] } "[]") "ok"
  checkEq "…and a shorter array is checked where it has items"
    (verdict { type := [.array], prefixItems := [Schema.string, Schema.string] } "[1]")
    "Invalid array item at index 0: Type mismatch: expected string, got number"
  checkEq "items: false refuses an item after the prefix"
    (verdict { type := [.array], prefixItems := [Schema.string], items := some Schema.nothing }
      "[\"a\",1]")
    "Invalid array item at index 1: No value is valid against the schema false"
  checkEq "a list item refusal names its index" (verdict (schemaOf (List Nat)) "[1,2,-3]")
    "Invalid array item at index 2: Value -3 out of range (expected min=0 )"
  checkEq "items after the prefix are indexed from the prefix's end (the fork restarted at 0)"
    (verdict { type := [.array], prefixItems := [Schema.string], items := some (schemaOf Nat) }
      "[\"a\",1,-2]")
    "Invalid array item at index 2: Value -2 out of range (expected min=0 )"
  -- the Specs' counters, compiled
  check "the fork's pipeline accepts the escalation"
    (forkPipeline userOnly (.obj escalation) matches .ok ())
  check "the opened validator accepts the extra member"
    (openEverything roleOnly (.obj extraMember) matches .ok ())

/-! ## The emitted documents -/

def emitted : CheckM Unit := do
  checkEq "a pair states its arity: minItems, maxItems, items: false"
    (toText (schemaOf (Int × Nat)))
    (some "{\"type\":\"array\",\"items\":false,\"prefixItems\":[{\"type\":\"integer\"},{\"type\":\"integer\",\"minimum\":0}],\"minItems\":2,\"maxItems\":2}")
  checkEq "false is written false, not {\"anyOf\":[]} (2020-12 §10.2.1.2)"
    (toText Schema.nothing) (some "false")
  checkEq "…as is a oneOf of none" (toText (Schema.oneOfSchemas [])) (some "false")
  checkEq "…not false with a description, which a boolean schema cannot carry: written as {not: {}}"
    (toText { Schema.nothing with description := some "never" }) (some "{\"description\":\"never\",\"not\":{}}")
  checkEq "an empty prefixItems is not written (2020-12 §10.3.1.1: as if absent)"
    (toText { type := [.array], prefixItems := [] }) (some "{\"type\":\"array\"}")
  checkEq "an empty tuple: no items at all"
    (toText (Schema.tuple [])) (some "{\"type\":\"array\",\"items\":false,\"minItems\":0,\"maxItems\":0}")
  checkEq "an empty anyOf on a string node is not written (the validator does not read it)"
    (toText { type := [.string], anyOf := [] }) (some "{\"type\":\"string\"}")
  checkEq "Point's schema"
    (toText (schemaOf Point))
    (some "{\"type\":\"object\",\"properties\":{\"x\":{\"type\":\"integer\"},\"y\":{\"type\":\"integer\",\"minimum\":0},\"label\":{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}},\"additionalProperties\":false,\"required\":[\"x\",\"y\"]}")
  checkEq "an open schema says additionalProperties: true"
    (toText (schemaOf ChatRequest))
    (some "{\"type\":\"object\",\"properties\":{\"model\":{\"type\":\"string\"},\"temperature\":{\"anyOf\":[{\"type\":\"number\"},{\"type\":\"null\"}]}},\"additionalProperties\":true,\"required\":[\"model\"]}")
  checkEq "Color's schema: anyOf of the enum and the tagged payloads"
    (toText (schemaOf Color))
    (some "{\"anyOf\":[{\"type\":\"string\",\"enum\":[\"red\",\"green\"]},{\"type\":\"object\",\"properties\":{\"rgb\":{\"type\":\"object\",\"properties\":{\"r\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255},\"g\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255},\"b\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255}},\"additionalProperties\":false,\"required\":[\"r\",\"g\",\"b\"]}},\"additionalProperties\":false,\"required\":[\"rgb\"]},{\"type\":\"object\",\"properties\":{\"named\":{\"type\":\"object\",\"properties\":{\"name\":{\"type\":\"string\"},\"alpha\":{\"anyOf\":[{\"type\":\"integer\",\"minimum\":0},{\"type\":\"null\"}]}},\"additionalProperties\":false,\"required\":[\"name\"]}},\"additionalProperties\":false,\"required\":[\"named\"]}]}")
  checkEq "a recursive definition is hoisted to $defs and referenced"
    (toText (Schema.anyOfSchemas [Schema.null, Schema.array (Schema.any (refName := some "T"))]
      (refName := some "T")))
    (some "{\"$defs\":{\"T\":{\"anyOf\":[{\"type\":\"null\"},{\"type\":\"array\",\"items\":{\"$ref\":\"#/$defs/T\"}}]}},\"$ref\":\"#/$defs/T\"}")
  check "every $ref of that document resolves"
    (Schema.refsResolved (Schema.anyOfSchemas [Schema.array (Schema.any (refName := some "T"))]
      (refName := some "T")))
  check "a dangling reference is caught"
    (!Schema.refsResolved (Schema.array (Schema.any (refName := some "Missing"))))
  -- incoherent `refName` hints are written in place, so the
  -- document says what `validate` checks.
  let twoDs := Schema.anyOfSchemas [Schema.anyOfSchemas [Schema.string] (some "D"),
    Schema.anyOfSchemas [Schema.integer] (some "D")]
  checkEq "two different definitions named D are written in place, not as one $defs entry"
    (toText twoDs) (some "{\"anyOf\":[{\"anyOf\":[{\"type\":\"string\"}]},{\"anyOf\":[{\"type\":\"integer\"}]}]}")
  check "…so the emitted document, read back, accepts 1 as validate does"
    ((validate twoDs (.num ⟨1, 0⟩)).isOk &&
      (match ofValue (toValue twoDs) with
       | .ok s => (validate s (.num ⟨1, 0⟩)).isOk
       | .error _ => false))
  checkEq "a reference without a definition is not a dangling $ref"
    (toText (Schema.any (some "D"))) (some "{}")
  checkEq "a reference node's own keywords are not dropped"
    (toText { Schema.string with refName := some "D" }) (some "{\"type\":\"string\"}")
  -- The depth bound: `toText` is an `Option` so a caller cannot hold a text
  -- our reader refuses. `deep n`'s document is `n + 2` JSON levels deep.
  let deep : Nat → Schema := fun n => n.repeat Schema.array Schema.string
  check "a schema nested past the reader's bound (512) is refused, not written"
    ((toText (deep 511)).isNone)
  check "…at the bound itself it is written, not refused (the bound is inclusive)"
    ((toText (deep 510)).isSome)
  check "…and one within it is written, and what it writes reads back as the document"
    (match toText (deep 509) with
     | some t =>
       match JsonValue.parse t with
       | .ok w => w == toValue (deep 509)
       | .error _ => false
     | none => false)
  -- The checks above are not vacuous. The emitter before this narrowing
  -- (`Rfc8259.jsonText`) does write this document — at its own depth, in a
  -- text `JsonValue.parse` refuses, which is the refusal `toText` now makes
  -- instead of writing it; and the printer before 2026-11-17 (`printD`) wrote
  -- `null`, not a text of the document at all.
  check "the old emitter's text is refused by our reader — the text toText declines"
    ((JsonValue.parse (Rfc8259.jsonText (toValue (deep 511)))).isOk == false)
  check "the historical printer writes null for it — the defect toText_ne_null rules out"
    ((toValue (deep 511)).printD == "null")

/-! ## Reading received schemas (`ofValue`) -/

/-- Read a schema document: its re-emitted text, or the refusal. The third
case — the emitter declining its own re-emission, which a document within
`Bounds.maxDepth` never reaches — is reported as itself, never as JSON. -/
def readOf (text : String) : String :=
  match ofValue (parse! text) with
  | .ok s => (toText s).getD "<the re-emission is past our reader's bound>"
  | .error e => toString e

/-- The emitter's own text, read back: `none` when the emitter declined it,
otherwise the schema's re-emitted text (a read error is its message) — so a
"reads back" check compares two `Option String`s and a refusal shows. -/
def readEmitted (text : Option String) : Option String :=
  text.bind fun t =>
    match ofValue (parse! t) with
    | .ok s => toText s
    | .error e => some (toString e)

/-- Read a schema document and validate an instance against it. -/
def readThenValidate (schemaText inst : String) : String :=
  match ofValue (parse! schemaText) with
  | .ok s => match validate s (parse! inst) with
    | .ok () => "ok"
    | .error e => toString e
  | .error e => s!"schema refused: {e}"

/-- `n` definitions, each an `anyOf` of two references to the next: 2^n
nodes inlined, from a document of n lines. -/
def laughs (n : Nat) : String :=
  let defs := (List.range n).map fun i =>
    s!"\"a{i}\":\{\"anyOf\":[\{\"$ref\":\"#/$defs/a{i+1}\"},\{\"$ref\":\"#/$defs/a{i+1}\"}]}"
  "{\"$defs\":{" ++ ",".intercalate (defs ++ [s!"\"a{n}\":\{\"type\":\"null\"}"]) ++
    "},\"$ref\":\"#/$defs/a0\"}"

/-- `n` levels of `items`. -/
def nested (n : Nat) : String :=
  (List.replicate n "{\"type\":\"array\",\"items\":").foldr (· ++ ·) "{}" ++ String.ofList (List.replicate n '}')

def reader : CheckM Unit := do
  -- the dialect
  checkEq "no $schema: 2020-12 (MCP's default)" (readOf "{\"type\":\"string\"}") "{\"type\":\"string\"}"
  checkEq "$schema 2020-12 is read" (readOf
    "{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\",\"type\":\"null\"}") "{\"type\":\"null\"}"
  checkEq "draft-07 is refused as a dialect, before its keywords are looked at"
    (readOf "{\"$schema\":\"http://json-schema.org/draft-07/schema#\",\"definitions\":{}}")
    "at the root: dialect not supported: $schema is http://json-schema.org/draft-07/schema#; only JSON Schema 2020-12 (https://json-schema.org/draft/2020-12/schema) is"
  checkEq "2019-09 is refused" (readOf "{\"$schema\":\"https://json-schema.org/draft/2019-09/schema\"}")
    "at the root: dialect not supported: $schema is https://json-schema.org/draft/2019-09/schema; only JSON Schema 2020-12 (https://json-schema.org/draft/2020-12/schema) is"
  checkEq "$schema below the root" (readOf
    "{\"type\":\"array\",\"items\":{\"$schema\":\"https://json-schema.org/draft/2020-12/schema\"}}")
    "at /items: $schema is read only at the document's root"
  -- strictness: a keyword not implemented is refused, never ignored
  checkEq "pattern is refused, not ignored" (readOf "{\"type\":\"string\",\"pattern\":\"^a$\"}")
    "at the root: keyword not implemented by this validator: pattern"
  checkEq "uniqueItems is refused" (readOf "{\"type\":\"array\",\"uniqueItems\":true}")
    "at the root: keyword not implemented by this validator: uniqueItems"
  -- allOf, not, if/then/else: implemented with the 2020-12-shaped type
  checkEq "if/then: then applies when if matches" (readThenValidate "{\"if\":{\"type\":\"string\"},\"then\":{\"minLength\":2}}" "\"a\"")
    "if matched and then did not: String of 1 characters out of range (expected min=2)"
  checkEq "…and not when if does not" (readThenValidate "{\"if\":{\"type\":\"string\"},\"then\":{\"minLength\":2}}" "1") "ok"
  checkEq "if/else: else applies when if does not match" (readThenValidate "{\"if\":{\"type\":\"string\"},\"else\":{\"minimum\":5}}" "1")
    "if did not match and else did not either: Value 1 out of range (expected min=5 )"
  checkEq "then without if asserts nothing (Core §10.2.2.2)" (readThenValidate "{\"then\":false}" "1") "ok"
  checkEq "allOf: every one" (readThenValidate "{\"allOf\":[{\"type\":\"integer\"},{\"minimum\":2}]}" "1")
    "Schema 1 of allOf does not match: Value 1 out of range (expected min=2 )"
  checkEq "not: refuses what it matches" (readThenValidate "{\"not\":{\"type\":\"string\"}}" "\"a\"")
    "The schema under not matched"
  checkEq "…and admits what it does not" (readThenValidate "{\"not\":{\"type\":\"string\"}}" "1") "ok"
  checkEq "allOf with type and a $ref-free conjunction reads back" (readOf "{\"type\":\"string\",\"allOf\":[{\"minLength\":1}],\"not\":{\"const\":\"x\"}}")
    "{\"type\":\"string\",\"allOf\":[{\"minLength\":1}],\"not\":{\"const\":\"x\"}}"
  checkEq "a keyword of an earlier draft that the 2020-12 meta-schema still lists is refused"
    (readOf "{\"type\":\"object\",\"dependencies\":{\"a\":[\"b\"]}}")
    "at the root: keyword not implemented by this validator: dependencies"
  -- an unknown name: an annotation (2020-12 §6.5)
  checkEq "a near miss is read past (an annotation) …" (readOf "{\"type\":\"string\",\"maxlength\":2}") "{\"type\":\"string\"}"
  checkEq "…and reported as a warning, located"
    ((nearMisses (parse! "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\",\" maxLength\":2}},\"Required\":[\"a\"]}")).map (·.describe))
    ["at the root: Required is not a keyword and asserts nothing; did you mean required?",
     "at /properties/a:  maxLength is not a keyword and asserts nothing; did you mean maxLength?"]
  checkEq "no near miss in an emitted document" ((nearMisses (toValue (schemaOf Point))).length) 0
  checkEq "an unknown name is an annotation: read past" (readOf "{\"type\":\"string\",\"x-vendor\":1}")
    "{\"type\":\"string\"}"
  checkEq "…at any depth, with any value"
    (readOf "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\",\"x-ui\":{\"pattern\":\"x\"}}}}")
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}"
  checkEq "…and it asserts nothing" (readThenValidate "{\"type\":\"string\",\"x-vendor\":1}" "\"a\"") "ok"
  checkEq "…beside $ref too" (readOf
    "{\"$defs\":{\"N\":{\"type\":\"string\"}},\"$ref\":\"#/$defs/N\",\"x-vendor\":1}")
    "{\"type\":\"string\"}"
  checkEq "…at any depth, located" (readOf
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\",\"pattern\":\"^a$\"}}}")
    "at /properties/a: keyword not implemented by this validator: pattern"
  -- `format`: an annotation (2020-12 §7.2.1's default)
  checkEq "format is an annotation: read, asserting nothing" (readOf
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\",\"format\":\"email\"}}}")
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}"
  checkEq "…so a string that is no email validates"
    (readThenValidate "{\"type\":\"string\",\"format\":\"email\"}" "\"not an email\"") "ok"
  checkEq "…and its value is still checked: a string" (readOf "{\"format\":5}")
    "at the root: format must be a string"
  checkEq "…in an unreferenced definition" (readOf
    "{\"$defs\":{\"Unused\":{\"pattern\":\"x\"}},\"type\":\"null\"}")
    "at /$defs/Unused: keyword not implemented by this validator: pattern"
  checkEq "a keyword twice" (readOf "{\"type\":\"string\",\"type\":\"null\"}")
    "at the root: keyword named more than once: type"
  -- annotations: accepted, checked for type, assert nothing
  checkEq "annotations are read and assert nothing" (readOf
    "{\"title\":\"T\",\"description\":\"d\",\"examples\":[1],\"default\":2,\"$comment\":\"c\",\"deprecated\":true,\"readOnly\":false,\"writeOnly\":false,\"type\":\"integer\"}")
    "{\"type\":\"integer\",\"description\":\"d\"}"
  checkEq "an annotation of the wrong type" (readOf "{\"title\":5}")
    "at the root: title must be a string"
  -- `oneOf`: exactly one (2020-12 §10.2.1.3)
  checkEq "oneOf is read as itself" (readOf "{\"oneOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}")
    "{\"oneOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}"
  checkEq "oneOf: one alternative matches" (readThenValidate
    "{\"oneOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}" "null") "ok"
  checkEq "oneOf: none matches" (readThenValidate
    "{\"oneOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}" "1") "No schema in oneOf matched"
  checkEq "oneOf: two match, refused (anyOf would accept)" (readThenValidate
    "{\"oneOf\":[{},{\"type\":\"null\"}]}" "null")
    "More than one schema in oneOf matched (alternatives 0 and 1)"
  checkEq "…the same document as anyOf accepts it" (readThenValidate
    "{\"anyOf\":[{},{\"type\":\"null\"}]}" "null") "ok"
  checkEq "oneOf below properties, the fork's Option field" (readThenValidate
    "{\"type\":\"object\",\"properties\":{\"to\":{\"oneOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}},\"additionalProperties\":false}"
    "{\"to\":7}") "Invalid property 'to': No schema in oneOf matched"
  checkEq "oneOf beside type: both read, both applied" (readThenValidate "{\"type\":\"string\",\"oneOf\":[{\"minLength\":1}]}" "1")
    "Type mismatch: expected string, got number"
  checkEq "oneOf beside anyOf: both read" (readOf "{\"anyOf\":[{}],\"oneOf\":[{}]}")
    "{\"anyOf\":[{}],\"oneOf\":[{}]}"
  checkEq "an empty oneOf is refused" (readOf "{\"oneOf\":[]}")
    "at the root: oneOf must be a non-empty array of schemas"
  checkEq "an unknown keyword inside oneOf is refused, located" (readOf "{\"oneOf\":[{\"pattern\":\"x\"}]}")
    "at /oneOf/0: keyword not implemented by this validator: pattern"
  -- 2020-12's meanings, not the derived types' defaults
  checkEq "absent additionalProperties is open (2020-12), not closed"
    (readOf "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}")
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}"
  checkEq "additionalProperties: false alone admits no member"
    (readThenValidate "{\"type\":\"object\",\"additionalProperties\":false}" "{\"a\":1}")
    "Unknown property: a"
  checkEq "additionalProperties as a schema: each other member against it"
    (readThenValidate "{\"type\":\"object\",\"properties\":{\"a\":{}},\"additionalProperties\":{\"type\":\"string\"}}" "{\"a\":1,\"b\":2}")
    "Invalid property 'b': Type mismatch: expected string, got number"
  -- the vocabulary added with the reader
  checkEq "maxLength" (readThenValidate "{\"type\":\"string\",\"maxLength\":3}" "\"abcd\"")
    "String of 4 characters out of range (expected max=3)"
  checkEq "minLength counts characters, not bytes" (readThenValidate "{\"type\":\"string\",\"minLength\":2}" "\"é\"")
    "String of 1 characters out of range (expected min=2)"
  checkEq "minItems" (readThenValidate "{\"type\":\"array\",\"minItems\":1}" "[]")
    "Array of 0 items out of range (expected min=1)"
  checkEq "a count may be written 2.0" (readOf "{\"type\":\"string\",\"minLength\":2.0}")
    "{\"type\":\"string\",\"minLength\":2}"
  checkEq "a count may not be -1" (readOf "{\"type\":\"string\",\"minLength\":-1}")
    "at the root: minLength must be a non-negative integer"
  -- type arrays, enum and const
  checkEq "type array: read as a set of types" (readOf "{\"type\":[\"string\",\"null\"],\"maxLength\":2}")
    "{\"type\":[\"string\",\"null\"],\"maxLength\":2}"
  checkEq "type array with an enum: null is of a listed type and refused by the enum"
    (readThenValidate "{\"type\":[\"string\",\"null\"],\"enum\":[\"a\",\"b\"]}" "null")
    "Invalid enum value 'null'. Allowed: [a, b]"
  checkEq "enum with null, no type: null validates" (readThenValidate "{\"enum\":[\"a\",null]}" "null") "ok"
  checkEq "const: equal by value (1.0 is 1, Core §4.2.2)" (readThenValidate "{\"const\":1}" "1.0") "ok"
  checkEq "an integer enum: equality by value" (readThenValidate "{\"type\":\"integer\",\"enum\":[1,2]}" "2.0") "ok"
  checkEq "an object enum: members in any order (Core §4.2.2)"
    (readThenValidate "{\"enum\":[{\"a\":1,\"b\":[true,null]}]}" "{\"b\":[true,null],\"a\":1}") "ok"
  checkEq "…and a different value refused"
    (readThenValidate "{\"enum\":[{\"a\":1}]}" "{\"a\":2}") "Invalid enum value '{\"a\":2}'. Allowed: [{\"a\":1}]"
  checkEq "a type twice" (readOf "{\"type\":[\"string\",\"string\"]}") "at the root: type names string more than once"
  checkEq "type and enum disjoint: nothing validates"
    (readThenValidate "{\"type\":\"integer\",\"enum\":[\"a\"]}" "1") "Invalid enum value '1'. Allowed: [a]"
  -- combinations: every keyword applies (2020-12 Core §7.1)
  checkEq "type with anyOf: both apply" (readThenValidate "{\"type\":\"string\",\"anyOf\":[{\"minLength\":1}]}" "\"\"")
    "No schema in anyOf matched"
  checkEq "anyOf with a type-specific keyword: both apply" (readThenValidate "{\"anyOf\":[{\"type\":\"string\"}],\"minLength\":1}" "\"\"")
    "String of 0 characters out of range (expected min=1)"
  checkEq "a type-specific keyword without type constrains its own type only"
    (readThenValidate "{\"properties\":{\"a\":{\"type\":\"string\"}}}" "{\"a\":1}")
    "Invalid property 'a': Type mismatch: expected string, got number"
  checkEq "…and passes another type" (readThenValidate "{\"properties\":{\"a\":{\"type\":\"string\"}}}" "7") "ok"
  checkEq "anyOf: [] is not a 2020-12 schema" (readOf "{\"anyOf\":[]}")
    "at the root: anyOf must be a non-empty array of schemas"
  -- 2020-12 Validation §6.2, §6.5, §8 and Appendix A, added after the first release
  checkEq "multipleOf: an exact decimal multiple validates (0.3 of 0.1)" (readThenValidate "{\"type\":\"number\",\"multipleOf\":0.1}" "0.3")
    "ok"
  checkEq "multipleOf: a non-multiple is refused" (readThenValidate "{\"type\":\"number\",\"multipleOf\":0.1}" "0.35")
    "Value 0.35 is not a multiple of 0.1"
  checkEq "multipleOf on an integer" (readThenValidate "{\"type\":\"integer\",\"multipleOf\":2}" "3")
    "Value 3 is not a multiple of 2"
  checkEq "multipleOf 0 is refused (strictly greater than 0)" (readOf "{\"multipleOf\":0}")
    "at the root: multipleOf must be a number greater than 0"
  checkEq "exclusiveMinimum: the bound itself is refused" (readThenValidate "{\"type\":\"integer\",\"exclusiveMinimum\":0}" "0")
    "Value 0 is not greater than 0"
  checkEq "…and above it validates" (readThenValidate "{\"type\":\"integer\",\"exclusiveMinimum\":0}" "1")
    "ok"
  checkEq "exclusiveMaximum compared exactly across scales" (readThenValidate "{\"type\":\"number\",\"exclusiveMaximum\":1.5}" "1.50")
    "Value 1.50 is not less than 1.5"
  checkEq "minProperties" (readThenValidate "{\"type\":\"object\",\"minProperties\":1}" "{}")
    "Object of 0 members out of range (expected min=1)"
  checkEq "maxProperties" (readThenValidate "{\"type\":\"object\",\"maxProperties\":1}" "{\"a\":1,\"b\":2}")
    "Object of 2 members out of range (expected max=1)"
  checkEq "dependentRequired: a present member's dependency missing" (readThenValidate "{\"type\":\"object\",\"dependentRequired\":{\"a\":[\"b\"]}}" "{\"a\":1}")
    "Member a requires member b"
  checkEq "…present" (readThenValidate "{\"type\":\"object\",\"dependentRequired\":{\"a\":[\"b\"]}}" "{\"a\":1,\"b\":2}")
    "ok"
  checkEq "…and nothing required when the member is absent" (readThenValidate "{\"type\":\"object\",\"dependentRequired\":{\"a\":[\"b\"]}}" "{\"b\":1}")
    "ok"
  checkEq "dependentRequired names a dependency twice: refused" (readOf "{\"dependentRequired\":{\"a\":[\"b\",\"b\"]}}")
    "at the root: dependentRequired names b more than once"
  checkEq "the content keywords are annotations: read, asserting nothing" (readThenValidate "{\"type\":\"string\",\"contentEncoding\":\"base64\",\"contentMediaType\":\"application/json\",\"contentSchema\":{\"type\":\"object\"}}" "\"not base64 at all\"")
    "ok"
  checkEq "contentSchema must be a schema" (readOf "{\"contentSchema\":3}")
    "at the root: contentSchema must be a schema (an object or a boolean)"
  checkEq "definitions is $defs (Validation Appendix A)" (readOf "{\"definitions\":{\"N\":{\"type\":\"string\"}},\"$ref\":\"#/definitions/N\"}")
    "{\"type\":\"string\"}"
  checkEq "…a separate container: #/$defs/N does not find definitions' N" (readOf "{\"definitions\":{\"N\":{\"type\":\"string\"}},\"$ref\":\"#/$defs/N\"}")
    "at the root: $ref to a definition that does not exist: N"
  checkEq "…every definitions entry read, referenced or not" (readOf "{\"definitions\":{\"U\":{\"pattern\":\"x\"}},\"type\":\"string\"}")
    "at /definitions/U: keyword not implemented by this validator: pattern"
  checkEq "…and only at the root" (readOf "{\"type\":\"array\",\"items\":{\"definitions\":{}}}")
    "at /items: definitions is read only at the document's root"
  -- boolean schemas
  checkEq "true is {}" (readThenValidate "true" "[1]") "ok"
  checkEq "false admits nothing" (readThenValidate "false" "null") "No value is valid against the schema false"
  checkEq "a number is not a schema" (readOf "3") "at the root: a schema is an object or a boolean, not a number"
  -- references
  checkEq "a local $ref is inlined" (readOf
    "{\"$defs\":{\"Name\":{\"type\":\"string\",\"minLength\":1}},\"type\":\"object\",\"properties\":{\"n\":{\"$ref\":\"#/$defs/Name\"}},\"required\":[\"n\"]}")
    "{\"type\":\"object\",\"properties\":{\"n\":{\"type\":\"string\",\"minLength\":1}},\"required\":[\"n\"]}"
  checkEq "a definition name is an RFC 6901 token" (readOf
    "{\"$defs\":{\"a/b~c\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/a~1b~0c\"}") "{\"type\":\"null\"}"
  checkEq "the emitter escapes it" (toText (Schema.anyOfSchemas [Schema.null] (refName := some "a/b")))
    (some "{\"$defs\":{\"a/b\":{\"anyOf\":[{\"type\":\"null\"}]}},\"$ref\":\"#/$defs/a~1b\"}")
  -- RFC 6901 §6: a `$ref` is a URI fragment, so a name holding a
  -- character the fragment rule does not admit is percent-encoded, and read back.
  checkEq "the emitter percent-encodes a name the fragment rule does not admit"
    (toText (Schema.anyOfSchemas [Schema.null] (refName := some "a b%é")))
    (some "{\"$defs\":{\"a b%é\":{\"anyOf\":[{\"type\":\"null\"}]}},\"$ref\":\"#/$defs/a%20b%25%C3%A9\"}")
  checkEq "the reader decodes it" (readOf
    "{\"$defs\":{\"a b%é\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/a%20b%25%C3%A9\"}") "{\"type\":\"null\"}"
  checkEq "a percent-encoded $defs is the same pointer (RFC 3986 §2.1)" (readOf
    "{\"$defs\":{\"A\":{\"type\":\"null\"}},\"$ref\":\"#/%24defs/A\"}") "{\"type\":\"null\"}"
  checkEq "a raw space is no URI fragment" (readOf "{\"$defs\":{\"a b\":{}},\"$ref\":\"#/$defs/a b\"}")
    "at the root: $ref not supported (only #/$defs/<name>): #/$defs/a b"
  checkEq "an escape RFC 6901 does not define" (readOf "{\"$defs\":{\"a\":{}},\"$ref\":\"#/$defs/a~2\"}")
    "at the root: $ref not supported (only #/$defs/<name>): #/$defs/a~2"
  checkEq "a SchemaError path is an RFC 6901 pointer" (readOf
    "{\"properties\":{\"a/b\":{\"type\":3}}}")
    "at /properties/a~1b: type must be a type name or a non-empty array of them"
  checkEq "a remote $ref is refused, not fetched" (readOf "{\"$ref\":\"https://example.com/s.json\"}")
    "at the root: remote $ref not dereferenced: https://example.com/s.json"
  checkEq "another pointer is not supported" (readOf "{\"$ref\":\"#/properties/a\"}")
    "at the root: $ref not supported (only #/$defs/<name>): #/properties/a"
  checkEq "an unresolved $ref is refused, not permissive" (readOf "{\"$ref\":\"#/$defs/Nope\"}")
    "at the root: $ref to a definition that does not exist: Nope"
  checkEq "a recursive $ref is refused where it closes" (readOf
    "{\"$defs\":{\"T\":{\"type\":\"array\",\"items\":{\"$ref\":\"#/$defs/T\"}}},\"$ref\":\"#/$defs/T\"}")
    "at /$defs/T/items: recursive $ref not supported: T"
  checkEq "$ref beside an assertion" (readOf "{\"$defs\":{\"A\":{}},\"$ref\":\"#/$defs/A\",\"type\":\"string\"}")
    "at the root: $ref beside type is not supported"
  checkEq "$ref beside an annotation is fine" (readOf
    "{\"$defs\":{\"A\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/A\",\"description\":\"d\"}") "{\"type\":\"null\"}"
  -- bounds
  check "2^20 nodes from 21 definitions: the expansion budget"
    ((readOf (laughs 20)).endsWith "more $ref expansions than the reader's bound")
  check "64 levels of nesting are read" (ofValue (parse! (nested 63)) matches .ok _)
  check "65 are refused" ((readOf (nested 64)).endsWith "schema nested deeper than the reader's bound")
  -- the round trip, compiled, on derived schemas
  checkEq "Point's schema reads back" (readEmitted (toText (schemaOf Point)))
    (toText (schemaOf Point))
  checkEq "Color's schema reads back" (readEmitted (toText (schemaOf Color)))
    (toText (schemaOf Color))
  checkEq "Account's schema reads back" (readEmitted (toText (schemaOf Account)))
    (toText (schemaOf Account))
  checkEq "ChatRequest's (open) schema reads back" (readEmitted (toText (schemaOf ChatRequest)))
    (toText (schemaOf ChatRequest))
  checkEq "a oneOf reads back" (readEmitted (toText (Schema.oneOfSchemas [Schema.string, Schema.null])))
    (toText (Schema.oneOfSchemas [Schema.string, Schema.null]))

/-! ## Every derived encoding validates, compiled -/

/-- The compiled validator on `a`'s encoding. -/
def conformsAt {α : Type} [HasSchema α] [Encode α] (a : α) : Bool :=
  validate (schemaOf α) (encode a) matches .ok ()

def conformance : CheckM Unit := do
  check "Point" (conformsAt ({ x := -3, y := 4, label := none } : Point))
  check "Color.named" (conformsAt (Color.named "teal" (some 3)))
  check "Box Nat" (conformsAt ({ item := 1, items := [2, 3], spare := some 4 } : Box Nat))
  check "Account" (conformsAt
    ({ id := 18446744073709551615, delta := -128, shade := .dark, corner := (-1, 2) } : Account))
  check "Labelled (extends)" (conformsAt ({ x := 1, y := 2, label := some "l", tag := "t" } : Labelled))

/-! ## `JsonValue.Bounded d` -/

open Rfc8259.JsonValue (Bounded) in
/-- What the decoder makes of a text, as `Bounded d`: `ok`, or the refusal. -/
def decodeBoundedOf (d : Nat) (text : String) : String :=
  match decode (α := Bounded d) (parse! text) with
  | .ok _ => "ok"
  | .error e => toString e

open Rfc8259.JsonValue (Bounded) in
def bounded : CheckM Unit := do
  checkEq "Bounded 509 publishes {}" (toText (schemaOf (Bounded 509))) (some "{}")
  checkEq "…which reads back" (readEmitted (toText (schemaOf (Bounded 509)))) (some "{}")
  check "a Bounded 3 value conforms, compiled"
    (conformsAt (Bounded.obj [("k", Bounded.arr [Bounded.num ⟨1, 0⟩])] : Bounded 3))
  checkEq "the schema admits a value one level too deep (bounded_schema_incomplete)"
    (verdict (schemaOf (Bounded 2)) "[[1]]") "ok"
  checkEq "…which the decoder refuses (Json.bounded_decode_ok)"
    (decodeBoundedOf 2 "[[1]]") "at the root: nested deeper than 2 levels"
  checkEq "…and reads at its own depth (Json.bounded_decode_of)" (decodeBoundedOf 3 "[[1]]") "ok"
  checkEq "a schema claiming a depth asserts nothing: 2020-12 has no maxDepth, so it is an annotation"
    (readOf "{\"maxDepth\":3}") "{}"

/-! ## Repeated names: refused, never negated into acceptance (S1)

The differential farm's minimised repros, read from their text
by the reader and the JSON parser a server runs, through `validate` and
`Json.Schema.verdict`. Until 2026-11-17 the first four answered VALID. -/

/-- The three-valued verdict on a schema text and an instance text. -/
def judge (schemaText instText : String) : String :=
  match ofValue (parse! schemaText) with
  | .error _ => "schema refused"
  | .ok s =>
    match Json.Schema.verdict s (parse! instText) with
    | .valid => "valid"
    | .invalid e => s!"invalid: {e}"
    | .refused k => s!"refused: {k}"

def repeatedNames : CheckM Unit := do
  let dup := "{\"a\":1,\"a\":2}"
  checkEq "S1: not type object, a repeated name" (judge "{\"not\":{\"type\":\"object\"}}" dup) "refused: a"
  checkEq "S1: not required" (judge "{\"not\":{\"required\":[\"a\"]}}" dup) "refused: a"
  checkEq "S1: not maxProperties" (judge "{\"not\":{\"maxProperties\":1}}" dup) "refused: a"
  checkEq "S1 via const: not const {a:1}, an instance that IS {a:1} read last-wins"
    (judge "{\"not\":{\"const\":{\"a\":1}}}" "{\"a\":1,\"a\":1}") "refused: a"
  checkEq "if/then cannot route around it"
    (judge "{\"if\":{\"type\":\"object\"},\"then\":false,\"else\":true}" dup) "refused: a"
  checkEq "nested in an array item" (judge "{\"items\":{\"not\":{\"type\":\"object\"}}}" "[{\"a\":1,\"a\":2}]")
    "refused: a"
  checkEq "type object alone is refused as before" (judge "{\"type\":\"object\"}" dup) "refused: a"
  checkEq "validate reports the refusal as the repeated member" (match ofValue (parse! "{\"not\":{\"type\":\"object\"}}") with
      | .ok s => match validate s (parse! dup) with | .ok () => "ok" | .error e => toString e
      | .error _ => "schema refused") "Member named more than once: a"
  checkEq "true says nothing about objects" (judge "true" dup) "valid"
  checkEq "an array schema says nothing about its items' objects"
    (judge "{\"type\":\"array\"}" "[{\"a\":1,\"a\":2}]") "valid"
  checkEq "not string: invalid under every reading, so its negation is valid"
    (judge "{\"not\":{\"type\":\"string\"}}" dup) "valid"
  checkEq "distinct names: not type object is invalid, as 2020-12 says"
    (judge "{\"not\":{\"type\":\"object\"}}" "{\"a\":1,\"b\":2}") "invalid: The schema under not matched"

end JsonSchemaTest

open JsonSchemaTest in
public def main : IO UInt32 :=
  Check.main "jsonschematest"
    [("the validator, compiled", validator),
     ("the emitted documents", emitted),
     ("reading received schemas", reader),
     ("derived encodings conform, compiled", conformance),
     ("JsonValue.Bounded d: the schema {}, the bound in the type", bounded),
     ("repeated names are refused, and no negation accepts them", repeatedNames)]
