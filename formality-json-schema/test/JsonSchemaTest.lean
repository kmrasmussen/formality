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
    ((schemaOf Point).properties.getD []).map (·.1) = ["x", "y", "label"] := rfl

/-- The renamed properties, and `required` under the renamed name. -/
theorem toolMessage_properties :
    ((schemaOf ToolMessage).properties.getD []).map (·.1) = ["tool_calls", "finish_reason"] ∧
      (schemaOf ToolMessage).required = ["tool_calls"] := ⟨rfl, rfl⟩

/-- A derived structure is closed unless it opts out. -/
theorem point_closed : (schemaOf Point).additionalProperties = false := rfl

/-- **`@[open_world]` opens it** — the keyword, not a marker in `description`. -/
theorem chat_open : (schemaOf ChatRequest).additionalProperties = true := rfl

/-- `Nat` publishes `minimum: 0`. -/
example : (schemaOf Nat).minimum = some ⟨0, 0⟩ := nat_minimum

/-! ## `uniqueNamesSpec` -/

/-- A validator: a schema and a value to a verdict. -/
abbrev Validator := Schema → JsonValue → Except ValidationError Unit

/-- Every object that validates against an object schema names each member
once. -/
def AcceptsOnlyUnique (V : Validator) : Prop :=
  ∀ (s : Schema) (ms : Members), s.kind = .object → V s (.obj ms) = .ok () → (names ms).Nodup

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
def openEverything : Validator := fun s v => validateJson { s with additionalProperties := true } v

/-- An extra `"admin"` member. -/
def extraMember : Members := [("role", .str "user"), ("admin", .bool true)]

/-- The schema with only `role`. -/
def roleOnly : Schema := Schema.object [("role", Schema.string)] ["role"]

/-- The opened validator accepts the extra member. Kernel-checked. -/
theorem openEverything_extra : openEverything roleOnly (.obj extraMember) = .ok () :=
  validateJson_openObject_correct _ _ _ (by decide) (checkRequired_of_mem _ _ (by decide))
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
  satisfies := fun _ _ _ h => validateJson_object_closed rfl rfl rfl h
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
def oneOfAsAnyOf : Validator := fun s v =>
  match s.kind, s.oneOf with
  | .oneOf, some alts => validateJson (Schema.anyOfSchemas alts) v
  | _, _ => validateJson s v

/-- `{}` or `null`: `Option Json.Raw`, as the fork publishes it — the case
where `oneOf` and `anyOf` part: `null` matches both alternatives. -/
def rawOrNull : List Schema := [Schema.any, Schema.null]

/-- The fork's reading accepts `null`, which both alternatives match. -/
theorem oneOfAsAnyOf_null : oneOfAsAnyOf (Schema.oneOfSchemas rawOrNull) .null = .ok () :=
  validateJson_anyOf_correct _ _ Schema.null (by simp [rawOrNull]) validateJson_null none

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
  satisfies := fun _ v h => (validateJson_oneOf_iff rfl rfl v).mp h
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
    obtain ⟨_, hms⟩ := validateJson_kind_object_complete rfl (h 1 Bounded.null)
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
    (verdict { kind := .array, prefixItems := some [Schema.string] } "[]") "ok"
  checkEq "…and a shorter array is checked where it has items"
    (verdict { kind := .array, prefixItems := some [Schema.string, Schema.string] } "[1]")
    "Invalid array item at index 0: Type mismatch: expected string, got number"
  checkEq "items: false refuses an item after the prefix"
    (verdict { kind := .array, prefixItems := some [Schema.string], items := some Schema.nothing }
      "[\"a\",1]")
    "Invalid array item at index 1: No schema in anyOf matched"
  checkEq "a list item refusal names its index" (verdict (schemaOf (List Nat)) "[1,2,-3]")
    "Invalid array item at index 2: Value -3 out of range (expected min=0 )"
  checkEq "items after the prefix are indexed from the prefix's end (the fork restarted at 0)"
    (verdict { kind := .array, prefixItems := some [Schema.string], items := some (schemaOf Nat) }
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
    "{\"type\":\"array\",\"items\":false,\"prefixItems\":[{\"type\":\"integer\"},{\"type\":\"integer\",\"minimum\":0}],\"minItems\":2,\"maxItems\":2}"
  checkEq "false is written false, not {\"anyOf\":[]} (2020-12 §10.2.1.2)"
    (toText Schema.nothing) "false"
  checkEq "…as is a oneOf of none" (toText (Schema.oneOfSchemas [])) "false"
  checkEq "…with a description, which a boolean schema cannot carry"
    (toText { Schema.nothing with description := some "never" }) "false"
  checkEq "an empty prefixItems is not written (2020-12 §10.3.1.1: as if absent)"
    (toText { kind := .array, prefixItems := some [] }) "{\"type\":\"array\"}"
  checkEq "an empty tuple: no items at all"
    (toText (Schema.tuple [])) "{\"type\":\"array\",\"items\":false,\"minItems\":0,\"maxItems\":0}"
  checkEq "an empty anyOf on a string node is not written (the validator does not read it)"
    (toText { kind := .string, anyOf := some [] }) "{\"type\":\"string\"}"
  checkEq "Point's schema"
    (toText (schemaOf Point))
    "{\"type\":\"object\",\"properties\":{\"x\":{\"type\":\"integer\"},\"y\":{\"type\":\"integer\",\"minimum\":0},\"label\":{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}},\"additionalProperties\":false,\"required\":[\"x\",\"y\"]}"
  checkEq "an open schema says additionalProperties: true"
    (toText (schemaOf ChatRequest))
    "{\"type\":\"object\",\"properties\":{\"model\":{\"type\":\"string\"},\"temperature\":{\"anyOf\":[{\"type\":\"number\"},{\"type\":\"null\"}]}},\"additionalProperties\":true,\"required\":[\"model\"]}"
  checkEq "Color's schema: anyOf of the enum and the tagged payloads"
    (toText (schemaOf Color))
    "{\"anyOf\":[{\"type\":\"string\",\"enum\":[\"red\",\"green\"]},{\"type\":\"object\",\"properties\":{\"rgb\":{\"type\":\"object\",\"properties\":{\"r\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255},\"g\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255},\"b\":{\"type\":\"integer\",\"minimum\":0,\"maximum\":255}},\"additionalProperties\":false,\"required\":[\"r\",\"g\",\"b\"]}},\"additionalProperties\":false,\"required\":[\"rgb\"]},{\"type\":\"object\",\"properties\":{\"named\":{\"type\":\"object\",\"properties\":{\"name\":{\"type\":\"string\"},\"alpha\":{\"anyOf\":[{\"type\":\"integer\",\"minimum\":0},{\"type\":\"null\"}]}},\"additionalProperties\":false,\"required\":[\"name\"]}},\"additionalProperties\":false,\"required\":[\"named\"]}]}"
  checkEq "a recursive definition is hoisted to $defs and referenced"
    (toText (Schema.anyOfSchemas [Schema.null, Schema.array (Schema.any (refName := some "T"))]
      (refName := some "T")))
    "{\"$defs\":{\"T\":{\"anyOf\":[{\"type\":\"null\"},{\"type\":\"array\",\"items\":{\"$ref\":\"#/$defs/T\"}}]}},\"$ref\":\"#/$defs/T\"}"
  check "every $ref of that document resolves"
    (Schema.refsResolved (Schema.anyOfSchemas [Schema.array (Schema.any (refName := some "T"))]
      (refName := some "T")))
  check "a dangling reference is caught"
    (!Schema.refsResolved (Schema.array (Schema.any (refName := some "Missing"))))

/-! ## Reading received schemas (`ofValue`) -/

/-- Read a schema document: its re-emitted text, or the refusal. -/
def readOf (text : String) : String :=
  match ofValue (parse! text) with
  | .ok s => toText s
  | .error e => toString e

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
  checkEq "if/then is refused" (readOf "{\"if\":{\"type\":\"string\"},\"then\":{\"minLength\":1}}")
    "at the root: keyword not implemented by this validator: if"
  checkEq "a keyword of an earlier draft that the 2020-12 meta-schema still lists is refused"
    (readOf "{\"type\":\"object\",\"dependencies\":{\"a\":[\"b\"]}}")
    "at the root: keyword not implemented by this validator: dependencies"
  -- an unknown name: an annotation (2020-12 §6.5)
  checkEq "an unknown name is an annotation: read past" (readOf "{\"type\":\"string\",\"x-vendor\":1}")
    "{\"type\":\"string\"}"
  checkEq "…at any depth, with any value"
    (readOf "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\",\"x-ui\":{\"pattern\":\"x\"}}}}")
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"additionalProperties\":true}"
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
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"additionalProperties\":true}"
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
  checkEq "oneOf beside type is refused" (readOf "{\"type\":\"string\",\"oneOf\":[{\"minLength\":1}]}")
    "at the root: oneOf together with type is not supported"
  checkEq "oneOf beside anyOf is refused" (readOf "{\"anyOf\":[{}],\"oneOf\":[{}]}")
    "at the root: anyOf together with oneOf is not supported"
  checkEq "an empty oneOf is refused" (readOf "{\"oneOf\":[]}")
    "at the root: oneOf must be a non-empty array of schemas"
  checkEq "an unknown keyword inside oneOf is refused, located" (readOf "{\"oneOf\":[{\"pattern\":\"x\"}]}")
    "at /oneOf/0: keyword not implemented by this validator: pattern"
  -- 2020-12's meanings, not the derived types' defaults
  checkEq "absent additionalProperties is open (2020-12), not closed"
    (readOf "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}}}")
    "{\"type\":\"object\",\"properties\":{\"a\":{\"type\":\"string\"}},\"additionalProperties\":true}"
  checkEq "additionalProperties: false alone admits no member"
    (readThenValidate "{\"type\":\"object\",\"additionalProperties\":false}" "{\"a\":1}")
    "Unknown property: a"
  checkEq "additionalProperties as a schema is not implemented"
    (readOf "{\"type\":\"object\",\"additionalProperties\":{\"type\":\"string\"}}")
    "at the root: additionalProperties must be a boolean (a schema here is not implemented)"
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
  checkEq "type array: one alternative per type" (readOf "{\"type\":[\"string\",\"null\"],\"maxLength\":2}")
    "{\"anyOf\":[{\"type\":\"string\",\"maxLength\":2},{\"type\":\"null\",\"maxLength\":2}]}"
  checkEq "type array with an enum: null only if the enum has it"
    (readThenValidate "{\"type\":[\"string\",\"null\"],\"enum\":[\"a\",\"b\"]}" "null")
    "Type mismatch: expected string, got null"
  checkEq "…which reads as the string enum alone" (readOf "{\"type\":[\"string\",\"null\"],\"enum\":[\"a\",\"b\"]}")
    "{\"type\":\"string\",\"enum\":[\"a\",\"b\"]}"
  checkEq "enum with null, no type" (readOf "{\"enum\":[\"a\",null]}")
    "{\"anyOf\":[{\"type\":\"string\",\"enum\":[\"a\"]},{\"type\":\"null\"}]}"
  checkEq "const is a one-value enum" (readOf "{\"const\":\"circle\"}") "{\"type\":\"string\",\"enum\":[\"circle\"]}"
  checkEq "an integer enum is not implemented" (readOf "{\"type\":\"integer\",\"enum\":[1,2]}")
    "at the root: enum values must be strings or null, not a number"
  checkEq "a type twice" (readOf "{\"type\":[\"string\",\"string\"]}") "at the root: type names string more than once"
  checkEq "type and enum disjoint: nothing validates"
    (readThenValidate "{\"type\":\"integer\",\"enum\":[\"a\"]}" "1") "No schema in anyOf matched"
  -- combinations the validator does not implement
  checkEq "type with anyOf" (readOf "{\"type\":\"string\",\"anyOf\":[{\"minLength\":1}]}")
    "at the root: anyOf together with type is not supported"
  checkEq "anyOf with a type-specific keyword" (readOf "{\"anyOf\":[{\"type\":\"string\"}],\"minLength\":1}")
    "at the root: anyOf together with minLength is not supported"
  checkEq "a type-specific keyword without type constrains its own type only"
    (readThenValidate "{\"properties\":{\"a\":{\"type\":\"string\"}}}" "{\"a\":1}")
    "No schema in anyOf matched"
  checkEq "…and passes another type" (readThenValidate "{\"properties\":{\"a\":{\"type\":\"string\"}}}" "7") "ok"
  checkEq "anyOf: [] is not a 2020-12 schema" (readOf "{\"anyOf\":[]}")
    "at the root: anyOf must be a non-empty array of schemas"
  -- boolean schemas
  checkEq "true is {}" (readThenValidate "true" "[1]") "ok"
  checkEq "false admits nothing" (readThenValidate "false" "null") "No schema in anyOf matched"
  checkEq "a number is not a schema" (readOf "3") "at the root: a schema is an object or a boolean, not a number"
  -- references
  checkEq "a local $ref is inlined" (readOf
    "{\"$defs\":{\"Name\":{\"type\":\"string\",\"minLength\":1}},\"type\":\"object\",\"properties\":{\"n\":{\"$ref\":\"#/$defs/Name\"}},\"required\":[\"n\"]}")
    "{\"type\":\"object\",\"properties\":{\"n\":{\"type\":\"string\",\"minLength\":1}},\"additionalProperties\":true,\"required\":[\"n\"]}"
  checkEq "a definition name is an RFC 6901 token" (readOf
    "{\"$defs\":{\"a/b~c\":{\"type\":\"null\"}},\"$ref\":\"#/$defs/a~1b~0c\"}") "{\"type\":\"null\"}"
  checkEq "the emitter escapes it" (toText (Schema.anyOfSchemas [Schema.null] (refName := some "a/b")))
    "{\"$defs\":{\"a/b\":{\"anyOf\":[{\"type\":\"null\"}]}},\"$ref\":\"#/$defs/a~1b\"}"
  -- RFC 6901 §6: a `$ref` is a URI fragment, so a name holding a
  -- character the fragment rule does not admit is percent-encoded, and read back.
  checkEq "the emitter percent-encodes a name the fragment rule does not admit"
    (toText (Schema.anyOfSchemas [Schema.null] (refName := some "a b%é")))
    "{\"$defs\":{\"a b%é\":{\"anyOf\":[{\"type\":\"null\"}]}},\"$ref\":\"#/$defs/a%20b%25%C3%A9\"}"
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
  checkEq "Point's schema reads back" (readOf (toText (schemaOf Point)))
    (toText (schemaOf Point))
  checkEq "Color's schema reads back" (readOf (toText (schemaOf Color)))
    (toText (schemaOf Color))
  checkEq "Account's schema reads back" (readOf (toText (schemaOf Account)))
    (toText (schemaOf Account))
  checkEq "ChatRequest's (open) schema reads back" (readOf (toText (schemaOf ChatRequest)))
    (toText (schemaOf ChatRequest))
  checkEq "a oneOf reads back" (readOf (toText (Schema.oneOfSchemas [Schema.string, Schema.null])))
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
  checkEq "Bounded 509 publishes {}" (toText (schemaOf (Bounded 509))) "{}"
  checkEq "…which reads back" (readOf (toText (schemaOf (Bounded 509)))) "{}"
  check "a Bounded 3 value conforms, compiled"
    (conformsAt (Bounded.obj [("k", Bounded.arr [Bounded.num ⟨1, 0⟩])] : Bounded 3))
  checkEq "the schema admits a value one level too deep (bounded_schema_incomplete)"
    (verdict (schemaOf (Bounded 2)) "[[1]]") "ok"
  checkEq "…which the decoder refuses (bounded_decode_ok)"
    (decodeBoundedOf 2 "[[1]]") "at the root: nested deeper than 2 levels"
  checkEq "…and reads at its own depth (bounded_decode_of)" (decodeBoundedOf 3 "[[1]]") "ok"
  checkEq "a schema claiming a depth asserts nothing: 2020-12 has no maxDepth, so it is an annotation"
    (readOf "{\"maxDepth\":3}") "{}"

end JsonSchemaTest

open JsonSchemaTest in
public def main : IO UInt32 :=
  Check.main "jsonschematest"
    [("the validator, compiled", validator),
     ("the emitted documents", emitted),
     ("reading received schemas", reader),
     ("derived encodings conform, compiled", conformance),
     ("JsonValue.Bounded d: the schema {}, the bound in the type", bounded)]
