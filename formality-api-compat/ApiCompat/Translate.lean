-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import ApiCompat.Shape
public import JsonSchema2020.Opened
public import JsonSchema2020.Emit

public section
@[expose] section

/-
  ApiCompat.Translate — from a published `Json.Schema` to a `Shape`, and a
  `Shape` to and from its canonical JSON.

  ## From schema to shape: translate the emitted fragment, refuse the rest

  `ofSchema` covers what `deriving ApiType` (formality-json-schema's handler)
  emits, and returns `.error` for anything else:

  | schema | shape | why it is refused, when it is |
  |---|---|---|
  | `$ref` (`refName`) | — | a recursive type; the model has no environment of definitions |
  | `prefixItems` | — | a tuple; the model has no fixed-arity shape (the decoder and the validator agree on the arity since a tuple's schema publishes it, `minItems`/`maxItems` and `items: false`; until then the validator allowed more items) |
  | `number` with bounds | — | never emitted |
  | `integer` with a fractional bound | — | never emitted |
  | `object` without `properties` | — | never emitted by a derived type |
  | a required name with no property | — | the validator would demand a key the decoder never reads |
  | two properties with one wire name | — | `@[json_snake_case]` can collide `fooBar` with `foo_bar` |

  A refused schema is not a refused BUILD: the surface records it as
  `Wire.unmodelled` with its published JSON, and the gate compares such a schema
  by equality (an unchanged unmodelled schema passes; any change is reported as
  unverifiable). That is a stated assumption, not a theorem: outside the
  modelled fragment, what the published (opened) form admits is not proved.

  **Which objects are constructor tags.** A tag object (`{"circle": {...}}`)
  must be `Extra.tagged`, because the derived decoder refuses an extra key
  there, and the schema does not say which objects are tags. The rule: an
  object that is an alternative of an `anyOf` with NO `null` alternative, has
  exactly one property, and requires it. Every tag object the deriver emits
  matches it (tagged unions are always a null-free `anyOf`: zero-argument
  constructors become a string enumeration, never `null`). (The fork published
  these as `oneOf`; the model's own name for the shape, `Shape.oneOf` and the
  canonical key `"oneOf"`, is unchanged, so a stored surface reads back and its
  identity does not move.) A structure matching
  it is classified `tagged` too, which is CONSERVATIVE: it makes an added
  response field look breaking, never the reverse.

  ## The canonical form

  `Shape.toJson` is the one rendering. Field order is irrelevant to `Accept`
  (`FieldsAccept` is a conjunction), and so is enumeration order (membership),
  so `ofSchema` sorts both and refuses duplicates; every object is written with
  its keys in ascending order (`sortedObj`) — the order `Lean.Json.compress`
  wrote before 2026-11-12, so a stored surface's canonical bytes, and the
  identity a client embeds, are unchanged. `oneOf` alternatives keep their
  order, because a decoder that tries them in order can give one value two
  meanings depending on it.
-/

open Rfc8259 (JsonValue Decimal)

open Rfc8259 (jsonText)

namespace ApiCompat

/-! ## Schema to shape -/

def intBound : Option Decimal → Except String (Option Int)
  | none => .ok none
  | some ⟨m, 0⟩ => .ok (some m)
  | some n => .error s!"an integer bound that is not an integer ({Rfc8259.printNumber n})"

/-- Sorted, without duplicates. -/
def normEnum (cases : List String) : List String :=
  (cases.mergeSort (fun a b => decide (a ≤ b))).eraseDups

/-- Is this an `anyOf` of the `Option` pattern (it has a `null` alternative)? -/
def hasNullAlt (alts : List Json.Schema) : Bool := alts.any (·.type == [.null])

/-- A string `enum`'s cases, if every value is a string. -/
def stringCases : List JsonValue → Option (List String)
  | [] => some []
  | .str c :: rest => (c :: ·) <$> stringCases rest
  | _ :: _ => none

/-- The first keyword outside the fragment `deriving ApiType` emits, if any:
the applicators beyond `anyOf`, `const`, and the bounds no derived type
publishes. Such a schema is unmodelled, as every schema outside the fragment
is. -/
def outsideFragment (s : Json.Schema) : Option String :=
  if !s.allOf.isEmpty then some "allOf"
  else if s.not.isSome then some "not"
  else if s.«if».isSome || s.«then».isSome || s.«else».isSome then some "if/then/else"
  else if s.const.isSome then some "const"
  else if s.multipleOf.isSome || s.exclusiveMinimum.isSome || s.exclusiveMaximum.isSome then
    some "multipleOf/exclusive bounds"
  else if s.minLength.isSome || s.maxLength.isSome then some "minLength/maxLength"
  else if s.minProperties.isSome || s.maxProperties.isSome || !s.dependentRequired.isEmpty then
    some "minProperties/maxProperties/dependentRequired"
  else none

mutual
/-- Translate a published schema. `tagCtx`: this schema is an alternative of a
null-free `anyOf`, where a single-required-property object is a constructor
tag. -/
def ofSchema (tagCtx : Bool) (s : Json.Schema) : Except String Shape :=
  match s.refName with
  | some n => .error s!"a recursive type (`$ref` to `{n}`)"
  | none =>
  match outsideFragment s with
  | some k => .error s!"a schema with `{k}`, which no derived type publishes"
  | none =>
  match s.type, s.anyOf, s.oneOf with
  | [], [], [] =>
      if ({ s with description := none } : Json.Schema).isEmpty then .ok .any
      else .error "a schema with keywords and no `type`"
  | [], _ :: _, _ :: _ => .error "an `anyOf` beside a `oneOf`"
  | [], _ :: _, [] =>
        match ofAlts (!hasNullAlt s.anyOf) s.anyOf 0 with
        | .ok as => .ok (.oneOf as)
        | .error e => .error e
  -- 2020-12 `oneOf` (exactly one), read from a received schema; nothing
  -- derives it, and `Shape.oneOf` is any-of.
  | [], [], _ :: _ => .error "a `oneOf` (exactly one), which no derived type publishes"
  | [t], [], [] =>
    match t with
    | .null => .ok .null
    | .boolean => .ok .bool
    | .number =>
        if s.minimum.isSome || s.maximum.isSome then .error "a `number` with bounds"
        else .ok .num
    | .integer =>
        match intBound s.minimum, intBound s.maximum with
        | .ok lo, .ok hi => .ok (.int lo hi)
        | .error e, _ | _, .error e => .error e
    | .string =>
        match s.enum with
        | none => .ok (.str none)
        | some vs =>
          match stringCases vs with
          | some cs => .ok (.str (some (normEnum cs)))
          | none => .error "an `enum` of values that are not strings"
    | .array =>
        match s.prefixItems with
        | _ :: _ => .error "a tuple (`prefixItems`)"
        | [] =>
        match _hi : s.items with
        | none => .ok (.arr .any)
        | some it =>
          match ofSchema false it with
          | .ok sh => .ok (.arr sh)
          | .error e => .error s!"[]: {e}"
    | .object =>
        match ofProps s.properties with
        | .error e => .error e
        | .ok fs =>
          let names := fs.map (·.1)
          if names.eraseDups.length != names.length then
            .error "two properties with one wire name"
          else if s.required.any (fun r => !names.contains r) then
            .error "a required name that is not a property"
          else
            let sorted := fs.mergeSort (fun a b => decide (a.1 ≤ b.1))
            let fields := Fields.ofList (sorted.map fun (n, sh) => (n, s.required.contains n, sh))
            let closed := s.additionalProperties.any (·.isNothing)
            let extra : Extra :=
              if !closed then .open
              else if tagCtx && fs.length == 1 && s.required.length == 1 then .tagged
              else .closed
            .ok (.obj fields extra)
  | _, _, _ => .error "a combination of `type`, `anyOf` and `oneOf` no derived type publishes"
termination_by sizeOf s
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Json.Schema.sizeOf_items_lt _ _hi; omega)
    | (have := Json.Schema.sizeOf_properties_lt s; omega)
    | (have := Json.Schema.sizeOf_anyOf_lt s; omega)

def ofProps (ps : List (String × Json.Schema)) : Except String (List (String × Shape)) :=
  match ps with
  | [] => .ok []
  | (n, p) :: rest =>
    match ofSchema false p, ofProps rest with
    | .ok sh, .ok r => .ok ((n, sh) :: r)
    | .error e, _ => .error s!".{n}: {e}"
    | _, .error e => .error e
termination_by sizeOf ps
decreasing_by all_goals simp_wf; omega

def ofAlts (tagCtx : Bool) (ss : List Json.Schema) (i : Nat) : Except String Alts :=
  match ss with
  | [] => .ok .nil
  | s :: rest =>
    match ofSchema tagCtx s, ofAlts tagCtx rest (i + 1) with
    | .ok sh, .ok r => .ok (.cons sh r)
    | .error e, _ => .error s!"<alt {i}>: {e}"
    | _, .error e => .error e
termination_by sizeOf ss
decreasing_by all_goals simp_wf; omega
end

/-! ## Canonical JSON

Every key and tag of the format is a definition in `Key`, read by the writer
AND the reader, so the two cannot spell a key differently. The workspace's
differential suite checks that they also agree on structure (its "the
canonical form reads back" case), where only the definitions can. -/

/-- An object with its members in **ascending name order** — `String`'s order,
which is `Lean.Json`'s `TreeMap` order. For a rendering whose bytes are an
identity (a shape's here, an API surface's built on it): a snapshot written
over `Lean.Json`, whose `compress` sorted every object, reads back with the
bytes it had; the sort is stable, and a canonical object has distinct names
anyway. (Until 2026-11-19 this was the web framework's; the order is the
canonical form's, so it is defined here with it.) -/
def sortedObj (ms : List (String × JsonValue)) : JsonValue :=
  .obj (ms.mergeSort fun a b => decide (a.1 ≤ b.1))

namespace Key
def any : String := "any"
def null : String := "null"
def boolean : String := "boolean"
def number : String := "number"
def string : String := "string"
def enum : String := "enum"
def integer : String := "integer"
def min : String := "min"
def max : String := "max"
def array : String := "array"
def object : String := "object"
def extra : String := "extra"
def required : String := "required"
def optional : String := "optional"
def oneOf : String := "oneOf"
def tagged : String := "tagged"
def closed : String := "closed"
def «open» : String := "open"
end Key

def Extra.name : Extra → String
  | .tagged => Key.tagged
  | .closed => Key.closed
  | .open => Key.open

def Extra.ofName? (s : String) : Option Extra :=
  [Extra.tagged, .closed, .open].find? (·.name == s)

/-- The shapes with no parameters, by name: one table for both directions. -/
def atoms : List (String × Shape) :=
  [(Key.any, .any), (Key.null, .null), (Key.boolean, .bool), (Key.number, .num), (Key.string, .str none)]

mutual
/-- The canonical rendering of a shape.

```
"any" | "null" | "boolean" | "number" | "string"
{"enum": [cases]}
{"integer": {"min": m?, "max": m?}}
{"array": shape}
{"object": {name: {"required"|"optional": shape}}, "extra": "closed"|"tagged"|"open"}
{"oneOf": [shapes]}
``` -/
def Shape.toJson : Shape → JsonValue
  | .any => .str Key.any
  | .null => .str Key.null
  | .bool => .str Key.boolean
  | .num => .str Key.number
  | .str none => .str Key.string
  | .str (some cs) => sortedObj [(Key.enum, .arr (cs.map .str))]
  | .int lo hi =>
      sortedObj [(Key.integer, sortedObj
        ((lo.toList.map fun l => (Key.min, JsonValue.num ⟨l, 0⟩)) ++
         (hi.toList.map fun h => (Key.max, JsonValue.num ⟨h, 0⟩))))]
  | .arr i => sortedObj [(Key.array, i.toJson)]
  | .obj fs e => sortedObj [(Key.object, sortedObj fs.toJsonPairs), (Key.extra, .str e.name)]
  | .oneOf as => sortedObj [(Key.oneOf, .arr as.toJsonList)]
def Fields.toJsonPairs : Fields → List (String × JsonValue)
  | .nil => []
  | .cons n r s rest =>
      (n, sortedObj [(if r then Key.required else Key.optional, s.toJson)]) :: rest.toJsonPairs
def Alts.toJsonList : Alts → List JsonValue
  | .nil => []
  | .cons s rest => s.toJson :: rest.toJsonList
end

/-- An object's members, its names distinct — so a reader that looks a key up
by name reads what any reader would. The canonical form is read BY NAME, not by
position: a stored snapshot may hold its members in any order (Lean's
`Json.pretty` wrote them in reverse). -/
def objPairs : JsonValue → Except String (List (String × JsonValue))
  | .obj kvs =>
    match Parse.firstRepeated (kvs.map (·.1)) with
    | some k => .error s!"the member `{k}` is named twice"
    | none => .ok kvs
  | j => .error s!"expected an object, got {jsonText j}"

def arrItems : JsonValue → Except String (List JsonValue)
  | .arr xs => .ok xs
  | j => .error s!"expected an array, got {jsonText j}"

private def intOf : JsonValue → Except String Int
  | .num ⟨m, 0⟩ => .ok m
  | j => .error s!"expected an integer, got {jsonText j}"

/-- Read a canonical shape back. Fuel bounds the nesting depth, so this is total
without being `partial` (a `partial def` would be an opaque constant about
which nothing could be proved, and would count against this package's trust
ceiling). `Wire.ofJson`'s caller supplies the fuel — the framework's surface
reader gives the text's length, which bounds any nesting the text can contain. -/
@[no_expose] def Shape.ofJsonFuel : Nat → JsonValue → Except String Shape
  | 0, _ => .error "nesting deeper than the fuel"
  | n + 1, j =>
    match j with
    | .str s => match atoms.lookup s with
      | some sh => .ok sh
      | none => .error s!"unknown shape `{s}`"
    | .obj _ => do
      let ps ← objPairs j
      match ps with
      | [(k, cs)] =>
        if k == Key.enum then
          let cs ← arrItems cs
          let cs ← cs.mapM fun c => match c with
            | .str s => .ok s
            | x => .error s!"an enum case that is not a string: {jsonText x}"
          .ok (.str (some cs))
        else if k == Key.integer then
          let bs ← objPairs cs
          let lo ← match bs.lookup Key.min with | some m => (some <$> intOf m) | none => .ok none
          let hi ← match bs.lookup Key.max with | some m => (some <$> intOf m) | none => .ok none
          if bs.all (fun (k, _) => k == Key.min || k == Key.max) then .ok (.int lo hi)
          else .error "an integer with a key other than min/max"
        else if k == Key.array then .arr <$> Shape.ofJsonFuel n cs
        else if k == Key.oneOf then
          let as ← arrItems cs
          let ss ← as.mapM (Shape.ofJsonFuel n)
          .ok (.oneOf (Alts.ofList ss))
        else .error s!"unknown shape {jsonText j}"
      | [_, _] =>
        match ps.lookup Key.extra, ps.lookup Key.object with
        | some e, some o => do
          let ex ← match e with
            | .str s => match Extra.ofName? s with
              | some x => .ok x
              | none => .error s!"unknown extra policy `{s}`"
            | x => .error s!"extra must be a string, got {jsonText x}"
          let fps ← objPairs o
          let fs ← fps.mapM fun (name, f) => do
            match ← objPairs f with
            | [(r, s)] =>
              if r == Key.required then .ok (name, true, ← Shape.ofJsonFuel n s)
              else if r == Key.optional then .ok (name, false, ← Shape.ofJsonFuel n s)
              else .error s!"field `{name}` must have exactly one key, `required` or `optional`"
            | _ => .error s!"field `{name}` must have exactly one key, `required` or `optional`"
          .ok (.obj (Fields.ofList fs) ex)
        | _, _ => .error s!"unknown shape {jsonText j}"
      | _ => .error s!"unknown shape {jsonText j}"
    | x => .error s!"unknown shape {jsonText x}"

/-! ## Publication: requests closed, responses open

A schema describes either what the server READS or what it WRITES, and the two
have opposite evolution rules (Formality's publication rule):

* **A request** (a request body, an MCP tool's `inputSchema`): the server's own
  validator refuses an undeclared key, and the published schema says so
  (`additionalProperties: false`). That refusal is a guardrail — a misspelt
  or smuggled argument is refused rather than ignored — so it stays.
* **A response** (an MCP tool's `outputSchema`): the reader is a CLIENT that may
  validate against the schema it cached (MCP: "Clients SHOULD validate
  structured results against this schema"; the TypeScript SDK does). A closed
  response schema makes every added result field a break for every such
  client, for no protection: the server is the writer, and a client gains
  nothing from refusing a key it does not read. So a response schema is
  published with no object refusing an undeclared key.

The server still EMITS the closed shape — its own runtime gate validates what
it sends against the schema it derives — so it is strict in what it produces,
and the published schema is what clients are told to accept. Opening a schema
only admits more, so no client that cached a closed one is broken by the
change (`ApiCompat.Shape.accept_opened`).

`Direction.publish` is the one function an outbound schema is published
through; the model of what it does to acceptance is `Direction.published`, and
`ApiCompat.Theory.publicationSpec` is its specification.

**HTTP responses are not yet published this way.** The framework's OpenAPI
document still publishes a route's response schema closed, while its own API
gate reads responses with `Reader.client`, which ignores an undeclared key (an
added response field is "compatible" there). A client generated from the
OpenAPI document that validates responses would be broken by a change the gate
passes. The rule was taken for a tool protocol's results; whether it
extends to HTTP responses is open. -/

/-- **The schema a descriptor publishes for a value travelling this way.** A
request's is the schema's document unchanged (closed unless the type is
`@[open_world]`); a response's is the document of the same schema with every
object opened (`Json.Schema.opened`, which `Json.Schema.opened_open` says leaves
no object closed — where the `Lean.Json` version was fuel over the emitted text,
only checked). -/
def Direction.publish : Direction → Json.Schema → JsonValue
  | .request, s => Json.Schema.toValue s
  | .response, s => Json.Schema.toValue s.opened

/-- A request's schema is published exactly as the document states it. -/
theorem Direction.publish_request (s : Json.Schema) :
    Direction.request.publish s = Json.Schema.toValue s := rfl

end ApiCompat
