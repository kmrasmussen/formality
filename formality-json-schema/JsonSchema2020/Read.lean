-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import JsonSchema2020.Emit
public import JsonSchema2020.Validate
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema.ofValue` — reading a received schema document

A client of MCP receives a tool's `"inputSchema"` and `"outputSchema"`
as JSON; MCP requires it to support JSON Schema 2020-12, to validate by the
schema's declared or default dialect, and to refuse an unsupported dialect
with an error saying so (base protocol, "JSON Schema Usage"). This module
turns such a document into a `Json.Schema` — the value `Json.Schema.validate`
checks instances against — or says why it cannot.

## The rule: a document is read only if *all* of it will be enforced

**A schema this package cannot fully check must not read as one it can.** So:

* **The dialect.** A `$schema` other than `https://json-schema.org/draft/2020-12/schema`
  is refused, by name (`unsupportedDialect`), before anything else is read —
  so a draft-07 document is told "dialect not supported", not "unknown
  keyword `"definitions"`". An absent `$schema` means 2020-12: MCP, "Schema
  Dialect", rule 1: "When a schema does not include a `$schema` field, it
  defaults to JSON Schema 2020-12".
* **A keyword 2020-12 defines and this package does not implement is
  refused, never ignored** (`unimplemented2020`: `"pattern"`, `"allOf"`,
  `"if"`, `"$dynamicRef"`, …). `{"type":"string","pattern":"^[a-z]+$"}` read
  by ignoring `pattern` validates every string, and an attacker-supplied
  schema says what the attacker likes. 2020-12 §6.5 says an implementation
  SHOULD treat a keyword it does not support as an annotation; for these, it
  is a declared strengthening (README.md: "a document is read only if all of
  it will be enforced"). The annotations (`JsonSchema2020.Vocabulary`) are
  read, by 2020-12's own statement that they assert nothing — `format` among
  them: 2020-12 §7.2.1 makes it an annotation by default (its assertion "MUST
  be disabled by default"), so reading it as one is conformant, and it is
  read as nothing more.
* **A name no 2020-12 vocabulary defines is an annotation** (`"x-vendor"`),
  as §6.5 recommends: it asserts nothing in any 2020-12 validator, so reading
  the document without it changes no verdict (`ofValueWith_unknown_annotation`).
* **Every keyword is read into its own field.** `Json.Schema` is 2020-12's
  shape — every keyword applied independently — so the reader combines
  nothing: `type` beside `anyOf`, a type-specific keyword without `type`,
  `enum` of any values, `additionalProperties` as a schema all read as
  written. An absent `additionalProperties` is absent (every member allowed,
  §10.3.2.3). The boolean schemas: `true` is `{}`, `false` is
  `Schema.nothing` (`{"not": {}}`). (Until 2026-11 the type was
  kind-dispatched, and this reader refused or rewrote combinations it could
  not hold.)
* **`$ref`** resolves only `#/$defs/<name>` (or `#/definitions/<name>`, the
  default meta-schema's older spelling, Validation Appendix A), a definition of the same
  document, by inlining it. A remote reference is refused (`remoteRef`) and
  never fetched (MCP, "`$ref` Resolution": implementations MUST NOT
  dereference a network URI); any other pointer is `unsupportedRef`. A cycle
  is refused when it closes (`recursiveRef`): `Json.Schema` is a finite tree
  and a recursive schema has no inlining. `$ref` with a sibling assertion is
  refused (2020-12 applies both; there is no `"allOf"`).
* **Bounds** (`Bounds`), against a hostile document (MCP, "Composition-Keyword
  Resource Use"): `maxDepth` nesting, which is also the reader's termination
  measure, and `maxRefs` expansions in all, which bounds the inlined tree —
  without it, twenty definitions each referring twice to the next inline to
  a million nodes.

What is proved about it is in `JsonSchema2020.ReadTheory`: the round trip
`ofValue (toValue s) = .ok s`, refusal of every unknown keyword at every
schema position, of every foreign dialect, and of every non-local `$ref`.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal)

/-- The URI of JSON Schema 2020-12's meta-schema: the one dialect read.

`@[expose]`d: RFC data — the URI is 2020-12's normative identifier for the
dialect (§8.1.1), not an implementation of anything. -/
@[expose] def dialect2020 : String := "https://json-schema.org/draft/2020-12/schema"

/-- Why a schema document was refused. -/
inductive SchemaError.Reason where
  /-- `$schema` names a dialect other than 2020-12 (MCP: "an appropriate
  error indicating the dialect is not supported"). -/
  | unsupportedDialect (uri : String)
  /-- A 2020-12 keyword this package does not implement. -/
  | unimplementedKeyword (name : String)
  | duplicateKeyword (name : String)
  /-- A name twice in `"properties"`, `"$defs"`, `"required"` or `"type"`. -/
  | duplicateName (keyword : String) (name : String)
  | invalidValue (keyword : String) (expected : String)
  | notASchema (actual : String)
  /-- `$schema`, `$defs` or `"definitions"` below the root. -/
  | misplaced (keyword : String)
  | remoteRef (ref : String)
  | unsupportedRef (ref : String)
  | unresolvedRef (name : String)
  | recursiveRef (name : String)
  | refWithSiblings (keyword : String)
  | tooDeep
  | tooManyRefs
  deriving DecidableEq, Repr

/-- **Why and where a schema document was refused.** `path` runs from the
document's root (formality-json's `Step`, rendered as an RFC 6901 pointer). -/
structure SchemaError where
  path : List Step := []
  reason : SchemaError.Reason
  deriving DecidableEq, Repr

namespace SchemaError

/-- The same refusal, one step further from the root. -/
def within (s : Step) (e : SchemaError) : SchemaError := { e with path := s :: e.path }

/-- A human-readable account of the reason. -/
def Reason.describe : Reason → String
  | .unsupportedDialect uri =>
      s!"dialect not supported: $schema is {uri}; only JSON Schema 2020-12 ({dialect2020}) is"
  | .unimplementedKeyword n => s!"keyword not implemented by this validator: {n}"
  | .duplicateKeyword n => s!"keyword named more than once: {n}"
  | .duplicateName k n => s!"{k} names {n} more than once"
  | .invalidValue k e => s!"{k} must be {e}"
  | .notASchema a => s!"a schema is an object or a boolean, not a {a}"
  | .misplaced k => s!"{k} is read only at the document's root"
  | .remoteRef r => s!"remote $ref not dereferenced: {r}"
  | .unsupportedRef r => s!"$ref not supported (only #/$defs/<name>): {r}"
  | .unresolvedRef n => s!"$ref to a definition that does not exist: {n}"
  | .recursiveRef n => s!"recursive $ref not supported: {n}"
  | .refWithSiblings k => s!"$ref beside {k} is not supported"
  | .tooDeep => "schema nested deeper than the reader's bound"
  | .tooManyRefs => "more $ref expansions than the reader's bound"

instance : ToString SchemaError :=
  ⟨fun e => (if e.path.isEmpty then "at the root" else "at " ++ (Step.pointer e.path).print) ++ ": " ++
    e.reason.describe⟩

end SchemaError

/-- **The reader's bounds** against a hostile document. -/
structure Bounds where
  /-- Subschemas nest at most this deep, `$ref` expansions included. -/
  maxDepth : Nat := 64
  /-- At most this many `$ref` expansions in the whole document. -/
  maxRefs : Nat := 1000

/-! ## Members to keywords -/

/-- A schema object's members, each named by the keyword it is. -/
abbrev KwMap := List (Keyword × JsonValue)

/-- The value of keyword `k`, if the schema object has one. -/
def KwMap.get (m : KwMap) (k : Keyword) : Option JsonValue := m.lookup k

/-- **Classify a schema object's members**: a `Keyword` is kept, each at
most once; a keyword 2020-12 defines and this package does not implement
(`unimplemented2020`) refuses the object; any other name is an annotation
(2020-12 §6.5) and is dropped — it asserts nothing. -/
def classify : List (String × JsonValue) → Except SchemaError KwMap
  | [] => .ok []
  | (n, v) :: rest =>
    match Keyword.ofName? n with
    | none =>
      if unimplemented2020.contains n then .error { reason := .unimplementedKeyword n }
      else classify rest
    | some k =>
      match classify rest with
      | .error e => .error e
      | .ok m => if m.any (·.1 == k) then .error { reason := .duplicateKeyword n }
                 else .ok ((k, v) :: m)

/-! ## Keyword values -/

/-- Refuse keyword `k`'s value. -/
def bad {α : Type} (k : Keyword) (expected : String) : Except SchemaError α :=
  .error { reason := .invalidValue k.name expected }

def optString (k : Keyword) : Option JsonValue → Except SchemaError (Option String)
  | none => .ok none
  | some (.str s) => .ok (some s)
  | some _ => bad k "a string"

def optNumber (k : Keyword) : Option JsonValue → Except SchemaError (Option Decimal)
  | none => .ok none
  | some (.num d) => .ok (some d)
  | some _ => bad k "a number"

def optBool (k : Keyword) (expected : String) : Option JsonValue → Except SchemaError (Option Bool)
  | none => .ok none
  | some (.bool b) => .ok (some b)
  | some _ => bad k expected

/-- `multipleOf`'s value: a number "strictly greater than 0" (2020-12
Validation §6.2.1). -/
def optPositive (k : Keyword) : Option JsonValue → Except SchemaError (Option Decimal)
  | none => .ok none
  | some (.num d) => if 0 < d.mantissa then .ok (some d) else bad k "a number greater than 0"
  | some _ => bad k "a number greater than 0"

/-- A count: a non-negative integer value (`2.0` is one). -/
def optCount (k : Keyword) : Option JsonValue → Except SchemaError (Option Nat)
  | none => .ok none
  | some (.num d) =>
    match integral? d with
    | some i => if 0 ≤ i then .ok (some i.toNat) else bad k "a non-negative integer"
    | none => bad k "a non-negative integer"
  | some _ => bad k "a non-negative integer"

/-- The strings of an array, or the first item that is not one. -/
def strings (k : Keyword) : List JsonValue → Except SchemaError (List String)
  | [] => .ok []
  | .str s :: rest => (s :: ·) <$> strings k rest
  | _ :: _ => bad k "an array of strings"

/-- `required`: distinct names (the meta-schema's `#/$defs/stringArray`). -/
def readRequired : Option JsonValue → Except SchemaError (List String)
  | none => .ok []
  | some (.arr vs) => do
    let ns ← strings .required vs
    match Parse.firstRepeated ns with
    | some n => .error { reason := .duplicateName Keyword.required.name n }
    | none => .ok ns
  | some _ => bad .required "an array of strings"

/-- `dependentRequired`'s members: each an array of distinct strings
(Validation §6.5.4: "Each element in the array MUST be a string and MUST be
unique"). -/
def readDeps : List (String × JsonValue) → Except SchemaError (List (String × List String))
  | [] => .ok []
  | (k, .arr vs) :: rest => do
    let ns ← strings .dependentRequired vs
    match Parse.firstRepeated ns with
    | some n => .error { reason := .duplicateName Keyword.dependentRequired.name n }
    | none =>
      let more ← readDeps rest
      pure ((k, ns) :: more)
  | _ :: _ => bad .dependentRequired "an object whose members are arrays of strings"

/-- `dependentRequired`: an object, each name once, of arrays of distinct
names. -/
def readDependentRequired : Option JsonValue →
    Except SchemaError (Option (List (String × List String)))
  | none => .ok none
  | some (.obj ds) =>
    match Parse.firstRepeated (ds.map (·.1)) with
    | some n => .error { reason := .duplicateName Keyword.dependentRequired.name n }
    | none => some <$> readDeps ds
  | some _ => bad .dependentRequired "an object whose members are arrays of strings"

/-- One `"type"` name. -/
def typeName? : JsonValue → Except SchemaError InstanceType
  | .str t =>
    match InstanceType.ofName? t with
    | some k => .ok k
    | none => bad .type "a type name (string, integer, number, boolean, array, object, null)"
  | _ => bad .type "a type name or a non-empty array of them"

/-- `"type"`: one name, or a non-empty array of distinct ones; absent, `[]`. -/
def readTypes : Option JsonValue → Except SchemaError (List InstanceType)
  | none => .ok []
  | some (.arr ts) => do
    let ks ← ts.mapM typeName?
    if ks.isEmpty then bad .type "a type name or a non-empty array of them" else
    match Parse.firstRepeated ks with
    | some k => .error { reason := .duplicateName Keyword.type.name k.name }
    | none => .ok ks
  | some v => do
    let k ← typeName? v
    .ok [k]

/-- `enum`: an array of values (Validation §6.1.2: "SHOULD have at least one
element", "SHOULD be unique" — neither required, so neither refused). -/
def readEnum : Option JsonValue → Except SchemaError (Option (List JsonValue))
  | none => .ok none
  | some (.arr vs) => .ok (some vs)
  | some _ => bad .enum "an array"

/-- An annotation's meta-schema type, for the refusal. -/
def annotationType : Keyword → String
  | .examples => "an array"
  | .contentSchema => "a schema (an object or a boolean)"
  | .deprecated | .readOnly | .writeOnly => "a boolean"
  | _ => "a string"

/-- Each annotation's value has its meta-schema type (2020-12 §8.3, §9). -/
def checkAnnotation : Keyword × JsonValue → Except SchemaError Unit
  | (.title, .str _) | (.description, .str _) | (.comment, .str _) | (.format, .str _) => .ok ()
  | (.contentEncoding, .str _) | (.contentMediaType, .str _) => .ok ()
  | (.contentSchema, .obj _) | (.contentSchema, .bool _) => .ok ()
  | (.examples, .arr _) | (.default, _) => .ok ()
  | (.deprecated, .bool _) | (.readOnly, .bool _) | (.writeOnly, .bool _) => .ok ()
  | (k, _) => if k.role == .annotation then bad k (annotationType k) else .ok ()

/-- **What a schema object below the root may not hold**, and its
annotations' types. -/
def checkNode : KwMap → Except SchemaError Unit
  | [] => .ok ()
  | (k, v) :: rest =>
    if k == .schema || k == .defs || k == .definitions then .error { reason := .misplaced k.name } else
    match checkAnnotation (k, v) with
    | .error e => .error e
    | .ok () => checkNode rest

/-- **A definition's key**: the root keyword it stands under — `$defs`, or
its older spelling `"definitions"` (Validation Appendix A: "implementations
SHOULD assume that \"$defs\" and \"definitions\" have the same behavior") —
and its name there. -/
abbrev DefKey := Keyword × String

/-- `$ref` may stand beside annotations only. -/
def checkRefSiblings : KwMap → Except SchemaError Unit
  | [] => .ok ()
  | (k, _) :: rest =>
    if k == .ref || k.role == .annotation then checkRefSiblings rest
    else .error { reason := .refWithSiblings k.name }

/-- **The definition a `$ref` names.** A `$ref` is a URI-reference; one that
is a fragment (`#…`) is read as an RFC 6901 pointer in its URI fragment
representation (RFC 6901 §6: percent-decoded, then UTF-8, then §3's syntax),
and followed only when it is `/$defs/<name>` — `refTarget`'s form, read back
exactly (`refDefinition_refTarget`) — or `/definitions/<name>`, the default
meta-schema's older spelling (Validation Appendix A). Any other fragment is
`unsupportedRef`; anything else is `remoteRef` (never fetched). The result
names the container and the definition: `#/$defs/a` and `#/definitions/a`
are different definitions. -/
def refDefinition : JsonValue → Except SchemaError DefKey
  | .str r =>
    match r.toList with
    | c :: f =>
      if c = '#' then
        match Rfc6901.Pointer.ofFragment (String.ofList f) with
        | some ⟨[d, name]⟩ =>
          if d = Keyword.defs.name then .ok (.defs, name)
          else if d = Keyword.definitions.name then .ok (.definitions, name)
          else .error { reason := .unsupportedRef r }
        | _ => .error { reason := .unsupportedRef r }
      else .error { reason := .remoteRef r }
    | [] => .error { reason := .remoteRef r }
  | _ => bad .ref "a string"

/-! ## Assembling a node -/

/-- A schema object's subschemas, read. -/
structure Children where
  properties : List (String × Schema) := []
  items : Option Schema := none
  prefixItems : List Schema := []
  additionalProperties : Option Schema := none
  allOf : List Schema := []
  anyOf : List Schema := []
  oneOf : List Schema := []
  not : Option Schema := none
  «if» : Option Schema := none
  «then» : Option Schema := none
  «else» : Option Schema := none

/-- **A node from its keywords and its subschemas, read**: each keyword into
its own field, independently — the schema type is 2020-12's shape, so there is
nothing to combine. -/
def assemble (m : KwMap) (c : Children) : Except SchemaError Schema := do
  let description ← optString .description (m.get .description)
  let type ← readTypes (m.get .type)
  let enum ← readEnum (m.get .enum)
  let required ← readRequired (m.get .required)
  let minimum ← optNumber .minimum (m.get .minimum)
  let maximum ← optNumber .maximum (m.get .maximum)
  let minLength ← optCount .minLength (m.get .minLength)
  let maxLength ← optCount .maxLength (m.get .maxLength)
  let minItems ← optCount .minItems (m.get .minItems)
  let maxItems ← optCount .maxItems (m.get .maxItems)
  let multipleOf ← optPositive .multipleOf (m.get .multipleOf)
  let exclusiveMinimum ← optNumber .exclusiveMinimum (m.get .exclusiveMinimum)
  let exclusiveMaximum ← optNumber .exclusiveMaximum (m.get .exclusiveMaximum)
  let minProperties ← optCount .minProperties (m.get .minProperties)
  let maxProperties ← optCount .maxProperties (m.get .maxProperties)
  let dependentRequired ← readDependentRequired (m.get .dependentRequired)
  pure { type, enum, const := m.get .const, multipleOf, maximum, exclusiveMaximum, minimum,
         exclusiveMinimum, maxLength, minLength, prefixItems := c.prefixItems, items := c.items,
         maxItems, minItems, properties := c.properties,
         additionalProperties := c.additionalProperties, required, maxProperties, minProperties,
         dependentRequired := dependentRequired.getD [], allOf := c.allOf, anyOf := c.anyOf,
         oneOf := c.oneOf, not := c.not, «if» := c.«if», «then» := c.«then», «else» := c.«else»,
         description }

/-! ## The reader -/

/-- Reading: refusal, or a result and the `$ref` expansions left. -/
abbrev ReadM := StateT Nat (Except SchemaError)

/-- Refuse, here. -/
def fail {α : Type} (r : SchemaError.Reason) : ReadM α := fun _ => .error { reason := r }

/-- A pure step. -/
def liftE {α : Type} (x : Except SchemaError α) : ReadM α := fun n =>
  match x with
  | .ok a => .ok (a, n)
  | .error e => .error e

/-- A refusal inside `x` is located one step further from the root. -/
def within {α : Type} (s : Step) (x : ReadM α) : ReadM α := fun n =>
  match x n with
  | .ok r => .ok r
  | .error e => .error (e.within s)

/-- One `$ref` expansion from the budget. -/
def spend : ReadM Unit := fun n =>
  match n with
  | 0 => .error { reason := .tooManyRefs }
  | n + 1 => .ok ((), n)

/-- `properties`' members, each read by `r`. -/
def readMembers (r : JsonValue → ReadM Schema) :
    List (String × JsonValue) → ReadM (List (String × Schema))
  | [] => pure []
  | (n, v) :: rest => do
    let s ← within (.member n) (r v)
    let ss ← readMembers r rest
    pure ((n, s) :: ss)

/-- An array of subschemas, each read by `r`; the `Nat` is the first's index. -/
def readEach (r : JsonValue → ReadM Schema) : List JsonValue → Nat → ReadM (List Schema)
  | [], _ => pure []
  | v :: rest, i => do
    let s ← within (.index i) (r v)
    let ss ← readEach r rest (i + 1)
    pure (s :: ss)

/-- `properties`: an object of subschemas, each name once. -/
def readProperties (r : JsonValue → ReadM Schema) :
    Option JsonValue → ReadM (List (String × Schema))
  | none => pure []
  | some (.obj ps) =>
    match Parse.firstRepeated (ps.map (·.1)) with
    | some n => fail (.duplicateName Keyword.properties.name n)
    | none => within (.member Keyword.properties.name) (readMembers r ps)
  | some _ => liftE (bad .properties "an object")

/-- A keyword whose value is one subschema: `items`, `additionalProperties`,
`not`, `if`, `then`, `else`. -/
def readOne (k : Keyword) (r : JsonValue → ReadM Schema) : Option JsonValue → ReadM (Option Schema)
  | none => pure none
  | some v => some <$> within (.member k.name) (r v)

/-- `prefixItems`, `allOf`, `anyOf`, `oneOf`: a non-empty array of subschemas
(the meta-schema's `#/$defs/schemaArray`); absent, `[]`. -/
def readList (k : Keyword) (r : JsonValue → ReadM Schema) :
    Option JsonValue → ReadM (List Schema)
  | none => pure []
  | some (.arr (v :: vs)) => within (.member k.name) (readEach r (v :: vs) 0)
  | some _ => liftE (bad k "a non-empty array of schemas")

/-- **A schema object's subschemas**, each read by `r`. -/
def readChildren (r : JsonValue → ReadM Schema) (m : KwMap) : ReadM Children := do
  let properties ← readProperties r (m.get .properties)
  let items ← readOne .items r (m.get .items)
  let prefixItems ← readList .prefixItems r (m.get .prefixItems)
  let additionalProperties ← readOne .additionalProperties r (m.get .additionalProperties)
  let allOf ← readList .allOf r (m.get .allOf)
  let anyOf ← readList .anyOf r (m.get .anyOf)
  let oneOf ← readList .oneOf r (m.get .oneOf)
  let not ← readOne .not r (m.get .not)
  let «if» ← readOne .«if» r (m.get .«if»)
  let «then» ← readOne .«then» r (m.get .«then»)
  let «else» ← readOne .«else» r (m.get .«else»)
  pure { properties, items, prefixItems, additionalProperties, allOf, anyOf, oneOf, not,
         «if», «then», «else» }

/-- **A schema object, classified.** `r` reads a subschema; `expand` reads a
definition, given its key and its value, in place of a `$ref` to it. -/
def readNode (r : JsonValue → ReadM Schema) (expand : DefKey → JsonValue → ReadM Schema)
    (defs : List (DefKey × JsonValue)) (stack : List DefKey) (m : KwMap) : ReadM Schema := do
  liftE (checkNode m)
  match m.get .ref with
  | some ref => do
    liftE (checkRefSiblings m)
    let key ← liftE (refDefinition ref)
    if stack.contains key then fail (.recursiveRef key.2) else do
    spend
    match defs.lookup key with
    | none => fail (.unresolvedRef key.2)
    | some d => within (.member Keyword.ref.name) (expand key d)
  | none => do
    let c ← readChildren r m
    liftE (assemble m c)

/-- **Read one schema** with `fuel` levels of nesting left, the document's
`$defs`, and the definitions being expanded on this path (`stack`). -/
def read : Nat → List (DefKey × JsonValue) → List DefKey → JsonValue → ReadM Schema
  | 0, _, _, _ => fail .tooDeep
  | f + 1, defs, stack, v =>
    match v with
    | .bool b => pure (if b then Schema.any else Schema.nothing)
    | .obj ms => do
      let m ← liftE (classify ms)
      readNode (read f defs stack) (fun key d => read f defs (key :: stack) d) defs stack m
    | other => fail (.notASchema (typeName other))

/-! ## The document -/

/-- The first `$schema` member naming a dialect other than 2020-12, if any. -/
def foreignDialect? : JsonValue → Option String
  | .obj ms => ms.findSome? fun (n, v) =>
      if n = Keyword.schema.name then
        match v with
        | .str u => if u = dialect2020 then none else some u
        | _ => none
      else none
  | _ => none

/-- `$schema`'s value is a string (2020-12's, by `foreignDialect?`). -/
def checkDialect : Option JsonValue → Except SchemaError Unit
  | some (.str _) | none => .ok ()
  | some _ => bad .schema "a URI string"

/-- `$defs` (or `"definitions"`, `k`): an object of definitions, each name
once, keyed by `k`. -/
def readDefs (k : Keyword) : Option JsonValue → Except SchemaError (List (DefKey × JsonValue))
  | none => .ok []
  | some (.obj ds) =>
    match Parse.firstRepeated (ds.map (·.1)) with
    | some n => .error { reason := .duplicateName k.name n }
    | none => .ok (ds.map fun (n, d) => ((k, n), d))
  | some _ => bad k "an object"

/-- Read every definition, referenced or not: a schema is valid only if all
of it is (and a definition holding `pattern` is no less a `pattern`). -/
def readAllDefs (fuel : Nat) (defs : List (DefKey × JsonValue)) :
    List (DefKey × JsonValue) → ReadM Unit
  | [] => pure ()
  | ((k, n), d) :: rest => do
    let _ ← within (.member k.name) (within (.member n) (read fuel defs [(k, n)] d))
    readAllDefs fuel defs rest

/-- The root's members without the root-only keywords. -/
def rootless (ms : List (String × JsonValue)) : List (String × JsonValue) :=
  ms.filter fun (n, _) =>
    n != Keyword.schema.name && n != Keyword.defs.name && n != Keyword.definitions.name

/-- The document's root: `$schema`, `$defs` and `"definitions"` are read here,
and only here. -/
def readRoot (b : Bounds) : JsonValue → ReadM Schema
  | .obj ms => do
    let m ← liftE (classify ms)
    liftE (checkDialect (m.get .schema))
    let ds ← liftE (readDefs .defs (m.get .defs))
    let olds ← liftE (readDefs .definitions (m.get .definitions))
    let defs := ds ++ olds
    readAllDefs b.maxDepth defs defs
    read b.maxDepth defs [] (.obj (rootless ms))
  | v => read b.maxDepth [] [] v

/-- **Read a schema document** within `b`: its `$schema` first. -/
def ofValueWith (b : Bounds) (doc : JsonValue) : Except SchemaError Schema :=
  match foreignDialect? doc with
  | some u => .error { reason := .unsupportedDialect u }
  | none =>
    match readRoot b doc b.maxRefs with
    | .ok (s, _) => .ok s
    | .error e => .error e

/-- **Read a schema document**, within the default `Bounds`.

`@[expose]`d: it IS `ofValueWith` at the default bounds, and exposing that
fact (not the reader, which stays hidden) is what lets every theorem about
`ofValueWith` — `ofValueWith_toValue`, the refusals — speak about `ofValue`.
The bounds are interface: `Bounds`' defaults say what a caller gets. -/
@[expose] def ofValue (doc : JsonValue) : Except SchemaError Schema := ofValueWith {} doc

/-! ## Near misses: a warning, never a refusal

A name no 2020-12 vocabulary defines is an annotation (§6.5), so a misspelt
keyword — `"maxlength"`, `"minimum "` — asserts nothing, here as in every
2020-12 validator. Refusing it would refuse conforming documents (Kasper,
2026-11-16: "misspelt keywords stay annotations, as the spec says"). What a
client can do is *tell someone*: `nearMisses` lists every member, at every
schema position, whose name differs from a keyword only in letter case or
surrounding whitespace, for the client to log. It changes no reading:
`ofValue` does not consult it. -/

/-- The keyword `n` nearly is: equal to its name up to letter case and
surrounding whitespace, and not equal to it. -/
def nearMiss? (n : String) : Option Keyword :=
  match Keyword.ofName? n with
  | some _ => none
  | none => Keyword.all.find? fun k => k.name.toLower == n.trimAscii.toString.toLower

/-- One near miss: where, the name written, the keyword it nearly is. -/
structure NearMiss where
  path : List Step
  name : String
  keyword : Keyword

/-- **Every near miss in a schema document**, at every schema position the
reader reads (properties, the single- and list-valued applicators, `$defs`
and `definitions` entries), within `fuel` levels. A warning list, never a
refusal. -/
def nearMissesAt : Nat → List Step → JsonValue → List NearMiss
  | 0, _, _ => []
  | f + 1, path, .obj ms =>
    let here := ms.filterMap fun (n, _) => (nearMiss? n).map fun k => ⟨path, n, k⟩
    let below := ms.flatMap fun (n, v) =>
      match Keyword.ofName? n, v with
      | some .properties, .obj ps | some .defs, .obj ps | some .definitions, .obj ps =>
        ps.flatMap fun (p, c) => nearMissesAt f (path ++ [.member n, .member p]) c
      | some k, .arr cs =>
        if k == .prefixItems || k == .allOf || k == .anyOf || k == .oneOf then
          (cs.zipIdx).flatMap fun (c, i) => nearMissesAt f (path ++ [.member n, .index i]) c
        else []
      | some k, c =>
        if k == .items || k == .additionalProperties || k == .not || k == .«if» ||
            k == .«then» || k == .«else» then nearMissesAt f (path ++ [.member n]) c
        else []
      | none, _ => []
    here ++ below
  | _ + 1, _, _ => []

/-- `nearMissesAt`, from the root, within the reader's default depth. -/
def nearMisses (doc : JsonValue) : List NearMiss := nearMissesAt ({} : Bounds).maxDepth [] doc

/-- A near miss, for a log line. -/
def NearMiss.describe (w : NearMiss) : String :=
  (if w.path.isEmpty then "at the root" else "at " ++ (Step.pointer w.path).print) ++
    s!": {w.name} is not a keyword and asserts nothing; did you mean {w.keyword.name}?"

end Json.Schema
