-- SPDX-FileCopyrightText: 2026 Predictable Machines
-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0 AND MIT

/-
Ported from lean4-json-schema (`JsonSchema/Validation.lean`), Copyright (c)
2026 Predictable Machines, MIT licence (LICENSE-MIT). Moved from `Lean.Json` onto
formality-rfc8259's `JsonValue`; README.md, "Provenance and licence", lists every change.
-/
module

public import JsonSchema2020.Keywords
public import Json.Object
public import Json.Instances
meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module is imported at run time, here or below.
#lean_free_at_runtime

public section

/-!
# `Json.Schema.validate` — the total validator

`validate schema v` checks a `JsonValue` against a `Json.Schema`, and returns
the first violation, located. It is total — well-founded on the schema, with
the array and member loops as the second component — so every theorem about
it is about the code that runs (`JsonSchema2020.Soundness`,
`JsonSchema2020.Completeness`).

## What changed from the fork, in this file

* **An object that names a member twice is refused** (`duplicateName`), before
  any member is read. The fork read each property by `List.find?` — the first
  member of its name — so `{"role":"user","role":"admin"}` validated against
  `role: enum ["user"]` while a last-wins reader (JavaScript's `JSON.parse`)
  sees `"admin"`. That is the parser differential formality-json's
  `json-unique-names` strengthening refuses; a validator that blesses such a
  document is the same defect one layer up. `validateJson_object_nodup` is the
  rule; `JsonSchemaTest.uniqueNamesSpec` its teeth.
* **`integer` means an integer value** (2020-12 §6.1.1: "a number with a zero
  fractional part"). The fork accepted any number for `integer`, so `1.5`
  validated against `Nat`'s schema and was refused only by the decoder after
  it. The test is formality-json's `integral?`, the one the integer decoders
  use, so the schema and the decoder cannot disagree about what an integer is.
* **`additionalProperties: true`** opens an object: unknown members are
  allowed, and the *named* ones are still validated. (Opening a schema by
  dropping `properties`, the obvious alternative, lets a modelled member of
  the wrong type pass validation, to be refused later by the decoder; a web
  framework's validation schema once did exactly that.)
* **`anyOf`** (was `oneOf`, validated with `anyOf` semantics).
* **`prefixItems` does not constrain the array's length** (2020-12
  §10.3.1.1: "This keyword does not constrain the length of the array"): the
  items that exist are checked against the schemas at their positions, and an
  array shorter than the prefix validates. The fork reported a short array as
  `typeMismatch`, and this package as "too few items" until 2026-11, so `[]`
  against `{"prefixItems":[{"type":"string"}]}` — valid in 2020-12 — was
  refused. A tuple's arity is stated by `minItems`/`maxItems` and `items:
  false` (`Schema.tuple`), keywords every validator reads, not by a reading of
  `prefixItems` only this one had. `validatePrefixItems_ok_iff` is the rule.

Added with the reader (`JsonSchema2020.Read`): **`minLength`/`maxLength`** on a string
(its characters, `String.length`) and **`minItems`/`maxItems`** on an array
(`validateJson_string_length_complete`, `validateJson_array_count_complete`).
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal printNumber)

/-- `a < b`, exactly: `mantissa / 10^exponent`, cross-multiplied. -/
def decimalLt (a b : Decimal) : Bool :=
  a.mantissa * (10 : Int) ^ b.exponent < b.mantissa * (10 : Int) ^ a.exponent

/-- Why a value does not validate. -/
inductive ValidationError where
  | typeMismatch (expected : String) (actual : String)
  | notInteger (value : Decimal)
  | missingRequired (field : String)
  | unknownProperty (field : String)
  | duplicateName (field : String)
  | outOfRange (value : Decimal) (min : Option Decimal) (max : Option Decimal)
  | invalidEnum (value : String) (allowed : List String)
  | lengthOutOfRange (length : Nat) (min : Option Nat) (max : Option Nat)
  | itemCountOutOfRange (count : Nat) (min : Option Nat) (max : Option Nat)
  | arrayItemInvalid (index : Nat) (error : ValidationError)
  | propertyInvalid (field : String) (error : ValidationError)
  | anyOfNoMatch
  /-- `oneOf`: no alternative validates. -/
  | oneOfNoMatch
  /-- `oneOf`: alternatives `first` and `second` (0-based) both validate. -/
  | oneOfManyMatch (first second : Nat)
  deriving Repr, DecidableEq

namespace ValidationError

/-- The bounds of a count, for a message: ` (expected min=1 max=3)`. -/
def countRange (min max : Option Nat) : String :=
  let parts := (min.map (s!"min={·}")).toList ++ (max.map (s!"max={·}")).toList
  if parts.isEmpty then "" else s!" (expected {" ".intercalate parts})"

/-- A human-readable account of the violation. -/
def toString : ValidationError → String
  | typeMismatch expected actual => s!"Type mismatch: expected {expected}, got {actual}"
  | notInteger value => s!"Not an integer: {printNumber value}"
  | missingRequired field => s!"Missing required field: {field}"
  | unknownProperty field => s!"Unknown property: {field}"
  | duplicateName field => s!"Member named more than once: {field}"
  | outOfRange value min max =>
      let minStr := min.map (fun m => s!"min={printNumber m}") |>.getD ""
      let maxStr := max.map (fun m => s!"max={printNumber m}") |>.getD ""
      let range := if minStr.isEmpty && maxStr.isEmpty then "" else s!" (expected {minStr} {maxStr})"
      s!"Value {printNumber value} out of range{range}"
  | invalidEnum value allowed => s!"Invalid enum value '{value}'. Allowed: {allowed}"
  | lengthOutOfRange n min max => s!"String of {n} characters out of range{countRange min max}"
  | itemCountOutOfRange n min max => s!"Array of {n} items out of range{countRange min max}"
  | arrayItemInvalid index error => s!"Invalid array item at index {index}: {toString error}"
  | propertyInvalid field error => s!"Invalid property '{field}': {toString error}"
  | anyOfNoMatch => "No schema in anyOf matched"
  | oneOfNoMatch => "No schema in oneOf matched"
  | oneOfManyMatch i j => s!"More than one schema in oneOf matched (alternatives {i} and {j})"

instance : ToString ValidationError := ⟨ValidationError.toString⟩

end ValidationError

/-- The 2020-12 type name of a value (as `"type"` would spell it). -/
def typeName : JsonValue → String
  | .null => "null"
  | .bool _ => "boolean"
  | .num _ => "number"
  | .str _ => "string"
  | .arr _ => "array"
  | .obj _ => "object"

/-- A number within optional inclusive bounds. -/
def validateRange (n : Decimal) (min max : Option Decimal) : Except ValidationError Unit :=
  match (min, max) with
  | (some lo, some hi) =>
      if decimalLt n lo || decimalLt hi n then .error (.outOfRange n (some lo) (some hi))
      else .ok ()
  | (some lo, none) =>
      if decimalLt n lo then .error (.outOfRange n (some lo) none) else .ok ()
  | (none, some hi) =>
      if decimalLt hi n then .error (.outOfRange n none (some hi)) else .ok ()
  | (none, none) => .ok ()

/-- A string's enum (`enum`, the subset: strings), when it has one. -/
def checkEnum (allowed : Option (List String)) (s : String) : Except ValidationError Unit :=
  match allowed with
  | some vals => if vals.contains s then .ok () else .error (.invalidEnum s vals)
  | none => .ok ()

@[simp] theorem checkEnum_none (s : String) : checkEnum none s = .ok () := (rfl)

/-- `n` within optional inclusive bounds: `minLength`/`maxLength` (a string's
characters) and `minItems`/`maxItems` (an array's items). -/
def countWithin (n : Nat) (min max : Option Nat) : Bool :=
  min.all (· ≤ n) && max.all (n ≤ ·)

@[simp] theorem countWithin_none (n : Nat) : countWithin n none none = true := (rfl)

/-- Every required name is a member. -/
def checkRequired (required : List String) (ms : Members) : Except ValidationError Unit :=
  match required with
  | [] => .ok ()
  | field :: rest =>
      match member? ms field with
      | none => .error (.missingRequired field)
      | some _ => checkRequired rest ms

/-- Every member is named in `props` (the closed world). -/
def checkUnknownFields (fields : Members) (props : List (String × Schema)) :
    Except ValidationError Unit :=
  match fields with
  | [] => .ok ()
  | (fieldName, _) :: rest =>
      match props.find? (fun (name, _) => name == fieldName) with
      | some _ => checkUnknownFields rest props
      | none => .error (.unknownProperty fieldName)

/-- The closed-world check, unless the schema is open. -/
def checkAdditional (open_ : Bool) (fields : Members) (props : List (String × Schema)) :
    Except ValidationError Unit :=
  if open_ then .ok () else checkUnknownFields fields props

mutual
/-- **Validate a value against a schema.** Total, so it can be reasoned
about; the public entry point is `validate`. A procedure, reached through
its soundness and completeness theorems. -/
def validateJson (schema : Schema) (json : JsonValue) : Except ValidationError Unit :=
  match schema.kind with
  | .string =>
      match json with
      | .str s =>
          match checkEnum schema.enum s with
          | .error e => .error e
          | .ok () =>
              if countWithin s.length schema.minLength schema.maxLength then .ok ()
              else .error (.lengthOutOfRange s.length schema.minLength schema.maxLength)
      | _ => .error (.typeMismatch "string" (typeName json))

  | .integer =>
      match json with
      | .num n =>
          match integral? n with
          | some _ => validateRange n schema.minimum schema.maximum
          | none => .error (.notInteger n)
      | _ => .error (.typeMismatch "integer" (typeName json))

  | .number =>
      match json with
      | .num n => validateRange n schema.minimum schema.maximum
      | _ => .error (.typeMismatch "number" (typeName json))

  | .boolean =>
      match json with
      | .bool _ => .ok ()
      | _ => .error (.typeMismatch "boolean" (typeName json))

  | .array =>
      match json with
      | .arr items =>
          if !countWithin items.length schema.minItems schema.maxItems then
            .error (.itemCountOutOfRange items.length schema.minItems schema.maxItems)
          else
          match _hpi : schema.prefixItems with
          | some prefixSchemas =>
              match validatePrefixItems prefixSchemas items 0 with
              | .error e => .error e
              | .ok () =>
                  match _hi : schema.items with
                  | some itemSchema =>
                      validateArrayItems itemSchema (items.drop prefixSchemas.length)
                        prefixSchemas.length
                  | none => .ok ()
          | none =>
              match _hi : schema.items with
              | some itemSchema => validateArrayItems itemSchema items 0
              | none => .ok ()
      | _ => .error (.typeMismatch "array" (typeName json))

  | .object =>
      match json with
      | .obj ms =>
          match Parse.firstRepeated (names ms) with
          | some k => .error (.duplicateName k)
          | none =>
            match checkRequired schema.required ms with
            | .error e => .error e
            | .ok () =>
              match _hp : schema.properties with
              | some props =>
                  match checkAdditional schema.additionalProperties ms props with
                  | .error e => .error e
                  | .ok () => validateProps props ms
              | none => .ok ()
      | _ => .error (.typeMismatch "object" (typeName json))

  | .null =>
      match json with
      | .null => .ok ()
      | _ => .error (.typeMismatch "null" (typeName json))

  | .any => .ok ()

  | .anyOf =>
      match _ho : schema.anyOf with
      | some schemas => validateAnyOf schemas json
      | none => .ok ()

  | .oneOf =>
      match _hx : schema.oneOf with
      | some schemas => validateOneOf schemas json 0 none
      | none => .ok ()
termination_by (sizeOf schema, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := Schema.sizeOf_items_lt _ _ _hi; omega)
    | (have := Schema.sizeOf_prefixItems_lt _ _ _hpi; omega)
    | (have := Schema.sizeOf_properties_lt _ _ _hp; omega)
    | (have := Schema.sizeOf_anyOf_lt _ _ _ho; omega)
    | (have := Schema.sizeOf_oneOf_lt _ _ _hx; omega)

/-- Item `idx + i` against `schemas[i]` (`prefixItems`), for each item there
is: an array shorter than the prefix is not refused (2020-12 §10.3.1.1, "does
not constrain the length of the array"; `validatePrefixItems_ok_iff`). -/
def validatePrefixItems (schemas : List Schema) (items : List JsonValue) (idx : Nat) :
    Except ValidationError Unit :=
  match schemas with
  | [] => .ok ()
  | s :: ss =>
      match items with
      | [] => .ok ()
      | item :: rest =>
          match validateJson s item with
          | .error e => .error (.arrayItemInvalid idx e)
          | .ok () => validatePrefixItems ss rest (idx + 1)
termination_by (sizeOf schemas, sizeOf items + 1)
decreasing_by all_goals simp_wf; omega

/-- Every item against `itemSchema`; `idx` is the first item's index. -/
def validateArrayItems (itemSchema : Schema) (items : List JsonValue) (idx : Nat) :
    Except ValidationError Unit :=
  match items with
  | [] => .ok ()
  | item :: rest =>
      match validateJson itemSchema item with
      | .error e => .error (.arrayItemInvalid idx e)
      | .ok () => validateArrayItems itemSchema rest (idx + 1)
termination_by (sizeOf itemSchema, sizeOf items + 1)
decreasing_by all_goals simp_wf; omega

/-- Each named property against its member, when present. Absence is
`checkRequired`'s business. -/
def validateProps (props : List (String × Schema)) (ms : Members) :
    Except ValidationError Unit :=
  match props with
  | [] => .ok ()
  | (name, propSchema) :: rest =>
      match member? ms name with
      | some value =>
          match validateJson propSchema value with
          | .error e => .error (.propertyInvalid name e)
          | .ok () => validateProps rest ms
      | none => validateProps rest ms
termination_by (sizeOf props, 0)
decreasing_by all_goals simp_wf; omega

/-- At least one alternative validates (`anyOf`), tried in order. -/
def validateAnyOf (schemas : List Schema) (json : JsonValue) : Except ValidationError Unit :=
  match schemas with
  | [] => .error .anyOfNoMatch
  | s :: rest =>
      match validateJson s json with
      | .ok () => .ok ()
      | .error _ => validateAnyOf rest json
termination_by (sizeOf schemas, 0)
decreasing_by all_goals simp_wf; omega

/-- Exactly one alternative validates (`oneOf`, 2020-12 §10.2.1.3), tried in
order, stopping at the second match: `found` is the index of the one matched
so far, `idx` the next alternative's. -/
def validateOneOf (schemas : List Schema) (json : JsonValue) (idx : Nat) (found : Option Nat) :
    Except ValidationError Unit :=
  match schemas with
  | [] =>
      match found with
      | some _ => .ok ()
      | none => .error .oneOfNoMatch
  | s :: rest =>
      match validateJson s json with
      | .ok () =>
          match found with
          | some i => .error (.oneOfManyMatch i idx)
          | none => validateOneOf rest json (idx + 1) (some idx)
      | .error _ => validateOneOf rest json (idx + 1) found
termination_by (sizeOf schemas, 0)
decreasing_by all_goals simp_wf; omega
end

/-- **Validate `v` against `schema`**: `.ok ()`, or the first violation.

`@[expose]`d: it IS `validateJson`, the public name of the validator, and
exposing that equation (not the validator, which stays hidden) is what lets
every soundness and completeness theorem about `validateJson` speak about
`validate` — an MCP client reasons about `validate`'s verdicts. -/
@[expose] def validate (schema : Schema) (v : JsonValue) : Except ValidationError Unit :=
  validateJson schema v

end Json.Schema
