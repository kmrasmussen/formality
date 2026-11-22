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

`validate schema v` checks a `JsonValue` against every keyword of a
`Json.Schema` — each independently, as 2020-12 defines a schema's verdict —
and returns the first violation, located. It is total (well-founded on the
schema, with the array and member loops as the second component), so every
theorem about it is about the code that runs. `JsonSchema2020.Semantics`
states what it decides: `validate s v = .ok () ↔ Valid s v`, with `Valid`
transcribing the specification's keyword definitions.

The keywords are checked in a fixed order: `type`, `enum`, `const`; the
keywords of the instance's own type (numbers, strings, arrays, objects); then
the applicators `allOf`, `anyOf`, `oneOf`, `not`, `if`/`then`/`else`. The order
decides which violation is reported, never whether there is one.

## What changed from the fork, in this file

* **An object that names a member twice is refused** (`duplicateName`), before
  any member is read: a validator that blessed `{"role":"user","role":"admin"}`
  against `role: enum ["user"]` is the parser differential formality-json's
  `json-unique-names` strengthening refuses.
* **`integer` means an integer value** (`1.0` yes, `1.5` no), by
  formality-json's `integral?`, the integer decoders' own test.
* **`additionalProperties`** is a schema, and an open object still validates
  its named members.
* **`prefixItems` does not constrain the array's length** (Core §10.3.1.1);
  a tuple's arity is `minItems`/`maxItems` and `items: false`.
* **Every keyword applies.** The fork's validator, like this package's until
  2026-11, dispatched on one `kind` and ignored the rest.
-/

namespace Json.Schema

open Rfc8259 (JsonValue Decimal printNumber)

/-! The order, equality, type and count notions below are `@[expose]`d:
each is a specification `Json.Schema.Valid` (`JsonSchema2020.Semantics`) is
stated through — the meaning of a 2020-12 notion (instance equality, Core
§4.2.2; an instance type, §4.2.1), not a procedure only the validator runs. -/

/-- `a < b`, exactly: `mantissa / 10^exponent`, cross-multiplied. -/
@[expose] def decimalLt (a b : Decimal) : Bool :=
  a.mantissa * (10 : Int) ^ b.exponent < b.mantissa * (10 : Int) ^ a.exponent

/-- `a = b` as numbers (`1.0 = 1`), exactly. -/
@[expose] def decimalEq (a b : Decimal) : Bool :=
  a.mantissa * (10 : Int) ^ b.exponent == b.mantissa * (10 : Int) ^ a.exponent

mutual
  /-- **Instance equality** (Core §4.2.2): both null, both the same boolean,
  both numbers of the same mathematical value (`1.0` equals `1`), both the
  same string, arrays equal item by item, objects with the same names each
  with equal values. Objects are compared as name-to-value maps, which is
  2020-12's data model (§4.2.1); an object naming a member twice is refused
  by the validator before any comparison. -/
  @[expose] def jsonEq : JsonValue → JsonValue → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .num a, .num b => decimalEq a b
    | .str a, .str b => a == b
    | .arr as, .arr bs => jsonEqList as bs
    | .obj ms, .obj ns => ms.length == ns.length && membersIn ms ns
    | _, _ => false
  termination_by a => sizeOf a

  /-- Arrays, item by item. -/
  @[expose] def jsonEqList : List JsonValue → List JsonValue → Bool
    | [], [] => true
    | a :: as, b :: bs => jsonEq a b && jsonEqList as bs
    | _, _ => false
  termination_by as => sizeOf as

  /-- Every member of `ms` has a member of `ns` of its name, equal to it. -/
  @[expose] def membersIn : List (String × JsonValue) → List (String × JsonValue) → Bool
    | [], _ => true
    | (k, v) :: rest, ns =>
      (match ns.lookup k with
       | some w => jsonEq v w
       | none => false) && membersIn rest ns
  termination_by ms => sizeOf ms
end

/-- Why a value does not validate. -/
inductive ValidationError where
  | typeMismatch (expected : String) (actual : String)
  | notInteger (value : Decimal)
  | missingRequired (field : String)
  | unknownProperty (field : String)
  | duplicateName (field : String)
  | outOfRange (value : Decimal) (min : Option Decimal) (max : Option Decimal)
  | invalidEnum (value : JsonValue) (allowed : List JsonValue)
  | constMismatch (value : JsonValue) (expected : JsonValue)
  | lengthOutOfRange (length : Nat) (min : Option Nat) (max : Option Nat)
  | itemCountOutOfRange (count : Nat) (min : Option Nat) (max : Option Nat)
  | arrayItemInvalid (index : Nat) (error : ValidationError)
  | propertyInvalid (field : String) (error : ValidationError)
  | anyOfNoMatch
  /-- `oneOf`: no alternative validates. -/
  | oneOfNoMatch
  /-- `oneOf`: alternatives `first` and `second` (0-based) both validate. -/
  | oneOfManyMatch (first second : Nat)
  /-- `exclusiveMinimum`/`exclusiveMaximum`: not strictly within. -/
  | exclusiveOutOfRange (value : Decimal) (min : Option Decimal) (max : Option Decimal)
  /-- `multipleOf`: the value divided by `divisor` is not an integer. -/
  | notMultipleOf (value : Decimal) (divisor : Decimal)
  /-- `minProperties`/`maxProperties`: the object's member count. -/
  | propertyCountOutOfRange (count : Nat) (min : Option Nat) (max : Option Nat)
  /-- `dependentRequired`: `dependent` is present, `field` is not. -/
  | dependentRequiredMissing (dependent : String) (field : String)
  /-- `allOf`: alternative `index` does not validate. -/
  | allOfInvalid (index : Nat) (error : ValidationError)
  /-- `not`: the schema under `not` validates. -/
  | notMatched
  /-- The schema `false` (`not` of the empty schema): no value is valid. -/
  | falseSchema
  /-- `if` validated and `then` did not. -/
  | thenInvalid (error : ValidationError)
  /-- `if` did not validate and `else` did not either. -/
  | elseInvalid (error : ValidationError)

namespace ValidationError

/-- The bounds of a count, for a message: ` (expected min=1 max=3)`. -/
def countRange (min max : Option Nat) : String :=
  let parts := (min.map (s!"min={·}")).toList ++ (max.map (s!"max={·}")).toList
  if parts.isEmpty then "" else s!" (expected {" ".intercalate parts})"

/-- A value for a message: a string as itself, anything else as JSON text. -/
def display : JsonValue → String
  | .str s => s
  | v => v.printD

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
  | invalidEnum value allowed => s!"Invalid enum value '{display value}'. Allowed: {allowed.map display}"
  | constMismatch value expected => s!"Value '{display value}' is not the const '{display expected}'"
  | lengthOutOfRange n min max => s!"String of {n} characters out of range{countRange min max}"
  | itemCountOutOfRange n min max => s!"Array of {n} items out of range{countRange min max}"
  | arrayItemInvalid index error => s!"Invalid array item at index {index}: {toString error}"
  | propertyInvalid field error => s!"Invalid property '{field}': {toString error}"
  | anyOfNoMatch => "No schema in anyOf matched"
  | oneOfNoMatch => "No schema in oneOf matched"
  | oneOfManyMatch i j => s!"More than one schema in oneOf matched (alternatives {i} and {j})"
  | exclusiveOutOfRange value min max =>
      let parts := (min.map (s!"greater than {printNumber ·}")).toList ++
        (max.map (s!"less than {printNumber ·}")).toList
      s!"Value {printNumber value} is not {" and ".intercalate parts}"
  | notMultipleOf value d => s!"Value {printNumber value} is not a multiple of {printNumber d}"
  | propertyCountOutOfRange n min max => s!"Object of {n} members out of range{countRange min max}"
  | dependentRequiredMissing dep field => s!"Member {dep} requires member {field}"
  | allOfInvalid i error => s!"Schema {i} of allOf does not match: {toString error}"
  | notMatched => "The schema under not matched"
  | falseSchema => "No value is valid against the schema false"
  | thenInvalid error => s!"if matched and then did not: {toString error}"
  | elseInvalid error => s!"if did not match and else did not either: {toString error}"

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

/-- **Does `v` have instance type `t`** (Validation §6.1.1; Core §4.2.1)?
`integer` is a number whose value is an integer (`1.0` is one), by
formality-json's `integral?`; every integer is a `number`. -/
@[expose] def typeMatches : InstanceType → JsonValue → Bool
  | .null, .null => true
  | .boolean, .bool _ => true
  | .object, .obj _ => true
  | .array, .arr _ => true
  | .number, .num _ => true
  | .integer, .num n => (integral? n).isSome
  | .string, .str _ => true
  | _, _ => false

/-- `a`, then `b`: the first violation of the two. -/
def both {ε : Type} (a b : Except ε Unit) : Except ε Unit :=
  match a with
  | .ok () => b
  | .error e => .error e

theorem both_ok_iff {ε : Type} (a b : Except ε Unit) : both a b = .ok () ↔ a = .ok () ∧ b = .ok () := by
  cases a with
  | ok u => cases u; simp [both]
  | error e => simp [both]

/-- `type`: the value is of one of the types, when there are any. -/
def checkType (ts : List InstanceType) (v : JsonValue) : Except ValidationError Unit :=
  if ts.isEmpty || ts.any (typeMatches · v) then .ok ()
  else match v with
    | .num n =>
      if ts.contains .integer && !ts.contains .number then .error (.notInteger n)
      else .error (.typeMismatch (" or ".intercalate (ts.map (·.name))) (typeName v))
    | _ => .error (.typeMismatch (" or ".intercalate (ts.map (·.name))) (typeName v))

/-- `enum`: the value equals one of them, when there is an `enum`. -/
def checkEnum (allowed : Option (List JsonValue)) (v : JsonValue) : Except ValidationError Unit :=
  match allowed with
  | some vals => if vals.any (jsonEq · v) then .ok () else .error (.invalidEnum v vals)
  | none => .ok ()

/-- `const`: the value equals it. -/
def checkConst (c : Option JsonValue) (v : JsonValue) : Except ValidationError Unit :=
  match c with
  | some e => if jsonEq e v then .ok () else .error (.constMismatch v e)
  | none => .ok ()

/-- A number within optional inclusive bounds. -/
def validateRange (n : Decimal) (min max : Option Decimal) : Except ValidationError Unit :=
  if min.all (fun lo => !decimalLt n lo) && max.all (fun hi => !decimalLt hi n) then .ok ()
  else .error (.outOfRange n min max)

/-- **`n` is a multiple of `d`** (Validation §6.2.1), exactly: `n / d` is
`n.mantissa · 10^d.exponent / (d.mantissa · 10^n.exponent)`. `false` for
`d = 0`, which the reader refuses ("strictly greater than 0"). -/
@[expose] def isMultipleOf (n d : Decimal) : Bool :=
  let den := d.mantissa * (10 : Int) ^ n.exponent
  den != 0 && (n.mantissa * (10 : Int) ^ d.exponent) % den == 0

/-- A number strictly within optional exclusive bounds. -/
def validateExclusive (n : Decimal) (lo hi : Option Decimal) : Except ValidationError Unit :=
  if lo.all (decimalLt · n) && hi.all (decimalLt n ·) then .ok ()
  else .error (.exclusiveOutOfRange n lo hi)

/-- A number that is a multiple of `multipleOf`, when there is one. -/
def validateMultipleOf (n : Decimal) : Option Decimal → Except ValidationError Unit
  | some d => if isMultipleOf n d then .ok () else .error (.notMultipleOf n d)
  | none => .ok ()

/-- **A number against the numeric keywords**: `minimum`, `maximum`,
`exclusiveMinimum`, `exclusiveMaximum`, `multipleOf`. -/
def validateNumber (schema : Schema) (n : Decimal) : Except ValidationError Unit :=
  both (validateRange n schema.minimum schema.maximum)
    (both (validateExclusive n schema.exclusiveMinimum schema.exclusiveMaximum)
      (validateMultipleOf n schema.multipleOf))

/-- `n` within optional inclusive bounds: `minLength`/`maxLength`,
`minItems`/`maxItems`, `minProperties`/`maxProperties`. -/
@[expose] def countWithin (n : Nat) (min max : Option Nat) : Bool :=
  min.all (· ≤ n) && max.all (n ≤ ·)

@[simp] theorem countWithin_none (n : Nat) : countWithin n none none = true := (rfl)

/-- A string against `minLength`/`maxLength`. -/
def validateString (schema : Schema) (s : String) : Except ValidationError Unit :=
  if countWithin s.length schema.minLength schema.maxLength then .ok ()
  else .error (.lengthOutOfRange s.length schema.minLength schema.maxLength)

/-- Every required name is a member. -/
def checkRequired (required : List String) (ms : Members) : Except ValidationError Unit :=
  match required with
  | [] => .ok ()
  | field :: rest =>
      match member? ms field with
      | none => .error (.missingRequired field)
      | some _ => checkRequired rest ms

/-- Every dependency holds (`dependentRequired`). -/
def checkDependentRequired (ms : Members) : List (String × List String) → Except ValidationError Unit
  | [] => .ok ()
  | (dep, fields) :: rest =>
    match member? ms dep with
    | none => checkDependentRequired ms rest
    | some _ =>
      match fields.find? (fun f => (member? ms f).isNone) with
      | some f => .error (.dependentRequiredMissing dep f)
      | none => checkDependentRequired ms rest

/-- An object against `minProperties`, `maxProperties`, `dependentRequired`. -/
def validateObjectCounts (schema : Schema) (ms : Members) : Except ValidationError Unit :=
  if !countWithin ms.length schema.minProperties schema.maxProperties then
    .error (.propertyCountOutOfRange ms.length schema.minProperties schema.maxProperties)
  else checkDependentRequired ms schema.dependentRequired

mutual
/-- **Validate a value against a schema**: every keyword (module
docstring), the first violation reported. Total, so it can be reasoned
about. **Two-valued**: an object that repeats a name where a schema
constrains objects is `duplicateName` — a failure, which `not`, `anyOf`,
`oneOf` and `if` read as a failure (finding S1). So it is not an entry point
for untrusted instances: `validate` (`JsonSchema2020.Refusal`) refuses such an
instance before this function judges it. -/
def validateJson (schema : Schema) (json : JsonValue) : Except ValidationError Unit :=
  both (checkType schema.type json) <|
  both (checkEnum schema.enum json) <|
  both (checkConst schema.const json) <|
  both (validateKind schema json) <|
  both (validateAllOf schema.allOf json 0) <|
  both (validateAnyOfKw schema.anyOf json) <|
  both (validateOneOfKw schema.oneOf json) <|
  both (validateNot schema json) (validateIf schema json)
termination_by (sizeOf schema, 2)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_allOf_lt schema; omega)
    | (have := Schema.sizeOf_anyOf_lt schema; omega)
    | (have := Schema.sizeOf_oneOf_lt schema; omega)
    | omega

/-- The keywords of the value's own type: numbers, strings, arrays, objects
(each ignores a value of another type). -/
def validateKind (schema : Schema) (json : JsonValue) : Except ValidationError Unit :=
  match json with
  | .num n => validateNumber schema n
  | .str s => validateString schema s
  | .arr items =>
    if !countWithin items.length schema.minItems schema.maxItems then
      .error (.itemCountOutOfRange items.length schema.minItems schema.maxItems)
    else
      both (validatePrefixItems schema.prefixItems items 0)
        (match _hi : schema.items with
         | some itemSchema =>
           validateArrayItems itemSchema (items.drop schema.prefixItems.length)
             schema.prefixItems.length
         | none => .ok ())
  | .obj ms =>
    if !schema.constrainsObjects then .ok () else
    match Parse.firstRepeated (names ms) with
    | some k => .error (.duplicateName k)
    | none =>
      both (checkRequired schema.required ms) <|
      both (validateObjectCounts schema ms) <|
      both (validateProps schema.properties ms)
        (match _ha : schema.additionalProperties with
         | some extra => validateAdditional schema.properties extra ms
         | none => .ok ())
  | _ => .ok ()
termination_by (sizeOf schema, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_items_lt _ _hi; omega)
    | (have := Schema.sizeOf_additional_lt _ _ha; omega)
    | (have := Schema.sizeOf_prefixItems_lt schema; omega)
    | (have := Schema.sizeOf_properties_lt schema; omega)

/-- `anyOf`, when present (`[]` is absent). -/
def validateAnyOfKw (schemas : List Schema) (json : JsonValue) : Except ValidationError Unit :=
  match schemas with
  | [] => .ok ()
  | s :: rest => validateAnyOf (s :: rest) json
termination_by (sizeOf schemas, 1)

/-- `oneOf`, when present (`[]` is absent). -/
def validateOneOfKw (schemas : List Schema) (json : JsonValue) : Except ValidationError Unit :=
  match schemas with
  | [] => .ok ()
  | s :: rest => validateOneOf (s :: rest) json 0 none
termination_by (sizeOf schemas, 1)

/-- `not`: the schema under it does not validate. -/
def validateNot (schema : Schema) (json : JsonValue) : Except ValidationError Unit :=
  match _hn : schema.not with
  | some n =>
    match validateJson n json with
    | .ok () => .error (if n.isEmpty then .falseSchema else .notMatched)
    | .error _ => .ok ()
  | none => .ok ()
termination_by (sizeOf schema, 1)
decreasing_by all_goals simp_wf; have := Schema.sizeOf_not_lt _ _hn; omega

/-- `if`/`then`/`else`: `then` when `if` validates, `else` when it does not. -/
def validateIf (schema : Schema) (json : JsonValue) : Except ValidationError Unit :=
  match _hc : schema.«if» with
  | some c =>
    match validateJson c json with
    | .ok () =>
      match _ht : schema.«then» with
      | some t =>
        match validateJson t json with
        | .ok () => .ok ()
        | .error e => .error (.thenInvalid e)
      | none => .ok ()
    | .error _ =>
      match _he : schema.«else» with
      | some e =>
        match validateJson e json with
        | .ok () => .ok ()
        | .error err => .error (.elseInvalid err)
      | none => .ok ()
  | none => .ok ()
termination_by (sizeOf schema, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Schema.sizeOf_if_lt _ _hc; omega)
    | (have := Schema.sizeOf_then_lt _ _ht; omega)
    | (have := Schema.sizeOf_else_lt _ _he; omega)

/-- Item `idx + i` against `schemas[i]` (`prefixItems`), for each item there
is: an array shorter than the prefix is not refused (Core §10.3.1.1). -/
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
termination_by (sizeOf schemas, sizeOf items + 3)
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
termination_by (sizeOf itemSchema, sizeOf items + 3)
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

/-- Every member `props` does not name, against `extra`
(`additionalProperties`). A member refused by `false` is an unknown
property (the closed world); by another schema, an invalid one. -/
def validateAdditional (props : List (String × Schema)) (extra : Schema) (ms : Members) :
    Except ValidationError Unit :=
  match ms with
  | [] => .ok ()
  | (name, value) :: rest =>
    if (props.map (·.1)).contains name then validateAdditional props extra rest
    else
      match validateJson extra value with
      | .error e =>
        if extra.isNothing then .error (.unknownProperty name) else .error (.propertyInvalid name e)
      | .ok () => validateAdditional props extra rest
termination_by (sizeOf extra, sizeOf ms + 3)
decreasing_by all_goals simp_wf; omega

/-- Every alternative validates (`allOf`); `idx` is the first's index. -/
def validateAllOf (schemas : List Schema) (json : JsonValue) (idx : Nat) :
    Except ValidationError Unit :=
  match schemas with
  | [] => .ok ()
  | s :: rest =>
      match validateJson s json with
      | .error e => .error (.allOfInvalid idx e)
      | .ok () => validateAllOf rest json (idx + 1)
termination_by (sizeOf schemas, 0)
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

/-- Exactly one alternative validates (`oneOf`), tried in order, stopping at
the second match: `found` is the index of the one matched so far, `idx` the
next alternative's. -/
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

end Json.Schema
