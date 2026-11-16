#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-json-schema's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation — most of them the fork's own
# behaviour, which this port changed (README.md, "Every change") — and each names
# what refuses it: `breaks:KILLER` a theorem (a suffix of its name), `suite:EXE`
# a compiled check where the property is about emitted text or an error's
# location, which no kernel-checked theorem here states. Run under a memory cap:
# a Lean build here can take many gigabytes. The driver, its exit codes and the
# classifier are formality-core/tool/mutation-driver.sh's.
#
# Started 2026-11-12 with the package.
# `JsonSchemaEvaluated` too (2026-11-16): the kernel-evaluated reader facts
# and two Specs live in that plain library since it split from the suite, and
# nothing in the other two imports it — so without it R14 and R18 built
# unmutated and SURVIVED, a check that could not fail.
MUT_LIBS=(FormalityJsonSchema JsonSchemaEvaluated jsonschematest)
mutations() {
# The validator's object rules: the two Specs' properties.
mutate "S1 an object naming a member twice is validated anyway (the fork, via Lean.Json)" JsonSchema2020/Validate.lean \
  '          match Parse.firstRepeated (names ms) with' \
  '          match (none : Option String) with' breaks:validateJson_object_parts
mutate "S2 additionalProperties: false is not enforced (every schema opened)" JsonSchema2020/Validate.lean \
  '  if open_ then .ok () else checkUnknownFields fields props' \
  '  if true then .ok () else checkUnknownFields fields props' breaks:validateJson_object_closed
mutate "S3 a missing required member is skipped" JsonSchema2020/Validate.lean \
  '      | none => .error (.missingRequired field)' \
  '      | none => checkRequired rest ms' breaks:checkRequired_complete
mutate "S4 integer accepts a fraction (the fork: any number)" JsonSchema2020/Validate.lean \
  '          | none => .error (.notInteger n)' \
  '          | none => validateRange n schema.minimum schema.maximum' breaks:validateJson_integer_complete
mutate "S5 anyOf with no matching alternative passes" JsonSchema2020/Validate.lean \
  '  | [] => .error .anyOfNoMatch' \
  '  | [] => .ok ()' breaks:validateAnyOf_complete
mutate "S6 a decimal bound compared at its own scale, not the other's" JsonSchema2020/Validate.lean \
  '  a.mantissa * (10 : Int) ^ b.exponent < b.mantissa * (10 : Int) ^ a.exponent' \
  '  a.mantissa * (10 : Int) ^ a.exponent < b.mantissa * (10 : Int) ^ b.exponent' suite:jsonschematest
mutate "S7 items after prefixItems are indexed from 0 (the fork)" JsonSchema2020/Validate.lean \
  '                        prefixSchemas.length' \
  '                        0' suite:jsonschematest
# The Specs' implementations.
mutate "S8 uniqueNamesSpec's implementation is the fork's pipeline" test/JsonSchemaTest.lean \
  '  impl := validateJson
  satisfies := fun _ _ hk h' \
  '  impl := forkPipeline
  satisfies := fun _ _ hk h' breaks:uniqueNamesSpec
mutate "S9 closedWorldSpec's implementation opens every schema" test/JsonSchemaTest.lean \
  '  impl := validateJson
  satisfies := fun _ _ _ h' \
  '  impl := openEverything
  satisfies := fun _ _ _ h' breaks:closedWorldSpec
# The corrections to the fork, kept.
mutate "S10 an Option field is required (the fork)" JsonSchema2020/Conforms.lean \
  '  ⟨schemaOf (Option α), false⟩' \
  '  ⟨schemaOf (Option α), true⟩' breaks:option_not_required
mutate "S11 Nat publishes Int's schema (no minimum: 0)" JsonSchema2020/Conforms.lean \
  'instance : HasSchema Nat := ⟨Schema.integer (some ⟨0, 0⟩)⟩' \
  'instance : HasSchema Nat := ⟨Schema.integer⟩' breaks:nat_minimum
mutate "S12 the handler marks every field required (the fork)" JsonSchema2020/Derive.lean \
  '    `(Json.Schema.requiredOfField $(Syntax.mkStrLit w) $(← proj f)))' \
  '    `([$(Syntax.mkStrLit w)]))' breaks:point_required
mutate "S13 the handler ignores @[open_world] in the schema" JsonSchema2020/Derive.lean \
  '  let ctor ← if ← isOpenWorld declName then `(Json.Schema.openObject) else `(Json.Schema.object)' \
  '  let ctor ← `(Json.Schema.object)' breaks:chat_open
# The emitted document says what is enforced.
# The emitted document says what is enforced. Since the reader, a keyword's
# spelling is `Keyword.name` (Vocabulary), and the emitter writes each keyword
# by `keywordValue` (Emit).
# Was suite:jsonschematest until `oneOf` became a keyword of its
# own, so spelling `anyOf` as it is two keywords with one name.
mutate "S14 anyOf published as oneOf (the fork: 2020-12's oneOf means exactly one)" JsonSchema2020/Vocabulary.lean \
  '  | items => "items" | prefixItems => "prefixItems" | anyOf => "anyOf"' \
  '  | items => "items" | prefixItems => "prefixItems" | anyOf => "oneOf"' breaks:names_nodup
# Was suite:jsonschematest until the reader: the round trip now refuses it.
mutate "S15 additionalProperties always published false (the fork)" JsonSchema2020/Emit.lean \
  '  | .additionalProperties => w.properties.map fun _ => .bool schema.additionalProperties' \
  '  | .additionalProperties => w.properties.map fun _ => .bool false' breaks:assemble_emit
# Lean-free at run time.
mutate "S16 the handler's Lean import made run-time (libLean in every executable deriving a schema)" JsonSchema2020/Derive.lean \
  'public meta import Lean.Elab.Deriving.Basic' \
  'public import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Basic' breaks
# The reader: each a reader that checks less than it says.
# Retargeted 2026-11-16 (the interim keyword policy): only a keyword 2020-12
# defines and this package does not implement is refused; a name no 2020-12
# vocabulary defines is an annotation (R17).
mutate "R1 a keyword 2020-12 defines and this package does not implement is skipped, not refused" JsonSchema2020/Read.lean \
  '      if unimplemented2020.contains n then .error { reason := .unimplementedKeyword n }' \
  '      if false then .error { reason := .unimplementedKeyword n }' breaks:classify_unimplemented
mutate "R17 a name no 2020-12 vocabulary defines refuses the document (this reader until 2026-11)" JsonSchema2020/Read.lean \
  '      else classify rest' \
  '      else .error { reason := .unimplementedKeyword n }' breaks:classify_unknown
mutate "R18 unknownAnnotationSpec's implementation is the strict reader" test/JsonSchemaEvaluated.lean \
  '  impl := ofValue
  satisfies := fun ms₁ ms₂' \
  '  impl := strictReader
  satisfies := fun ms₁ ms₂' breaks:unknownAnnotationSpec
mutate "R2 a foreign \$schema is not noticed (read as 2020-12)" JsonSchema2020/Read.lean \
  '        | .str u => if u = dialect2020 then none else some u' \
  '        | .str _ => none' breaks:ofValueWith_refuses_dialect
mutate "R3 a \$ref's /\$defs/ segment is not checked (#/properties/x names a definition)" JsonSchema2020/Read.lean \
  '        | some ⟨[d, name]⟩ => if d = Keyword.defs.name then .ok name else .error { reason := .unsupportedRef r }' \
  '        | some ⟨[_, name]⟩ => .ok name' breaks:refDefinition_local
mutate "R4 an absent additionalProperties reads as closed (the derived types' default, not 2020-12's)" JsonSchema2020/Read.lean \
  '  | some ps, none => (some ps, true)' \
  '  | some ps, none => (some ps, false)' breaks:read_absent_additionalProperties_open
# Retargeted when `oneOf` was added: `shape` reads `anyOf` and `oneOf` through one
# `applicator`, so the mutant now reads `type` beside either.
mutate "R5 type beside anyOf is read, and the anyOf dropped by the string branch" JsonSchema2020/Read.lean \
  '    | some _, _, _ => combo k.name Keyword.type.name' \
  '    | some _, _, _ => .ok node' breaks:read_type_anyOf_refused
mutate "R6 a type array's null alternative ignores the enum" JsonSchema2020/Read.lean \
  '  | some (_, nullOk), k => k == .string || (k == .null && nullOk)' \
  '  | some (_, _), k => k == .string || k == .null' breaks:read_typeArray_enum_no_null
mutate "R7 the false schema reads as true" JsonSchema2020/Read.lean \
  '    | .bool b => pure (if b then Schema.any else Schema.anyOfSchemas [])' \
  '    | .bool _ => pure Schema.any' breaks:read_false_nothing
mutate "R8 a recursive \$ref is not detected where it closes (runs to the depth bound)" JsonSchema2020/Read.lean \
  '    if stack.contains name then fail (.recursiveRef name) else do' \
  '    if false then fail (.recursiveRef name) else do' suite:jsonschematest
mutate "R9 the \$ref budget is never exhausted (2^20 nodes from 21 definitions)" JsonSchema2020/Read.lean \
  '  | 0 => .error { reason := .tooManyRefs }' \
  '  | 0 => .ok ((), 0)' suite:jsonschematest
mutate "R10 an annotation's value type is not checked" JsonSchema2020/Read.lean \
  '  | (k, _) => if k.role == .annotation then bad k (annotationType k) else .ok ()' \
  '  | (_, _) => .ok ()' suite:jsonschematest
mutate "R11 an unreferenced definition is not read (its pattern passes)" JsonSchema2020/Read.lean \
  '    readAllDefs b.maxDepth defs defs' \
  '    pure ()' breaks:ofValueWith_refuses_unimplemented
mutate "R12 \$schema/\$defs below the root are accepted" JsonSchema2020/Read.lean \
  '    if k == .schema || k == .defs then .error { reason := .misplaced k.name } else' \
  '    if false then .error { reason := .misplaced k.name } else' suite:jsonschematest
mutate "R13 \$ref beside an assertion is accepted (the assertion dropped)" JsonSchema2020/Read.lean \
  '    else .error { reason := .refWithSiblings k.name }' \
  '    else checkRefSiblings rest' breaks:checkRefSiblings_mem
mutate "R14 unimplementedKeywordSpec's implementation is the lenient reader" test/JsonSchemaEvaluated.lean \
  '  impl := ofValue
  satisfies := fun _ _ _ hm hu' \
  '  impl := lenientReader
  satisfies := fun _ _ _ hm hu' breaks:unimplementedKeywordSpec
# The vocabulary added with it.
mutate "V1 maxLength is published but not enforced" JsonSchema2020/Validate.lean \
  '              if countWithin s.length schema.minLength schema.maxLength then .ok ()' \
  '              if true then .ok ()' breaks:validateJson_string_length_complete
mutate "V2 minItems is published but not enforced" JsonSchema2020/Validate.lean \
  '          if !countWithin items.length schema.minItems schema.maxItems then' \
  '          if false then' breaks:validateJson_array_count_complete
mutate "V3 minLength is enforced but not published (the emitted document says less)" JsonSchema2020/Emit.lean \
  '  | .minLength => schema.minLength.map natValue' \
  '  | .minLength => none' breaks:assemble_emit
# `oneOf` and `format` (for an MCP client's schemas).
mutate "O1 oneOf accepts a second match (the fork's oneOf, validated as anyOf)" JsonSchema2020/Validate.lean \
  '          | some i => .error (.oneOfManyMatch i idx)' \
  '          | some _ => .ok ()' breaks:validateOneOf_ok_iff
mutate "O2 oneOf with no matching alternative passes" JsonSchema2020/Validate.lean \
  '      | none => .error .oneOfNoMatch' \
  '      | none => .ok ()' breaks:validateOneOf_ok_iff
mutate "O3 oneOf is read as anyOf (admits a value two alternatives accept)" JsonSchema2020/Read.lean \
  '  | none, some alts => applicator .oneOf { kind := .oneOf, oneOf := some alts, description }' \
  '  | none, some alts => applicator .oneOf { kind := .anyOf, anyOf := some alts, description }' breaks:assemble_emit
mutate "O4 exactlyOneSpec's implementation is the fork's oneOf" test/JsonSchemaTest.lean \
  '  impl := validateJson
  satisfies := fun _ v h' \
  '  impl := oneOfAsAnyOf
  satisfies := fun _ v h' breaks:exactlyOneSpec
mutate "O5 oneOf beside anyOf is read (one of them dropped)" JsonSchema2020/Read.lean \
  '  | some _, some _ => combo Keyword.anyOf.name Keyword.oneOf.name' \
  '  | some alts, some _ => applicator .anyOf { kind := .anyOf, anyOf := some alts, description }' suite:jsonschematest
mutate "F1 format read as an assertion it never enforces (its value unchecked)" JsonSchema2020/Vocabulary.lean \
  '  | writeOnly | format => .annotation' \
  '  | writeOnly => .annotation' suite:jsonschematest
# `JsonValue.Bounded d`: its schema is `{}`, and must stay true.
mutate "B1 Bounded d publishes MCP's structuredContent shape, an open object (false of an array or a scalar)" JsonSchema2020/Conforms.lean \
  'instance {d : Nat} : HasSchema (Bounded d) := ⟨Schema.any⟩' \
  'instance {d : Nat} : HasSchema (Bounded d) := ⟨Schema.openObject []⟩' breaks:bounded_schema_admits_all
mutate "B2 boundedTruthSpec's implementation is the object schema" test/JsonSchemaTest.lean \
  '  impl := fun d => schemaOf (Bounded d)' \
  '  impl := fun _ => Schema.openObject []' breaks:boundedTruthSpec
# RFC 6901: a `$ref` is a pointer in a URI fragment, written by
# `refTarget`, read by `refDefinition`. R3 above was retargeted the same day.
mutate "R15 the emitter escapes the name as a token but does not percent-encode it (the bug this package had until 2026-11)" JsonSchema2020/Emit.lean \
  'def refTarget (name : String) : String := "#" ++ (refPointer name).toFragment' \
  'def refTarget (name : String) : String := "#" ++ (refPointer name).print' breaks:refDefinition_refTarget
mutate "R16 the emitter writes the name raw (the fork's bug)" JsonSchema2020/Emit.lean \
  'def refTarget (name : String) : String := "#" ++ (refPointer name).toFragment' \
  'def refTarget (name : String) : String := "#/" ++ Keyword.defs.name ++ "/" ++ name' breaks:refDefinition_refTarget
# 2020-12's arrays of schemas (2026-11-16): `prefixItems` constrains no
# length (§10.3.1.1), a tuple states its arity, and no empty `anyOf`, `oneOf`
# or `prefixItems` is written (§10.2.1.2–3).
mutate "A1 prefixItems refuses an array shorter than itself (the fork, and this package until 2026-11)" JsonSchema2020/Validate.lean \
  '      match items with
      | [] => .ok ()
      | item :: rest =>
          match validateJson s item with
          | .error e => .error (.arrayItemInvalid idx e)' \
  '      match items with
      | [] => .error (.itemCountOutOfRange idx (some (idx + schemas.length)) none)
      | item :: rest =>
          match validateJson s item with
          | .error e => .error (.arrayItemInvalid idx e)' breaks:validatePrefixItems_ok_iff
mutate "A2 a tuple publishes prefixItems alone, its arity unstated" JsonSchema2020/Keywords.lean \
  '  { kind := .array, prefixItems := some schemas, items := some nothing,
    minItems := some schemas.length, maxItems := some schemas.length }' \
  '  { kind := .array, prefixItems := some schemas }' breaks:validateJson_tuple_complete
mutate "E1 an empty anyOf is written as {\"anyOf\":[]}" JsonSchema2020/Emit.lean \
  '  | .anyOf => w.anyOf.bind schemaArray' \
  '  | .anyOf => w.anyOf.map .arr' breaks:toValueCore_schemaArray
mutate "E2 an applicator of no alternative is written as its members (false written as {})" JsonSchema2020/Emit.lean \
  '    if schema.isFalse then .bool false else' \
  '    if false then .bool false else' breaks:toValueCore_isFalse
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
