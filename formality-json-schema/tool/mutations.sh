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
  '    match Parse.firstRepeated (names ms) with' \
  '    match (none : Option String) with' breaks:validateKind_ok_iff
mutate "S2 additionalProperties: false is not enforced (every schema opened)" JsonSchema2020/Validate.lean \
  '         | some extra => validateAdditional schema.properties extra ms' \
  '         | some _ => .ok ()' breaks:validateKind_ok_iff
mutate "S3 a missing required member is skipped" JsonSchema2020/Validate.lean \
  '      | none => .error (.missingRequired field)' \
  '      | none => checkRequired rest ms' breaks:checkRequired_complete
mutate "S4 integer accepts a fraction (the fork: any number)" JsonSchema2020/Validate.lean \
  '  | .integer, .num n => (integral? n).isSome' \
  '  | .integer, .num _ => true' breaks:integer_not_fraction
mutate "S5 anyOf with no matching alternative passes" JsonSchema2020/Validate.lean \
  '  | [] => .error .anyOfNoMatch' \
  '  | [] => .ok ()' breaks:validateAnyOf_complete
mutate "S6 a decimal bound compared at its own scale, not the other's" JsonSchema2020/Validate.lean \
  '  a.mantissa * (10 : Int) ^ b.exponent < b.mantissa * (10 : Int) ^ a.exponent' \
  '  a.mantissa * (10 : Int) ^ a.exponent < b.mantissa * (10 : Int) ^ b.exponent' suite:jsonschematest
mutate "S7 items after prefixItems are indexed from 0 (the fork)" JsonSchema2020/Validate.lean \
  '             schema.prefixItems.length' \
  '             0' suite:jsonschematest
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
  '  | .additionalProperties => w.additionalProperties' \
  '  | .additionalProperties => some (.bool false)' breaks:readChildren_emit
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
  '        | some ⟨[d, name]⟩ =>
          if d = Keyword.defs.name then .ok (.defs, name)' \
  '        | some ⟨[d, name]⟩ =>
          if true then .ok (.defs, name)' breaks:refDefinition_local
mutate "R4 an absent additionalProperties reads as closed (the derived types' default, not 2020-12's)" JsonSchema2020/Read.lean \
  '  let additionalProperties ← readOne .additionalProperties r (m.get .additionalProperties)' \
  '  let additionalProperties ← (fun o => o.orElse fun _ => some Schema.nothing) <$> readOne .additionalProperties r (m.get .additionalProperties)' breaks:read_absent_additionalProperties_open
# Retargeted when `oneOf` was added: `shape` reads `anyOf` and `oneOf` through one
# `applicator`, so the mutant now reads `type` beside either.
mutate "R5 type beside anyOf: the anyOf dropped (what the kind-dispatched type did)" JsonSchema2020/Read.lean \
  '         dependentRequired := dependentRequired.getD [], allOf := c.allOf, anyOf := c.anyOf,' \
  '         dependentRequired := dependentRequired.getD [], allOf := c.allOf, anyOf := if type.isEmpty then c.anyOf else [],' breaks:read_type_anyOf_both
mutate "R6 a type array's enum dropped" JsonSchema2020/Read.lean \
  '  let enum ← readEnum (m.get .enum)' \
  '  let enum ← if type.length > 1 then pure none else readEnum (m.get .enum)' breaks:read_typeArray_enum
mutate "R7 the false schema reads as true" JsonSchema2020/Read.lean \
  '    | .bool b => pure (if b then Schema.any else Schema.nothing)' \
  '    | .bool _ => pure Schema.any' breaks:read_false_nothing
mutate "R8 a recursive \$ref is not detected where it closes (runs to the depth bound)" JsonSchema2020/Read.lean \
  '    if stack.contains key then fail (.recursiveRef key.2) else do' \
  '    if false then fail (.recursiveRef key.2) else do' suite:jsonschematest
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
  '    if k == .schema || k == .defs || k == .definitions then .error { reason := .misplaced k.name } else' \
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
  '  if countWithin s.length schema.minLength schema.maxLength then .ok ()' \
  '  if true then .ok ()' breaks:validateString_ok_iff
mutate "V2 minItems is published but not enforced" JsonSchema2020/Validate.lean \
  '    if !countWithin items.length schema.minItems schema.maxItems then' \
  '    if false then' breaks:validateKind_ok_iff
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
  '         oneOf := c.oneOf, not := c.not,' \
  '         oneOf := [], not := c.not,' breaks:assemble_emit
mutate "O4 exactlyOneSpec's implementation is the fork's oneOf" test/JsonSchemaTest.lean \
  '  impl := validateJson
  satisfies := fun alts v h => by' \
  '  impl := oneOfAsAnyOf
  satisfies := fun alts v h => by' breaks:exactlyOneSpec
mutate "O5 oneOf beside anyOf: the oneOf not applied (one keyword per node, the old type's limit)" JsonSchema2020/Validate.lean \
  '  both (validateOneOfKw schema.oneOf json) <|' \
  '  both (if schema.anyOf.isEmpty then validateOneOfKw schema.oneOf json else .ok ()) <|' breaks:validateJson_ok_iff
mutate "F1 format read as an assertion it never enforces (its value unchecked)" JsonSchema2020/Vocabulary.lean \
  '  | writeOnly | format | contentEncoding | contentMediaType | contentSchema => .annotation' \
  '  | writeOnly | contentEncoding | contentMediaType | contentSchema => .annotation' suite:jsonschematest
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
  '  { type := [.array], prefixItems := schemas, items := some nothing,
    minItems := some schemas.length, maxItems := some schemas.length }' \
  '  { type := [.array], prefixItems := schemas }' breaks:validateJson_tuple_complete
mutate "E1 an absent list keyword written as an empty array ({\"anyOf\":[]})" JsonSchema2020/Emit.lean \
  '  | [] => none
  | v :: vs => some (.arr (v :: vs))' \
  '  | [] => some (.arr [])
  | v :: vs => some (.arr (v :: vs))' breaks:schemaArray_ne_nil
mutate "E2 false written as its members ({\"not\":{}})" JsonSchema2020/Emit.lean \
  '    if schema.isNothing then .bool false else' \
  '    if false then .bool false else' breaks:toValueCore_isNothing
# The keywords added after the first release (2026-11-16): Validation §6.2,
# §6.5, and Appendix A's `definitions`.
mutate "K1 multipleOf read but not enforced" JsonSchema2020/Validate.lean \
  '  | some d => if isMultipleOf n d then .ok () else .error (.notMultipleOf n d)' \
  '  | some _ => .ok ()' breaks:validateNumber_ok_iff
mutate "K2 an exclusive bound compared inclusively (the bound itself admitted)" JsonSchema2020/Validate.lean \
  '  if lo.all (decimalLt · n) && hi.all (decimalLt n ·) then .ok ()' \
  '  if lo.all (fun l => !decimalLt n l) && hi.all (fun h => !decimalLt h n) then .ok ()' breaks:validateNumber_ok_iff
mutate "K3 a dependentRequired dependency skipped" JsonSchema2020/Validate.lean \
  '      | some f => .error (.dependentRequiredMissing dep f)' \
  '      | some _ => checkDependentRequired ms rest' breaks:checkDependentRequired_ok_iff
mutate "K4 minProperties/maxProperties read but not enforced" JsonSchema2020/Validate.lean \
  '  if !countWithin ms.length schema.minProperties schema.maxProperties then' \
  '  if false then' breaks:validateJson_object_counts_complete
mutate "K5 multipleOf enforced but not published" JsonSchema2020/Emit.lean \
  '  | .multipleOf => schema.multipleOf.map .num' \
  '  | .multipleOf => none' breaks:assemble_emit
mutate "K6 #/definitions/x looked up among \$defs (one container for two)" JsonSchema2020/Read.lean \
  '          else if d = Keyword.definitions.name then .ok (.definitions, name)' \
  '          else if d = Keyword.definitions.name then .ok (.defs, name)' breaks:refDefinition_local
mutate "K7 an unreferenced definitions entry not read (its pattern passes)" JsonSchema2020/Read.lean \
  '    readAllDefs b.maxDepth defs defs' \
  '    readAllDefs b.maxDepth defs ds' breaks:ofValueWith_refuses_unimplemented
mutate "K8 contentSchema's value not checked to be a schema" JsonSchema2020/Read.lean \
  '  | (.contentSchema, .obj _) | (.contentSchema, .bool _) => .ok ()' \
  '  | (.contentSchema, _) => .ok ()' suite:jsonschematest
# The 2020-12-shaped type (2026-11-17): allOf, not, if/then/else, instance equality.
mutate "N1 not ignored" JsonSchema2020/Validate.lean \
  '    | .ok () => .error (if n.isEmpty then .falseSchema else .notMatched)' \
  '    | .ok () => .ok ()' breaks:validateNot_ok_iff
mutate "N2 allOf stops at its first alternative" JsonSchema2020/Validate.lean \
  '      | .ok () => validateAllOf rest json (idx + 1)' \
  '      | .ok () => .ok ()' breaks:validateAllOf_ok_iff
mutate "N3 then not applied when if matches" JsonSchema2020/Validate.lean \
  '        | .error e => .error (.thenInvalid e)' \
  '        | .error _ => .ok ()' breaks:validateIf_ok_iff
mutate "N4 numbers compared as written (1.0 is not 1), not by value (Core §4.2.2)" JsonSchema2020/Validate.lean \
  '    | .num a, .num b => decimalEq a b' \
  '    | .num a, .num b => a == b' suite:jsonschematest
mutate "N5 an object enum compared member by member in order (Core §4.2.2: unordered)" JsonSchema2020/Validate.lean \
  '    | .obj ms, .obj ns => ms.length == ns.length && membersIn ms ns' \
  '    | .obj ms, .obj ns => ms.length == ns.length && membersIn ms ns && (ms.map (·.1)) == (ns.map (·.1))' suite:jsonschematest
# --- Refusal (S1, 2026-11-17): a repeated name is refused, and no
# negation turns the refusal into acceptance (JsonSchema2020/Refusal.lean).
mutate "D1 the verdict skips the refusal: two-valued again, so not(type object) accepts {a:1,a:2}" JsonSchema2020/Refusal.lean \
  '  match refusal? s v with
  | some k => .refused k' \
  '  match (none : Option String) with
  | some k => .refused k' breaks:verdict_refused_iff
mutate "D2 a refusal under not is not looked for (the operand of not is skipped)" JsonSchema2020/Refusal.lean \
  '  (match _hn : s.not with | some n => refusal? n v | none => none).or <|' \
  '  (none : Option String).or <|' breaks:refusal?_isSome_iff
mutate "D3 the not rule is dropped from the specification too (then the Spec must stop it)" JsonSchema2020/Refusal.lean \
  '  | not {s : Schema} {v : JsonValue} {n : Schema} : s.not = some n → Refused n v → Refused s v' \
  '  | not {s : Schema} {v : JsonValue} {n : Schema} : s.not = some n → Refused n v → s.not = none → Refused s v' breaks:Refused.negation
mutate "D4 enum/const do not refuse (the 2026-11-16 constrainsObjects alone): not(const {a:1}) accepts {a:1,a:1}" JsonSchema2020/Refusal.lean \
  '  (if s.enum.isSome || s.const.isSome then repeatedName? v else none).or <|' \
  '  (none : Option String).or <|' breaks:refusal?_isSome_iff
# --- Opening a published schema (`Json.Schema.opened`, JsonSchema2020/Opened.lean)
# Moved from the web framework with the operation (2026-11-19), where it was
# P4 of the framework's table: the property is now a theorem
# (`opened_open`: no closed node anywhere); over `Lean.Json` it was fuel and
# only the framework's API test caught this.
mutate "OP1 opened leaves additionalProperties as it was (the framework's P4)" JsonSchema2020/Opened.lean \
  "    additionalProperties := s.additionalProperties.map fun _ => {}" \
  "    additionalProperties := s.additionalProperties" breaks:opened_open
# --- The depth defect (2026-11-23): the emitter wrote a schema nested past the
# printer's bound as `null`, which reads back as the null value; then it wrote
# such a document at its own depth (`Rfc8259.jsonText`), a text our own reader
# refuses. `toText` is now `JsonValue.print`, declining (`none`) exactly the
# documents the reader would refuse, and its theorems below refuse both old
# implementations.
mutate "E3 toText substitutes null past the bound (the printer before 2026-11-17)" JsonSchema2020/Emit.lean \
  'def toText (schema : Schema) : Option String := JsonValue.print (toValue schema)' \
  'def toText (schema : Schema) : Option String := some (JsonValue.printD (toValue schema))' breaks:toText_ne_null
mutate "E4 toText stays total (jsonText), writing a text our own reader refuses — the defect this narrowing removes" JsonSchema2020/Emit.lean \
  'def toText (schema : Schema) : Option String := JsonValue.print (toValue schema)' \
  'def toText (schema : Schema) : Option String := some (Rfc8259.jsonText (toValue schema))' breaks:toText_parsed
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
