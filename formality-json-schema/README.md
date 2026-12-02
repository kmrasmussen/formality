# formality-json-schema

JSON Schema 2020-12 for Lean 4, with a verified validator and a proof that
derived encoders write only what their published schemas admit.

## What it is

A JSON Schema as a Lean value, `Json.Schema`, over formality-rfc8259's JSON
value `Rfc8259.JsonValue`, and around it:

* **the schema type**, in 2020-12's shape: one field per keyword, `type` a
  set of instance types, every keyword applied independently — `allOf`,
  `anyOf`, `oneOf`, `not` and `if`/`then`/`else` beside anything. A list
  keyword's `[]` is the keyword absent, so an empty `anyOf`, `oneOf`, `allOf`
  or `prefixItems`, which 2020-12 forbids, has no inhabitant;
* **the validator**, `Json.Schema.verdict : Schema → JsonValue → Verdict` —
  **valid, invalid, or refused** — and `Json.Schema.validate`, the same read
  as an `Except ValidationError Unit`: total (well-founded, not `partial`),
  and **deciding exactly the specification**: `validate_ok_iff : validate s v
  = .ok () ↔ ¬ Refused s v ∧ Valid s v`. `Json.Schema.Valid` transcribes
  2020-12's keyword definitions, one conjunct per keyword (decided by the
  two-valued core, `validateJson_ok_iff`); `Json.Schema.Refused` says when an
  instance object that names a member twice is refused — and it is refused,
  never judged, so no `not` can turn the refusal into acceptance (below,
  "Repeated member names");
* **the emitter**, `Json.Schema.toValue` / `toText`, which writes a schema as a
  2020-12 document (definitions hoisted to `$defs`, references as
  `#/$defs/<name>`). `toText` is an `Option String`: `none` exactly when the
  document nests past our JSON reader's bound, so a caller cannot hold a
  schema text that reader refuses — what it writes parses back to the document
  (`toText_parsed`);
* **conformance**: `Json.Schema.Conforms α` says every value formality-json's
  `Json.Encode α` writes validates against the type's published schema
  (`Json.Schema.HasSchema α`). It is proved for every base type and, by a
  generated proof, for every derived type;
* **a deriving handler**, `deriving Json.Schema.HasSchema, Json.Schema.Conforms`,
  that takes field names and wire shapes from formality-json's handler, so the
  codec, its proof and the schema cannot drift apart. `@[open_world]` on a
  type publishes `additionalProperties: true`; otherwise derived objects are
  closed;
* **the reader**, `Json.Schema.ofValue : JsonValue → Except SchemaError Schema`,
  which turns a *received* schema document (for example a tool's input schema
  sent by a Model Context Protocol server) into a `Json.Schema`, refusing other
  dialects and every 2020-12 keyword the validator does not implement, and
  reading a name 2020-12 does not define as an annotation.

The modules are `JsonSchema2020.*` (the dialect they implement); the Lean
namespace is `Json.Schema`, beside formality-json's `Json.Encode`.

**One rule shapes the reader: a document is read only if all of it will be
enforced.** A member of a schema object that is not a keyword this package
implements is one of two things, and the reader treats them oppositely:

* **A keyword JSON Schema 2020-12 defines and this package does not implement**
  (`"pattern"`, `"uniqueItems"`, `"contains"`, `"$dynamicRef"`, …) is
  **refused**, with a named error, at every schema position of the document
  and its `$defs`. We know what it means and cannot honour it, and ignoring it
  is the attack: `{"type":"string","pattern":"^[a-z]+$"}`, read by ignoring
  `pattern`, validates every string, and a received schema is the sender's to
  write. 2020-12 §6.5 says an implementation SHOULD treat a keyword it does
  not support as an annotation; for these keywords this is a declared
  strengthening, and it refuses some conforming documents, visibly.
* **A name no 2020-12 vocabulary defines** (`x-vendor`, an extension a tool
  adds) is **an annotation**, as §6.5 recommends: it asserts nothing in any
  2020-12 validator, so the document reads exactly as it would without it
  (`ofValueWith_unknown_annotation`). One consequence to know: a misspelt
  keyword (`"maxlength"` for `"maxLength"`) is such a name, and is read as
  asserting nothing — as every 2020-12 validator reads it. `Json.Schema.nearMisses`
  lists every name that differs from a keyword only in case or surrounding
  whitespace, located, for a client to log: a warning, never a refusal.

The pure annotations of 2020-12 (`title`, `description`, `examples`,
`default`, `$comment`, `deprecated`, `readOnly`, `writeOnly`; `format`,
which 2020-12 §7.2.1 makes an annotation by default; and the content
vocabulary, `contentEncoding`, `contentMediaType`, `contentSchema`, which
"do not function as validation assertions") are read, and their values
type-checked.

**Repeated member names are refused**, as in formality-json: an object that
names a member twice does not validate, against any object schema. A validator
that collapsed repeats first (last-wins) would bless a document that a
first-wins reader reads differently.

**Requirements.** Lean `v4.35.0`, formality-rfc8259, formality-rfc6901,
formality-json, and
formality-core (for `#lean_free_at_runtime` and, in the suite, `Check` and
`Formality.Spec`).

**No `Lean*` module at run time.** Every run-time module carries
`#lean_free_at_runtime`, a compile-time check from formality-core, and the
census root `JsonSchema2020.All` runs `#forbid_runtime_imports` over the
library and the handler. The handler's `Lean.Elab` imports are `meta`, and
`JsonSchema2020.Attr` (which registers `@[open_world]`) is imported only
`meta`. The test executable (`lake exe jsonschematest`), which links the validator, the
emitter, the reader and derived schemas, does not link Lean's compiler
library: its emitted C calls `lean_initialize_runtime_module()` and never
`lean_initialize()` (3.4 MB, measured).

## Guarantees

All proofs are free of `sorry` and `native_decide`.

| guarantee | theorem / Spec | file |
|---|---|---|
| **The validator decides exactly 2020-12's keyword definitions**, for every schema and every value, on what it does not refuse: `validate s v = .ok () ↔ ¬ Refused s v ∧ Valid s v`; the two-valued core `validateJson s v = .ok () ↔ Valid s v` | `Json.Schema.validate_ok_iff`, `Json.Schema.verdict_valid_iff`, `Json.Schema.validateJson_ok_iff`; `Json.Schema.Valid` | `JsonSchema2020/Refusal.lean`, `JsonSchema2020/Semantics.lean` |
| **An instance that repeats a member name where a subschema constrains it is refused — three outcomes, and no negation turns a refusal into acceptance** (finding S1: `{"not":{"type":"object"}}` once accepted `{"a":1,"a":2}`) | `Json.Schema.verdict_refused_iff`, `Json.Schema.refusal?_isSome_iff`, `Json.Schema.Refused.negation`, `Json.Schema.verdict_negation`; `JsonSchemaTest.refusedNegationSpec` (counter: the two-valued validator) | `JsonSchema2020/Refusal.lean`, `test/JsonSchemaEvaluated.lean` |
| Only an instance that repeats a name somewhere is ever refused; on any other, `validate` is `validateJson` | `Json.Schema.Refused.repeatsName`, `Json.Schema.validate_of_unique` | `JsonSchema2020/Refusal.lean` |
| Every value a type's encoder writes validates against the type's published schema (proved for every base instance; generated for every derived type) | `Json.Schema.Conforms` (class, field `valid`) | `JsonSchema2020/Conforms.lean` |
| Members that fit validate as an object: the rule every derived structure's conformance proof concludes with | `Json.Schema.Fits.validate`, `Json.Schema.validateJson_obj_object` | `JsonSchema2020/Bridge.lean` |
| An object that validates against a schema constraining objects names each member once (`{}`, `true`, accepts every value, Core §4.3.2; a repeated name's meaning is undefined, Core §4.2.1, and refused rather than read one way) | `Json.Schema.validateJson_object_nodup` | `JsonSchema2020/Completeness.lean` |
| Every `required` name is a member of an object that validates | `Json.Schema.validateJson_object_required` | `JsonSchema2020/Completeness.lean` |
| A closed object that validates names no member its `properties` does not | `Json.Schema.validateJson_object_closed` | `JsonSchema2020/Completeness.lean` |
| `integer` validates only numbers whose value is an integer, within range (`1.0` yes, `1.5` no) | `Json.Schema.validateJson_integer_complete` | `JsonSchema2020/Completeness.lean` |
| A `oneOf` schema validates a value if and only if exactly one alternative does | `Json.Schema.validateJson_oneOf_iff` | `JsonSchema2020/Completeness.lean` |
| `minLength`/`maxLength` and `minItems`/`maxItems` are enforced, not only published | `Json.Schema.validateJson_string_length_complete`, `Json.Schema.validateJson_array_count_complete` | `JsonSchema2020/Completeness.lean` |
| The numeric keywords, both directions: inclusive and exclusive bounds and `multipleOf` (exact divisibility, no rounding) | `Json.Schema.validateNumber_ok_iff` (`JsonSchema2020/Semantics.lean`), `Json.Schema.isMultipleOf_iff`, `Json.Schema.validateJson_number_keywords_complete` | `JsonSchema2020/Completeness.lean` |
| `minProperties`/`maxProperties` and `dependentRequired` are enforced; `dependentRequired` both directions | `Json.Schema.validateJson_object_counts_complete`, `Json.Schema.checkDependentRequired_ok_iff` (`JsonSchema2020/Semantics.lean`) | `JsonSchema2020/Completeness.lean` |
| `enum` and `const` compare by instance equality (Core §4.2.2): `1.0` equals `1`, objects regardless of member order | `Json.Schema.jsonEq` (the definition `Valid` is stated through) | `JsonSchema2020/Validate.lean` |
| The reader reads back what the emitter writes, for every canonical schema within the bounds | `Json.Schema.ofValueWith_toValue` | `JsonSchema2020/ReadTheory.lean` |
| A keyword 2020-12 defines and this package does not implement, at any schema position of a document (root, subschemas, every `$defs` entry, referenced or not), refuses the document | `Json.Schema.ofValueWith_refuses_unimplemented` | `JsonSchema2020/ReadTheory.lean` |
| A name no 2020-12 vocabulary defines is an annotation: the document, or any schema object read, reads as it does without it (2020-12 §6.5) | `Json.Schema.ofValueWith_unknown_annotation`, `Json.Schema.read_unknown_annotation` | `JsonSchema2020/ReadTheory.lean` |
| `prefixItems` checks each item against the schema at its position and constrains no length: an array shorter than the prefix, `[]` included, validates (2020-12 §10.3.1.1) | `Json.Schema.validatePrefixItems_ok_iff`, `Json.Schema.validateJson_prefixItems_empty` | `JsonSchema2020/Soundness.lean` |
| A tuple (`α × β`) states its arity: what validates against it is an array of exactly its length, each item valid at its position | `Json.Schema.validateJson_tuple_complete` | `JsonSchema2020/Completeness.lean` |
| An opened schema refuses an unmodelled member at no node, at any depth (what a server publishes for what it writes, so an added member breaks no client that cached the schema; not claimed under `not`, where opening refuses more) | `Json.Schema.opened_open` | `JsonSchema2020/Opened.lean` |
| `false` (`Schema.nothing`, `{"not": {}}`) admits nothing | `Json.Schema.validateJson_nothing` | `JsonSchema2020/Soundness.lean` |
| An empty `anyOf`, `oneOf`, `allOf` or `prefixItems` has no inhabitant (`[]` is the keyword absent), and every one the emitter writes, at every schema position of the document, is a non-empty array (2020-12 §10.2.1, §10.3.1.1) | `Json.Schema.toValue_schemaArrays_nonempty` | `JsonSchema2020/ReadTheory.lean` |
| A `$schema` naming another dialect is refused as such | `Json.Schema.ofValueWith_refuses_dialect` | `JsonSchema2020/ReadTheory.lean` |
| A `$ref` that is not a fragment is refused as remote (never fetched); every definition name the emitter writes reads back as itself | `Json.Schema.refDefinition_remote`, `Json.Schema.refDefinition_refTarget` | `JsonSchema2020/ReadTheory.lean` |
| The unique-names property has teeth: it refutes, in the kernel, a pipeline that collapses repeats last-wins before validating | `JsonSchemaTest.uniqueNamesSpec` (a `Formality.Spec`) | `test/JsonSchemaTest.lean` |
| The closed-world property refutes a validator that opens every object | `JsonSchemaTest.closedWorldSpec` (a `Formality.Spec`) | `test/JsonSchemaTest.lean` |
| The exactly-one property refutes `oneOf` validated as any-of | `JsonSchemaTest.exactlyOneSpec` (a `Formality.Spec`) | `test/JsonSchemaTest.lean` |
| The refusal of unimplemented keywords refutes the reader that drops every name it does not implement | `JsonSchemaTest.unimplementedKeywordSpec` (a `Formality.Spec`) | `test/JsonSchemaEvaluated.lean` |
| Reading unknown names as annotations refutes the reader that refused them (this package's until 2026-11) | `JsonSchemaTest.unknownAnnotationSpec` (a `Formality.Spec`) | `test/JsonSchemaEvaluated.lean` |

`validateJson_ok_iff` is the theorem the others are corollaries of. The
soundness lemmas (what makes a value validate against each constructor:
`validateJson_object_correct`, `validateJson_anyOf_correct`,
`validateJson_integer_range`, …, `JsonSchema2020/Soundness.lean`) are the
form the deriving handler applies; the completeness theorems
(`JsonSchema2020/Completeness.lean`) read a keyword off a success, for every
schema — no longer only for one `kind`. All are stated over `validateJson`,
of which `validate` is the public name.
The suite applies the round trip to derived schemas, closing its
`canonical` side condition by `decide`: `point_roundTrip`, `color_roundTrip`,
`account_roundTrip`, `chat_roundTrip`, `box_roundTrip`, `pair_roundTrip`
(a tuple, its `items: false` included), `nothing_roundTrip` (`false`),
`keywords_roundTrip` and `objectKeywords_roundTrip` (the keywords added
for 2020-12 conformance), and
`oneOf_roundTrip` for a hand-built `oneOf`.

## Axioms

`#print axioms`, run (Lean v4.35.0) from a plain file importing JsonSchema2020.All — first on the exported tree of the first release, again on 2026-11-16 with the fixes to `prefixItems`, `false` and unknown keywords:

```
'Json.Schema.validateJson_object_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.validateJson_oneOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.Fits.validate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.ofValueWith_toValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.ofValueWith_refuses_unimplemented' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.ofValueWith_unknown_annotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.refDefinition_refTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.validatePrefixItems_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.validateJson_tuple_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Schema.toValue_schemaArrays_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; nothing here rests on `sorryAx`, on an axiom `native_decide` adds (Lean 4.35 adds one per use, named `<theorem>._native.native_decide.ax_…`) or on an axiom of the package's own.

**Trust surface.** The package declares no `axiom`, no `@[extern]` and no
`partial` definition; the validator, the emitter and the reader are
structurally or well-foundedly recursive. It has exactly one opaque constant:
`Json.Schema.openWorldExt`, the environment extension that `@[open_world]`
registers. An `initialize` declaration is opaque by construction. It is used
only at compile time, by the deriving handler (every importer of
`JsonSchema2020.Attr` imports it `meta`), and no theorem depends on it.

## What is exposed, and why

Lean's module system hides a definition's body from importing modules unless
it is `@[expose]`d. Here a body is exposed only when it **is** the
specification a client is entitled to compute with, never because some client
happened to evaluate it; each exposure says why at its site. By kind:

* **2020-12's own spellings** (`Json.Schema.InstanceType.name`,
  `Json.Schema.Keyword.name`, `Json.Schema.dialect2020`): the standard's
  normative names, through which a client writes a keyword instead of a
  string literal.
* **The schema value** (the constructors `Json.Schema.object`,
  `Json.Schema.string`, `Json.Schema.anyOfSchemas`, …): record
  literals of `Json.Schema`. A constructor computes nothing; hiding it
  would hide the value a server publishes.
* **A published schema** (every `Json.Schema.HasSchema` and `Json.Schema.Field`
  instance, `Json.Schema.requiredOf`, `Json.Schema.integerBetween`): the
  schema a type publishes is the interface itself, and a client states facts
  about it by unfolding — `(schemaOf Point).required = ["x", "y"]` by `rfl`.
  The `Json.Schema.Conforms` instances are proofs and stay hidden.
* **Specifications stated through a definition** (`Json.Schema.Fits.opt`,
  `Json.Schema.accepts`, `Json.Schema.canonical` and its parts,
  `Json.Schema.fold`): a predicate's body is its meaning;
  `Json.Schema.canonical`, the round trip's hypothesis, is discharged by
  `decide` on a client's own schema. It says "names distinct" as
  `List.Nodup`, the specification, so deciding it needs no hidden body.
* **A public name for a hidden procedure** (`Json.Schema.validate`, which is
  `Json.Schema.validateJson`; `Json.Schema.ofValue`, which is
  `Json.Schema.ofValueWith` at the default bounds): every theorem about the
  procedure then speaks about the entry point a client calls.

Hidden, and reached through theorems only: the validator
(`Json.Schema.validateJson` and its helpers), the emitter, the reader, the reference bookkeeping, the keyword tables. Their
*names* can appear in the soundness theorems' hypotheses
(`validateJson_object_correct` takes `checkRequired req ms = .ok ()`), and
the lemmas (`checkRequired_of_mem`, `validateAdditional_of_known`,
`validateProps_of_valid`, `validateArrayItems_of_forall`) discharge those
hypotheses from plain facts, so a client never unfolds a helper.

Inside the package a module reasons about a sibling's bodies through
`import all`, with the reason at the import. The suite is two files on
purpose: `test/JsonSchemaEvaluated.lean` evaluates the reader in the kernel,
which needs its body, so it is a plain (non-`module`) file that sees every
body; `test/JsonSchemaTest.lean` is a module with no `import all`, so every
`deriving Json.Schema.HasSchema, Json.Schema.Conforms` in it is elaborated
against the exposed surface alone — the witness that a derived conformance
proof needs no hidden body.

## The honest wall

What is not proved, what is only tested, and what is trusted.

* **Refusal is fail-closed, not exact.** `Refused` refuses wherever a
  subschema that applies at a location constrains a repeated-name object
  there — including a branch that could not change the outcome
  (`{"anyOf":[{"type":"object"},true]}` is refused, though every reading of
  the instance is valid) and both `then` and `else` whatever `if` says. The
  exact rule ("refuse only when the verdict depends on the reading") is a
  supervaluation over readings, exponential in general; the static rule is
  stated, decidable, and never accepts what a reading would reject. That last
  sentence is not itself a theorem yet: the theorem would say that an
  accepted instance is `Valid` under every reading of its repeated names
  (first-wins, last-wins, any), which needs a reading relation on
  `JsonValue`; `verdict_valid_iff` with `Refused.repeatsName` is what is
  proved.
* **`Conforms` is about the two-valued core.** It says an encoder's output
  satisfies `validateJson`; `validate` agrees on every value that repeats no
  name (`validate_of_unique`), which an encoder's output is not proved to be
  in general.

* **A subset of 2020-12.** The validator implements the keywords in the
  dialect table below, and the reader refuses the rest of 2020-12's by name
  (a name 2020-12 does not define is read as an annotation, above):
  `"pattern"`, `"patternProperties"`,
  `"propertyNames"`, `"dependentSchemas"`, `"unevaluatedProperties"`,
  `"unevaluatedItems"`, `"contains"` and its bounds, `"uniqueItems"`,
  `"$id"`, `"$anchor"`, `"$dynamicRef"`, `"$dynamicAnchor"`, `"$vocabulary"`,
  and three names the 2020-12 dialect meta-schema still lists from earlier
  drafts (`"dependencies"`, `"$recursiveAnchor"`, `"$recursiveRef"`;
  `Json.Schema.unimplemented2020` says why). Many real
  schemas use `"pattern"`; such a schema is refused. Refusal is the safe direction, not support. `"pattern"` waits on a
  verified ECMA-262 regular-expression engine, a package of its own.
* **`Valid` is a transcription, checked by reading.** `validateJson_ok_iff`
  proves the validator decides `Valid`; that `Valid` says what the
  specification says is the reading of one conjunct per keyword against its
  definition (`JsonSchema2020.Semantics`), with its primitives —
  `typeMatches`, `jsonEq`, `decimalLt`, `isMultipleOf` — definitions, not
  theorems (`decimalLt` against the rationals, `jsonEq` against §4.2.2, are
  not proved). There is also no theorem that what validates against
  `ofValue doc` is what 2020-12 says validates against `doc`: the reader now
  maps every keyword to its own field, so the statement is close to the
  round trip, but the document's meaning is not a Lean value here, and the
  unknown-keyword strengthening stays a refinement *by construction*.
* **`$ref`: local `#/$defs/<name>` only, inlined, not recursive.** The reader
  resolves such a reference inside the document and inlines it, so the result
  is a finite tree. A remote reference is refused
  (`SchemaError.Reason.remoteRef`) and never fetched; any other pointer is
  `SchemaError.Reason.unsupportedRef`; a missing definition is
  `SchemaError.Reason.unresolvedRef`, never `{}`; a reference to a definition
  already being expanded on the same path is
  `SchemaError.Reason.recursiveRef`, since a recursive schema has no
  finite inlining; a `$ref` beside another keyword is refused (2020-12
  applies both; inlining it under an `allOf` would do so, and is not built). The bounds
  (`Bounds`: `Bounds.maxDepth` 64, which is also the reader's termination measure;
  `Bounds.maxRefs` 1000 expansions in the whole document) refuse a hostile document
  such as 21 definitions each referring twice to the next (2^20 nodes). The
  recursive-reference and budget refusals are checked by the suite, not by a
  theorem.
* **Recursive types get no derived schema.** formality-json derives their
  codecs; this handler refuses them with a message. Their schema needs `$ref`
  at recursive positions and their `Conforms` a well-founded induction, and the
  validator treats a reference position in a hand-built `Json.Schema` as `{}`
  (it does not follow it), so a hand-built recursive schema validates less
  than it publishes. Following references needs fuel or a measure on the
  definitions: a design not yet done.
* **Only one direction is stated.** `Conforms`: everything the encoder writes
  validates. Not stated: everything that validates, the decoder reads. The
  schema is more liberal than the decoder in a known place: `UInt64`'s schema
  is any string (there is no `pattern`). For a request, the decoder still
  refuses; only the layer reporting it differs. (`α × β` was another until
  2026-11: its schema published `prefixItems` alone, which constrains no
  length; it now states its arity, `validateJson_tuple_complete`.)
* **`Option` fields publish `anyOf [α, null]`.** Right for a reader (the
  decoder reads `null` as absent), more liberal than the writer (the member
  codec never writes `null`). In a response schema this reads as a nullable
  field. `Option α` under `Option` publishes the same ambiguity formality-json's
  codec has (`NeverNull`), rather than resolving it.
* **The other round trip is not stated.** `ofValueWith_toValue` covers
  `ofValue ∘ toValue` on canonical schemas (no `refName`, no name twice where
  the reader refuses one). `toValue ∘ ofValue` is true of every form examined,
  and not stated.
* **The emitted text is pinned by the suite, not by a theorem.** The emitter is
  well-founded, so the kernel does not evaluate it; the exact
  documents for a structure, an open structure, a mixed inductive and a
  hoisted definition are checked compiled.
* **`Field.required` trusts its instance's law.** A hand-written member codec
  that may omit a member must say `required := false`; the conformance law
  refuses the instance otherwise.
* **`format` asserts nothing.** It is read as an annotation (its value checked
  to be a string), as 2020-12 §7.2.1 requires by default. Asserting the
  formats the stack can parse (RFC 3339 date-times, RFC 3986 URIs) behind an
  opt-in is not built.
* **Error locations and messages are tested, not proved**: the index of an
  item after `prefixItems`, a decimal bound compared across scales, and every
  refusal's message are checked by the suite.

## Standards

* **JSON Schema 2020-12** (https://json-schema.org/draft/2020-12): the subset
  below, Core and Validation. Everything emitted is 2020-12 without a
  `$schema` keyword, the default dialect where none is declared (as the Model
  Context Protocol specifies for tool schemas). A received document's
  `$schema`, if present, must be `https://json-schema.org/draft/2020-12/schema`,
  at the root only.
* **RFC 8259** (https://www.rfc-editor.org/rfc/rfc8259), through
  formality-rfc8259's value: the validator works on that value, with exact
  decimals, and refuses repeated member names (the strengthening formality-json
  declares, after RFC 7493 §2.3).
* **RFC 6901, JSON Pointer** (https://www.rfc-editor.org/rfc/rfc6901). A `$ref`
  is the pointer `/$defs/<name>` in its URI fragment form (§6): the name
  escaped as a token (`~0`, `~1`), then percent-encoded where RFC 3986's
  `Rfc3986.Grammar.fragment` rule requires. Both directions are
  formality-rfc6901's (`Rfc6901.Pointer.toFragment` when emitting,
  `Rfc6901.Pointer.ofFragment` when reading), and `refDefinition_refTarget` proves every name round-trips. A
  `SchemaError`'s location is an RFC 6901 path. Against RFC 6901's
  requirements this package is an *application* of JSON Pointer: §5 (a pointer in a
  JSON string is escaped as a JSON string) is proved for the one pointer the
  stack writes into a document, the `$ref`; §6's fragment form is proved in
  formality-rfc6901; §7 ("an application SHOULD specify the impact and handling of
  each type of error") is graded *residue*, because the handling is a stated,
  proved refusal (`refDefinition_remote`, `refDefinition_local`, the
  `SchemaError.Reason.unsupportedRef` and `SchemaError.Reason.unresolvedRef`
  errors) but "specify" is met by
  documentation. The `$ref` reader resolves by lookup in `$defs`, not by
  general pointer evaluation.

### The dialect: what is validated and what is read

Every keyword is validated independently of the others (Core §7.1), and read
into its own field.

| 2020-12 keyword | validated | read | notes |
|---|---|---|---|
| `type` | yes, a set of types (`integer`: a number with a zero fractional part) | one name, or an array of distinct names | |
| `enum`, `const` | yes, instance equality (Core §4.2.2: `1.0` is `1`, members in any order) | any values | |
| `properties` | yes | yes, each name once | in order |
| `additionalProperties` | yes, a schema | a schema (`true`/`false` included); absent, every member allowed | derived types: `false`, or `true` under `@[open_world]` |
| `required` | yes | distinct names | |
| `items` | yes | a schema | |
| `prefixItems` | yes, each item that exists; no length constraint (§10.3.1.1) | non-empty | a tuple states its arity with `minItems`/`maxItems` and `items: false` |
| `allOf`, `anyOf` | yes | non-empty | an empty one has no inhabitant |
| `oneOf` | yes, exactly one (`validateJson_oneOf_iff`) | non-empty | nothing derives it |
| `not` | yes | a schema | `false` is `{"not": {}}` |
| `if`, `then`, `else` | yes (`then`/`else` without `if` assert nothing) | schemas | |
| `minimum`, `maximum` | yes, exact decimals | yes | inclusive |
| `minLength`, `maxLength` | yes | yes; `2.0` is a count | Unicode scalar values |
| `minItems`, `maxItems` | yes | yes | |
| `multipleOf` | yes, exactly (`0.3` is a multiple of `0.1`) | a number above 0 | `isMultipleOf_iff` |
| `exclusiveMinimum`, `exclusiveMaximum` | yes, exact decimals | yes | strict |
| `minProperties`, `maxProperties` | yes | yes | members, each named once |
| `dependentRequired` | yes | an object of arrays of distinct names | `checkDependentRequired_ok_iff` |
| `$ref` | emitted as `#/$defs/<name>` | `#/$defs/<name>` inlined; see The honest wall | |
| `$defs` | emitted at the root | root only; every definition read, referenced or not | |
| `definitions` | not emitted | as `$defs` (Validation Appendix A), a container of its own: `#/definitions/<name>` | |
| `$schema` | not emitted | root only; anything but 2020-12 refused first | |
| `true` / `false` schemas | `false` emitted for `Schema.nothing`; `true` for `{}` under `items` and `additionalProperties` | `{}` / `Schema.nothing` | |
| `title`, `description`, `examples`, `default`, `$comment`, `deprecated`, `readOnly`, `writeOnly`, `format`, `contentEncoding`, `contentMediaType`, `contentSchema` | annotations | accepted, value type checked, assert nothing | 2020-12 §7.2.1, §8.3, §9; Validation §8 |
| every other 2020-12 keyword, and `"dependencies"`, `"$recursiveAnchor"`, `"$recursiveRef"` | no | refused, "not implemented" | `Json.Schema.unimplemented2020` |
| anything else (`"x-vendor"`, ...) | no | an annotation: read past, asserting nothing | 2020-12 §6.5 |

## Provenance and licence

This package is a port of **lean4-json-schema by Predictable Machines**
(https://github.com/predictable-machines/lean4-json-schema), taken from the
fork https://github.com/kmrasmussen/lean4-json-schema (branch `lean-modules`,
revision `ec0f2f82`). Thank you to the Predictable Machines authors: the
validator's shape, its termination argument, the split into soundness and
completeness, and the idea of a bridge from encoders to schemas are theirs.

**Licence.** The package is licensed under Apache-2.0, with MIT-licensed
portions. lean4-json-schema is distributed under the MIT licence; its original
copyright notice ("Copyright (c) 2026 Predictable Machines") and MIT permission
notice are kept, unchanged, in `LICENSE-MIT`. The ported files carry
the SPDX licence expression `Apache-2.0 AND MIT` and a header naming the upstream
file each came from. The modifications are licensed under Apache-2.0.

### What was ported, from where

| here | upstream (lean4-json-schema) | |
|---|---|---|
| `JsonSchema2020/Keywords.lean` | `JsonSchema/Schema.lean` | moved from `Lean.Json` onto `JsonValue` |
| `JsonSchema2020/Validate.lean` | `JsonSchema/Validation.lean` | moved from `Lean.Json` onto `JsonValue` |
| `JsonSchema2020/Emit.lean` | `JsonSchema/Schema.lean` (the serializer) and `JsonSchema/Correctness/Serialization.lean` | emits `JsonValue` |
| `JsonSchema2020/Soundness.lean` | `JsonSchema/Correctness/Soundness.lean` | restated over `JsonValue` |
| `JsonSchema2020/Completeness.lean` | `JsonSchema/Correctness/Completeness.lean` | restated over `JsonValue` |
| `JsonSchema2020/Bridge.lean` | `JsonSchema/Correctness/Bridge.lean` | restated over `JsonValue` |
| `JsonSchema2020/Conforms.lean` | `JsonSchema.HasJSONSchema` and `JsonSchema.ValidatesAgainstSchema` (`JsonSchema/Correctness/ValidatesAgainstSchema.lean`) | restated against formality-json's `Encode` rather than `Lean.ToJson`; the member level (`Field`, `ConformsField`, `Fits.field`) is new |
| `JsonSchema2020/Derive.lean` | `JsonSchema/Derive/Schema.lean` (schema half) and `JsonSchema/Derive/SchemaValid.lean` (proof half) | rewritten for formality-json's wire form and proof rules |

New in this package, not ported: `JsonSchema2020/Vocabulary.lean`,
`Read.lean`, `ReadTheory.lean`, `Attr.lean`, `All.lean`, the test suite and
the mutation table.

### Every change

Each is a place where the upstream types said one thing and its run time, or
its published document, another.

| # | change | upstream | here | pinned by |
|---|---|---|---|---|
| P1 | the value | `Lean.Json` (a `TreeMap`; `import Lean` at run time) | formality-rfc8259's `JsonValue` (member lists, exact `Decimal`) | `#lean_free_at_runtime` per module; `#forbid_runtime_imports` in `JsonSchema2020.All` |
| P2 | repeated member names | invisible: `Lean.Json.parse` collapsed them last-wins before validation | refused (`duplicateName`), before any member is read | `validateJson_object_parts` / `validateJson_object_nodup`; `uniqueNamesSpec` |
| P3 | `integer` | any number (`1.5` validated as a `Nat`) | an integer *value* (`1.0` yes, `1.5` no), by formality-json's `integral?` | `validateJson_integer_complete` |
| P4 | `oneOf` and `anyOf` | validated any-of, *published* `oneOf` (2020-12: exactly one) | the keyword says what is enforced: derived unions publish `anyOf`; `oneOf` is validated as exactly-one | `Keyword.names_nodup`; suite (emitted text) |
| P5 | `additionalProperties` | always `false`; a framework opened a type with a marker in `description` and rewrote the emitted JSON | a field of the schema, validated and published | `validateJson_object_closed`; `closedWorldSpec` |
| P6 | open objects | (in the Formality web framework's use) open objects dropped `properties` for validation, so a modelled member of the wrong type passed | an open object still validates its modelled members | suite |
| P7 | `Option` fields | required (every field was) | not required: the member codec's class value (`Field.required`) | `option_not_required`, `point_required` |
| P8 | `Nat` | `{"type":"integer"}`, as `Int` | `minimum: 0` | `nat_minimum` |
| P9 | an item after `prefixItems` | its error indexed from 0 | indexed from the prefix's end | suite |
| P10 | `prefixItems` and arity | an array shorter than `prefixItems` refused, as `typeMismatch` (its own comment called it a stopgap); this package kept the rule, as "too few items", until 2026-11 | `prefixItems` constrains no length (2020-12 §10.3.1.1); a tuple states its arity (`minItems`, `maxItems`, `items: false`) | `validatePrefixItems_ok_iff`, `validateJson_tuple_complete` |
| P11 | the bridge | seven lemmas about `TreeMap` internals, one naming an internal Std API "that may break" | lemmas about a list; the `Fits` rules | |
| P12 | the derived proof | `native_decide` for enums; `simp_all` scripts | `decide` on strings; the `Fits` rules, proved once | no `native_decide` in the package |
| P13 | the handlers | `public import Lean` at run time | `meta` only | `#lean_free_at_runtime` on `JsonSchema2020.Derive` |
| P14 | encoder target | `Lean.ToJson` | formality-json's `Json.Encode` (whose wire form is Lean's `ToJson` convention) | the generated proofs |

P2, P3, P4, P9 and P10 correct defects in the version ported. P2, P3 and P10
are pinned by regression theorems (each checked to fail when the old
behaviour is put back); P4's published text and P9's error index are checked
by the suite, also under mutation.

## Building and testing

```
lake build                  # the library (JsonSchema2020, JsonSchema2020.All) and jsonschematest
lake exe jsonschematest     # the compiled suite
```

`lake build` checks every proof, the `#lean_free_at_runtime` and
`#forbid_runtime_imports` checks, and the suite modules' compile-time pins:
the derived types' `HasSchema` and `Conforms` instances (generated proofs,
elaborated in `test/JsonSchemaTest.lean` against only what a client of the
library sees), the six `Formality.Spec`s, the round trips of derived
schemas, and kernel-checked reader examples
(`read_absent_additionalProperties_open`, `read_type_anyOf_both`,
`read_typeArray_enum`, `read_false_nothing`,
`read_unknown_annotation_string`, in
`test/JsonSchemaEvaluated.lean`, the one module that sees the reader's body).

`lake exe jsonschematest` runs the **compiled** validator, emitter and reader on
parsed documents: every refusal with its message (an integer fraction, a
negative `Nat`, `UInt8` 256, decimal bounds at different scales, missing,
unknown, repeated and nested members, `UInt64` as a number, open world three
ways, tags, enums, pair arity, `prefixItems` on a shorter array, item indices
before and after `prefixItems`);
the exact emitted documents (a pair's arity, `false` for an applicator of
none); `refsResolved` both ways; every derived type's
encoding validating; and the reader on received documents (foreign dialects,
unimplemented and unknown keywords, `$ref` forms including percent-encoded
ones, recursive references, the expansion budget, annotations' value types,
unknown names read as annotations, `oneOf` and `format`).

`tool/mutations.sh` (driven by formality-core's `tool/mutation-driver.sh`)
applies plausible wrong implementations one at a time (most of them the
upstream behaviour this port changed, the rest the reader's likely mistakes)
and checks that each is refused by the theorem that states the rule or, where
the property is emitted text or an error's location, by the suite. It
rebuilds the package once per mutant.

## Depending on it

`formality-json-schema` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-json-schema"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-json-schema"
```

or in a `lakefile.lean`:

```lean
require «formality-json-schema» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-json-schema"
```

It requires `formality-rfc8259`, `formality-rfc6901`, `formality-json`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 AND MIT (`LICENSE`, `NOTICE`, `LICENSE-MIT`).
