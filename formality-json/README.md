# formality-json

Typed JSON codecs for Lean 4, whose round trip is a theorem.

## What it is

`Json.Encode α` and `Json.Decode α` turn a type's values into, and out of,
formality-rfc8259's JSON value `Rfc8259.JsonValue` (objects as member
lists in document order, numbers as exact decimals). Around those two
classes the package provides:

* **the law as a class**: `Json.LawfulCodec α` says `decode (encode a) = .ok a`
  for every `a : α`; every base instance proves it;
* **base codecs** for `Bool`, `String`, `Decimal`, `Nat`, `Int`, the fixed-width
  integers, `List`, `Array`, `Option`, `α × β`, `α ⊕ β`, `JsonValue` itself and
  `Json.Raw` (a value carried exactly as received);
* **a deriving handler**, `deriving Json.Encode, Json.Decode, Json.LawfulCodec`,
  for structures and inductive types, including recursive, nested and mutual
  ones. The third clause generates the round-trip *proof*, assembled from
  lemmas proved once in this package, so a derived type is lawful by
  construction rather than by testing;
* **omitted-default members** (`@[json_omit_default]`): a field whose value
  equals the default it declares (`retries : Nat := 3`) is written as **no
  member**, and absence reads back as that default — so a data file written
  before the field existed still reads, and the canonical text omits it
  (`Json.memberOfDefault`, `Json.Reader.fieldDefault`);
* **a text layer**: `Json.encodeText : α → Option String` and
  `Json.decodeText : String → Except Json.ReadError α`, joined to
  formality-rfc8259's printer and parser and their round-trip theorem, and
  `Json.readCanonical`, which accepts only a value's one spelling
  (`Json.readCanonical_written`, `Json.readCanonical_canonical`);
* **located refusals**: a `Json.DecodeError` carries a path, rendered as an
  RFC 6901 JSON Pointer, and a reason from a closed set;
* **a transitional bridge** to Lean's `Lean.ToJson` / `Lean.FromJson`
  (`Json.LeanBridge`), for code migrating one type at a time.

The wire form follows Lean's own `deriving ToJson` convention: a structure is
an object with one member per field in field order; a constructor without
fields is its name as a string (`"red"`); a constructor with named fields is
`{"rgb": {"r": 1, "g": 2, "b": 3}}`. A `none` field is an absent member; on
decode, a member reads `none` from absence and from `null`. `UInt64` and
`Int64` are written as strings holding the number (RFC 7493 §2.2), as Lean
does. A number whose *value* is an integer (`1`, `1.0`, `1E+03`) is accepted
as an integer and a fraction is refused, which is what JSON Schema's `"integer"`
admits (Lean's `FromJson Nat` refuses `1.0`; this difference is deliberate).
Unknown members are ignored by a derived decoder, as Lean's are: closing the
world is the schema's job (formality-json-schema).

**Omitted-default members are opt-in, per field.** A field marked
`@[json_omit_default]` is written as no member when its value equals the
default its own `:=` declares, and absence reads as that default. The
canonical form therefore **omits** the member, which is the point: adding a
defaulted field to a type does not force rewriting the data files, because a
file without the member decodes to the default and re-encodes without it. Two
spellings exist (the member written out decodes too), but only one is
canonical, and `Json.readCanonical` refuses the other
(`Json.memberOfDefault_eq_nil_iff`). The comparison is `=` on the field's
type, so an opted-in field's type needs `DecidableEq`, and the derived codec
takes it for the type parameters the field's type mentions. Lean allows no
attributes on structure fields, so the attribute goes on the field's
projection, before the codec is derived:

```lean
structure Config where
  name : String
  retries : Nat := 3

attribute [json_omit_default] Config.retries

deriving instance Json.Encode, Json.Decode, Json.LawfulCodec for Config
```

A default that depends on another field (`m : Nat := n + 1`) is refused where
the attribute is applied: absence could not be read as it without the other
fields. The attribute takes no argument (the default is the field's own, not a
second copy) and is global (a type's wire form is read by every importer's
codec; `local`/`scoped` are refused). A function-typed field has no codec at
all. A *recursive* field whose default is itself recursive needs `DecidableEq`
of the recursive type, which Lean cannot derive (The honest wall).

**One strengthening is declared.** RFC 8259 §4 says object member names
"SHOULD be unique" and leaves a repeated name's meaning "unpredictable". This
package refuses it: `Json.decodeObject` refuses an object that names a member
twice before reading any member, and `Decode JsonValue` refuses a repeat
anywhere inside the value. The attack it blocks is the parser differential:
`{"role":"user","user":"u","role":"admin"}` is `"user"` to a first-wins reader
and `"admin"` to a last-wins one (JavaScript's `JSON.parse`), so two components
disagree about what was sent. I-JSON (RFC 7493 §2.3) makes uniqueness a MUST.
The cost is that a conforming peer which sends repeats is refused. The opt-out
is explicit and names its reading: `Json.decodeObjectWith .firstWins` or
`.lastWins`, or `Json.Raw` for a value carried as-is. That this only *narrows*
RFC 8259 is proved (see Guarantees).

**Requirements.** Lean `v4.35.0`, formality-rfc8259, formality-rfc6901,
formality-parse, and formality-core (for the
`#lean_free_at_runtime` check and, in the test suite, its `Check` and
`Formality.Spec`).

**No `Lean*` module at run time.** Every run-time module (`Json.Error`,
`Json.Codec`, `Json.Object`, `Json.Tagged`, `Json.Instances`,
`Json.Recursive`, `Json.Text`, `Json.Derive`) carries `#lean_free_at_runtime`,
a compile-time check from formality-core that fails the build if a `Lean*`
module enters the module's run-time closure. The deriving handler's
`Lean.Elab` imports are `meta`, and `Json.Attr` (which registers
`@[json_snake_case]`, `@[json_name]` and `@[json_omit_default]`, and imports
`Lean.EnvExtension`) is imported only `meta`,
so deriving costs an executable nothing at run time. The test executable
(`lake exe jsontest`), which links derived codecs, the parser and the printer, does not
link Lean's compiler library: its emitted C calls
`lean_initialize_runtime_module()` and never `lean_initialize()` (3.0 MB,
measured on aarch64). Three modules are outside that run-time library and are
built only through the audit root `Json.All`: `Json.All` itself,
`Json.Refinement` (a plain file, see The honest wall) and `Json.LeanBridge`,
which imports `Lean.Data.Json` at run time by design.

### Field names

`@[json_snake_case]` on a type renames every field's member name to snake
case. `@[json_name "workers/message"]` on a field's projection renames **that
one** member to the given string — for a wire key that is not a Lean
identifier, or a name no transform of the field's name produces; it wins over
the type's renaming. The member name is computed in one function, which the
codec, the generated proof and formality-json-schema's derived schema all use,
so they rename together. Two fields mapping to one member name are a compile
error, and the string is a literal: no second reading of it exists.

```lean
structure VersionAnnotations where
  workersMessage : Option String
  migrationTag : Option String

attribute [json_name "workers/message"] VersionAnnotations.workersMessage
deriving instance Json.Decode for VersionAnnotations
```

A `@[json_name]` is applied to a field's **projection** (`Config.retries`) — Lean
allows no attributes on structure fields — after the structure and before the
codec is derived (`deriving instance`, not a `deriving` clause). A constructor's
named fields are not projections, so they take their names from
`@[json_snake_case]` only.

## Guarantees

All proofs are free of `sorry` and `native_decide`.

| guarantee | theorem / Spec | file |
|---|---|---|
| Decoding what was encoded gives it back, for every value of a lawful type | `Json.LawfulCodec.decode_encode` (the class's field) | `Json/Codec.lean` |
| A derived structure decodes from its own members: the three rules a generated proof is assembled from conclude here | `Json.Agree.decodeObject` | `Json/Object.lean` |
| A derived constructor with fields decodes from its tagged object | `Json.decodeTagged_fields` | `Json/Tagged.lean` |
| The text round trip: what `encodeText` writes, `decodeText` reads back | `Json.decodeText_encodeText` | `Json/Text.lean` |
| Every object the default decoder accepts names each member once | `Json.decodeObject_ok_nodup` | `Json/Object.lean` |
| On such an object the first-wins and last-wins reading of every name agree | `Json.decodeObject_ok_unambiguous`, `Json.member?_reverse_of_nodup` | `Json/Object.lean` |
| The strengthening refines RFC 8259: a text a derived structure accepts is an RFC 8259 JSON text (formality-rfc8259's §2 grammar), its value an object with distinct names, read identically under both readings | `Json.decodeText_object_refines` | `Json/Refinement.lean` |
| Every text any decoder here accepts is an RFC 8259 JSON text | `Json.decodeText_grammatical` | `Json/Refinement.lean` |
| `Decode JsonValue` accepts no value with a repeated name anywhere, and returns it unchanged | `Json.decode_jsonValue_ok` | `Json/Instances.lean` |
| What `decodeText` decoded is at most `defaultMaxDepth` (512) deep, so the decoders' recursion on untrusted text is bounded by the parser's | `Json.decodeText_depth` | `Json/Text.lean` |
| A tagged value is a string or a one-member object: never two candidate constructors | `Json.decodeTagged_ok_shape` | `Json/Tagged.lean` |
| A `none` field is an absent member, never `"k": null` | `Json.memberOf_none` | `Json/Object.lean` |
| **The canonical form omits a defaulted member**: an omitted-default member list is empty exactly at the default | `Json.memberOfDefault_eq_nil_iff`, `Json.member?_memberOfDefault` | `Json/Object.lean` |
| An omitted-default member round-trips: absence reads the default, a present member its value | `Json.Agree.fieldDefault` | `Json/Object.lean` |
| …and the recursive (bounded) codec does the same | `Json.Rec.LawfulF.omitDefault`, `Json.Rec.EncFieldBelow.omitDefault_coherent`, `Json.Rec.FieldBelow.omitDefault_coherent` | `Json/Recursive.lean` |
| The canonical reader accepts what the writer writes, and every accepted text is the value's encoding | `Json.readCanonical_written`, `Json.readCanonical_canonical` | `Json/Text.lean` |
| An integer type refuses a fraction (the round trip cannot see a decoder that truncates) | `Json.decode_nat_fraction`, `Json.decode_nat_negative`, `Json.decode_int64_overflow` | `Json/Instances.lean` |
| A recursive type's object reader is the flat one when handed the flat codec, so recursive fields are written and refused exactly as flat ones | `Json.Rec.decodeObjectLe_coherent`, `Json.Rec.decodeTaggedLe_coherent` | `Json/Recursive.lean` |
| A refusal's location reads back as its path (RFC 6901 §3) | `Json.DecodeError.pointer_parse` | `Json/Error.lean` |
| The unique-names property has teeth: it accepts the derived decoder and refutes, in the kernel, the last-wins decoder on the escalation document above (which reads `"admin"`) | `JsonTest.uniqueNamesSpec` (a `Formality.Spec`) | `test/JsonTest.lean` |

Every base instance's `LawfulCodec` is proved in `Json/Instances.lean`, with
one deliberate exception: `JsonValue`'s decoder refuses repeated names, so its
round trip holds exactly on values without them
(`Json.decode_encode_jsonValue`), and a `LawfulCodec JsonValue` instance would
be false. `Option α` is lawful only when `Encode α` never writes `null`
(`Json.NeverNull`); `Option (Option β)` is ambiguous on the wire and has no
lawful instance, and a derived type with such a field cannot derive
`LawfulCodec` (pinned by `#guard_msgs` in the suite).

## Axioms

`#print axioms`, run on the exported tree of the first release (Lean v4.35.0) from a plain file importing Json.All:

```
'Json.decodeObject_ok_nodup' depends on axioms: [propext]
'Json.decodeText_encodeText' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.decodeText_object_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.decodeText_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Json.Rec.decodeObjectLe_coherent' depends on axioms: [propext, Quot.sound]
```

`propext`, `Classical.choice` and `Quot.sound` are Lean's three standard axioms; nothing here rests on `sorryAx`, on an axiom `native_decide` adds (Lean 4.35 adds one per use, named `<theorem>._native.native_decide.ax_…`) or on an axiom of the package's own.

**Trust surface.** The package declares no `axiom`, no `@[extern]` and no
`partial` definition; recursion is structural or well-founded throughout
(including `Json.LeanBridge.ofLean`, well-founded on `sizeOf` rather than
`partial`). It has exactly three opaque constants: `Json.snakeCaseExt`,
`Json.jsonNameExt` and `Json.omitDefaultExt`, the environment extensions that
`@[json_snake_case]`, `@[json_name]` and `@[json_omit_default]` register. An
`initialize` declaration is opaque by construction. All three are used only at
compile time, by the deriving handler (`Json.Derive` imports `Json.Attr`
`meta`), and no theorem depends on them.

## What is exposed, and why

Lean's module system hides a definition's body from importing modules unless
it is `@[expose]`d. Here a body is exposed only when it is **interface** — a
specification or a value a client is entitled to compute with — and each
exposure says why at its site. By kind:

* **Type aliases** (`Json.Reader`, `Json.Rec.RReader`): an alias must reduce
  for code in another module to typecheck against it, and a derived decoder's
  reader is written in the deriving module.
* **Wire forms and the object vocabulary** (`Json.memberOf`, `Json.encodeTag`,
  `Json.encodeTagged`, `Json.encodeIntString`, `Json.member?`, `Json.names`,
  `Json.encodeText`): the JSON a codec writes. formality-json-schema's
  conformance proofs are statements about exactly these terms.
* **The deriving handler's interface** (`Json.Alt.nullary`, `Json.Alt.fields`,
  `Json.Rec.AltLe.nullary`, `Json.Rec.AltLe.fields`, `Json.Rec.Inside`,
  `Json.Rec.Within`): `deriving LawfulCodec` writes its proofs into the
  deriving module, and they close by `rfl` through these bodies.
  `test/JsonDeriveClient.lean` derives every shape from a module that imports
  `Json` without `import all`, so a missing exposure fails this package's own
  build rather than a downstream one.
* **Depth bounds** (`Json.depthOf`, `Json.fieldDepthOf`, `Json.argDepthOf`,
  `Json.encodeBounded`): names for an instance's index, which `decide` must
  see to check a bound such as `depthOf T + 2 ≤ 512`.
* **Specifications** (`Json.Rec.DecodesTo`, `Json.Rec.Lawful`,
  `Json.Rec.NonNull`, `Json.integral?`): a proposition's body is its meaning;
  `Json.integral?` is the integer a JSON number denotes, which the `Int`/`Nat`
  decoders and JSON Schema's `"integer"` are stated in.
* Nothing is exposed for a client's convenience. A derived decoder's
  evaluation closure (`Json.Reader.pure`, `Json.Reader.ap`,
  `Json.Reader.field`, `Json.decodeObjectWith`, `Json.decodeObject`,
  `Json.decodeItems`, `Json.repeatIn` and its two partners,
  `Json.DecodeError.here`, `Json.DecodeError.within`, `Json.kindOf`,
  `Json.mismatch`) is hidden: these are procedures, and a client reasons
  about a decoder through the round-trip and refusal theorems
  (`Json.decodeObject_duplicate`, `Json.decodeObject_ok_nodup`, …), not by
  evaluating it. A proof that must evaluate a decoder on a closed value lives
  in a plain (non-`module`) file, which sees every body.

Everything else — the error renderers, `Json.decodeText`, the snake-case
attribute machinery, the recursive readers' internals, the Lean bridge — is
hidden, and reached through theorems. Inside the package a module reasons
about a sibling's bodies through `import all`, never through an exposure.

## The honest wall

What is not proved, what is only tested, and what is trusted.

* **The derived proof says the decoder inverts the encoder, not that the wire
  form is the one you expect.** Any injective encoding round-trips. The shapes
  (Lean's `ToJson` convention) are pinned separately: by `rfl` examples
  (`point_wire`, `color_wire_nullary`, `color_wire_fields` in the suite), by
  `simp` for recursive types (`tree_wire`; a well-founded definition does not
  reduce by `rfl`), and by the compiled suite's exact-text checks.
* **What the round trip cannot see is pinned theorem by theorem**, not by one
  general statement: integer refusals, `Option` absence and `null`, the tagged
  value's shape, the unique-names refusal. A mistake the round trip cannot see
  and no named theorem covers would go unnoticed except by the test suite.
* **Only one direction is stated.** `decode ∘ encode = ok`. There is no
  statement that every value `decode` accepts is the encoding of what it
  returned (`decode` accepts `1.0` for `1`, `null` for an absent `Option`
  member, and ignores unknown members, so `encode ∘ decode` is not the
  identity on accepted inputs, by design).
* **Recursive types: three container shapes only.** A recursive occurrence
  must be the type itself, at its own parameters, directly or under `List`,
  `Array` and `Option`. Under any other container (`Nat × T`, a user structure
  holding one, a non-uniform `T (List α)`), `Option` directly under `Option`,
  or a recursive structure that `extends` another, the handler refuses with a
  message naming the field. A general answer needs a class of traversable
  containers with a bounded codec each; that is a design, not yet done.
* **Constructors with unnamed fields are refused.** Lean writes them as
  `{"c": x}` / `{"c": [x, y]}`; supporting them needs a positional reader with
  its own rules.
* **Omitted-default members: the default is the field's `:=`, reduced at
  compile time; some defaults cannot be used.**
  * A default that **depends on another field** (`m : Nat := n + 1`) is
    refused where the attribute is applied: absence would decode to a value
    that needs the other fields.
  * A **function-typed field** has no `Encode` at all (no codec for function
    types), so it cannot derive either; the field's type must have a codec and
    a `DecidableEq`.
  * A **recursive field whose default is recursive** (`kids : List Tree := []`)
    needs `DecidableEq Tree`, and Lean's `deriving DecidableEq` refuses a
    recursive structure, so such a type needs a hand-written instance. The
    recursive path itself is proved (`LawfulF.omitDefault`); the *defaulted
    recursive field* is what is not derivable here.
  * The emitted default is the field's declaration value **reduced**
    (`whnf`), not a reference to Lean's generated default-value auxiliary: in
    Lean 4.35.0 that auxiliary does not compile
    (`external-bug-reports/P1-lean4-default-value-aux-uncompilable`). A default
    whose reduction is expensive at elaboration time costs it once per
    deriving, not per value.

    TheoDD-comment-required: not provable — whether Lean's default-value
    auxiliary compiles is the compiler's behaviour, outside this tree's logic.
    Covered by that report and by the compiled suite, which never references
    the auxiliary.
  * **The schema is not taught yet.** formality-json-schema's derived
    required list and its conformance proof are about `Json.memberOf`, so a
    type that derives both the codecs and the schema and marks a field is a
    *compile error* — loud, not a schema that quietly requires an absent
    member. Teaching it is a separate change in formality-json-schema.
  * **A canonical file reader needs no change**: the shape is "parse, decode,
    and accept only if the value equals the encoding", which is
    `Json.readCanonical`'s rule. An application whose reader checks
    `Json.encode d = v` already accepts a file that omits a defaulted member
    and refuses one that spells it, so the old files keep reading; its
    written/canonical theorems are generic over `encode` and `LawfulCodec`,
    so they hold for a type that opts in.
* **The canonical reader's "one spelling" is one JSON *value*, not one byte
  sequence.** `readCanonical` compares the parsed value with `encode`, so a
  text with other whitespace or layout is accepted; the compact printer's text
  is what `encodeText` writes.
* **Stack depth is measured, not proved.** The decoders set no depth limit of
  their own: untrusted input arrives as text, and the parser refuses nesting
  beyond 512 levels, which `Json.decodeText_depth` carries to the decoder.
  How much stack a 512-deep decode uses is a property of the compiled code and
  the thread's stack size, outside the logic. Measured on an 8 MB stack: a
  binary-tree spine of depth 10^6 (2·10^6 JSON levels) built in-process
  encodes and decodes; a `JsonValue` built in-process at about 2·10^6 levels
  and beyond overflows the stack. The suite pins the text boundary (a spine of
  255 round-trips through text, 256 does not print) and a spine of 100000
  round-tripping as a value.
* **`Nat` and `Int` beyond 2^53 are written as exact numbers.** RFC 7493 §2.2
  says an I-JSON message SHOULD NOT carry them, since a peer that reads numbers
  as doubles rounds them. The fixed-width 64-bit types are strings; the
  unbounded ones are not, because that would change the shape of every id and
  count. A string codec for unbounded integers does not exist yet.
* **No `Float` codec.** Floats would be a lossy codec and should be named so.
  `-0.0` is not a `Decimal` distinct from `0.0`; an IEEE codec would have to
  say so.
* **A `Decimal` with a huge exponent is costly to test for integrality**
  (`10 ^ exponent` is computed, before the divisibility test). From received
  text the cost is proportional to the text's length, not amplified: the
  parser bounds the written exponent below `maxExponent` (1000), and the fraction's
  digits, which also count, are each a byte of input. A value built in code
  is not bounded: `decodeInt (.num ⟨0, 10 ^ 9⟩)` computes `10 ^ (10 ^ 9)`.
  Not an attack surface on untrusted input; a guarded `integral?` (refuse
  `exponent > Nat.log2 |mantissa|` before the power, proved equal and
  installed by `@[csimp]`) is the fix if one is wanted.
* **The refinement theorems live in a plain (non-`module`) file**,
  `Json.Refinement`, because formality-rfc8259's grammar development
  (`Grammar`, `Accept`, `Complete`, `Sound`) is not yet a `module`, and a
  module cannot import a plain file. Nothing at run time needs them; they are
  built through `Json.All`.
* **The Lean bridge (`Json.LeanBridge`) is transitional and claims no law.**
  It exists so code can move from `Lean.Json` to `JsonValue` one type at a time,
  and is to be deleted when that migration is done. It imports
  `Lean.Data.Json` at run time, is not part of the `Json` umbrella, and nothing
  else in the package imports it. Its bridges are four named `def`s, not
  instances, so no type silently picks up Lean's encoding. `Lean.Json` is a
  sorted map: member order is lost and a repeated name keeps its last value,
  so `decodeOfFromJson` refuses a repeated name before Lean sees it
  (`Json.LeanBridge.decodeOfFromJson_ok_noRepeat`). There is **no round-trip
  law** across the bridge, and none can be stated as an equation: `Lean.Json`'s
  equality is structural on a balanced tree, so `toLean (ofLean j) = j` fails
  for two trees with the same contents shaped differently (formality-rfc8259
  documents such counterexamples). `ofLean` is total and well-founded; the two
  `sizeOf` membership lemmas it needs for `Std.TreeMap` are proved here, as
  Lean core does not provide them.
* **The `#lean_free_at_runtime` check and the 3.0 MB size are about this build.**
  That the suite's executable (`lake exe jsontest`) never calls `lean_initialize()` was checked in its emitted C;
  a downstream executable's closure is its own.

## Standards

* **RFC 8259, The JavaScript Object Notation (JSON) Data Interchange Format**
  (https://www.rfc-editor.org/rfc/rfc8259). The value, its parser and its
  printer are formality-rfc8259's; this package reads and writes typed values
  over them. §4's "names SHOULD be unique" is strengthened to a refusal, and
  that the strengthening refines RFC 8259 is proved
  (`Json.decodeText_object_refines`, `Json.decodeText_grammatical`).
* **RFC 7493, The I-JSON Message Format**
  (https://www.rfc-editor.org/rfc/rfc7493). §2.3 (names MUST be unique) is
  what the decoder enforces; §2.2 is why 64-bit integers are strings. Its
  advice on large unbounded integers is not followed (The honest wall).
* **RFC 6901, JavaScript Object Notation (JSON) Pointer**
  (https://www.rfc-editor.org/rfc/rfc6901). A refusal's location is a JSON
  Pointer, printed by formality-rfc6901's `Rfc6901.Pointer.print`, and
  `Json.DecodeError.pointer_parse` proves it reads back as the path. Against
  RFC 6901's requirements this package is an *application* of JSON
  Pointer: it prints pointers and never evaluates one. §5 (a pointer inside a
  JSON string is escaped as a JSON string) is proved through formality-rfc8259's
  printer. §7 ("an application SHOULD specify the impact and handling of each
  type of error") is graded *residue*: the handling is a stated, proved
  refusal, but "specify" is met by documentation.

## Building and testing

```
lake build              # the library (Json, Json.All) and jsontest
lake exe jsontest       # the compiled suite
```

`lake build` checks every proof, the `#lean_free_at_runtime` checks, and the
suite module's compile-time pins: the wire forms (`rfl`), the derived
`LawfulCodec` instances of its recursive, nested and mutual types (`Tree`,
`Rose`, `Expr`/`Stmt`, and others), `uniqueNamesSpec`, and the handler's
refusals (`#guard_msgs`: `Option (Option β)`, unsupported recursive shapes,
two fields on one member name).

`lake exe jsontest` runs the **compiled** code on concrete documents: the round trip
of every derived type through text (one type exercising every field shape at
once; `UInt64` max, `Int64` min, a negative `Decimal`, string escapes); the
exact printed text, matching Lean's `ToJson` form; every refusal with its
exact JSON Pointer (a repeat at the root, in a nested object, in a
constructor payload and deep inside a `JsonValue`; a missing member; a
fraction; a negative `Nat`; `UInt8` out of range three levels down; wrong
kind; unknown tag; a two-member tagged object; a bare tag for a constructor
with fields; pair arity; `UInt64` as a number and beyond its range; a list
element); RFC 6901 escaping; and the recursive types' round trips, exact
text, located refusals and the depth boundary.

`tool/mutations.sh` (driven by formality-core's `tool/mutation-driver.sh`)
applies plausible wrong implementations one at a time (the default decoder
reading first-wins, a `none` written as `null`, an integer truncating a
fraction, a recursive list written in reverse, and twenty more) and checks
that each breaks the build at the theorem that states the rule. It rebuilds
the package once per mutant.

## Depending on it

`formality-json` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-json"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-json"
```

or in a `lakefile.lean`:

```lean
require «formality-json» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-json"
```

It requires `formality-parse`, `formality-rfc8259`, `formality-rfc6901`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
