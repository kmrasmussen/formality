# formality-rfc8259

RFC 8259 JSON for Lean 4, on formality-parse's total parser combinators: a value
that keeps member order and repeated names and holds numbers as exact decimals,
a parser proved to accept exactly the RFC's grammar under the §9 limits, compact
and pretty printers whose output provably reads back as the value, and a fast
byte-walking parser and printer proved equal to their specifications. No
`Lean*` module at run time.

## What it is

The value is `Rfc8259.JsonValue`: an object's members as a list in document
order (repeated names kept, so a reader can refuse them), numbers as exact
decimals (`Decimal`, no `Float`). It imports no `Lean*` module, so an
executable using it links no libLean (`lake exe slimjson`, 4.7 MB when first
measured).

* **The parser** accepts exactly RFC 8259's `JSON-text` under the limits §9
  permits (nesting depth, exponent range, scalar-value escapes), and the limits
  only remove texts. The parser that runs is a fast byte walk proved equal to
  the combinator specification, errors included, and registered `@[csimp]`, so
  every theorem about the specification is about the compiled code.
* **The printers**, compact and pretty, write texts that read back as the value,
  with `=`, for every value. The pretty printer is linear and proved to write
  the specification's bytes.
* **A member-list view**, `ListJson`, also keeps each number's spelling, for
  readers (JOSE) that must see which spelling they got; whenever it succeeds,
  its value is what the text denotes.
* **The `Lean.Json` view** (transitional, outside the umbrella): `Lean.Json`'s
  parser and printer under their old names, derived from `JsonValue`.

Split out of formality-parse on 2026-11-14; the parser combinators and their
theory stay there. The namespace is `Rfc8259`.

**Requires** Lean `v4.35.0` and two other Formality packages: `formality-parse`
(the combinators, `Parse.Error`, the round-trip vocabulary) and
`formality-core` (`Formality.Spec` and `kernel_decide`, which library modules
here use, and the `Check` harness). Pure Lean: no C, no FFI.

### Using it

```lean
import Rfc8259

open Rfc8259

#eval JsonValue.parse "{\"a\":[1,2,3]}"                 -- Except Parse.Error JsonValue
#eval (JsonValue.parse "{\"a\":1}").toOption.bind JsonValue.print
#eval JsonValue.parse "[[[[]]]]" (maxDepth := 3)         -- an error value, not a crash
```

Import `Rfc8259`, not `Rfc8259.Value` alone: the umbrella brings `@[csimp]`
lemmas into scope, and without them the compiler runs the specification's
combinator code (correct, about six times slower). The umbrella links no
libLean; `Rfc8259.LeanJson` and `Rfc8259.LeanBridge` (the `Lean.Json` view) do,
and are imported by name.

## Guarantees

Every name below is a theorem (or, where marked *Spec*, a `Formality.Spec`: a
property bundled with the real implementation that satisfies it and a
plausible wrong implementation that provably does not). Paths are relative to
this package.

| Guarantee | Theorem / Spec | File |
|---|---|---|
| The parser's language is exactly RFC 8259's `JSON-text` under the §9 limits (nesting, exponent range, scalar-value escapes); and those limits only remove texts. | `Rfc8259.JsonValue.parse_ok_iff`, `Rfc8259.Grammar.within_sub_rfc` | `Rfc8259/Sound.lean`, `Rfc8259/Grammar.lean` |
| Print, then parse, returns the value, with `=`, for every value: objects in objects, repeated names, every string, every decimal. | `Rfc8259.JsonValue.parse_print` | `Rfc8259/ValueRoundTrip.lean` |
| The pretty printer's output (any layout, any width) reads back as the value. | `Rfc8259.JsonValue.parse_pretty` | `Rfc8259/PrettyRoundTrip.lean` |
| The fast parser that runs equals the specification on every input and budget, the `Parse.Error` (position, expectation, context) included; registered `@[csimp]`. | `Rfc8259.JsonValue.Fast.parse_eq`, `Rfc8259.JsonValue.Fast.parse_eq_fast` | `Rfc8259/ValueFastEq.lean` |
| A parsed value is never deeper than the parser's budget, so a consumer recursing over it inherits the bound. *Spec* counter: a parser that skips one level's charge inside members. | `Rfc8259.JsonValue.parse_depth_le`, `Rfc8259.JsonValue.depthSpec` | `Rfc8259/Depth.lean`, `Rfc8259/DepthSpec.lean` |
| Whenever the member-list reader succeeds, its value is what the text denotes (§3–§7): member names, order and repeats, each number with its own spelling. | `Rfc8259.ListJson.parse_denotes` | `Rfc8259/ListJsonDenote.lean` |
| *Spec*: the printer round-trips; a printer that quotes strings without escaping them does not. | `Rfc8259.JsonValue.printerSpec` | `Rfc8259/ValueGrammar.lean` |

`Rfc8259.JsonValue.round_trip`, `Rfc8259.JsonValue.parse_complete` and
`Rfc8259.JsonValue.parse_sound` are further headline results in the same style.

## Axioms

`#print axioms` from a plain file importing `Rfc8259.All` shows only Lean's
three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) under the
results above; nothing rests on `sorryAx`, on `Lean.ofReduceBool`
(`native_decide`) or on an axiom of the package's own. Inside a `module`,
`#print axioms` reads Lean's exported axiom summary, which has been observed to
under-report; so the release was checked by computing each declaration's
axioms from its body instead, which holds this package to the kernel's three
axioms only, `native_decide` 0, and no `@[extern]`, `opaque` or `axiom` of its
own.

## The honest wall

What is proved above is a property of Lean definitions. This section is what is
not proved, what is only tested, and what is trusted.

### Trusted, not proved

* **Lean's kernel, compiler and runtime.** UTF-8 validation is delegated to
  core's `String.fromUTF8?`. The `@[csimp]` replacements (fast parser, fast
  printers, linear pretty printer) are *proved* equal to their specifications,
  so they add nothing to this list.
* **The differential against `Lean.Json.parse`** and the JSONTestSuite run are
  tests against other programs, not proofs.

### Totality is not resource safety

* **`[123123e100000]`**, thirteen bytes from JSONTestSuite, once made the parser
  evaluate `10 ^ 100000` and panic. The bound is now on the exponent's value:
  below 1000, read by a fold that saturates at 1000 (`digitsToNatSat`), so
  no conversion ever builds a large number and leading zeros (`1e00001`, which
  §6 allows) are read, not refused. Until 2026-11-17 a four-digit count was
  checked first, which refused `1e00001` (J1, found by the
  differential farm).
* **A number's mantissa has no digit limit**, and converting it is quadratic in
  its digit count. The body size a server accepts is the only bound.
* **The depth limit (512) is a convention, not a derived bound.** The theorem
  bounds the value's depth; the stack a 512-deep recursion over it uses is a
  property of compiled code and thread stack size. (`Lean.Json` survives seven
  million nesting levels and aborts the process, uncatchably, at eight million;
  here the same input is an ordinary `Parse.Error`.)
* **Costs are measured, not proved.** The pretty printer's linear replacement is
  proved to write the same bytes; "linear" itself is a benchmark result.

### Stated, not proved

* **Value-level completeness of the member-list reader** (every text denoting
  `l` parses to `l`), and with it "whitespace never changes the value" in
  general (proved for the printers' own layouts) and the exact round trip for
  `ListJson` with spellings. Sized, not started.

### The `Lean.Json` view (transitional)

`Rfc8259.parse`, `print` and `printD` are `Lean.Json`'s parser and printer under
their old names, for callers that have not moved to `JsonValue`. The view is
*derived*: `Rfc8259.parse s d` is proved to be `JsonValue.parse s d` mapped
through `toLean` (`Rfc8259.JsonValue.toLean_parse`). Its limits are
`Lean.Json`'s: an object's `Std.TreeMap.Raw` depends on insertion order, so the
round trip is proved only up to content equality and for values whose objects
hold no objects (`Rfc8259.parse_print_equiv`); repeated member names collapse
last-wins. The modules that import `Lean*` at run time are named for it
(`LeanJson`, `LeanBridge`, `LeanGrammar`, `LeanPrint`, `MkObj`, and the
`Lean.Json` round-trip theory: `Theory`, `Equiv`, `ScalarRT`, `Integer`,
`NumberRT`, `Array`, `Object`, `Generator`, `KernelChecked`). `Rfc8259.All`
pins the umbrella's run-time closure free of `Lean` and `Lake`.

### Choices a reader should know

* **The parser is strict.** Lone `\uD800`-range escapes are refused (a Lean
  `Char` cannot hold one), as are exponents of value 1000 or more; a leading
  byte-order mark is refused (§8.1's option declined).
* **`-0.0` and `0.0` are one value** (`⟨0, 1⟩`).
* **Error positions are where `many` backtracked to**, not where the input went
  wrong: `[1,2,x]` fails at byte 4 (the comma). The fast parser reproduces this
  exactly, because its equality theorem includes errors.
* **`JsonValue.printD`** writes `"null"` for a value deeper than the default
  budget. A writer that cannot bound depth should use `print` (which returns
  `none`) or `Rfc8259.jsonText` (which writes the value at its own depth).

### Plain (non-`module`) files

`Rfc8259/All.lean`, the audit root, and twelve theory files — `Grammar`,
`Accept`, `Complete`, `Sound`, `Generator`, `KernelChecked`, `LeanGrammar`,
`ListJsonGrammar`, `ListJsonDenote`, `ValueGrammar`, `PrettyGrammar`,
`DepthSpec`, `ObjectPlain` — are plain Lean files: they hold kernel-evaluated
theorems (`decide +kernel`) or proofs that unfold bodies a `module` does not
export. A `module` cannot import a plain file, so **`import Rfc8259` does not
include them**: the grammar theorems (`parse_ok_iff` and its neighbours) are
reached through `Rfc8259.All` or by importing the file. `lake build` builds
both roots.

## Standards

| Document | What this package implements |
|---|---|
| [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259) — JSON | The grammar of §2–§7 as a parser and two printers (compact and pretty), with §9's three limits; a Lean transcription of the ABNF (`Rfc8259.Grammar`) the parser is proved against. |

The RFC's text is not redistributed here (it is the IETF Trust's); read it at
the link above. Clause by clause, its 13 clauses (every requirement, with the
theorems that carry it) are all PROVED by this package's theorems.

## Building and testing

```
lake build
```

builds the library (roots `Rfc8259` and `Rfc8259.All`) and the two default
executables; a broken proof is a build failure.

```
lake exe rfc8259test
```

The behavioural suite, both views: RFC 8259's examples and the shapes around
them, §6's and §7's rejections, the depth bound exactly, and round trips. It
asserts rejection *positions*. The harness (`formality-core`'s `Check`) first
runs a negative control and refuses to report unless every planted failure was
caught.

```
lake exe slimjson
```

Parses a document into a `JsonValue`, checks the repeat detector, prints it and
parses it back, in an executable whose root imports only the Lean-free modules.
Its emitted C calls `lean_initialize_runtime_module()`, never
`lean_initialize()`.

```
git clone https://github.com/nst/JSONTestSuite JSONTestSuite
lake exe conformance JSONTestSuite/test_parsing
```

JSONTestSuite conformance plus a differential against `Lean.Json.parse`; the
corpus is not vendored, so `conformance` is not a default target. It fails
closed: a missing path or fewer than 250 countable cases is an error. Against
JSONTestSuite commit `1ef36fa`: must-accept 95/95, must-reject 176/176,
implementation-defined 5 accepted and 17 rejected; 15 differences from
`Lean.Json`, all cases where this parser is stricter.

```
lake exe rfc8259bench
```

Compiled throughput against `Lean.Json` (the specification's code, the fast
parser, the printers, the pretty printer). Measured on an aarch64 VPS, Lean
4.35, median of seven runs: a 205-byte body ×20 000 parses in 79 ms fast vs
582 ms specification vs 73 ms `Lean.Json`; the linear pretty printer is ~35×
the specification on a 91 KB document.

`tool/mutations.sh` records the package's mutation tests: each entry is a
plausible wrong implementation that must make `lake build` fail.

## Depending on it

`formality-rfc8259` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.3.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc8259"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.3.0"
subDir = "formality-rfc8259"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc8259» from git "https://github.com/kmrasmussen/formality" @ "v0.3.0" / "formality-rfc8259"
```

It requires `formality-core`, `formality-parse`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
