# formality-parse

Total, proof-carrying parser combinators for Lean 4. The parser type is indexed
by whether it consumes input, so divergent repetition is a type error rather
than a hang and no definition in the package is `partial`; its theory states
what the combinators do (no overrun, exhaustive `many`, consumption of
choices), and the round-trip vocabulary lets a printer/parser pair be proved
inverse one combinator at a time.

## What it is

Parsers consume input an attacker chose, so their failure modes are security
properties and worth proving things about. In Lean, proving anything about a
parser-combinator library runs into a specific obstacle.

Start with `many p`, which applies `p` until it fails. If `p` can succeed
without advancing the cursor (`pure 0` does), `many p` loops forever. Lean
requires every recursive definition to come with a termination proof, and none
exists here, because the function genuinely does not terminate. The standard
library's `Std.Internal.Parsec` therefore marks it `partial`, which is the
correct annotation for its type. But a `partial def` enters the logic as an
**opaque constant**: its defining equations are never given to the kernel, so
a theorem about `many` can be written and never proved. The property is
contagious. `Lean.Json`'s parser is built from `partial def`s, so nothing can be
proved about it, nor about anything built on it.

This library indexes the parser type by whether it consumes input,
`Parser (consumes : Bool) α`, and gives `many` only `Parser true`. Divergent
repetition is then a type error rather than a hang, and the index supplies the
termination measure. Recursive grammars, where no cursor measure exists (an
array element is parsed at a position the array has not yet passed), take an
explicit depth budget that is at once the resource limit and the structural
recursion's measure. `Parser` is deliberately not a `Monad`: `bind`'s result
index depends on both arguments, so sequencing is written with explicit
operators (`>>==`, `*>>`, `<<*`, `<||>`) instead of `do`-notation. That is the
price of the guarantee, paid on purpose; where no proof is needed,
`Std.Internal.Parsec` is the more pleasant tool.

## What is in it, and what is built on it

* **`Parse.Core`** — `Parser`, `Cursor`, the combinators; **`Parse.Theory`** —
  their laws.
* **`Parse.RoundTrip`**, **`Parse.RoundTrip.Greedy`** — `Runs`, `RunsUpTo`,
  `RunsBefore`, `Fails` and their composition laws: "the parser reads back what
  the printer wrote", stated one combinator at a time.
* **`Parse.Stream`** — byte-at-a-time tokenisation whose answer does not depend
  on how the input was chunked.
* **`Parse.Bytes.*`** — ASCII classes, UTF-8 and decimal-digit facts the
  standards' proofs share.
* **`Parse.Distinct`** — the one repeat detector the parsers share.
* **`Parse.Text`** — Danish-correct case folding, a total regular-pattern
  matcher sound and complete for a declarative semantics, and the `rx%`
  reader.

The standards are their own packages since 2026-11-14 (the parse split), each
on these combinators or beside them: **formality-rfc8259** (JSON),
**formality-rfc6901** (JSON Pointer), **formality-rfc9110** (HTTP semantics),
**formality-rfc9112** (HTTP/1.1 framing), **formality-rfc6265** (cookies),
**formality-http-auth** (`Authorization`, `WWW-Authenticate`),
**formality-url** (query strings, `LocalPath`, loopback hosts) and
**formality-event-stream** (`text/event-stream`).

**Requires** Lean `v4.35.0` and `formality-core` (the `Check` test harness,
`Formality.Spec`, `kernel_decide`, the import guards). Pure Lean: no C, no FFI.

### Using it

```lean
import Parse

open Parse

/-- One or more ASCII digits, as their bytes. -/
def digits : Parser true (Array UInt8) := Parser.many1 (Parser.satisfy (fun b => 48 ≤ b && b ≤ 57))
```

## Guarantees

Every name below is a theorem (or, where marked *Spec*, a `Formality.Spec`: a
property bundled with the real implementation that satisfies it and a
plausible wrong implementation that provably does not). Paths are relative to
this package.

| Guarantee | Theorem | File |
|---|---|---|
| No parser, hand-written ones included, leaves its cursor past the end of the input. (Nearly free: it is a field of `Cursor`; stated so the design cannot lose it.) | `Parse.Theory.no_overrun` | `Parse/Theory.lean` |
| `many` stops exactly where its argument fails; it cannot terminate early and return a short list. | `Parse.Theory.manyAux_exhaustive` | `Parse/Theory.lean` |
| A choice consumes only if both branches do, which is why `orElse`'s index is `c₁ && c₂`. | `Parse.Theory.orElse_consuming` | `Parse/Theory.lean` |
| Streaming tokenisation does not depend on chunking: tokenising `a`, then the pending bytes followed by `b`, gives exactly the tokens of `a ++ b`. | `Parse.Stream.Automaton.tokenize_append` | `Parse/Stream.lean` |

## Axioms

Only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`); nothing rests on `sorryAx`, on `Lean.ofReduceBool`
(`native_decide`) or on an axiom of the package's own. Inside a `module`,
`#print axioms` reads Lean's exported axiom summary, which has been observed to
under-report; the Formality workspace's audit computes each declaration's
axioms from its body, and holds this package to the kernel's three axioms,
`native_decide` 0, no `@[extern]`, `opaque` or `axiom`, and a census floor a
drop fails.

## The honest wall

What is proved above is a property of Lean definitions. This section is what
is not proved, what is only tested, and what is trusted.

* **Lean's kernel, compiler and runtime.** The code that runs is the
  definitions' compilation; `ByteArray`, `String` and `Nat` operations are Lean's
  C runtime; UTF-8 validation is core's `String.fromUTF8?`.
* **`Parse.Text`'s choice of *which* match a pattern reports**: the
  backtracking order is CPython `re`'s, checked against CPython's output, not
  proved. The `rx%` reader has no theorems; its output is checked the same way.
* **`Preserves` is not enforced by the `Parser` type.** A hand-written
  `Parser.mk` could return a cursor into a different, longer input.
  `manyAux_exhaustive` therefore takes `Preserves p` as a hypothesis, and
  `many` stays total regardless through a runtime guard. The `Consuming`
  lemmas cover the library's combinators, not parsers built by hand around
  them: a hand-written parser's index is a claim nothing checks.
* **Totality is not resource safety.** Termination says nothing about how much
  a parser allocates; the standards' packages state their own caps (a JSON
  exponent bound, HTTP numerals' significant-digit bounds).
* **The socket.** Bytes arriving is `IO`. Nothing here covers how they arrive.

## Building and testing

```
lake build
```

builds the library (root `Parse`, every file a `module`) and `parsetest`; a
broken proof is a build failure.

```
lake exe parsetest
```

`Parse.Text` against CPython `re`'s answers. The harness (`formality-core`'s
`Check`) first runs a negative control of deliberately failing assertions and
refuses to report a result unless every one was caught.

`tool/mutations.sh` records the package's mutation tests: each entry is a
plausible wrong implementation that must make `lake build` fail.

Part of the Formality Project, whose tiebreaker for design arguments is that
provability beats brevity: the code is larger and less ergonomic than Parsec
because the index and the depth budget are threaded by hand, and that trade is
the point.

## Depending on it

`formality-parse` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.1.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-parse"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.1.0"
subDir = "formality-parse"
```

or in a `lakefile.lean`:

```lean
require «formality-parse» from git "https://github.com/kmrasmussen/formality" @ "v0.1.0" / "formality-parse"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
