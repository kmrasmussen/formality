# formality-rfc6901

RFC 6901 JSON Pointer for Lean 4, over formality-rfc8259's `JsonValue`: the
reference-token escape and its round trip, a reader proved to accept exactly
the RFC's `json-pointer` grammar, evaluation in which every error condition of
§4 is a typed refusal, and the URI fragment form of §6, with every row of the
RFC's example tables evaluated by the kernel. No `Lean*` module at any phase.

## What it is

A JSON Pointer names one value inside a JSON document: `/items/3/price`, each
`/`-prefixed reference token one step down — an object's member, by name, or
an array's element, by index.

* **Reference tokens (§3).** `~` is written `~0` and `/` is written `~1`; the
  reader refuses a `~` followed by anything but `0` or `1`. One left-to-right
  scan is §4's two ordered substitutions: `~01` is `~1`, never `/`.
* **Pointers (§3).** `Pointer` is a list of unescaped tokens, with
  `Pointer.print` and `Pointer.parse`.
* **Evaluation (§4).** `Pointer.eval` over `Rfc8259.JsonValue`: a member by
  exact code-point equality; a member name the object repeats is an error, not
  a choice; an array index is `array-index` (no leading zero); `-` is always an
  error; every failure is an `EvalError` naming the prefix that did evaluate.
* **URI fragments (§6).** `Pointer.toFragment` percent-encodes the pointer's
  UTF-8 exactly where RFC 3986's `fragment` rule requires (formality-rfc3986's
  `Percent.isFragmentChar`); `Pointer.ofFragment` reads one back.

Split out of formality-parse on 2026-11-14. The namespace is `Rfc6901`.

**Requires** Lean `v4.35.0` and `formality-rfc8259` (the value),
`formality-rfc3986` (percent-encoding), `formality-parse` (a UTF-8 lemma) and
`formality-core` (`Formality.Spec`). Pure Lean.

```lean
import Rfc6901
open Rfc6901

#eval (Pointer.parse "/a/1").map (·.tokens)              -- some ["a", "1"]
```

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| The token reader accepts exactly §3's grammar; unescape ∘ escape = id, and a token has one spelling. | `Rfc6901.unescapeChars_isSome_iff`, `Rfc6901.unescapeChars_escapeChars`, `Rfc6901.escapeChars_of_unescapeChars` | `Rfc6901.lean` |
| The pointer reader accepts exactly `json-pointer = *( "/" reference-token )`; print, then parse, is the identity, and a pointer has one text. *Spec* counter: a printer that escapes `~` and forgets `/`. | `Rfc6901.Pointer.parse_isSome_iff`, `Rfc6901.Pointer.parse_print`, `Rfc6901.Pointer.print_parse`, `Rfc6901.printSpec` | `Rfc6901.lean` |
| What we write as a fragment is a URI `fragment`, and it reads back. | `Rfc6901.Pointer.toFragment_lang`, `Rfc6901.Pointer.ofFragment_toFragment` | `Rfc6901.lean` |
| Every row of §5's and §6's example tables, evaluated by the real reader and evaluator, by the kernel; the bytes we write for each. | `Rfc6901.Vectors.s5_*`, `Rfc6901.Vectors.s6_*` | `Rfc6901/Vectors.lean` |

Only Lean's three standard axioms; `native_decide` 0; no `@[extern]`, `opaque`
or `axiom` of its own. `Rfc6901/Vectors.lean` is a plain file (`decide
+kernel` over `String` bodies a module does not export), reached through
`Rfc6901.All`, which `lake build` builds.

## The honest wall

A pointer does not say whether a token addresses a member or an element: that
depends on the value it is applied to (`"0"` is a member name of an object and
an index of an array). Callers that know which keep that knowledge. What an
application does when evaluation fails (§7, error handling) is left to that
application — the one clause of RFC 6901's ten that this package cannot prove
(9 PROVED, 1 RESIDUE).

## Standards

| Document | What this package implements |
|---|---|
| [RFC 6901](https://www.rfc-editor.org/rfc/rfc6901) — JSON Pointer | Printer, reader, evaluator (§3, §4), the URI-fragment form (§6), every row of §5's and §6's example tables evaluated by the kernel. |

The RFC's text is not redistributed here (it is the IETF Trust's); read it at
the link above. `tool/mutations.sh` records the
package's mutation tests (P6901-1 to -8), each a plausible wrong implementation
that must make `lake build` fail.

## Depending on it

`formality-rfc6901` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.3.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc6901"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.3.0"
subDir = "formality-rfc6901"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc6901» from git "https://github.com/kmrasmussen/formality" @ "v0.3.0" / "formality-rfc6901"
```

It requires `formality-core`, `formality-parse`, `formality-rfc3986`, `formality-rfc8259`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
