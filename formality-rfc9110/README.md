# formality-rfc9110

RFC 9110 HTTP Semantics for Lean 4: the byte rules every HTTP parser shares
(`tchar`, `field-vchar`), methods, status codes with §15's rule for
unrecognised ones, `Range`/`Content-Range` interpretation that cannot be talked
into trusting the server, and HTTP-date with a printer that always writes
IMF-fixdate and reads back. Imports nothing outside Lean core but
formality-core's proof vocabulary.

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| HTTP-date: the one printer writes IMF-fixdate, and it reads back. | `Rfc9110.HttpDate.imf_imfChars` | `Rfc9110/Date.lean` |
| HTTP-date, *the RFC's reading*: `parseUnrefined` (the day-name kept as data) reads exactly the IMF-fixdate / rfc850 / asctime spellings, the two-digit year by the 50-year rule. | `Rfc9110.HttpDate.parseUnrefined_iff` | `Rfc9110/Date.lean` |
| HTTP-date, *the default*: `parse` is that reading narrowed to dates whose day-name is their weekday — a declared strengthening (RFC 9110 lets a recipient ignore the day-name; we refuse a date whose day-name is not its weekday), and it only narrows. | `Rfc9110.HttpDate.parse_iff`, `parse_refines` | `Rfc9110/Date.lean` |
| *Spec*: a reader offered as the RFC's must read every spelling the RFC permits (F1: not refuse the epoch); the default must refuse a wrong day-name. | `Rfc9110.HttpDate.unrefinedSpec`, `consistentDefaultSpec` | `Rfc9110/Date.lean` |
| *Spec*: an accepted `206` is the bytes it claims, from the range requested; a reader that trusts `Content-Range` is not. | `Rfc9110.Range.interpretSpec` | `Rfc9110/Range.lean` |
| A 200 to a range request is the whole representation, whatever was asked. | `Rfc9110.Range.interpret_200` | `Rfc9110/Range.lean` |
| A received media type reads back what it writes, for every value. | `Rfc9110.MediaType.parse_render` | `Rfc9110/MediaType.lean` |
| Folding a `Content-Type`'s case changes nothing but the parameter values' case (§8.3.1). | `Rfc9110.MediaType.parse_foldCase` | `Rfc9110/MediaType.lean` |
| *Spec*: dispatch on a `Content-Type` is by media type; a `startsWith` prefix check is not. | `Rfc9110.MediaType.eventStreamSpec` | `Rfc9110/MediaType.lean` |
| Every spelling the stack sends is canonical and names itself when read back. | `Rfc9110.MediaType.parse_render_sent` | `Rfc9110/MediaType.lean` |
| The two presentations of `tchar` agree on every byte; no control is a field-vchar. | `Rfc9110.isTokenChar_eq_isTChar`, `Rfc9110.isFieldVChar_ctl` | `Rfc9110.lean` |

Only Lean's three standard axioms; `native_decide` 0; no `@[extern]`, `opaque`
or `axiom`.

## Standards

| Document | What this package implements |
|---|---|
| [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110) — HTTP Semantics | Tokens and field values (§5.5, §5.6.2), methods (§9), status codes (§15), ranges (§14), HTTP-date (§5.6.7), media types sent and received (§8.3.1, with §5.6.3–§5.6.6's parameters, quoted strings and OWS). |
| [RFC 6838](https://www.rfc-editor.org/rfc/rfc6838) — Media Type Specifications | §4.3: a parameter specified more than once is an error, and is refused. |

Split out of formality-parse on 2026-11-14; the namespace is `Rfc9110`.
`lake exe rfc9110test`
runs the parse/render surface (methods, status classes, redirects);
`tool/mutations.sh` the mutation tests.

## Depending on it

`formality-rfc9110` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc9110"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-rfc9110"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc9110» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-rfc9110"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
