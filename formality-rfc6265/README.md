# formality-rfc6265

RFC 6265 HTTP cookies for Lean 4, server side, on formality-parse's total
combinators: the `Cookie` request header parsed, `Set-Cookie` rendered so that
every header a server can emit is inside §4.1.1's grammar and free of CR, LF
and NUL, and the cookie token proved to be RFC 9110's `tchar`, byte for byte.

## Guarantees

| Guarantee | Theorem | File |
|---|---|---|
| Every header the renderer emits is free of CR, LF and NUL. | `Rfc6265.renderChecked_safe` | `Rfc6265.lean` |
| A well-formed cookie pair parses back to itself. | `Rfc6265.parsePair_render` | `Rfc6265.lean` |
| A quoted value is a parse error, not an alias of the unquoted one. | `Rfc6265.dquote_not_cookieOctet` | `Rfc6265.lean` |
| RFC 6265's `token` is RFC 9110's `tchar` on every byte (§4.1.1 imports the rule by reference). | `Rfc6265.cookie_token_is_http_token` | `Rfc6265/HttpToken.lean` |

Only Lean's three standard axioms; `native_decide` 0.

## The honest wall

* **Cookie value injectivity across a whole header** is not proved; per-pair
  parse/render is.
* **Quoted cookie values are refused**, deliberately stricter than §4.1.1: the
  parser does not have to survive an attacker choosing which spelling to send.
* No user-agent side (§5): forty of the RFC's sixty requirement rows bind the
  user agent, which nothing here is.

## Standards

| Document | What this package implements |
|---|---|
| [RFC 6265](https://www.rfc-editor.org/rfc/rfc6265) — HTTP State Management | The `Cookie` request header (§4.2), `Set-Cookie` rendering (§4.1). |

Split out of formality-parse on 2026-11-14 ; the namespace is `Rfc6265`. `lake exe rfc6265test` runs the behavioural suite.

## Depending on it

`formality-rfc6265` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc6265"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-rfc6265"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc6265» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-rfc6265"
```

It requires `formality-core`, `formality-parse`, `formality-rfc9110`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
