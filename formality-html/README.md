# formality-html

The single home for HTML rendering in this tree. A document type whose text nodes are escaped by construction, a `Url` type in which a `javascript:` or scheme-relative URL cannot be expressed, a DSL whose tag and attribute names are checked by the elaborator, and theorems in `Html.Theory` about what those guarantee — so a page built on it has no string-concatenated HTML to get wrong.

## Status

Working, and used by the pages this project serves: the authorization and consent pages, a blog, a vocabulary trainer, and a standards catalogue that annotates RFCs.

Proved, in `Html.Theory`: rendered text contains no `<` or `>`; an escaped attribute contains no quote, `<` or `>`; the number of `<` in a rendered document depends only on its element structure, never on a user string; every `TagName`/`AttrName` is safe because validity is a field; a URL cannot carry a dangerous scheme (`toString_scheme_shape`), is never scheme-relative (`toString_no_scheme_relative`), and goes cleartext only to `127.0.0.1` (`cleartext_only_to_loopback`).

The honest wall: there is no model of a browser's HTML parser, so "cannot produce a script the author did not write" is closed empirically by the OWASP payloads in `Html.Test.Xss`, not by a theorem. HTML has no RFC; the WHATWG standard can move.

## What is here

| module | what it owns |
|---|---|
| `Html.Escape` | `escapeText` / `escapeAttr`, one pass, `Char → String`, and what each guarantees |
| `Html.Url` | the `Url` type: four shapes, no scheme argument, so no `javascript:` and no `scheme-relative` render |
| `Html.LocalPath` | a same-origin path: the type a redirect or a form action takes |
| `Html.RawText` | `StaticScript`, `StaticStyle`: the only bodies a `<script>`/`<style>` can hold |
| `Html.Core` | `TagName`, `AttrKind`, `AttrName k`, `ElementTag`, `Attr`, `Html`, `render` |
| `Html.Dsl` | `H.div`, `H.a`, `H.klass`, … — every name checked at elaboration |
| `Html.Script` | the two script doors, neither taking a `String` |
| `Html.Unrepresentable` | the bypasses that must not compile, each pinned by `#guard_msgs` with its exact error |
| `Html.Theory` | the theorems and the axiom audit |
| `Html.Form` | how a browser constructs a route's typed form input (`derive_form_for`), with `page_never_refused` |
| `Html.Document` | a whole page: masthead, title, body; there is no head to write, so the viewport cannot be omitted |
| `Html.Shell`, `Html.Site`, `Html.Theme`, `Html.Asset` | a site's look: shell assets served by the app itself, the theme switch, and pages that link exactly the assets their look has |
| `Html.Time` | `isoUtc`, `relativeTime` — the display half of a timestamp |
| `Html.Tokens` | colour roles and the palettes, as CSS custom properties |
| `Html.Test.Xss` | the OWASP payloads, URL and structure checks, and the time examples, as compiled checks |

## Building and using

```
lake build            # Html, htmltest
lake exe htmltest     # XSS payloads, URLs, structure, time
```

Pure Lean, no FFI, no C, no OpenSSL: a page renders from values, and the two thunks it caches are ordinary Lean thunks.

It depends on [formality-core](../formality-core) (the `Spec` structure and the suite harness), [formality-url](../formality-url) (`Url.LocalPath` and the query type) and [formality-rfc3986](../formality-rfc3986) (`Html.percentEncode` is `Rfc3986.Percent.encodeText`, so there is one percent codec in the tree).

## A page cannot be built from strings

Every route's page is an `Html` value, and every user-supplied string reaches it through `H.txt` or an attribute value — both escaped by one pass whose guarantees are theorems. An attribute's name decides what its value means: a URL-valued name takes a `Url`, not a `String`, and `<script>`/`<style>` take a constant body, not an `Html`. The bypasses are in `Html.Unrepresentable`, each as a `#guard_msgs` block that fails the build if the bypass starts compiling.

`Html.Form` closes the other half: a `<form>` in a page and the handler that receives it were two independent facts that merely happened to agree. `derive_form_for` derives the page's controls from the route's input type, so the page a handler renders states, by construction, exactly the input that handler decodes; `page_never_refused` is the theorem.

## Depending on it

`formality-html` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-html"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-html"
```

or in a `lakefile.lean`:

```lean
require «formality-html» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-html"
```

It requires `formality-core`, `formality-url`, `formality-rfc3986`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
