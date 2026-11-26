# formality-url

The URL questions a web server asks of untrusted input, answered on top of
formality-rfc3986: a query-string codec that decodes once and never re-encodes
during a lookup, whether a URI reference keeps the base's origin as a browser
resolves it, `LocalPath` (a redirect target that cannot leave the site, the
RFC 9700 §4.11 open-redirect guard made a type), and which URI hosts name this
machine.

## What it is

* **`Url.Query`** — percent-decoding and query strings. It exists because a
  lookup that re-encodes its key (Lean 4.33's `Std.Http.URI.Query.find?`) made
  `?%6Fwner=victim` unreachable as `owner`: a validator that saw the key and
  dropped its value. Decoding is many-to-one, so the API decodes once and
  compares decoded text.
* **`Url.Origin`** — does a URI reference keep the base's origin? RFC 3986
  §5.2.2 for a conforming parser, and the WHATWG URL Standard's rewriting
  (stripped C0/space, removed tab/newline, backslash as slash) for a browser.
* **`Url.LocalPath`** — the type of a redirect target that cannot be an open
  redirect: `path-absolute [ "?" query ]`, never `//`, no character a browser
  rewrites. A declared strengthening of RFC 9700 §2.1's MUST.
* **`Url.Loopback`** — `LoopbackHost`, classified over formality-rfc3986's
  `HostValue` by what a host denotes, never by its spelling (RFC 3986 §7.4).

Split out of formality-parse on 2026-11-14 (slice S4 of the parse split), where
the first three were `Parse.Rfc3986` (a namespace that shadowed
formality-rfc3986's inside `namespace Parse`) and the last
`Parse.LoopbackHost`. The namespace is `Url`.

## Guarantees

| Guarantee | Theorem / Spec | File |
|---|---|---|
| *Spec*: the `LocalPath` validator never admits a value that leaves the origin; `startsWith "/"` does (`//evil.com`). | `Url.localPathSpec`, `Url.isLocalPath_keepsOrigin` | `Url/LocalPath.lean` |
| A `LocalPath` with a parameter appended is still one. | `Url.LocalPath.addParam_value` | `Url/LocalPath.lean` |
| The query encoder is injective; every character it emits is ASCII and an encoded-output byte (never `:`, never a control). | `Url.percentEncode_injective`, `Url.percentEncodeChars_chars` | `Url/Query.lean` |
| The encoder is RFC 3986 §2.1's percent-encoding, as formality-rfc3986 defines it. | `Url.percentEncodeStr_eq` | `Url/Query.lean` |
| `%00` is refused where text is expected. | `Url.text?_nul` | `Url/Query.lean` |
| Loopback classification is by value: `127.0.0.0/8`, every spelling of `::1`, `localhost` in any case — and `127.0.0.1.evil.example` is not loopback. | `Url.LoopbackHost.Examples.classify_examples` | `Url/Loopback.lean` |

## The honest wall

* **The query codec's parser round trip** is stated, not proved: the encoder
  half is (in formality-rfc3986); the parser half is kernel-checked on all 256
  single bytes and a hostile corpus. `encode ∘ decode = id` is false (`%6F`
  and `o` decode alike) and is not stated.
* The browser model in `Url.Origin` is the WHATWG parser's three rewrites, as
  written there; it is not a full URL parser.

## Building and testing

`lake build` builds the library (roots `Url` and `Url.All`; the plain files
`Url.QueryKernel` and `Url.OriginPlain` hold the kernel-checked corpus and are
reached through `Url.All`) and checks every theorem. `lake exe urltest` runs the
query codec on the inputs the module exists for: an over-encoded key decodes to
the same name, and `+` differs between forms and generic URIs.

## Depending on it

`formality-url` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.4.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-url"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.4.0"
subDir = "formality-url"
```

or in a `lakefile.lean`:

```lean
require «formality-url» from git "https://github.com/kmrasmussen/formality" @ "v0.4.0" / "formality-url"
```

It requires `formality-core`, `formality-parse`, `formality-rfc3986`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
