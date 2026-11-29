# formality-auth-headers

The HTTP authentication headers for Lean 4 (RFC 9110 §11): `Authorization`
credentials — `Basic` (RFC 7617), `Bearer` (RFC 6750) and `DPoP` (RFC 9449) —
and `WWW-Authenticate` challenges, each parsed and rendered, with a round trip
and a soundness theorem: anything accepted is a rendering, up to scheme case
and separator spaces.

## Guarantees

| Guarantee | Theorem | File |
|---|---|---|
| `Authorization` credentials round-trip. | `AuthHeaders.Authorization.parse_render` | `AuthHeaders/Authorization.lean` |
| Anything accepted is a rendering, up to scheme case and separator spaces. | `AuthHeaders.Authorization.parse_sound` | `AuthHeaders/Authorization.lean` |
| `WWW-Authenticate` challenges round-trip. | `AuthHeaders.WwwAuthenticate.parse_render` | `AuthHeaders/WwwAuthenticate.lean` |

Only Lean's three standard axioms; `native_decide` 0.

## Standards

| Document | What this package implements |
|---|---|
| [RFC 9110 §11](https://www.rfc-editor.org/rfc/rfc9110#section-11) | The authentication framework: credentials and challenges. |
| [RFC 7617](https://www.rfc-editor.org/rfc/rfc7617) — Basic | `Basic` credentials (§2). |
| [RFC 6750](https://www.rfc-editor.org/rfc/rfc6750), [RFC 9449](https://www.rfc-editor.org/rfc/rfc9449) | `Bearer` (§2.1) and `DPoP` (§7.1) credentials. |

Split out of formality-parse on 2026-11-14 ; the namespaces are `AuthHeaders.Authorization` and `AuthHeaders.WwwAuthenticate`.
Everything it claims is checked by `lake build`.

## Depending on it

`formality-auth-headers` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-auth-headers"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-auth-headers"
```

or in a `lakefile.lean`:

```lean
require «formality-auth-headers» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-auth-headers"
```

It requires `formality-rfc9110`, `formality-rfc4648`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
