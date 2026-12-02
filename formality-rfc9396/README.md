# formality-rfc9396

RFC 9396 Rich Authorization Requests for Lean 4: `authorization_details` as typed values rather than a JSON blob — the envelope's typed refusals, a registry that dispatches an entry by its REQUIRED `type`, the attenuation preorder §6.1 leaves to each type, and the stored-decoding rule, with the "unknown type MUST be refused" rule as a `Formality.Spec`. It sits on `formality-oauth`, which imports none of it.

## What it is

RFC 9396 lets a client ask for authority that a scope string cannot express: a
payment of at most 50 EUR to a named payee, a booking between two dates. The
request carries `authorization_details`, a non-empty JSON array of objects,
each with a REQUIRED `type` that "determines the allowable contents of the
object" (§2). The RFC fixes the envelope and deliberately leaves the algebra to
each type: "there is no standardized mechanism to compare two arbitrary
authorization detail requests" (§6.1).

This package is that envelope, with nothing above it:

| module | what it holds |
|---|---|
| `Rfc9396.Envelope` | `RarError` — every case is §5's `invalid_authorization_details` — and the three member readers every type needs (`Members.field`, `strings`, `nat`) |
| `Rfc9396.Registry` | `Order` (§6.1's preorder, with pointwise `AllLe`), `Registry D` (a party's types, strict per-type decoder, encoder, `locations`, order), `decodeEntry` (dispatch by `type`, a repeated `type` refused), `decodeRequestJson` (§2's non-empty array), `decodeStoredJson` (`[]` is a grant with no entries), and the theorem that a type is advertised exactly when it is dispatched |
| `Rfc9396.Theory` | `unknownTypeSpec`: §5's "MUST refuse any unknown type" as a `Formality.Spec`, whose counter is the liberal decoder that skips what it does not understand |

The laws are fields of `Registry`: a decoder that disagrees with its `typeOf`,
or an order that is not a preorder, does not elaborate.

## Where it came from

The RFC half of `formality-authz`'s `Authz.Rar`, copied here by the extension
split (step 4 of `formality-oauth/EXTENSIONS-DESIGN.md`) with its
names and theorem statements unchanged, so the oracle for the move is `git
diff` on the extracted lines. The consent screen, narrowing, `admitsUsed`,
`implied` and the ledger's keying are a platform's and stayed in
`formality-authz`; the OAuth bindings — the parameter as a string, the token
response member, the introspection member, the metadata member — are
`Rfc9396.Oauth`, which lands with the base's remaining slots.

## The layering is a build fact

`formality-oauth` is the base: RFC 6749, 6750, 7636, and the slots an extension
sits on (`Oauth.Extension`). This package requires it; it does not require this
package, so `import Rfc9396` inside the base **does not resolve** — the
direction is a property of the build graph, not a convention a reviewer checks.
`Rfc9396.All` adds the guard that the boundary stays data: nothing here reaches
HTML, the ORM, routes, a platform's grant model or OpenSSL.

## Build

Part of the Formality monorepo; built through Bazel with
`formality-bazel/bin/fbz`, and gated by `gate.json` beside this file. There is
no test executable: every claim is a theorem, a `Spec` or a `#forbid_imports`
guard, so `lake build` is the whole check.

## Depending on it

`formality-rfc9396` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-rfc9396"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-rfc9396"
```

or in a `lakefile.lean`:

```lean
require «formality-rfc9396» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-rfc9396"
```

It requires `formality-core`, `formality-jose`, `formality-oauth`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
