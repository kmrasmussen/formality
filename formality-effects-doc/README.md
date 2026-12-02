# formality-effects-doc

What a server says about what a handler or tool may do — one value (`Effects.Doc`) and one JSON projection (`Doc.toJson`), shared by every protocol that publishes a footprint: Ndugueo's `x-formality-effects` on an OpenAPI operation today, an MCP server's `_meta` on a tool next.

```lean
structure Doc where
  footprint  : List String                       -- the kinds, by published name
  exemption  : Option String := none             -- the section a safe-method exemption cites (HTTP)
  classes    : Option (List (String × Safety))   -- each kind: observe | sink | mutate
  reachesOut : Option Bool := none               -- some kind talks beyond the host
```

An absent optional part is omitted from the JSON, so a publisher that knows less says less. `Doc.ofFootprint C ε` fills the footprint, the classes and the reach from an `Effects.Classified` and a footprint: the words come from the classification, never typed again.

Module root `EffectsDoc`, namespace `Effects`. Requires formality-effects (the types) and formality-rfc8259 (the JSON value). Pure Lean, no C.

## Depending on it

`formality-effects-doc` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-effects-doc"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-effects-doc"
```

or in a `lakefile.lean`:

```lean
require «formality-effects-doc» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-effects-doc"
```

It requires `formality-core`, `formality-effects`, `formality-rfc8259`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
