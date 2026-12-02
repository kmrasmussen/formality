# formality-api-compat

When may an old peer of a JSON API still talk to a new one? This is the
wire-shape model of a JSON value, and of which reader refuses an undeclared
key; a checker whose empty answer is a proof that no old value is refused
(`problems_sound`); adapters for a breaking change old clients still cross;
the translation from a published JSON Schema; and the rule for publishing
schemas — requests as validated, responses open. It names no web framework:
the model is about JSON values, JSON Schemas and two readers, and any
framework's API gate can be proved against it.

## Status

Working. Split out of a web framework on 2026-11-19, where it was that
framework's `Api.*` modules: neutral in content, but a library that needed the
model (a tool protocol's core) had to depend on the framework. It moved below
the framework, and the framework depends on it. The modules are all under
`ApiCompat`:

| module | what |
|---|---|
| `ApiCompat.Shape` | `Shape`, `Reader`, `Extra` (who refuses an unknown key), `Direction`; `Accept r s v` and `Emits s v` over the JSON value; `Shape.opened` and `accept_opened` |
| `ApiCompat.Compatible` | `problems fuel r src tgt : List Problem` — the checker IS its explanation; `problems_sound`, `compatible_sound`, `request_compose`; `Teeth`, the wrong checkers it refutes |
| `ApiCompat.Translate` | `ofSchema` (a published `Json.Schema` to a `Shape`, refusing what it cannot model); the canonical JSON of a shape and back; `Direction.publish` |
| `ApiCompat.Wire` | a surface entry's request or response: a `Shape`, or the schema recorded as published when it is outside the model |
| `ApiCompat.Adapter` | `Adapt` (a program over JSON with a shape), `shapeOf_emits`, `adapted_sound`, `accounted_carries`: a breaking edge old clients still cross, with every loss stated |
| `ApiCompat.Report` | `compareWire`, `compareWireVia`: one change in words, every breaking finding a `Problem` of the sound checker |
| `ApiCompat.Oracle` | `accepts`, `Accept` executable, for differential suites against real readers |
| `ApiCompat.Theory` | the theorem index (`publicationSpec` among them), with `#print axioms` |

## Two directions, two readers

Version skew is schema evolution on the wire. A browser holding last week's
script talks to this week's server; a client that cached last release's
tool descriptors calls this release's tools.

| direction | writer | reader | compatible when |
|---|---|---|---|
| request | an OLD client | the NEW server (`Reader.server`: validate, then decode) | every value the old shape admits, the new admits |
| response | the NEW server | an OLD client (`Reader.client`: decode alone) | every value the new shape emits, the old decodes |

One checker answers both, because both are the same question with the shapes
in different seats: `problems` lists every way a value `Emits src` might fail
`Accept r tgt`, and `problems_sound` says an empty list means no value is
refused. An empty list is a proof; a non-empty one may be conservative — a
false alarm costs a human a look, a false pass costs a client.

## Publication: requests closed, responses open

A schema describes either what a server reads or what it writes. A request is published as the server validates it, so an
undeclared argument is refused rather than ignored; a response is published
with no object refusing an undeclared key, so a client that validates against
what it cached is never broken by a field the server added. `Direction.publish`
is the one function an outbound schema goes through, and `publicationSpec` is
the specification: it rejects the plausible wrong policy "publish both open".

## The honest wall

Acceptance, not meaning. An optional response field the new server stopped
sending is accepted by an old client — as absent. That is information loss,
not a crash, and a gate reports it as a note (`shapeNotes`, unverified, which
informs a reviewer and decides nothing). A theorem that claimed more would be
false.

A schema outside the fragment a derived type emits (a recursive `$ref`, a
tuple, bounded floats) is not modelled: it is recorded as published, compared
by the equality of that JSON, and a change to it is refused as unverifiable
rather than checked.

The model is measured against the real readers by a differential suite in the
workspace this package is exported from — that suite drives a web framework's
server reader and derived codecs, so it is not part of this release; what this
release carries is the theorems and the mutation table (`tool/mutations.sh`),
whose mutations must each break the build.

## Building and using

```
lake build
```

builds the library from the package directory (a declarative `lakefile.toml`).
It requires [formality-json-schema](../formality-json-schema) (the schema a
type publishes, `Json.Schema.opened`), [formality-json](../formality-json)
(the codec instances), [formality-rfc8259](../formality-rfc8259) (the JSON
value every shape is about), [formality-parse](../formality-parse) (a parser
that refuses a repeated member name) and [formality-core](../formality-core)
(`Formality.Spec`, the teeth of the checker). Pure Lean: no `sorry`, no
`native_decide`, no opaque, no axiom beyond Lean's three.

```lean
import ApiCompat
open ApiCompat

-- An added required request field breaks old clients; the problem says where.
#eval (problems 8 .server (.obj .nil .closed)
        (.obj (.cons "id" true .num .nil) .closed)).map (·.path)
-- [[ApiCompat.Seg.field "id"]]
```

## Depending on it

`formality-api-compat` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-api-compat"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-api-compat"
```

or in a `lakefile.lean`:

```lean
require «formality-api-compat» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-api-compat"
```

It requires `formality-json-schema`, `formality-json`, `formality-rfc8259`, `formality-parse`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
