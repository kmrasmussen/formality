# formality-effects

Lean's `IO` is one undifferentiated type: a handler that reads a file and one that deletes `/` look the same. This package makes an effect visible in the type, so that "this route only reads" or "this tool cannot reach the network" can be stated, checked, and — where it can be — proved. It holds two disciplines: `Effects.Eff`, a capability-indexed wrapper over `IO` whose guarantees are stated against a separate world model, and `Effects.Program`, a program as data over a signature, run by one interpreter.

## Status

Working. It is the effect layer of this project's applications: the effects of their handlers, and of their file-touching tools.

What is proved:

* **Confinement** (`Effects.Theory`). A trace whose primitives are all well classified and all inside a capability set cannot change a component outside it: `noninterference` is the general statement, `net_free_preserves_net`, `fs_free_preserves_fs`, `readOnly_preserves_fs` and `pure_changes_nothing` are its instances. The order on capability sets is a reflexive, transitive subtyping relation with a bottom and a top (`subsumes_refl`, `subsumes_trans`, `subsumes_bot`, `subsumes_top`), and `weaken` — the only way a footprint changes — never drops a capability (`weaken_never_drops`).
* **Programs as data** (`Effects.Program`). A program is a lawful monad (`LawfulMonad (Program σ ε)`), and `run` *is* `interp` at the state monad (`interp_stateM`). The interpreters are the unique functions satisfying their defining equations (`interp_unique`, `interpIn_unique`, `run_unique`), so a client proves through equations and never by unfolding a body. `index_is_evidence_not_decision` states what the footprint index is and is not.
* **The wire** (`Effects.Codec`, `Effects.Bounded`, `Effects.Boundary`). A codec's byte-level round trip (`decode_encode`) and the regression theorem that what crosses a boundary is the CBOR of the value or nothing at all, never a different value's bytes (`encode_sound`). Payload types that carry their bound (`Bytes n`, `Text n`, `Seq α n`) make the boundary total by type: on a `Sig.TotalWire` every message crosses with no `Fits` premise anywhere (`driveWire_any`).
* **Sequential equivalence** (`Effects.Serializable`). If every request performs at most one store operation, then **every** interleaving of **any** number of requests equals a sequential run in some order, with every request at the same step and hence the same responses (`serializable`, `serializable_responses`); the obligation a route author discharges is one request running alone (`lift`), the projection corollary narrows it to the part of the store a property mentions (`serializable_projected`), and `model_serializable` is the form a shared model takes.
* **The discipline is audited** (`Effects.Audit`). Three commands fail the build if a namespace forges a capability, calls `unsafeAssume`, or launders an `Eff` through `unsafe` + `unsafeCast` + `@[implemented_by]` — the last of which `#print axioms` cannot see. They are run over this package's own namespaces by `EffectsExample/AuditorControls.lean`, including the negative controls that make each command fail on purpose.

## The honest wall

What the disciplines do **not** guarantee, each demonstrated by running code (`EffectsExample/Escape.lean`, and `test/EffectsTest.lean` §5, which fails if a documented bypass silently closes):

1. **`private` is narrower than it sounds.** `by constructor; exact (io : IO Unit)` builds an `Eff [] Unit` in safe Lean, and the generated `casesOn` reads a private field. `#audit_no_forging` catches both. `Eff.unsafeAssume` is the reviewed, exported forging primitive the primitives in `Effects/Prim.lean` are built from.
2. **Capability sets are coarse.** The index says "may read the filesystem", not "may read THIS file": `EffectsExample.Handler.getConfig` reads a relative path, which is as unconstrained as its effects once were.
3. **Confinement, not information flow.** `Effects.Theory` proves which world components a computation can change; it says nothing about what values it can observe and leak (`net_free_preserves_net`'s docstring). That needs a model where the returned value is indexed too, and is the largest gap here.

`Effects.Program` answers (1) by construction — no constructor holds `IO`, so there is nothing to forge — but not (2) or (3), which it inherits at its own granularity (a database read may read any table).

## Gap list

1. **An `Eff` cannot await.** It is over `IO`; a web framework's handler is `ContextAsync`. `Eff.runIn` discharges a complete `Eff` into `ContextAsync`, but a handler that must await in the middle cannot be written as one `Eff` — it is two, with the capability set stated twice. Generalising `Eff` over a base monad needs a `LawfulMonad ContextAsync`, which Lean does not ship. **Answered for handlers by `Effects.Program`**: a program is in no monad, so `interp` at `ContextAsync` awaits each operation as it is interpreted.
2. **`EffectsExample/SiteHandler.lean` mirrors a web framework's handler shape rather than requiring the framework**, so it goes stale silently if that shape changes. Accepted: requiring the framework would make this package unbuildable whenever the framework is mid-refactor.

## What is here

| module | what it owns |
|---|---|
| `Effects.Cap` | the capability vocabulary — the security policy, deliberately small, flat and closed |
| `Effects.Footprint` | the set algebra of a footprint, over any vocabulary: the same order serves the OS capabilities and an application's effect kinds |
| `Effects.Core` | `Eff`, the indexed monad, a private constructor and the one door in (`unsafeAssume`); `ReadHandle`, resource safety without linear types |
| `Effects.Prim` | the classification table: every primitive, the capability it needs, and why |
| `Effects.Audit` | `#audit_no_unsafe_assume`, `#audit_no_laundering`, `#audit_no_forging`, `#audit_report` |
| `Effects.Theory` | the world model, well-classified traces, confinement, and the axiom audit |
| `Effects.Program` | `Program σ ε α`, its equations, the two interpreters, `toStep` |
| `Effects.Safety` | RFC 9110 §9.2.1 as a property of programs: a safe method's handler cannot mutate |
| `Effects.Registry` | a primitive another package declares, under a classification it proves |
| `Effects.Codec` | a value as deterministic CBOR (RFC 8949), with the round trip proved |
| `Effects.Bounded` | payloads that carry their bound, so their codec is total |
| `Effects.Step` | a program as a resumable step machine: it returns its next operation |
| `Effects.Boundary` | a step machine across a host boundary, as bytes, with the reference host |
| `Effects.Slots` | many programs in flight; resuming one touches no other |
| `Effects.Declared` | a registered primitive's pure half, so it can cross a boundary |
| `Effects.Local` | operations a module answers itself, beside the ones that cross |
| `Effects.Locus` | which operations touch the shared store |
| `Effects.Serializable` | every interleaving is some sequential run |

`EffectsExample/*` are checked examples: the escape the audits catch, the negative controls that make every audit and every `#guard_msgs` assertion fail on purpose, the safe-route design, and the proofs that a web framework's handler and a total wire fit.

## Handlers as programs

The design the examples work out: a route declares its footprint, and the handler is a `Program` under that footprint, so it cannot perform anything else and there is no `IO` in its type to escape through.

* A handler on a safe method takes a **safe route** type (`Effects.Safety`, `EffectsExample/SafeRoute.lean`): a route type in which a mutating footprint on `GET` cannot be written, with a `Formality.Spec` whose counter is the mistake people actually make — "opening the inbox marks the message read".
* A handler that crosses a worker boundary is a `Step` (`Effects.Step`, `Effects.Boundary`): the module never calls its host, it *returns* its next operation as bytes and is resumed with the answer's bytes, so what it can do is what its footprint permits and the host is the only thing holding `IO`.
* An `Eff` still discharges into a handler whose type is `ContextAsync (Except Err Out)` — `EffectsExample/SiteHandler.lean` pins that against a framework's actual handler shape.

## What is exposed, and why

Most definitions' bodies are private to the package: a proof elsewhere sees a name and its type, not its implementation. The bodies that stay exposed (`@[expose]`) are listed at the top of each module, and each is one of four kinds: a specification (a `Prop`, whose body is its statement); a type-level construction a dependent is typed against; a wire format (a codec, which is its encoder, decoder and nesting bound); or the effect language's semantics, which clients reach through equations rather than bodies.

## Building and using

```
lake build              # Effects, EffectsExample, effectstest, steptest
lake exe effectstest    # the discipline: permits what it should, and the escape still escapes
lake exe steptest       # the boundary alone, at the closure a Worker module would link
```

Both suites need a fresh scratch directory in `FL_SCRATCH` and refuse to run without one. `EffectsExample` is a default target on purpose: it holds the `#guard_msgs` assertions that ill-effected code does not compile, so `lake build` checks them.

Runtime code imports `Effects.Prim` (and `Effects.Theory`), not the root `Effects`: the root also imports `Effects.Audit`, whose command elaborators import `Lean`, and an executable whose import closure holds a `Lean*` module links the whole compiler — a hundred megabytes nothing outside a build needs.

Pure Lean, no FFI, no C. It depends on [formality-core](../formality-core) (`Formality.Spec` and the suite harness) and [formality-rfc8949](../formality-rfc8949) (the CBOR layer the boundary's wire is built on).

## Depending on it

`formality-effects` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-effects"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-effects"
```

or in a `lakefile.lean`:

```lean
require «formality-effects» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-effects"
```

It requires `formality-core`, `formality-rfc8949`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
