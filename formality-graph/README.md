# formality-graph

Finite directed graphs, and `Dag α`: a graph that carries a rank certificate and the proofs that it is acyclic, closed (no dangling edge) and duplicate-free, however it was built. It is the lowest layer a DAG can live in — pure Lean, no FFI, no C, depending only on [formality-core](../formality-core) — so that every part of a program that keeps a DAG (commits, prerequisites, issues, scopes) shares one theory instead of writing its own.

## Status

Working. The arrow convention is that `a → b` means "`a` depends on `b`": a commit on its parent, a module on an import, a migration step on its parent, a card on its prerequisite. Writing it down once here is the point, so the same theorem about an edge is not re-derived with the arrow reversed in each application.

Proved, among others:

* `Digraph.acyclic_addEdge_iff` — adding `a → b` to an acyclic graph keeps it acyclic exactly when `b` does not already reach `a`;
* `Ranked.acyclic` — a rank strictly decreasing along every edge proves acyclicity; an accepted edge gets its new certificate by construction, not by search;
* `Dag.reaches_iff` — the bounded search decides reachability; `Digraph.reaches_iff` decides it on any finite digraph, cycles included (`Graph.Decide`);
* `Graph.Partial` — graphs queried one node at a time, where "unknown" is a value: a budgeted closure proved sound and complete (`close_sound`, `close_complete_extends`, `mem_close_iff`), and the bridge `reach_toPartial_iff` from a held `Digraph`;
* `Graph.Load` — `Dag.ofListsFast` builds the same graph as `Dag.ofLists`, with the same refusals and errors (`ofListsFast_graph`), and every query depends only on the graph (`SameGraph`).

The honest wall: that `Dag.ofLists` loads *every* acyclic, closed, duplicate-free row set is not proved (soundness is by construction); `levels` is not proved to be a partition of the nodes in order, only that a dependency sits at a strictly lower level; and lookups are linear on association lists, deliberately. `reachF` and `pathF` are the SPECIFICATION a memoised search would be proved against; at the sizes this library is used for they are also fast enough to run.

## What is here

| module | what it owns |
|---|---|
| `Graph.Basic` | `Digraph α`, `Reach`, `Acyclic`, `Closed`, `Walk`, and the `assoc` lemmas everything rests on |
| `Graph.Edge` | `addEdge` / `removeEdge` on digraphs, and `acyclic_addEdge_iff` |
| `Graph.Rank` | `Ranked`, `Ranked.acyclic`, and the bounded searches `reachF` / `pathF` / `depthF` with their soundness and completeness |
| `Graph.Dag` | `Dag α`: graph, rank table and proofs; `addNode`, `addEdge`, `removeEdge`, `reaches`, `path?`, `dependencies`, `dependents`, `depth`, `levels`, `ofLists` |
| `Graph.Spec` | the `Formality.Spec`s on the edge decision, and `unknownIsNotNoSpec` on partial graphs |
| `Graph.Partial` | graphs queried one node at a time, the budgeted `close`, `Verdict` / `decideReach`, and the bridge from `Digraph` |
| `Graph.Walk` | the fuelled breadth-first walk over a held graph, with `walkAux_extends` and `walk_mem_nodes` |
| `Graph.Load` | `Dag.ofListsFast` and `Dag.dependenciesFast`, with the theorems that they answer as `ofLists` and `dependencies` do |
| `Graph.Decide` | `Digraph.reaches`, which decides `Reach` on any finite digraph, cycles included, and `Digraph.ofPairs` |

## The rank is a certificate, not a search

`Dag.addEdge` must produce a rank for the new graph. It is built, not searched for: every node that reaches `a` moves up by `rank b + 1`, which lifts `a` above `b`, and every old edge keeps decreasing because "reaches `a`" is closed backwards along edges. So a correct edge is never refused because a heuristic gave up. The table is materialised at each step rather than kept as a closure, so evaluating a rank after a thousand edits does not replay a thousand graphs.

## Building and using

```
lake build            # Graph, graphtest
lake exe graphtest    # the DAG operations on concrete graphs, the exact refusals, and ofListsFast against ofLists
```

The suite runs the operations the theorems describe on concrete graphs, pins the exact refusal (which row, which cycle) that a caller shows a person, and compares `ofListsFast` with `ofLists` on every refusal kind — including checking that the fast path is taken rather than the fallback. It is exported with the package, so it runs from the released tree.

## Depending on it

`formality-graph` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-graph"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "formality-graph"
```

or in a `lakefile.lean`:

```lean
require «formality-graph» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "formality-graph"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
