# ndugueo-native

The native host of an [Ndugueo](../ndugueo) app: it serves the app over Lean's
own HTTP/1.1 server (`Std.Http.Server`, on libuv's TCP). Ndugueo is the app
layer and serving is secondary, so each way of serving is a package of its own,
and this is the one that runs the app in process. It holds the native server,
the theorems about that server's own output, the wire suites that drive it on a
real socket, and the two demo executables.

## Status

Working: every app in the tree that serves natively uses it, and the two demos
start and answer over a loopback socket. The main modules:

- `NdugueoNative.Server` — the host itself: reading a `Std.Http` request into a
  `RequestHead`, interpreting a planned response on `Std.Http`'s builder,
  serving static files off the event loop, the canonical-origin gate on a live
  request, and `run`/`runReady`/`serveWithPreconditions`.
- `NdugueoNative.Theory` — what `handle`, the request handler, guarantees of
  its own output: `handle_refuses_unnamed_origin`, `handle_admits_named`,
  `handle_noAuthority`. They are the same facts the dispatcher states for every
  host (`Ndugueo.Dispatch.respondGated_*`), restated of this host's `handle`, so
  a `handle` that skipped the gate breaks a proof rather than a convention.
- `NdugueoNative`, `NdugueoNative.All` — the root an app imports; and the plain
  audit root, which pins that this host's run-time closure *does* reach
  `Std.Http`'s transport. `ndugueo` is pinned to be free of it, and this check
  is the witness that the pin is not vacuous.
- The demos are not here. The notes demo moved to the SQLite package on
  2026-11-22, and the acceptance demo to the workspace's package of teaching
  demos on 2026-11-23: a host serves an app, it does not ship
  one.

The declarations keep the `Ndugueo` namespace: most of them interpret
`Ndugueo`'s own types, which dot notation needs under `Ndugueo.*`, and every
theorem name an app or a proof cites (`Ndugueo.handleAdmitted_eq_respond`,
`Ndugueo.sendDated_native`) still resolves. The module name is what says
"native"; `import NdugueoNative` in the module holding `main` is the whole
difference from another host.

## The honest wall

- What a theorem states about this host is what its output value is. That the
  server *calls* a function (the refresh, the flush before the bind, the
  protect) is not provable — no property of a result distinguishes a call that
  consulted it from one that did not — so each of those has a named mutation in
  `tool/mutations.sh` that a wire suite's check turns red, and the check is
  where the fact is pinned.
- `serveStatic` reads a whole file on a dedicated thread (`spawnBlocking`), so
  it does not stall the event loop; it still loads the file into memory before
  sending a byte, and it has neither `sendfile` nor streaming.
- libuv is not fenced out of `ndugueo`'s closure: the edge is an upstream
  import, and it is the reason this package's witness above is needed.

## Building and using

From the package directory, with `ndugueo` and `formality-core` beside it:

```
lake build                 # the library, the demos, the suites
lake exe methodtest        # HEAD, 405 with Allow, 501 — on a real socket
lake exe statustest        # the dispatcher's status lines, headers, body bounds
lake exe streamtest        # streaming responses on loopback
lake exe notes             # the notes demo (SQLite)
lake exe acceptance        # the acceptance demo
```

`methodtest`, `statustest` and `streamtest` are wire suites: each starts a
server on an ephemeral loopback port and checks the bytes that come back, so a
defect in the native host's lines of `ContextAsync` — which no theorem reaches
— fails a check rather than passing silently. `streamprobe` is the ~70 s
measurement behind the streaming limits (`Std.Http`'s idle cut, the heartbeat);
it is not a suite. `tool/mutations.sh` holds this package's hand mutations,
each of which must break the build or turn a named check red.

## Depending on it

`ndugueo-native` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.6.1`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "ndugueo-native"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.6.1"
subDir = "ndugueo-native"
```

or in a `lakefile.lean`:

```lean
require «ndugueo-native» from git "https://github.com/kmrasmussen/formality" @ "v0.6.1" / "ndugueo-native"
```

It requires `ndugueo`, `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
