# formality-event-stream

WHATWG HTML §9.2 `text/event-stream` (Server-Sent Events) for Lean 4: an
encoder in which a payload cannot forge an event — a name or id that could
break a line has no inhabitant, and every `data` line break is split as the
decoder will read it — and the standard's own decoding algorithm, with the
round trip proved. Imports nothing outside Lean core but formality-core's
`Formality.Spec`.

## What it is

SSE is the response-side twin of request smuggling: the frame boundary is a
blank line and the field boundary a line break, so a payload that carries a
newline can forge structure. `"data: " ++ payload ++ "\n\n"` turns the payload
`x\n\nevent: admin\ndata: forged` into two events, the second named by the
attacker.

* `data` may contain any characters; the encoder splits it at every line break
  the decoder recognises (CR LF, CR, LF) and writes one `data:` line per piece.
* An event name and an id are types (`EventName`, `EventId`) whose values carry
  the proof that they hold no CR or LF (and, for an id, no NUL). A comment (the
  heartbeat) is a `Line`, likewise.
* `decode` follows §9.2.6 "Interpreting an event stream" step by step.

Split out of formality-parse on 2026-11-14, where
it was `Parse.Whatwg.EventStream`. The module and namespace are
`Whatwg.EventStream`.

```lean
import Whatwg.EventStream
open Whatwg.EventStream

#eval encodeString [.comment { chars := "ping".toList }]   -- ": ping\n"
```

## Guarantees

| Guarantee | Theorem / Spec |
|---|---|
| The injection theorem: the lines an event encodes to are exactly its field lines and one blank line; how many depends on the event's shape, never on what its pieces contain. | `Whatwg.EventStream.encode_lines` |
| The round trip: decoding an encoded sequence of frames gives back exactly its events as the decoder sees them. | `Whatwg.EventStream.decode_encode` |
| *Spec*: an encoder that interpolates the payload (the naive one above) is refuted by a kernel-evaluated payload. | `Whatwg.EventStream.encoderSpec` |

Only Lean's three standard axioms; `native_decide` 0; no `@[extern]`, `opaque`
or `axiom`.

## The honest wall

* **Byte-level decoding** (UTF-8 with replacement, §9.2.6) is the caller's: the
  decoder takes `List Char`.
* The `retry` field is produced but not surfaced; the decoder ignores it.
* **No incremental decoding**: `decode` reads a whole body.
* One deliberate projection: the DOM's `lastEventId` persists across events;
  `Wire.id` is the value this event's block set, and `lastEventIds` recovers the
  DOM's view from it.

## Building and testing

`lake build` checks every theorem; `lake exe eventstreamtest` runs the decoder
against the specification's algorithm, case by case.

## Depending on it

`formality-event-stream` is released in the Formality mirror, https://github.com/kmrasmussen/formality, at tag `v0.5.0`
(Lean toolchain `leanprover/lean4:v4.35.0`). In a `lakefile.toml`:

```toml
[[require]]
name = "formality-event-stream"
git = "https://github.com/kmrasmussen/formality"
rev = "v0.5.0"
subDir = "formality-event-stream"
```

or in a `lakefile.lean`:

```lean
require «formality-event-stream» from git "https://github.com/kmrasmussen/formality" @ "v0.5.0" / "formality-event-stream"
```

It requires `formality-core`, which Lake takes from the same repository at the same tag: inside the mirror they are `path` dependencies, so every package at a tag is built against exactly the packages released with it. Requiring several packages from the mirror, give every `require` the same
tag: each is a clone of its own, and Lake takes a package's siblings from
whichever clone it resolves first, so two tags would mix two releases.

Licence: Apache-2.0 (`LICENSE`, `NOTICE`).
