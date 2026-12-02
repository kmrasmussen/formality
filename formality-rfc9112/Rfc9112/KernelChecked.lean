-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112.KernelChecked.ResponseHead
import Rfc9112.KernelChecked.HeadTooMany
import Rfc9112.KernelChecked.HeadMaxRead
import Rfc9112.KernelChecked.Request
import Rfc9112.KernelChecked.Chunked
import Rfc9112.KernelChecked.Trailers
import Rfc9112.KernelChecked.Framing

/-!
# RFC 9112, evaluated by the kernel — on the parsers that run

Every theorem under `Rfc9112/KernelChecked/` is a closed fact about this package's
**real** readers (`parseResponseHead`, `parseRequestHead`, `decodeChunked`, and the
old readers the `Formality.Spec`s keep as counters), checked by the kernel's
evaluator (`decide +kernel` / `kernel_decide`): no `native_decide`, no compiler trust.

**Plain, not a `module`**, and that is the whole reason these files exist.
Evaluating a parser in the kernel needs the body of every `Parse.Core` combinator it
is built from, and those bodies are not exported: formality-parse exposes interface,
and its combinators are reached through `Parse.Laws`, not unfolded. The same holds
of this package's own readers: their bodies are hidden, and what they read is stated
in their laws. A module cannot evaluate a body it cannot see; a plain file imports
every body. Every *general* theorem of the package — the ones quantified over
inputs — is proved in the modules from the laws; only these closed vectors, and the
Specs whose `rejects` is a closed evaluation of the counter, need the bodies.
`Rfc9112.All`, the census root, imports this umbrella, so the library builds it and
the census counts it. formality-rfc8259's `Rfc8259/KernelChecked.lean` and
formality-url's `Url/QueryKernel.lean` are the same arrangement.

**Why six files (2026-12-02).** One file held every closed evaluation and its
elaboration peaked at about 8.2 GiB, over the executors' per-action memory guard,
so it was killed whenever it was not a cache hit. Each kernel evaluation of a
parser is an independent closed term; nothing in one needs another, so they are
split by subject (response head, head bounds, request head, chunked, trailers,
framing). Same theorem names and namespaces as before the split.

What would let these return to the modules: either a proof of each from the
laws (a symbolic run over a concrete input — possible, and long), or a
deep-embedded parser whose interpreter is exposed. Proposed, not done.
-/
