-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Rfc9112
import Rfc9112.Std
import Rfc9112.Request
import Rfc9112.Response
import Rfc9112.Chunked
import Rfc9112.Trailers
import Rfc9112.Framing
import Rfc9112.Unfold
import Rfc9112.KernelChecked

/-!
# `Rfc9112.All` — everything formality-rfc9112 declares

The census root, and the package's umbrella: `Rfc9112` holds message framing
(§6) and the streaming `Feeder`; the leaves are the request and response heads
(§2–§5), chunked coding (§7.1), trailers (§7.1.2), the one framing function
every reader uses, obs-fold unfolding (§5.2) and the `Std.Http` bridge.

Plain, not a `module`, because it imports `Rfc9112.KernelChecked` — the closed
vectors the kernel evaluates on the real parsers, which need `Parse.Core`'s
bodies (that file's header). A module may not import a plain file.
-/
