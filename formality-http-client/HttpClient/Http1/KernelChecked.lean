-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import HttpClient.Http1
import KernelDecide

/-!
# The HTTP client's response reader, evaluated by the kernel

formality-tls's `TlsKernelChecked` until 2026-11-19, library
`HttpClientKernelChecked` now.

`Http.parseResponseBytes_obsFold` runs the client's response reader on one
folded response, through every layer between the octets and the caller, with
the kernel's evaluator (`kernel_decide`; no `native_decide`).

**Plain, not a `module`** (2026-11-15): a kernel run of the reader needs the
body of every formality-parse combinator under it, and formality-parse does
not export them. A plain file sees every body. Same name and namespace as when it lived in
`HttpCore.lean`; the `TlsKernelChecked` library builds it, and mutation C5
builds that library. formality-rfc9112's `Rfc9112/KernelChecked.lean` is the
same arrangement.
-/

namespace Http

/-- **A folded field line is read as part of the value it continues.** The
three readings of these octets give three different answers, so the theorem
says which one the client takes: the unfolding — `X-A` is
`a   Content-Length: 1` (the CRLF and the SP after it are three SP), there is
no framing field, and the body is `ok` to the close. Reading the continuation
as a field of its own (the smuggling reading) would frame the body by
`Content-Length: 1` and return `o`; refusing it (this client until
2026-11-11) would return an error. -/
theorem parseResponseBytes_obsFold :
    (match parseResponseBytes .get
        "HTTP/1.1 200 OK\r\nX-A: a\r\n Content-Length: 1\r\n\r\nok".toUTF8 with
      | .ok r => r.status == 200 && r.body.toList == "ok".toUTF8.toList &&
          r.headers.toList == [("x-a", "a   Content-Length: 1")]
      | .error _ => false) = true := by
  kernel_decide

end Http
