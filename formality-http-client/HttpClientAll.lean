-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient
public import HttpClient.Live.Http1
public import HttpClient.Live.Confidential
public import HttpClient.Live.Bearer
public import HttpClient.Live.Peer
public import HttpClient.Live.Fetch
public import HttpClient.Registration

/-!
# `HttpClientAll` — the whole package, as one import

A release's umbrella package imports one root per package (that is what its
generated `lakefile.toml` and root module do, so `lake build` at the mirror's
root builds the whole release). This module is that root for
formality-http-client: `HttpClient` (the pure layer), and the native modules
under `HttpClient.Live` — the HTTP/1.1 verbs over a transport, a credential's
connectors, the bearer request, a configured peer and `fetch` — plus the
declared `http.fetch` binding.

The two audit roots are deliberately not imported: `HttpClientAudit` runs
`#print axioms` pins, which belong to this package's build and not to every
consumer's, and `HttpClient.Http1.KernelChecked` is a kernel run of the
response reader, kept in a library of its own. `lake build` in this directory
builds both, as it builds every default target.
-/
