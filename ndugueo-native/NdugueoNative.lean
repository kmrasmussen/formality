-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import NdugueoNative.Server
public import NdugueoNative.Listen
public import NdugueoNative.Theory

/-!
# `NdugueoNative` — an Ndugueo app, served by `Std.Http`

The package root an app imports to serve natively. `NdugueoNative.Server` is
the native host (`run`, `runReady`, `serveWithPreconditions`, and the request
handler `handle` they install); `NdugueoNative.Theory` states what that
handler's own output guarantees.

The app itself — its routes, its `App`, the dispatcher that answers it — is
`ndugueo`'s, and nothing there knows this package exists: the import runs one
way, from this package to that one.
-/
