-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import NdugueoNative
import ImportGuard

/-!
# `NdugueoNative.All`: the audit root

Plain, like `Ndugueo.All`: the package root plus the layering checks that
refuse inside a `module` (`#forbid_runtime_imports`). The census (`fl-audit`)
is rooted here; the trust root is `NdugueoNative`.

## What this package adds to an app's run-time closure

`Std.Http`'s server (`Std.Http.Server.*`), its HTTP/1.1 protocol machine
(`Std.Http.Protocol.*`) and its transport (`Std.Http.Transport`): exactly what
`ndugueo` is pinned to be free of (`Ndugueo.All`). The check below is
the same rule on this package's server, and it fails — the guard sees the
native host, so the passing checks in `Ndugueo.All` are not vacuous. Until
2026-11-11 this witness was in `Ndugueo.All`, about `Ndugueo.Server`. -/

/--
error: layering violation: the run-time import closure of NdugueoNative.Server contains [Std.Http.Transport], under forbidden root(s) [Std.Http.Transport]; the first is reached as NdugueoNative.Server → Std.Http.Server → Std.Http.Server.Connection → Std.Http.Transport
-/
#guard_msgs in
#forbid_runtime_imports from NdugueoNative.Server : Std.Http.Transport
