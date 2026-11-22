-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Crypto.Pure
import Crypto.Sha256.Vectors
import Crypto.HmacSha256.Vectors
import Crypto.Hkdf.Vectors
import ImportGuard
import Lean.Elab.Command

/-!
# `Crypto.PureAll` — the audit root of formality-crypto (the pure half)

Plain on purpose: `#forbid_imports` and the `#guard_msgs` pins below refuse
inside a `module`. Nothing should import it.

## The package boundary is the guard, and this is its second lock

formality-crypto has no OpenSSL because its lakefile requires none and none of
its files imports a module of the OpenSSL host package (Lake cannot resolve one:
the package is not a dependency). That is true of the layout; this file makes it
true of a *future edit* too. If a `require` of the host is ever added, and a
pure module starts importing a native one, this file stops elaborating.

The forbidden name is the host's whole root, `CryptoOpenssl`: the host's modules
are `CryptoOpenssl.*` and the pure ones `Crypto.*`, two roots (Lean resolves a
module's root component to one `LEAN_PATH` entry, so two packages cannot share
one), and `#forbid_imports` is a prefix test.
-/

/-- info: import closure clear of [CryptoOpenssl] -/
#guard_msgs in
#forbid_imports CryptoOpenssl
