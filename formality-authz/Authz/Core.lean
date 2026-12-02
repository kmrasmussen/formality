-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Authz.Ident
import Authz.Grant
import Authz.Attenuation
import Authz.Delegation
import Authz.Rar
import Authz.Rar.Sum
import Authz.App
import Authz.Prog
import Authz.Introspected
import Authz.Ownership
import Authz.Store
import Authz.DelegatedWrite
import ImportGuard

/-!
# `Authz.Core` — the half of formality-authz that knows no application

Every module here is generic in the application: its RAR registry
(`Authz.Rar.Registry D`), its operation layer (`Authz.App`). The first
application is the package's first instance, and
its modules — the `contact-landlord` type and registration, its decision, PEP
instance, endpoint, system theorem, exchange theorems, and slice — still
live in the default `Authz` library beside the core (a later split moves them
out). Until then, the boundary is this build-time fact: nothing in the
generic core's import closure is that application's.

A generic module that reaches for `ContactLandlord` (the way the registry,
the consent screen and introspection once did) now fails here,
naming the module.
-/

/-- info: import closure clear of [Authz.Detail, Authz.Consent, Authz.Pdp, Authz.Pep, Authz.Endpoint, Authz.System, Authz.Exchange, Authz.Slice] -/
#guard_msgs (whitespace := lax) in
#forbid_imports Authz.Detail Authz.Consent Authz.Pdp Authz.Pep Authz.Endpoint Authz.System
  Authz.Exchange Authz.Slice
