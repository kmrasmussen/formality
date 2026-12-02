-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Authz.Grant
public import Authz.Store
public import Authz.DelegatedWrite
public import Authz.DelegatedWriteTeeth
public import Authz.ScopeOrder
public import Authz.Supersede
public import Authz.App
public import Authz.Prog
public import Authz.Detail
public import Authz.Consent
public import Authz.Pdp
public import Authz.Pep
public import Authz.Endpoint
public import Authz.System
public import Authz.Attenuation
public import Authz.Delegation
public import Authz.Exchange
public import Authz.Rar
public import Authz.Rar.Sum
public import Authz.Detail.Registry
public import Authz.Pep.Introspected
public import Authz.Slice
public import Authz.Introspected
public import Authz.Ident
public import Authz.Ownership

public section
@[expose] section

/-!
# formality-authz — RAR grants, an AuthZEN-shaped PDP, and a PEP you can prove things about

The layer is generic over the application (since 2026-10-18): `Authz.App` is
what an app declares, `Authz.Prog` the one PEP and its theorems for every app
(`run_trace`, `interp_admitted`, `run_footprint_refused`), and `Authz.Pep` the
first application's instance. The headline results are `Authz.run_sound`,
`Authz.sendEndpoint_exact` and `Authz.reachable_sound` — since 2026-10-14
stated over `VerifiedAccess` — and the separate SQLite package carries them to
the INSERTs a database executes.
-/
