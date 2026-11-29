#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-oauth-rs's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; `breaks` ones must BREAK
# the build of the `OauthRs` library, where the theorems that rule them out are
# stated; `builds` ones are caught elsewhere, named in their comment. Run
# inside `nix develop`, under a memory cap (CLAUDE.md, "Cap build memory").
# The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's; the gate runs `--check`.
#
# This package is the PURE role: mutations of the web framework's guard, the
# DPoP route and the clock belong to the layer above, with the theorems they
# break — a mutation belongs to the package that holds the theorem it breaks,
# so a table left behind would grep a name that no longer exists and kill
# nothing.
MUT_LIBS=(OauthRs)
mutations() {
# B1: the bearer guard answers a repeated Authorization 401 invalid_token —
# the reading RFC 6750 §3.1's table rules out. `admit_table`, `bearerTableSpec`,
# `admit_malformed`.
mutate "B1 a repeated Authorization answered 401 invalid_token" OauthRs/Bearer.lean \
  '  | .repeated _ => .error (e.challenge (some .invalidRequest) (some "Authorization header sent more than once"))

/-- Whatever `admit` lets through' \
  '  | .repeated _ => .error (e.challenge (some .invalidToken) (some "Authorization header sent more than once"))

/-- Whatever `admit` lets through' breaks
# B4: the Worker-linkable module reaches the native verifier. The
# `Oauth.Rfc.Rfc9068` umbrella is pure and the native host is the package
# `OauthOpenssl`, which this package does not require at all, so
# `import OauthOpenssl` does not resolve here: that mutant is unrepresentable
# by the missing `require`, the strongest form. What a
# module of the pure role can still reach by mistake is the relying-party
# flow, which `formality-oauth` holds; that is the import the pin must refuse.
mutate "B4 OauthRs.Bearer imports the relying-party flow (Oauth.State)" OauthRs/Bearer.lean \
  'public import Oauth.Rfc.Rfc9068.Core
' \
  'public import Oauth.Rfc.Rfc9068.Core
public import Oauth.State
' breaks .:OauthRs
# B5: the admitted evidence's module imports the native token guard.
# The native token guard is another package's and its import does not resolve
# here; PKCE is the relying-party module the pin names.
mutate "B5 the admitted evidence's module imports PKCE (Oauth.Rfc.Rfc7636)" OauthRs/Certified.lean \
  'public import Oauth.Rfc.Rfc7662.Core
' \
  'public import Oauth.Rfc.Rfc7662.Core
public import Oauth.Rfc.Rfc7636
' breaks .:OauthRs
# B6: the bearer judge forgets RFC 9449 §7.2 — a DPoP-bound token admitted as
# a bearer token, on every host that judges through it. The
# judge runs the generic rule (`Oauth.SenderConstraint.refuseBound`); B6 is now
# the projection it reads the binding through.
mutate "B6 the bearer judge admits a DPoP-bound token (reads no binding)" OauthRs/Bearer.lean \
  '  | .ok vj => Oauth.SenderConstraint.refuseBound (fun v => v.claims.cnf) .boundToKey (VerifiedAccess.ofJwt x vj now)' \
  '  | .ok vj => Oauth.SenderConstraint.refuseBound (fun _ => (none : Option Jose.JwkThumbprint)) .boundToKey (VerifiedAccess.ofJwt x vj now)' breaks:judgeBearer_unbound
# N1–N7: the subject is the role's, so the table is the role's, and the labels
# are distinct from the layer above's so no two tables print the same id for
# different edits.
mutate "N1 a refusal without the resource_metadata pointer (admit_challenge_points)" OauthRs/Bearer.lean \
  "  { resourceMetadata := some e.metadataUrl, scope := e.advertisedScopes.strings, error, errorDescription := why }" \
  "  { resourceMetadata := none, scope := e.advertisedScopes.strings, error, errorDescription := why }" breaks
mutate "N2 a token that does not verify is a 403, not a 401 (admit_invalid_is_401)" OauthRs/Bearer.lean \
  "    | .error err => .error (e.challenge (some .invalidToken) (some err.describe))" \
  "    | .error err => .error (e.challenge (some .insufficientScope) (some err.describe))" breaks
# N3 (MCP authorization, scopes): the document's scopes_supported.
# The 401 half has no mutant: `AdvertisedScopes` cannot hold offline_access.
mutate "N3 the RFC 9728 document publishes the caller's scopes as given, offline_access included (noOfflineAccessSpec)" OauthRs/Bearer.lean \
  "  , authorizationDetailsTypes, scopesSupported := withoutOfflineAccess scopesSupported }" \
  "  , authorizationDetailsTypes, scopesSupported }" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
