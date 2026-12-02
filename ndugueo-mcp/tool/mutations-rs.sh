#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-rs.sh — the resource-server role's Ndugueo half: hand mutations.
#
# Each `breaks` mutation must break the build of the libraries that state the
# theorem it breaks (`McpNdugueo`, whose `OauthRsNdugueo.*` modules
# hold them, and `McpNdugueoGuards`, which pins `verified`'s keys). The driver,
# its exit codes and `retire` are formality-core/tool/mutation-driver.sh's; the
# table's `--check` is cheap enough to run before every build.
#
# A mutation belongs to the package whose build states the theorem it breaks.
# The labels are unique across the tables — no two tables print one id for
# different edits — and comments are the entries' own.
MUT_LIBS=(McpNdugueo McpNdugueoGuards)
mutations() {
# B2: the Bearer guard verifies with the check that ignores cnf (§7.2).
# `verified_ok`, whose statement names the check the guard's body calls.
mutate "B2 the Bearer guard verifies with the check that ignores cnf (§7.2)" OauthRsNdugueo/Verified.lean \
  '  fun _ ctx => (admitAt (VerifiedAccess.verifyPublishedBearer x k) e ctx.time? (ctx.authorization h)).mapError challengeRefusal' \
  '  fun _ ctx => (admitAt (VerifiedAccess.verifyPublished x k) e ctx.time? (ctx.authorization h)).mapError challengeRefusal' breaks:verified_ok
# R13: the token guard takes keys of any issuer — RFC 9068 §4's "the keys
# provided by the authorization server" unenforced. `VerifiedAccess` and
# `Oauth.AsKeys` are indexed by an `Oauth.Issuer`, so the relaxation is a
# well-formed definition; `verified_ok`, whose proof states the case over the
# check the guard's body names, refuses it. The `#guard_msgs` block is
# `McpNdugueoGuards`'; by build order
# (an error in `McpNdugueo` stops `McpNdugueoGuards`) it is never reached.
mutate "R13 Oauth.ResourceServer.verified takes keys of any issuer" OauthRsNdugueo/Verified.lean \
  'def verified {Env : Type} {rs : Reads} (x : Expected) (k : AsKeys x.issuer) (e : Endpoint)
    (h : rs.declaresAuthorization = true) :
    Env → RequestContext rs → Except Ndugueo.Refusal (VerifiedAccess k.keys x) :=
  fun _ ctx => (admitAt (VerifiedAccess.verifyPublishedBearer x k) e ctx.time? (ctx.authorization h)).mapError challengeRefusal' \
  'def verified {Env : Type} {rs : Reads} {i : Oauth.Issuer} (x : Expected) (k : AsKeys i) (e : Endpoint)
    (h : rs.declaresAuthorization = true) :
    Env → RequestContext rs → Except Ndugueo.Refusal (VerifiedAccess k.keys x) :=
  fun _ ctx => (admitAt (VerifiedAccess.verifyBearer k.keys x) e ctx.time? (ctx.authorization h)).mapError challengeRefusal' breaks:verified_ok
# N4–N7: the token guard's instant is the dispatcher's reading for
# the request (`Ndugueo.RequestTime`), never an application clock.
mutate "N4 verified judges every token at the epoch (the default-zero app clock; verified_ok, verified_unstamped)" OauthRsNdugueo/Verified.lean \
  "  fun _ ctx => (admitAt (VerifiedAccess.verifyPublishedBearer x k) e ctx.time? (ctx.authorization h)).mapError challengeRefusal" \
  "  fun _ ctx => (admit (VerifiedAccess.verifyPublishedBearer x k) e 0 (ctx.authorization h)).mapError challengeRefusal" breaks
# RFC 9449 §7 at the resource server (`OauthRs.DPoP`, and §7.2 on the Bearer
# guards).
mutate "D1 the dual route's bearer arm ignores cnf" OauthRsNdugueo/DPoP.lean \
  '  match h : VerifiedAccess.verifyPublishedBearer x k t.value now with' \
  '  match h : VerifiedAccess.verifyPublished x k t.value now with' unrepresentable
mutate "D2 an admitted proof is not kept: the store's log is handed back unchanged (§11.1)" OauthRsNdugueo/DPoP.lean \
  '    | .ok b => (.ok (.dpop b), b.proof.after)' \
  '    | .ok b => (.ok (.dpop b), log)' breaks:decideDual_ok
mutate "D3 a refused proof is answered in the Bearer challenge (§7.2's which-challenge rule)" OauthRsNdugueo/DPoP.lean \
  '  e.dualDPoP p err.challengeError err.describe' \
  '  e.dualBearer p .invalidToken err.describe' breaks:dpopRefusal_placement
mutate "D4 two DPoP fields: the request is admitted on its token alone, no proof checked (§4.3 step 1)" OauthRsNdugueo/DPoP.lean \
  '  | .present (.dpop _), .repeated _ =>
    .error (e.dualDPoP p .invalidRequest "more than one DPoP header field (RFC 9449 §4.3)")' \
  '  | .present (.dpop t), .repeated _ => .ok (.bearer t)' breaks:decideDual_repeated_proof
mutate "N5 admitAt judges a request with no time at the epoch (admitAt_ok, unstampedSpec)" OauthRsNdugueo/Guard.lean \
  "  | some t, f => admit verify e t.now f
  | none, f => e.unstamped f" \
  "  | some t, f => admit verify e t.now f
  | none, f => admit verify e 0 f" breaks
# N6's killer is unstampedSpec's own `satisfies`, in the edited declaration —
# so named. A verdict given as a line number in a dependency's file would be
# vacuous: the classifier failing to find that file names nothing.
mutate "N6 unstampedSpec.impl := appClockGuard" OauthRsNdugueo/Guard.lean \
  "  impl := admitAt" \
  "  impl := appClockGuard" breaks:unstampedSpec
mutate "N7 the introspection-era guard judges a request with no time at the epoch (guardAt_ok, provide_unstamped)" OauthRsNdugueo/Introspection.lean \
  "  | some t, f => adm.guard e t.now f
  | none, f => e.unstamped f" \
  "  | some t, f => adm.guard e t.now f
  | none, f => adm.guard e 0 f" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
