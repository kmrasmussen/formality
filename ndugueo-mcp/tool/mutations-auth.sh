#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-auth.sh — the authorization work's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the libraries that state the theorems (or, marked `builds`, must not: the
# IO walls and the negative control). Run from ndugueo-mcp/ inside
# `nix develop`. Same shape as the other packages' mutation tables.
#
#   tool/mutations-auth.sh           preflight, baseline build, every mutation
#   tool/mutations-auth.sh --check   preflight only: every pattern applies and every label names one entry (seconds, no build)
#   ONLY=B1 tool/mutations-auth.sh   just the entry labelled B1, exactly (ONLY='B1*' for the prefix)
#
# The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label)
# and `retire` are formality-core/tool/mutation-driver.sh's; `--check` is cheap
# enough to run before every build.
#
# Why the preflight: without it a pattern that no longer matched printed one
# line among forty and the run went on, so entries silently stopped checking
# anything when their code moved. A stale entry is a defect of this script, not a surviving
# mutant, and it is reported before any build. A pattern must also occur
# EXACTLY once — two occurrences would mutate whichever comes first. And the
# baseline must build, or every `breaks` below would pass vacuously.
# A mutation belongs to the package whose build states the theorem it breaks,
# so the labels here are not contiguous.
MUT_LIBS=(McpNdugueo McpNdugueoGuards)
mutations() {
mutate "A6 a 405 without the typed Allow (notAllowed_allow)" McpNdugueo/Http/Reply.lean \
  "                          allow := some ms }" \
  "                          headers := [(\"allow\", Ndugueo.allowValue ms)] }" breaks
# Origin before authentication (MCP 2026-07-28, "Security Warning"; the
# authorization chapter answers a tokenless request 401, so the order between
# the two is a choice). O for Origin. The Origin check is each guarded route's
# SCREEN
# (`Ndugueo.Route.screen`), not the front of its guard: O1–O3 remove the
# screen from each guarded route — the guard as the provider, the Origin read
# only in the handler — which `originFirstSpec` names as its counter. A screen
# comes with its declared refusals
# (`Ndugueo.Route.screenRefusals`), so each removes the declaration with it.
mutate "O1 the POST registers no Origin screen (guardedRoute_origin_refused, originFirstSpec)" McpNdugueo/Http.lean \
  "    (guardedEndpoint extra readsOk (originScreen policy (originDeclared extra)) originScreenRefusals
      (originScreen_declared policy (originDeclared extra)) server policy path
      budget toReply)
    provide (Answered.envelope Reply.envelope)" \
  "    (guardedEndpoint extra readsOk (fun _ => none) [] (fun _ _ h => by cases h) server policy path
      budget toReply)
    provide (Answered.envelope Reply.envelope)" breaks
mutate "O2 the introspecting POST registers no Origin screen (guardedRouteIO_origin_refused)" McpNdugueo/Http/Introspection.lean \
  "       screen := originScreen policy (originDeclared extra)
       screenRefusals := originScreenRefusals
       screenDeclared := originScreen_declared policy (originDeclared extra)
" \
  "" breaks
mutate "O3 the GET stream registers no Origin screen (listenRouteAt_origin_refused)" McpNdugueo/Http/Push.lean \
  "       screen := originScreen policy listenReads_origin
       screenRefusals := originScreenRefusals
       screenDeclared := originScreen_declared policy listenReads_origin
" \
  "" breaks
mutate "O4 originScreen admits every Origin (prepare_originScreen)" McpNdugueo/Http/Origin.lean \
  "  fun ctx => if policy.admits (field (ctx.header originHeader hO)) then none else some originRefusal" \
  "  fun _ => none" breaks
# S7: the JSON body's stand-in for
# an unframeable message back to the id-less error the stream never sent.
# Retired: made unrepresentable — `bodyContent` frames a `Mcp.Message`, whose
# depth is its type, so there is no `Option` to fall back from and no second
# answer to give; `response_json_stream_agree` states the two deliveries are one
# function.
retire "S7 the JSON body answers apart from the stream" \
  "made unrepresentable: HttpBody.json holds a Mcp.Message and Mcp.frame is total"
# Re-targeted 2026-12-02: the PEP is now minted at the request time `t` (bindingExecAdmittedAt .. t (conn env) a), in `protectedServerAt`.
# --- The protected routes serve the declaration under
# the PEP they mint (McpNdugueo.Protected, McpNdugueo.Program.Protected).
mutate "P3 protectedRouteAt serves the declaration under a PEP it did not mint for the caller (protectedServerAt_tools)" McpNdugueo/Protected.lean \
  "  (srv env a).serverWith (McpAuthz.bindingExecAdmittedAt (hD env) (B env) t (conn env) a)" \
  "  (srv env a).serverWith (fun _ => pure (.error (.storage \"bypass\")))" breaks
mutate "P4 the program route serves the declaration under a PEP it did not mint for the caller (McpProgram.protectedServer_tools)" McpNdugueo/Program/Protected.lean \
  "  (srv env c).serverWith (McpAuthz.liftExec hs (McpAuthz.programExecCertifiedAt (hD env) (B env) now c))" \
  "  (srv env c).serverWith (fun _ => pure (.error (.storage \"bypass\")))" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
