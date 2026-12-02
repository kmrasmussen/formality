#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-program.sh — the seal-less dispatcher and the PEP as a program,
# repeatable.
#
# U1–U3 are wrong decisions about state at a server with no seal, refused by
# `Mcp.Principal`/`Mcp.Unsealed`'s theorems; P1 is a PEP program that does more
# than its one transaction, refused by `McpAuthz.programExec_eq`/`_trace` (Ndugueo's binding of `execLoaded`); C1
# is the dispatcher's closure reaching OpenSSL again, refused by `McpNdugueoGuards`'
# `#forbid_runtime_imports` pins.
#
# R1–R7: the guarded program route. R1/R2 are closure regressions (`McpNdugueoGuards` pins); R3–R6 wrong routes
# or admissions refused by `McpProgram.Route`'s and `McpHttp.Program`'s
# theorems; R7 a defect no theorem reaches (the program route reading the
# wrong header into the endpoint's request), killed by the differential drive
# `mcpndugueotest` runs (`McpProgramDriveChecks`). Run from ndugueo-mcp/ inside `nix develop`,
# under a memory cap.
#
#   tool/mutations-program.sh           preflight, baseline build, every mutation
#   tool/mutations-program.sh --check   preflight only (seconds, no build)
#   ONLY=U1 tool/mutations-program.sh   just U1
#
# The driver is formality-core/tool/mutation-driver.sh.
# The program route (R), the Worker's admissions (W) and the introspecting
# admission (I) are below; the seal-less dispatcher's and the PEP's entries are
# the protocol and authorization core's own tables.
MUT_LIBS=(McpNdugueo McpNdugueoGuards)
mutations() {
# R1: the reply type reaches the role's umbrella — the native guard and
# the introspection client with it (for `challengeStatus`). The role's Ndugueo
# half is `OauthRsNdugueo` (this package), whose umbrella imports the native
# host, and `Reply` needs only its `Guard`.
mutate "R1 McpHttp.Reply imports the role's umbrella (the native guard with it)" McpNdugueo/Http/Reply.lean \
  'public import OauthRsNdugueo.Guard' \
  'public import OauthRsNdugueo' breaks
# R2: the program route imports the native endpoint (say, for `replyAt`).
mutate "R2 McpProgram.Route imports McpHttp" McpNdugueo/Program/Route.lean \
  'public import McpNdugueo.Http.Origin' \
  'public import McpNdugueo.Http.Origin
public import McpNdugueo.Http' breaks
# R3: the program route without the Origin screen — the guard-as-provider order.
mutate "R3 the program route has no Origin screen" McpNdugueo/Program/Route.lean \
  '    (guardedEndpoint extra readsOk (originScreen policy (originDeclared extra)) originScreenRefusals
      (originScreen_declared policy (originDeclared extra)) adm server unsealed policy path toReply hc)' \
  '    (guardedEndpoint extra readsOk (fun _ => none) [] (fun _ _ h => by cases h) adm server unsealed
      policy path toReply hc)' breaks:guardedRoute_origin_refused
# R4: a refused admission still reads the endpoint's clock before answering.
mutate "R4 a refused admission performs an operation of its own" McpNdugueo/Program/Route.lean \
  '  | .error r => pure r' \
  '  | .error r => do let _ ← Effect.now hc; pure r' breaks:answer_refused
# R5: the program route decodes its body as JSON — the native route takes it raw.
mutate "R5 the program route's body format differs from the native route's" McpNdugueo/Program/Route.lean \
  '    reads := reads ++ extra, readsOk := readsOk, bodyFormat := .raw' \
  '    reads := reads ++ extra, readsOk := readsOk, bodyFormat := .json' breaks:handWrittenProgramRouteAt_prepare
# R6: local verification asks the registered operation anyway.
mutate "R6 a locally verified caller is re-established by the registered operation" McpNdugueo/Http/Program.lean \
  '  | .done a => pure (.ok a)' \
  '  | p@(.done _) => Effect.call (establishRegistration _ e) p hk' breaks:establishProgram_done
# R7: the endpoint's request reads Mcp-Method where Mcp-Name belongs.
mutate "R7 the program route reads the wrong header as Mcp-Name" McpNdugueo/Program/Route.lean \
  '    mcpName := field (ctx.header nameHeader
      (declaresSingletonHeader_append extra nameHeader (by decide)))' \
  '    mcpName := field (ctx.header methodHeader
      (declaresSingletonHeader_append extra methodHeader (by decide)))' suite:mcpndugueotest
# W1–W6: the Worker-linkable
# admission. W1–W4 closure regressions (`McpNdugueoGuards`), W2 the wall itself
# coming back through formality-jose; W5 a Worker verdict that refuses unlike
# the native guard (`verdictSpec`); W6 a rendering no theorem fixes, killed by
# the drive (`McpProgramDriveChecks`, the Worker admission against the native
# local grant).
mutate "W1 the admitted caller's MCP module imports the native token guard" McpNdugueo/Program/Certified.lean \
  'public import OauthRs.Certified' \
  'public import OauthRs.Certified
public import OauthRs.Verified' breaks
mutate "W2 the wall returns: JWA's keys beside OpenSSL's RSA verifier again" ../formality-jose/Jose/Rfc/Rfc7518.lean \
  'public import Crypto.RsaKey' \
  'public import Crypto.Rsa' breaks
mutate "W4 the Worker admission imports the native bearer check" McpNdugueo/Program/Worker.lean \
  'public import Oauth.AsKeys.Core' \
  'public import Oauth.AsKeys.Core
public import OauthRs.Verified' breaks
mutate "W5 the Worker refuses a bad token with a bare 401 (no challenge)" McpNdugueo/Program/Worker.lean \
  '  (Oauth.ResourceServer.judgeBearer x r now).mapError fun err => McpHttp.challengeReply (e.judgedChallenge err)' \
  '  (Oauth.ResourceServer.judgeBearer x r now).mapError fun err => .message 401 (Mcp.encodeError none (.invalidRequest err.describe))' breaks:verdictSpec
mutate "W6 a refusal decided after the guard is sent with no RFC 6750 body" McpNdugueo/Http/Reply.lean \
  '  .refused (.json ⟨(Oauth.ResourceServer.challengeResponse c).body,
    Nat.le_trans (Oauth.ResourceServer.challengeResponse_body_depth c) (by decide)⟩) c' \
  '  .refused .empty c' suite:mcpndugueotest
# I1–I7: the Worker's introspecting admission. I1 the shared
# judge admitting a DPoP-bound answer; I2 the program door's refusal losing its
# RFC 6750
# description; I3 the mint at a made-up instant; I4 the answer's claims read
# from the delivered JSON when present (formality-oauth's `signedAnswerSpec`
# property); I5 the request sent to another target than the pinned endpoint;
# I6 the application's clock read instead of the world's; I7 the module
# reaching the native introspection client (closure pin). A wrong client
# secret — refusing more than the native door, which no soundness theorem
# reaches — is killed by an end-to-end run against a local authorization
# server, not a suite this driver runs.
mutate "I1 the shared introspection judge admits a DPoP-bound answer" ../formality-oauth-rs/OauthRs/Introspected.lean \
  '    | some _ => .error (e.challenge (some .invalidToken) (some AccessTokenError.boundToKey.describe))' \
  '    | some _ => .ok (.introspected i)' breaks:judgeIntrospected_ok
mutate "I2 the program door refuses an inactive token without the RFC 6750 description" McpNdugueo/Program/Introspecting.lean \
  '    pure ((Oauth.ResourceServer.judgeIntrospected (e env) r).mapError McpHttp.challengeReply)' \
  '    pure ((Oauth.ResourceServer.judgeIntrospected (e env) r).mapError fun c => McpHttp.challengeReply { c with errorDescription := none })' breaks:introspectingAdmission_inactive
mutate "I3 the answer is minted at instant 0, not the clock read before asking" McpNdugueo/Program/Introspecting.lean \
  '      pure (IntrospectedAccess.ofJwtResult cfg.identity dec v askedAt)' \
  '      pure (IntrospectedAccess.ofJwtResult cfg.identity dec v 0)' breaks:introspect_ok
mutate "I4 the claims are read from the delivered JSON when there is one" ../formality-oauth/Oauth/Rfc/Rfc7662/Core.lean \
  '  fun v _ askedAt => (IntrospectedAccess.ofJwtResult r dec v askedAt).map (·.claims)' \
  '  fun v plain askedAt => match plain with
    | some (.active c) => .ok c
    | _ => (IntrospectedAccess.ofJwtResult r dec v askedAt).map (·.claims)' breaks:fromSigned_signedOnly
mutate "I5 the introspection request goes to another target than the pinned endpoint" McpNdugueo/Program/Introspecting.lean \
  '  (HttpClient.Call.prepareAny cfg.endpoint r (some cred)).mapError toString' \
  '  (HttpClient.Call.prepareAny (cfg.endpoint.withTarget ⟨"/introspect", by decide⟩) r (some cred)).mapError toString' breaks:call_endpoint
mutate "I6 askedAt is the application's clock" McpNdugueo/Program/Introspecting.lean \
  '  let askedAt ← Effect.now hc' \
  '  let askedAt ← Effect.appNow hc' breaks:introspect_trace
# I8: a program
# that verifies, then refuses every answer — sound (refusing is), so only the
# exactness equation `McpHttp.introspect_exact` is false of it. Measured: the
# build stops first at `introspect_ok`, whose PROOF follows the program's shape
# (its statement still holds of the mutant: it never admits) — a kill by proof
# fragility, recorded as such rather than named after a property it does not
# test.
mutate "I8 the program verifies the answer, then refuses it whatever it said" McpNdugueo/Program/Introspecting.lean \
  '      pure (IntrospectedAccess.ofJwtResult cfg.identity dec v askedAt)' \
  '      pure (match v with | _ => .error .inactive)' breaks:introspect_ok
mutate "I7 the introspecting admission imports the native introspection client" McpNdugueo/Program/Introspecting.lean \
  'public import HttpClient.Declared' \
  'public import HttpClient.Declared
public import OauthRs.Introspection' breaks
# W7: a Worker admission that
# verifies and then fails closed on every token — a stub left in. It is
# SOUND: `verifyingAdmission_sound`'s statement holds of it (its proof script,
# shape-dependent, also stops at a `change` — measured, not a refusal of the
# statement). What refuses the statement is `verifyingAdmission_establish`
# (with `_exact`, `_complete`), on formality-jose's `verifyByPrim_eq_bind`.
mutate "W7 the Worker verifies, then refuses every token (fails closed, a stub left in)" McpNdugueo/Program/Worker.lean \
  '    pure (verdictReply (x env) (k env) (e env) r now)' \
  '    pure (verdictReply (x env) (k env) (e env) (.error (.signature .badSignature)) now)' breaks:verifyingAdmission_establish
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
