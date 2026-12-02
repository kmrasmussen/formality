#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations-auth.sh — the authorization work's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the libraries that state the theorems (or, marked `builds`, must not: the
# IO walls and the negative control). Run from formality-mcp/ in the
# workspace's development shell. The same shape as the other packages' tables.
#
#   tool/mutations-auth.sh           preflight, baseline build, every mutation
#   tool/mutations-auth.sh --check   preflight only: every pattern applies and every label names one entry (seconds, no build)
#   ONLY=B1 tool/mutations-auth.sh   just the entry labelled B1, exactly (ONLY='B1*' for the prefix)
#
# The driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label / 3 duplicate label)
# and `retire` are formality-core/tool/mutation-driver.sh's; the gate runs `--check`
# (the workspace gate's mutations step, declared in this package's own row).
#
# Why the preflight (2026-11-10): until then a pattern that no
# longer matched printed one line among forty and the run went on, so six
# entries (B1 B2 B5 B8 B12 B13) silently stopped checking anything when their
# code moved. A stale entry is a defect of this script, not a surviving
# mutant, and it is reported before any build. A pattern must also occur
# EXACTLY once — two occurrences would mutate whichever comes first. And the
# baseline must build, or every `breaks` below would pass vacuously.
# Split 2026-11-20: the entries on the Ndugueo binding and on the sign-in glue
# (B1 B2 B28 A1–A6 T1–T4 O1–O4 S7) are ndugueo-mcp's
# tool/mutations-auth.sh; this package no longer builds either.
MUT_LIBS=(Mcp McpAuthz McpHttpClient McpGuards McpKernelChecked)
mutations() {
mutate "B3 requestState bound to the binding only (principal forgotten)" Mcp/Principal.lean \
  "  mint fresh b e st := s.mint fresh (principalBinding principal b) e st" \
  "  mint fresh b e st := s.mint fresh (principalBinding \"\" b) e st" breaks
mutate "B4 principal framed without its length (ambiguous concatenation)" Mcp/Principal.lean \
  "def frame1 (s : String) : List Char := List.replicate s.length '1' ++ '0' :: s.toList" \
  "def frame1 (s : String) : List Char := s.toList ++ ['|']" breaks
mutate "B5 a PEP denial reported as a tool execution error (replyOf_refusals)" McpAuthz/Core.lean \
  "  | .error (.refused (.denied q)) => .refused (deniedRefusal (A.deniedScope q))" \
  "  | .error (.refused (.denied _)) => .failed [.text \"the grant does not cover this request\"]" breaks
mutate "B6 an authorization refusal sent as 400" Mcp/Http.lean \
  "  | .error (.unauthorized (.insufficient _ _)) => 403" \
  "  | .error (.unauthorized (.insufficient _ _)) => 400" breaks
# B7 re-targeted 2026-11-11: the resource client reads through the shared
# `Oauth.readAttributed`; the mistake still writable is answering an error
# before attributing it.
mutate "B7 the client reads error before iss" ../formality-oauth/Oauth/Rfc/Rfc8707.lean \
  '  match readAttributed p.find ps with
  | .error e => .error (.ofAttribution e)' \
  '  match readCallback ps with
  | .ok (.failure r) => .ok (.refused r.error none)
  | _ =>
  match readAttributed p.find ps with
  | .error e => .error (.ofAttribution e)' breaks
mutate "B8 the token request without resource (resource_consistent)" ../formality-oauth/Oauth/Rfc/Rfc8707.lean \
  "    , (\"code_verifier\", p.verifier.secret), (\"resource\", p.resource.toString) ]" \
  "    , (\"code_verifier\", p.verifier.secret) ]" breaks
mutate "B9 step-up with the challenged scopes only" McpHttpClient/Discovery.lean \
  "  previous ++ challenged.filter (fun s => !previous.contains s)" \
  "  challenged" breaks
mutate "B10 WWW-Authenticate quoting forgets the backslash" ../formality-auth-headers/AuthHeaders/WwwAuthenticate.lean \
  "  | c :: cs => (if c == '\"' || c == '\\\\' then ['\\\\', c] else [c]) ++ escape cs" \
  "  | c :: cs => (if c == '\"' then ['\\\\', c] else [c]) ++ escape cs" breaks
mutate "B11 the Bearer reader takes the first of two Bearer challenges" ../formality-oauth/Oauth/Rfc/Rfc6750.lean \
  "  | [b] =>" \
  "  | b :: _ =>" breaks
# B12: `Prog` became generic (K1, 2026-10-18): `.send i k` is now `.op e h k`,
# whose continuation takes the call's result `A.Ret e`. The old mutant ("map
# drops a send", `.send _ k => k.map f`) no longer typechecks — dropping the
# call would need a result nobody produced — so the type now rules it out. The
# property it pinned (relabelling a body's result changes no write:
# `Authz.interp_map`, `run_map_written`, which McpAuthz's headline uses) is
# kept under the typeable wrong map: one that performs each call twice.
mutate "B12 Prog.map performs each call twice (interp_map, run_map_written)" ../formality-authz/Authz/Prog.lean \
  "  | .op e h k => .op e h (fun r => (k r).map f)" \
  "  | .op e h k => .op e h (fun _ => .op e h (fun r => (k r).map f))" breaks
# B13 keeps onRefusal's shape (so `onRefusal_cases` still holds) and forgets
# the requested set on the 401 path only: `onRefusal_keeps` is what breaks.
# Re-targeted 2026-11-10: the one mint of `Ask` is now `authorizeFor`, and
# the Ask carries RFC 9470's acr_values/max_age.
mutate "B13 the 401 path re-authorizes without the requested scopes (onRefusal_keeps)" McpHttpClient/AuthMachine.lean \
  "  (.authorize r.challenge
     ⟨if (stepUpScopes st.requested r.challenged).isEmpty then none
      else some (stepUpScopes st.requested r.challenged), r.authn.1, r.authn.2⟩," \
  "  let prev := match r with | .unauthorized _ => [] | _ => st.requested
  (.authorize r.challenge
     ⟨if (stepUpScopes prev r.challenged).isEmpty then none
      else some (stepUpScopes prev r.challenged), r.authn.1, r.authn.2⟩," breaks
mutate "B14 every tool listed, the per-call scope check forgotten (D1')" Mcp/Server.lean \
  "            match ts.refusals.find? (·.1.val == p.name) with" \
  "            match (none : Option (ToolName × AuthzRefusal)) with" breaks
# Re-targeted 2026-12-02: the dispatcher became a plan (`.answer`/`.call`); the equation is `Mcp.serve_refused`.
mutate "B14b a refused tool answered -32602 Unknown tool (D1's counter)" Mcp/Server.lean \
  "            | some (_, r) => .answer (.done (.error (.unauthorized r)))" \
  "            | some (_, _) => .answer (.done (.error (.invalidParams s!\"Unknown tool: {p.name}\")))" breaks:serve_refused
mutate "B14c the listing filtered by scope again (D1)" McpAuthz/Core.lean \
  "  { tools := ts.map (·.compile exec)
    uniqueNames := by
      rw [List.map_map]
      exact unique" \
  "  { tools := (permittedTools scopes ts).map (·.compile exec)
    uniqueNames := by
      rw [List.map_map]
      exact (List.filter_sublist.map _).nodup unique" breaks
# B15 BUILDS, on purpose: the IO shell ignoring the machine's Ask is not
# statable ("you cannot prove that a function is called"). Ignoring the Ask
# altogether fails conformance auth/scope-step-up; THIS form (Config.scopes
# wins) passes conformance and is caught only by a deployment's own end-to-end
# drive.
mutate "B15 (the IO wall) authorize prefers Config.scopes over its Ask" McpHttpClient/Auth.lean \
  "  let scopes := ask.scopes.getD (initialScopes challenge prm)" \
  "  let scopes := cfg.scopes.getD (ask.scopes.getD (initialScopes challenge prm))" builds
# B16–B20 (2026-11-10, MCP-AUTHORIZATION-MATRIX M8/M9/M14, scope/client-priority).
mutate "B16 every DCR registration native (M9's counter)" McpHttpClient/Auth.lean \
  "    .ok { redirectUris := [cfg.redirectUri.uri], clientName := cfg.clientName, applicationType := cfg.kind
          grantTypes := cfg.grantTypes }" \
  "    .ok { redirectUris := [cfg.redirectUri.uri], clientName := cfg.clientName, applicationType := .native
          grantTypes := cfg.grantTypes }" breaks
mutate "B17 pre-registered elsewhere falls back silently (M8's counter)" McpHttpClient/Auth.lean \
  "  | none => if cfg.preRegistered.isEmpty then unregistered cfg as else .mismatch (cfg.preRegistered.map (·.1))" \
  "  | none => unregistered cfg as" breaks
mutate "B18 the person asked before dynamic registration (M14)" McpHttpClient/Auth.lean \
  "where fallback := match as.registrationEndpoint with
  | some r => .dynamic r
  | none => if cfg.userAgent.askClientId.isSome then .prompt else .none" \
  "where fallback := if cfg.userAgent.askClientId.isSome then .prompt else match as.registrationEndpoint with
  | some r => .dynamic r
  | none => .none" breaks
mutate "B19 the initial scopes ignore the challenge" McpHttpClient/Discovery.lean \
  "  | some c => if c.scope.isEmpty then prm.scopesSupported else c.scope" \
  "  | some _ => prm.scopesSupported" breaks
mutate "B20 a second mint of Grant (a token not bound to the server's AS)" McpHttpClient/Auth.lean \
  "/-! ## User agents -/" \
  "@[no_expose] def forge (g : Grant) : Grant := ⟨g.issuer, g.authorizationServers, g.issuer_mem, g.resource, [], [], g.accessToken⟩

/-! ## User agents -/" breaks
# B21 BUILDS, on purpose: a peer-chosen URL dialled as the operator's. That a
# call site passes `.peer` is not statable; the provenance is a required
# argument so it cannot be forgotten, only mis-chosen, as here.
mutate "B21 (the IO wall) AS metadata fetched as the operator's" McpHttpClient/Auth.lean \
  "    match ← fetch cfg.peers u with" \
  "    match ← fetch .operator u with" builds
# B22–B27 (2026-11-10, RFC 9728 / RFC 8414 client rows: 3.1/get, 5.2, 7.2, §3.2).
mutate "B22 get sends a POST" McpHttpClient/Url.lean \
  "  request prov .get url [] none ports" \
  "  request prov .post url [] none ports" breaks
mutate "B23 the metadata steps handed a POST" McpHttpClient/Auth.lean \
  "def metadataGet : MetadataGet := fun prov url => get prov url" \
  "def metadataGet : MetadataGet := fun prov url => post prov url \"\" \"application/json\"" breaks
mutate "B24 a re-authorization after a 401 drops its challenge (discover once)" McpHttpClient/AuthMachine.lean \
  "  (.authorize r.challenge" \
  "  (.authorize (match r with | .unauthorized _ => none | _ => r.challenge)" breaks
mutate "B25 an authorization asks for a scope nobody named" McpHttpClient/AuthMachine.lean \
  "      else some (stepUpScopes st.requested r.challenged), r.authn.1, r.authn.2⟩," \
  "      else some (stepUpScopes st.requested r.challenged ++ [\"offline_access\"]), r.authn.1, r.authn.2⟩," breaks
mutate "B26 the RFC 9728 reader acts on a parameter it does not understand" ../formality-oauth/Oauth/Rfc/Rfc9728.lean \
  "  let scopesSupported ← optArr get \"scopes_supported\"
  return" \
  "  let scopesSupported ← optArr get \"scopes_supported\"
  if (get \"signed_metadata\").isSome then throw .badJson
  return" breaks
# B27 RETIRED 2026-11-28: "the RFC 9728 reader accepts a
# document naming no authorization server". The record's member is an
# `Oauth.AuthorizationServers` now, so a reader that accepted one and held it
# cannot be written — there is no `AuthorizationServers` for `[]` to return.
# The property moved to `Oauth.authorizationServersSpec` (counter: the
# pre-2026-11-22 reader, kernel-refuted) and to formality-oauth's O61/O62.
retire "B27 the RFC 9728 reader accepts a document naming no authorization server" \
  "made unrepresentable 2026-11-28: Oauth.ResourceMetadata.authorizationServers is an Oauth.AuthorizationServers; the refusal is Oauth.authorizationServersSpec"
# The client side of the token (2026-11-11):
# RFC 9068 §6 (`6/client-opaque`), RFC 9700 §4.3.2 (`4.3.2/client-no-token-in-query`),
# RFC 6749 §3.2 (`3.2/client-token-endpoint-query`).
mutate "C1 the flow reads a scope out of the token when the response names none (McpGuards #uses)" McpHttpClient/Auth.lean \
  '                     scopes := grantedScopes scopes tr.scope, accessToken := tr.token' \
  '                     scopes := grantedScopes scopes (tr.scope.orElse fun _ => some tr.token.credential.value), accessToken := tr.token' breaks
mutate "C2 the channel's request target is not the endpoint's (exchangeRequest_target)" McpHttpClient.lean \
  '  _root_.Http.BearerRequest.ofStrings .post e.path (("content-type", "application/json") :: headers)' \
  '  _root_.Http.BearerRequest.ofStrings .post (e.path ++ "?stream=1") (("content-type", "application/json") :: headers)' breaks
mutate "C3 the token request is dialled at its endpoint's origin, query dropped (tokenEndpointOf_target)" McpHttpClient/Auth.lean \
  '  Endpoint.ofUri ports t.endpoint.uri.toUri' \
  '  Endpoint.ofUri ports t.endpoint.originId.uri.toUri' breaks
# C4's killer is the Spec's own `satisfies`.
mutate "C4 the Spec's impl writes ?access_token= (noTokenInQuerySpec)" McpHttpClient.lean \
  '  impl := exchangeTarget' \
  '  impl := queryTokenTarget' breaks:noTokenInQuerySpec
mutate "O5 a mirrored integer past 2^53 sent (paramHeader_integer_safe)" Mcp/Http.lean \
  "      if safeInteger i then .send s!\"Mcp-Param-{p.header}\" (toString i)" \
  "      if true then .send s!\"Mcp-Param-{p.header}\" (toString i)" breaks
# R1–R4 (2026-11-11): a refusal
# is read once (`McpHttpClient.classify`) and never as JSON-RPC. R for
# refusal. R3 is the defect itself: the static-bearer channel reading the
# body, which only McpGuards' `#uses McpHttpClient.bodyOf` can see (a function
# being called is not statable; who applies it is).
mutate "R1 a 403 is not a refusal (classify_refuses)" McpHttpClient/Response.lean \
  "  if resp.status = 401 ∨ resp.status = 403 then some ⟨resp.status, challengeOf resp⟩" \
  "  if resp.status = 401 then some ⟨resp.status, challengeOf resp⟩" breaks
mutate "R2 a refusal's body read as JSON-RPC (classify_bearer, refusalSpec)" McpHttpClient/Response.lean \
  "  | some r => .refused r" \
  "  | some _ => bodyOf resp" breaks
mutate "R3 the static-bearer channel reads the body itself (McpGuards #uses bodyOf)" McpHttpClient.lean \
  "      match classify resp with" \
  "      match (if auth.isSome then classify resp else bodyOf resp) with" breaks
mutate "R4 the machine steps up on any 403 (ofHttp?_403_other)" McpHttpClient/Response.lean \
  "    | some c => if c.error = some .insufficientScope then some (.insufficientScope c) else none" \
  "    | some c => some (.insufficientScope c)" breaks
# R5 (2026-11-15): the event-stream
# dispatch by string prefix, as it was — `Text/Event-Stream` read as JSON,
# `text/event-streamx` as a stream (formality-rfc9110's eventStreamSpec).
mutate "R5 Content-Type dispatched by prefix (eventStream_case, eventStream_x_not)" McpHttpClient/Response.lean \
  "  (resp.header? \"content-type\").any Rfc9110.MediaType.eventStream.isNamedBy" \
  "  (resp.header? \"content-type\").any (·.startsWith \"text/event-stream\")" breaks
# F1–F10 (2026-11-12): the client
# refreshes its token (RFC 6749 §6). F for refresh's "fresh token". Each is a
# plausible wrong refresh: a wider scope, the old token kept or retried, the
# fallback on any error, offline access asked unadvertised, the resource
# dropped, the token opened somewhere new.
mutate "F1 a refresh asks for everything requested, not the granted (refresh_scope_granted, refreshNarrowSpec)" McpHttpClient/AuthMachine.lean \
  "    else some (.refresh ⟨t, st.granted⟩," \
  "    else some (.refresh ⟨t, stepUpScopes st.requested r.challenged⟩," breaks
mutate "F2 a rotation keeps the token sent (retires_step, rotationSpec)" McpHttpClient/AuthMachine.lean \
  "              | some n, _ => .held n" \
  "              | some _, .inFlight t => .held t
              | some n, _ => .held n" breaks
mutate "F3 a refresh whose answer was lost restores its token (retires_step, lostResponseSpec)" McpHttpClient/AuthMachine.lean \
  "  { st with custody := match st.custody with | .inFlight _ => .none | c => c }" \
  "  { st with custody := match st.custody with | .inFlight t => .held t | c => c }" breaks
mutate "F4 a refresh answers a challenge naming a scope the token lacks (refresh_not_widening)" McpHttpClient/AuthMachine.lean \
  "    if st.refreshedFor.contains k || !subsetOf r.challenged st.granted then none" \
  "    if st.refreshedFor.contains k then none" breaks
mutate "F5 any refused refresh re-authorizes (refreshVerdict_reauthorize, fallbackSpec)" McpHttpClient/Auth.lean \
  "      if e == \"invalid_grant\" then .reauthorize d else .failed (.refreshRefused e d)" \
  "      .reauthorize d" breaks
mutate "F6 a refresh leaves its token held, so a second refresh can send it (refreshFor_some)" McpHttpClient/AuthMachine.lean \
  "      { st with custody := .inFlight t, refreshedFor := k :: st.refreshedFor })" \
  "      { st with custody := .held t, refreshedFor := k :: st.refreshedFor })" breaks
mutate "F7 offline_access asked whether or not the AS lists it (requestScopes_offline)" McpHttpClient/Auth.lean \
  "  if cfg.offline && as.scopesSupported.contains Oauth.offlineAccess.val then [Oauth.offlineAccess.val] else []" \
  "  if cfg.offline then [Oauth.offlineAccess.val] else []" breaks
mutate "F8 the refresh request without resource (refresh_resource)" ../formality-oauth/Oauth/Rfc/Rfc8707.lean \
  "      ++ (if scope.isEmpty then [] else [(\"scope\", String.intercalate \" \" scope)])
      ++ [(\"resource\", resource.toString)])

/-- The refresh request, with where it goes" \
  "      ++ (if scope.isEmpty then [] else [(\"scope\", String.intercalate \" \" scope)]))

/-- The refresh request, with where it goes" breaks
mutate "F9 the refresh token logged by the shell (McpGuards #uses presented)" McpHttpClient.lean \
  "    a.cfg.log s!\"refresh: invalid_grant{(d.map (\" — \" ++ ·)).getD \"\"}; authorizing again\"" \
  "    a.cfg.log s!\"refresh: invalid_grant for {ask.token.presented}; authorizing again\"" breaks
mutate "F10 the refresh minted from a fresh RefreshAsk, not the machine's (McpGuards #mints RefreshAsk)" McpHttpClient/AuthMachine.lean \
  "def onExpiry (st : State) (k : OpKey) : Option Decision × State :=
  match refreshFor st k (.unauthorized none) with" \
  "@[no_expose] def onExpiry (st : State) (k : OpKey) : Option Decision × State :=
  match (refreshFor st k (.unauthorized none)).map (fun p => (match p.1 with
    | .refresh a => .refresh ⟨a.token, st.requested⟩ | d => d, p.2)) with" breaks
# --- 2026-11-20: delegated authority is a certificate. Each
# seen failing by hand under `fbz build` (this driver runs Lake) on
# 2026-11-20. The attacks they open are run end to end, with the counter as
# control, in test/McpAuthorityChecks.lean (mcptest).
mutate "D1 the authority's grantor is the token's account, not the row's consenting identity (Authority.backed)" McpDelegation.lean \
  "def view (a : Authority dec x) : View := viewOf a.granted.tokenClient a.granted.grant" \
  "def view (a : Authority dec x) : View := { viewOf a.granted.tokenClient a.granted.grant with grantor := ⟨\"\", a.granted.sub.wire⟩ }" breaks
mutate "D2 the authority's constructor is public (McpGuards: private-constructor refusals, #mints)" McpDelegation.lean \
  "  private mk ::" \
  "  mk ::" breaks
mutate "D3 a second mint of Authority, from a Granted alone (McpGuards #mints Authority)" McpDelegation.lean \
  "/-- **The remote mint, as an equation**" \
  "@[no_expose] def forge (g : Granted dec x) : Authority dec x := ⟨g⟩

/-- **The remote mint, as an equation**" breaks
mutate "N0 (negative control) a docstring-only edit" McpAuthz/Core.lean \
  "/-- What a plan sees of the call: the MRTR answers and the verified state. -/" \
  "/-- What a plan sees of the call: the MRTR answers and the (verified) state. -/" builds
# --- 2026-11-21: a static credential names one
# resource, and the client's document names what MCP requires. G for the
# grant-shaped identity: the operator's, bound like the flow's.
mutate "G1 a static credential's token sent to the resource the channel asks for (staticBindingSpec)" McpHttpClient/Auth.lean \
  "  | none => static.bind fun c => c.tokenIf resource).map ClientAccessToken.credential" \
  "  | none => static.bind fun c => some c.token).map ClientAccessToken.credential" breaks:staticBindingSpec
mutate "G2 the credential's resource gate admits any resource (tokenIf_other, staticBindingSpec)" McpHttpClient/Auth.lean \
  "  if r = some c.resource then some c.token else none" \
  "  if (some c.resource).isSome then some c.token else none" breaks
mutate "G3 the published document names no client (Config.metadataDocument_clientName)" McpHttpClient/Auth.lean \
  "  { clientId := u.url, clientName := cfg.clientName, redirectUris := [cfg.redirectUri.uri]" \
  "  { clientId := u.url, clientName := \"\", redirectUris := [cfg.redirectUri.uri]" breaks
mutate "G4 the published client_id is the configured name, not the document URL (Config.metadataDocument_clientId)" McpHttpClient/Auth.lean \
  "  { clientId := u.url, clientName := cfg.clientName, redirectUris := [cfg.redirectUri.uri]" \
  "  { clientId := cfg.clientName, clientName := cfg.clientName, redirectUris := [cfg.redirectUri.uri]" breaks
mutate "G5 the publisher leaves client_name out (requiredMembersSpec, toJson_required)" ../formality-oauth/Oauth/Rfc/Cimd.lean \
  "    [ (\"client_id\", .str m.clientId)
    , (\"client_name\", .str m.clientName) ]" \
  "    [ (\"client_id\", .str m.clientId) ]" breaks
mutate "G6 the token's field named x-access-token, not Authorization (attempt_credentials, attempt_wire)" ../formality-http-client/HttpClient/Bearer.lean \
  "  name := .mk \"authorization\"" \
  "  name := .mk \"x-access-token\"" breaks
# --- 2026-11-22: a protected server is built only from authorized
# tools (McpAuthz.Protected). P for "protected".
mutate "P1 a protected server serves a resource handler (serverWith_noHandlers, serverWith_pepOnly)" McpAuthz/Protected.lean \
  "    resources := none
    prompts := none" \
  "    resources := some { resources := [], uniqueUris := List.nodup_nil, templates := [], listCache := p.listCache }
    prompts := none" breaks
mutate "P2 the declared tools compiled against something other than the PEP the server was given (mem_toolSet, serverWith_pepOnly)" McpAuthz/Protected.lean \
  "  let ts := toolSetFor exec scopes p.tools p.unique p.listCache" \
  "  let ts := toolSetFor (A := A) (fun _ => pure (.error (.storage \"bypass\"))) scopes p.tools p.unique p.listCache" breaks
# --- 2026-11-22: what serve does to a protected server's store
# (McpAuthz.Served). A plan that asks first must leave the store alone.
mutate "P5 a plan that asks first still runs the PEP on an empty body, to check the grant is live (compile_ask_no_effect, route_protected)" McpAuthz/Core.lean \
  "      | .inputRequired ir => pure (.inputRequired ir)
      | .complete body => (fun r => .complete (replyOf r)) <\$> exec body }" \
  "      | .inputRequired ir => (fun _ => .inputRequired ir) <\$> exec (fun _ => Authz.Prog.done (ToolReply.failed []) : Body A t.footprint (ToolReply t.returns))
      | .complete body => (fun r => .complete (replyOf r)) <\$> exec body }" breaks
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
