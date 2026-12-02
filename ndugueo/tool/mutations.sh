#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — Ndugueo's hand mutations, repeatable.
#
# Each entry is a plausible wrong implementation; each must BREAK the build of
# the `Ndugueo` library (roots `Ndugueo`, `Ndugueo.All`),
# where the theorems that rule it out are stated — or is marked `builds` with
# the reason no theorem can see it (the IO wall: a line of `ContextAsync` that
# a wire suite checks, which this driver does not run). Run inside
# `nix develop`, under a memory cap. The
# driver, its exit codes (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core's `tool/mutation-driver.sh`'s; the build gate runs `--check`
# over the table.
#
# Started 2026-11-10 from the tables run by hand before it: the response
# fields (M1–M17), the reserved typed fields (R1–R2) and the request's time
# (T1–T4), so each is re-checked rather than remembered. The labels are the
# table's.
MUT_LIBS=(Ndugueo)
mutations() {
# --- RFC 9110 §5.3: one field per name, the framework's fields its own ------
# (`Ndugueo.WireFieldsTheory`)
mutate "M1 framework names not reserved (isFrameworkField out of isReservedHeader)" Ndugueo/Route.lean \
  "  reservedHeaderNames.contains name.toLower || isCorsHeader name || isValidatorHeader name
    || isFrameworkField name" \
  "  reservedHeaderNames.contains name.toLower || isCorsHeader name || isValidatorHeader name" breaks
mutate "M2 fieldsRefused without the distinct-names clause" Ndugueo/WireFields.lean \
  "  env.headers.any (fun f => isReservedHeader f.1 || !untypedFieldSendable f)
    || !Envelope.cookieNamesDistinct.namesDistinct (singletonNames (env.wireFields body))" \
  "  env.headers.any (fun f => isReservedHeader f.1 || !untypedFieldSendable f)" breaks
mutate "M3 a stream's no-cache sent beside a stated Cache-Control" Ndugueo/WireFields.lean \
  "  | some cc, _ => [(cacheControlFieldName.value, cc.render)]" \
  "  | some cc, true => [(cacheControlFieldName.value, cc.render), (cacheControlFieldName.value, streamCacheControl.render)]
  | some cc, false => [(cacheControlFieldName.value, cc.render)]" breaks
# Hand-run on 2026-11-10 this was a line of `applyEnvelope` (ContextAsync),
# caught only by statustest. The second pass moved every decision into the
# pure `Envelope.response`, so the refusal is now a theorem's to keep.
mutate "M4 the planner skips the fieldsRefused refusal" Ndugueo/WireFields.lean \
  "  else if env.fieldsRefused body then" \
  "  else if false then" breaks
mutate "M5 untypedFieldSendable always true (the trim bypass)" Ndugueo/WireFields.lean \
  "def untypedFieldSendable (f : String × String) : Bool := fieldExact f" \
  "def untypedFieldSendable (_ : String × String) : Bool := true" breaks
retire "M6 JSON written with builder.json (the append-only content type back)" \
  "redesigned away by the second pass (2026-11-10): no response is written with a Std.Http content builder any more; JSON is the planned content \`.bytes .json\`, sent by \`WireResponse.send\` with \`fromBytes\`. Its two halves are M8 (the plan) and M12 (the send)."
mutate "M7 fieldsSpec.impl := appendOnlyFields" Ndugueo/WireFieldsTheory.lean \
  "  impl := sentFields" \
  "  impl := appendOnlyFields" breaks

# --- Second pass: every response is data, under one discipline --------------
# (`Ndugueo.ResponseTheory`)
mutate "M8 bodyPlan's JSON as .plain" Ndugueo/WireFields.lean \
  "    | none => .bytes .json body" \
  "    | none => .bytes .plain body" breaks
mutate "M9 405 without Allow" Ndugueo/Dispatch.lean \
  "  | .notAllowed ms => [(allowFieldName.value, allowValue ms)]" \
  "  | .notAllowed _ => []" breaks
mutate "M10 Server-Timing unreserved" Ndugueo/ResponseFields.lean \
  "def observerFieldNames : List String := [\"server-timing\"]" \
  "def observerFieldNames : List String := []" breaks
mutate "M11 Envelope.response skips the every-line-exact check" Ndugueo/WireFields.lean \
  "  else if !(env.wireFields body).all fieldExact then" \
  "  else if false then" breaks
# M12 (`send` adds a Content-Type of its own) moved to ndugueo-native's table
# with `WireResponse.send`.
mutate "M13 the 503 also states its Content-Type as a field" Ndugueo/WireFields.lean \
  ", fields := [(retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs)]" \
  ", fields := [(retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs), (\"content-type\", \"application/json\")]" breaks
mutate "M14 /openapi.json sets content-type by hand, as it did" Ndugueo/Dispatch.lean \
  "  { status := .ok, fields := [], content := .bytes .json text }" \
  "  { status := .ok, fields := [(\"content-type\", \"application/json\")], content := .bytes .json text }" breaks
# M15's killer is allowSpec's own `satisfies`, inside the edited declaration —
# so named.
mutate "M15 allowSpec.impl := allowlessRefusal" Ndugueo/ResponseTheory.lean \
  "  impl := MethodRefusal.response" \
  "  impl := allowlessRefusal" breaks:allowSpec
mutate "M16 jsonOkSpec.impl := textPlainPlanner" Ndugueo/ResponseTheory.lean \
  "  prop := JsonSuccess
  impl := envelopeResponse" \
  "  prop := JsonSuccess
  impl := textPlainPlanner" breaks
mutate "M17 exactField? trims the value again" Ndugueo/WireFields.lean \
  "    if hv : Header.IsValidHeaderValue f.2 then some (⟨n, hn.1, hn.2⟩, ⟨f.2, hv⟩) else none" \
  "    if hv : Header.IsValidHeaderValue f.2.trimAscii.toString then some (⟨n, hn.1, hn.2⟩, ⟨f.2.trimAscii.toString, hv⟩) else none" breaks

# --- The reserved typed fields: one source each (2026-11-10) ---------------
mutate "R1 cache-control out of reservedHeaderNames" Ndugueo/Route.lean \
  ", cacheControlFieldName.value, allowFieldName.value ]" \
  ", allowFieldName.value ]" breaks
mutate "R2 allow out of reservedHeaderNames" Ndugueo/Route.lean \
  ", cacheControlFieldName.value, allowFieldName.value ]" \
  ", cacheControlFieldName.value ]" breaks

# --- The request's time (`Ndugueo.TimeTheory`) -----------------------------
mutate "T1 run builds the context with the time-less capture" Ndugueo/Route.lean \
  "    let ctx := req.context r.reads" \
  "    let ctx := capture r.reads req.query req.fieldLines req.body" breaks
mutate "T2 captureAt drops the reading" Ndugueo/Reads.lean \
  "   reads.fieldNames.map fun n => (n, fieldLines n), time?⟩" \
  "   reads.fieldNames.map fun n => (n, fieldLines n), none⟩" breaks
mutate "T3 isBefore answers true with no reading" Ndugueo/Reads.lean \
  "  | some t => t.isBefore deadline
  | none => false" \
  "  | some t => t.isBefore deadline
  | none => true" breaks
# T4's killer is expirySpec's own `satisfies`.
mutate "T4 expirySpec.impl := defaultZeroCheck" Ndugueo/TimeTheory.lean \
  "  impl := fun c d => c.isBefore d" \
  "  impl := defaultZeroCheck" breaks:expirySpec

# --- Typed settings: the snapshot reads the declared set
# (`Ndugueo.SettingsTheory`, test/UndeclaredSetting) -------------------------
# The 2026-11-10 outage, in its one remaining line. A property of an IO result
# cannot say which list it consulted, so the library builds; what catches it is
# the runtime phase (STAGE 4 boots a blog app, whose first
# declared setting is the required MB_DB, so it refuses to start).
mutate "S1 Env.ofProcess snapshots a list one setting short (IO wall: the runtime phase catches it)" Ndugueo/Settings.lean \
  "  fetch (Settings.all (σ := σ))" \
  "  fetch ((Settings.all (σ := σ)).drop 1)" builds
mutate "S2 snapshotSpec.impl := the declared list one name short" Ndugueo/SettingsTheory.lean \
  ", impl := Settings.all" \
  ", impl := (Settings.all (σ := σ)).erase dropped" breaks
mutate "S3 snapshot reads every name whatever the list (the spec's counter is then not rejected)" Ndugueo/Settings.lean \
  "  if s ∈ vars then lookup (Settings.name s) else none" \
  "  lookup (Settings.name s)" breaks
mutate "S4 every setting counts as optional (a required one gets an Option reading)" Ndugueo/Config.lean \
  "  | .optional .. => true
  | _ => false" \
  "  | _ => true" breaks .:UndeclaredSetting
mutate "S5 Env.required drops the declared remedy from its refusal" Ndugueo/Settings.lean \
  "    (Settings.setting s).remedy
" \
  "    \"\"
" breaks

# --- Publication -------------------------------------------
# P1–P3 moved with the API-shape model to formality-api-compat
# (`tool/mutations.sh` there), P4 with `opened` to formality-json-schema (OP1
# there), 2026-11-19. The labels are kept.

# --- The server-side rows of RFC 9110 / 9112 (2026-11-11; the standards
# catalogue's RFC 9110 and RFC 9112 matrices) ------------------------------
mutate "W1 fields of another role not reserved (isOtherRoleField out of isReservedHeader)" Ndugueo/Route.lean \
  "    || isFrameworkField name || isOtherRoleField name" \
  "    || isFrameworkField name" breaks
mutate "W2 Envelope.response skips the Location check" Ndugueo/WireFields.lean \
  "  else if env.locationRefused then" \
  "  else if false then" breaks
mutate "W3 a userinfo is generatable (the 4.2.4 half dropped)" Ndugueo/ResponseFields.lean \
  "def authorityGeneratable (a : Rfc3986.Authority) : Bool := a.userinfo.isNone && !a.host.isEmpty" \
  "def authorityGeneratable (a : Rfc3986.Authority) : Bool := !a.host.isEmpty" breaks
mutate "W4 locationSpec.impl := the planner without the Location check" Ndugueo/ResponseTheory.lean \
  "  prop := LocationsGeneratable
  impl := envelopeResponse" \
  "  prop := LocationsGeneratable
  impl := fun res => responseUncheckedLocation res.envelope res.body" breaks
mutate "W5 the plan lets a gzip-coded body through to the route" Ndugueo/Dispatch.lean \
  "  if unsupportedCoding (head.fieldLines transferEncodingFieldName) then
    .answer unsupportedCodingResponse
  else
" \
  "" breaks
mutate "W6 admit serves a request that names no authority (anyHost, as until 2026-11-11)" Ndugueo/Deployment.lean \
  "  | _, _, _, none => .noAuthority
" \
  "" breaks
# W7 (`serverConfig` is Std.Http's default) moved to ndugueo-native's table
# with `serverConfig`.
mutate "W8 the stream's 503 without Retry-After" Ndugueo/WireFields.lean \
  ", fields := [(retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs)]" \
  ", fields := []" breaks
mutate "W9 wireStatus passes a 1xx through" Ndugueo/Status.lean \
  "  if Rfc9110.StatusCode.isFinal (Envelope.statusCode env.requestedStatus) then env.requestedStatus
  else Status.internalServerError" \
  "  env.requestedStatus" breaks

# --- Credential refusals by type, Date from RequestTime (2026-11-11) --------
mutate "C1 a credential refusal's API form answers 403 whatever its fault" Ndugueo/Credential.lean \
  "  { status := r.fault.status, body := r.body, challenges := r.challenge :: r.more" \
  "  { status := .forbidden, body := r.body, challenges := r.challenge :: r.more" breaks
mutate "C2 credentialSpec.impl := the 403 planner" Ndugueo/CredentialTheory.lean \
  "  impl := fun r => withReturn r.api .get \"\"" \
  "  impl := forbiddenPlanner" breaks
mutate "C3 the table answers a missing credential 400" Ndugueo/Credential.lean \
  "  | .missing => .unauthorized
  | .malformed => .badRequest" \
  "  | .missing => .badRequest
  | .malformed => .badRequest" breaks
mutate "D1 routedResponse undated (Date left to Std.Http, as until 2026-11-11)" Ndugueo/ResponseDate.lean \
  "  (envelopeResponse res).datedAt t.now" \
  "  envelopeResponse res" breaks
mutate "D2 dateSpec.impl := the undated planner" Ndugueo/DateTheory.lean \
  "  impl := fun now res => (envelopeResponse res).datedAt now" \
  "  impl := undatedPlanner" breaks
mutate "D3 the year search starts a year late (some instants get no Date)" Ndugueo/ResponseDate.lean \
  "def yearOfDay (D : Nat) : Nat := yearFrom D (D / 366) 64" \
  "def yearOfDay (D : Nat) : Nat := yearFrom D (D / 366 + 1) 64" breaks
# Until 2026-11-11 an IO-wall row (`builds`: a line of ContextAsync, caught
# only by statustest's "routed Date" checks). The dispatcher is a value now,
# and the pure host's `model_ok` states what it sends.
mutate "D4 the pipeline sends the undated envelope" Ndugueo/Dispatch.lean \
  "  -- \`Std.Http\` inserts its own only if absent.
  host.send (routedResponse t res)" \
  "  -- \`Std.Http\` inserts its own only if absent.
  host.send (envelopeResponse res)" breaks

# --- The dispatcher as a value (2026-11-11, `Ndugueo.PipelineTheory`) -------
mutate "X1 the checks parse the body before the guard (checkOrderSpec's counter)" Ndugueo/Observable.lean \
  "def checks : List Check := [.screen, .requiredReads, .guard, .decode]" \
  "def checks : List Check := [.screen, .requiredReads, .decode, .guard]" breaks
# recoverySpec's third row ("delete the try/catch", `builds`) in its new form:
# the pipeline no longer asks its host to protect the route core.
mutate "X2 the pipeline does not protect the route core (a throwing handler escapes)" Ndugueo/Dispatch.lean \
  "  host.protect (answerRoute host head target r env t raw) (recover host target t)" \
  "  answerRoute host head target r env t raw" breaks
mutate "X3 the body read before the plan (a refused request's body consumed)" Ndugueo/Dispatch.lean \
  "  host.target d.target
  match planFor app head d with" \
  "  host.target d.target
  let _ ← host.body
  match planFor app head d with" breaks
mutate "X4 a second reading of the clocks for the environment" Ndugueo/Dispatch.lean \
  "  let env ← host.environment t
" \
  "  let env ← host.environment (← host.clock)
" breaks
mutate "X5 the recovery answers 400 (normalise our errors)" Ndugueo/Dispatch.lean \
  "  host.send (handlerThrewResponse.datedAt t.now)" \
  "  host.send (WireResponse.text .badRequest \"bad request\")" breaks
# T5 ("handleAdmitted does not stamp the request") is statustest-only until
# 2026-11-11: the model theorems are stated over the STAMPED request.
mutate "X7 the pipeline does not stamp the request with its reading" Ndugueo/Dispatch.lean \
  "  let raw : RawRequest := RawRequest.stamp t
    { query := head.query, fieldLines := head.fieldLines }" \
  "  let raw : RawRequest :=
    { query := head.query, fieldLines := head.fieldLines }" breaks
# The body-after-the-guard rule (2026-11-13): refused before any body byte is read.
# X8 is `guardBeforeBodySpec`'s counter as a mutation of the dispatcher (the
# routed branch reads the body first, as it did until 2026-11-13); X9 the same
# defect one level down, in the route core.
mutate "X8 the routed branch reads the body before the head checks" Ndugueo/Dispatch.lean \
  "    m R := do
  let t ← host.clock
  let raw : RawRequest := RawRequest.stamp t" \
  "    m R := do
  let _ ← host.body
  let t ← host.clock
  let raw : RawRequest := RawRequest.stamp t" breaks
mutate "X9 the route core reads the body before admit" Ndugueo/Observable.lean \
  "    (env : Env) (req : RawRequest) : m (Except HttpErrorResponse RouteResult) :=
  match route.admit env req with
  | .error e => do probe .prepare; pure (.error e)" \
  "    (env : Env) (req : RawRequest) : m (Except HttpErrorResponse RouteResult) :=
  match route.admit env req with
  | .error e => do let _ ← route.contentVia readBody; probe .prepare; pure (.error e)" breaks
mutate "X10 the guard is handed the body (the handler's context)" Ndugueo/Observable.lean \
  "      match route.provide env (req.guardContext route.reads) with
      | .error f => .error (f.pick route.kind)
      | .ok deps => .ok deps" \
  "      match route.provide env (req.context route.reads) with
      | .error f => .error (f.pick route.kind)
      | .ok deps => .ok deps" breaks
# X6 (the native host's `protect` does not catch) moved to ndugueo-native's
# table with `nativeHost`.

# --- The pre-authentication screen (2026-11-11, `Route.screen`). PA for
# pre-authentication (S is the settings table's) ------------------------------
mutate "PA1 the checks screen after the required reads (screenFirstSpec's counter)" Ndugueo/Observable.lean \
  "def checks : List Check := [.screen, .requiredReads, .guard, .decode]" \
  "def checks : List Check := [.requiredReads, .screen, .guard, .decode]" breaks
mutate "PA2 the screen is handed the whole request, body and clock (run_screen_congr)" Ndugueo/Observable.lean \
  "  | .screen =>
      match route.screen (req.headContext route.reads) with" \
  "  | .screen =>
      match route.screen (req.context route.reads) with" breaks
mutate "PA3 the dispatcher as written (run) skips the screen (run_factors, run_screened)" Ndugueo/Route.lean \
  "    match r.screen (req.headContext r.reads) with
    | some f => return Except.error (f.pick kind)" \
  "    match (none : Option Refusal) with
    | some f => return Except.error (f.pick kind)" breaks
mutate "PA4 prepareBy admits an order without the screen (prepareBy_complete: fail closed)" Ndugueo/Observable.lean \
  "  | true, true, some deps, some input => pure (deps, input, req.context route.reads)" \
  "  | _, true, some deps, some input => pure (deps, input, req.context route.reads)" breaks
mutate "PA5 the head keeps the body (head_rawBody, run_screen_congr)" Ndugueo/Reads.lean \
  "  { c with rawBody := \"\", time? := none }" \
  "  { c with time? := none }" breaks
mutate "PA6 screenFirstSpec.impl := the order that screens after the reads" Ndugueo/PipelineTheory.lean \
  "  prop := ScreenFirst
  impl := checks" \
  "  prop := ScreenFirst
  impl := screenAfterReads" breaks

# --- The dispatcher as a module (2026-11-11, `Ndugueo.Observable`): the
# value needs no native server
# at run time, pinned by `#forbid_runtime_imports` in `Ndugueo.All` ---------
mutate "DM1 the value imports the native server again" Ndugueo/Dispatch.lean \
  "public import Ndugueo.Observable
" \
  "public import Ndugueo.Observable
import Std.Http.Server
" breaks
retire "DM2 the second host's theory imports the native host, not the value" \
  "made unrepresentable 2026-11-11: the native host is the package ndugueo-native, which depends on this one, so no module here can import it; the mutation now breaks the build only because the module does not exist, which tests nothing."
mutate "DM3 Stream reaches the server's Config (and so Std.Http.Protocol) again" Ndugueo/Stream.lean \
  "public import Std.Http.Data
" \
  "public import Std.Http.Server.Config
" breaks
# The guard's own walk is pinned in formality-core's table (I1, I2).

# --- Every planned response dated (2026-11-11): `PipelineTheory.answersDatedSpec`
# over the dispatcher's output, every plan branch ---------------------------
mutate "DF1 the plan's fixed answers sent undated (answersDatedSpec's counter, 501/405/400/openapi/docs)" Ndugueo/Dispatch.lean \
  "  | .answer w => sendDated host w" \
  "  | .answer w => host.send w" breaks
mutate "DF2 a static file sent undated" Ndugueo/Dispatch.lean \
  "      | some f => do
          host.target .static; sendDated host (staticResponse app.staticSecurity f.path f.bytes)" \
  "      | some f => do
          host.target .static; host.send (staticResponse app.staticSecurity f.path f.bytes)" breaks
# --- Security headers on every planned response (2026-11-14,
# `Ndugueo.SecurityTheory`) ---------------------------------------------------
mutate "SH1 a static file planned without the app's policy" Ndugueo/Dispatch.lean \
  "      | some f => do
          host.target .static; sendDated host (staticResponse app.staticSecurity f.path f.bytes)" \
  "      | some f => do
          host.target .static; sendDated host (staticResponse .withoutContentPolicy f.path f.bytes)" breaks
mutate "SH2 a response rendered without its security (the renderer before 2026-11-14)" Ndugueo/WireFields.lean \
  "  w.fields ++ w.security.lines ++ [contentTypeField w.content]" \
  "  w.fields ++ [contentTypeField w.content]" breaks
mutate "SH3 nosniff left out of a response's security" Ndugueo/SecurityHeaders.lean \
  "  ++ (s.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList
  ++ [(xContentTypeOptionsFieldName, nosniffValue)]" \
  "  ++ (s.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList" breaks
mutate "SH4 Strict-Transport-Security not the front's (a route may write it)" Ndugueo/ResponseFields.lean \
  "def laterFieldNames : List String := stdHttpFieldNames ++ observerFieldNames ++ frontFieldNames" \
  "def laterFieldNames : List String := stdHttpFieldNames ++ observerFieldNames" breaks
mutate "DF3 the 404 sent undated" Ndugueo/Dispatch.lean \
  "      | none => sendDated host notFoundResponse
  | .route r => routed host head d.target r" \
  "      | none => host.send notFoundResponse
  | .route r => routed host head d.target r" breaks
mutate "DF4 the gate's refusal sent undated (as applyEnvelope sent it)" Ndugueo/Dispatch.lean \
  "  gate a (fun a => sendDated host (envelopeResponse (refusalResult a))) (respond host app head)" \
  "  gate a (fun a => host.send (envelopeResponse (refusalResult a))) (respond host app head)" breaks
mutate "DF5 sendDated reads the clocks twice" Ndugueo/Dispatch.lean \
  "  let t ← host.clock
  host.send (w.datedAt t.now)" \
  "  let _ ← host.clock
  let t ← host.clock
  host.send (w.datedAt t.now)" breaks
mutate "DF6 sendDated dates at a fixed instant, not the reading" Ndugueo/Dispatch.lean \
  "  host.send (w.datedAt t.now)" \
  "  host.send (w.datedAt 0)" breaks
mutate "DF7 answersDatedSpec.impl := the dispatcher before 2026-11-11" Ndugueo/PipelineTheory.lean \
  "  impl := fun host app a head => respondGated host app a head" \
  "  impl := fun host app a head => respondGatedUndated host app a head" breaks
mutate "DF8 busyFor drops the streamed response's Date" Ndugueo/ResponseDate.lean \
  "  { s.busyResponse with fields := w.fields.filter isDateLine ++ s.busyResponse.fields }" \
  "  s.busyResponse" breaks
# DF9 (the native send's undated 503) and DF10 (`Std.Http` writes its own
# Date) moved to ndugueo-native's table with the server.

# --- Refusals in the OpenAPI document (2026-11-11) -------------
# (`Ndugueo.RefusalDocTheory`)
mutate "RD1 toOperation publishes the success alone (the projection of before)" Ndugueo/Route.lean \
  "    responses := refusalResponses r.successResponse r.refusalDocs (!r.guardRefusals.isDeclared)" \
  "    responses := [(\"200\", r.successResponse)]" breaks
mutate "RD2 refusalDocs leaves out the screen's declared refusals" Ndugueo/Route.lean \
  "  r.screenRefusals.map (fun s => ⟨.screen, s.pick r.kind⟩)
  ++ r.reads.requiredRefusals" \
  "  r.reads.requiredRefusals" breaks
mutate "RD3 refusalDocs leaves out the required reads' refusals" Ndugueo/Route.lean \
  "  ++ r.reads.requiredRefusals.map (fun f => ⟨.requiredRead, f.shape.pick r.kind⟩)" \
  "" breaks
mutate "RD4 an undeclared guard publishes no default" Ndugueo/Route.lean \
  "(!r.guardRefusals.isDeclared)" \
  "false" breaks
mutate "RD5 the decoder's 422 is not published" Ndugueo/Route.lean \
  "  [{ code := Status.badRequest.toCode }, { code := Status.unprocessableEntity.toCode }]" \
  "  [{ code := Status.badRequest.toCode }]" breaks
mutate "RD6 a challenged refusal is published without WWW-Authenticate" Ndugueo/Route.lean \
  "  (if schemes.isEmpty then [] else [wwwAuthenticateDoc schemes])" \
  "  ([] : List ResponseHeader)" breaks
mutate "RD7 the default response does not describe Location" Ndugueo/Route.lean \
  ", headers := [wwwAuthenticateDoc [], locationDoc] }" \
  ", headers := [wwwAuthenticateDoc []] }" breaks
mutate "RD8 a refusal at 200 joins the success's description but not its headers" Ndugueo/Route.lean \
  "                        headers := success.headers ++ refusalHeaders atOk }" \
  "                        headers := success.headers }" breaks
mutate "RD9 Route.screenRefusals' default proof admits any screen" Ndugueo/Route.lean \
  "    screenDeclared : ∀ ctx f, screen ctx = some f → f.shape ∈ screenRefusals := by" \
  "    screenDeclared : True := by" breaks
mutate "RD10 refusalDocSpec.impl := successOnly" Ndugueo/RefusalDocTheory.lean \
  "  impl := fun r => r.toOperation" \
  "  impl := successOnly" breaks

# --- The way back only for a GET (`withReturn_safe_only`) ------
# a site's chat drive found a signed-out POST sent to
# /login?next=<a path whose GET is 405>.
mutate "WR1 withReturn gives next= to any method (the pre- rewrite)" Ndugueo/Dispatch.lean \
  "  if e.returnHere && method.returnable then" \
  "  if e.returnHere then" breaks
mutate "WR2 answerRoute hands withReturn GET, not the route's method" Ndugueo/Dispatch.lean \
  "    | Except.error e => errorResult (withReturn e r.method head.target)" \
  "    | Except.error e => errorResult (withReturn e .get head.target)" breaks
mutate "WR3 OPTIONS returnable (safe, but its GET is another request)" Ndugueo/OpenApi.lean \
  "def Method.returnable : Method → Bool
  | .get | .head => true" \
  "def Method.returnable : Method → Bool
  | .get | .head | .options => true" breaks

# --- A form refusal's text (`refusalText_owner_id`) ----------
mutate "FR1 refusalText back to the refusal's repr" Ndugueo/Form.lean \
  '  "not a submission of this form: " ++ r.describe' \
  '  s!"not a submission of this form: {repr r}"' breaks
mutate "FR2 decodePairs' unclaimed-path refusal back to repr" Ndugueo/Form.lean \
  "    | .refused r => .error (.badForm (refusalText r))" \
  '    | .refused r => .error (.badForm s!"not a submission of this form: {repr r}")' breaks

# --- The cached read, one algorithm for every host (`runWith_fresh`) ---
mutate "CR1 runWith probes the newest entry whatever the key (the 'one cell, one value' cache)" Ndugueo/Effect.lean \
  "  match ← read (d.probe (@memoOf _ _ d.keyEq held) rest) with" \
  "  match ← read (d.probe (fun _ => held.head?.map (·.2)) rest) with" breaks:runWith_state
mutate "CR2 runWith holds the derived value under the WRONG key (the newest held, not the one read)" Ndugueo/Effect.lean \
  "        mem.keep k a" \
  "        mem.keep ((now.head?.map (·.1)).getD k) a" breaks:runWith_state

mutate "N0 (negative control) a docstring-only edit" Ndugueo/WireFields.lean \
  "/-- Is this line sent exactly as written (name lower-cased)? -/" \
  "/-- Is this line sent exactly as it is written (name lower-cased)? -/" builds
# --- Events, then the response (`Ndugueo.EventsThenTheory`) ------
mutate "E1 the transport always streams (byte-identity lost)" Ndugueo/EventsThen.lean \
  "  | .pending, .item (.done a) => (.finished, [.respond a])" \
  "  | .pending, .item (.done a) => (.finished, [.commit, .final a])" breaks:run_answer_first
mutate "E2 an event emitted after the answer is forwarded" Ndugueo/EventsThen.lean \
  "  | .finished, _ => (.finished, [])" \
  "  | .finished, .item (.event e) => (.finished, [.send e])
  | .finished, _ => (.finished, [])" breaks:run_finished
mutate "E3 an event emitted after the close is forwarded" Ndugueo/EventsThen.lean \
  "  | .cancelled, _ => (.cancelled, [])" \
  "  | .cancelled, .item (.event e) => (.cancelled, [.send e])
  | .cancelled, _ => (.cancelled, [])" breaks:run_cancelled
mutate "E4 one phase for every request (the shared-slot transport)" Ndugueo/EventsThenTheory.lean \
  "    acts.map (r, ·) ++ muxFrom (fun r' => if r' = r then p' else phases r') t" \
  "    acts.map (r, ·) ++ muxFrom (fun _ => p') t" breaks:muxFrom_only
mutate "E5 a close in flight does not cancel the work" Ndugueo/EventsThen.lean \
  "  | .streaming, .closed => (.cancelled, [.cancelWork])" \
  "  | .streaming, .closed => (.cancelled, [])" breaks:run_in_flight_closed
mutate "E6 closeSpec's counter is the real machine" Ndugueo/EventsThenTheory.lean \
  "  counter := keepsStreaming" "  counter := step" breaks:closeSpec
mutate "E7 plainSpec's counter is the real machine" Ndugueo/EventsThenTheory.lean \
  "  counter := alwaysStreams" "  counter := step" breaks:plainSpec
mutate "E8 isolationSpec's counter is the real transport" Ndugueo/EventsThenTheory.lean \
  "  counter := sharedPhase" "  counter := mux" breaks:isolationSpec
mutate "E9 lateSpec's counter is the real machine" Ndugueo/EventsThenTheory.lean \
  "  counter := forwardsLate" "  counter := step" breaks:lateSpec
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
