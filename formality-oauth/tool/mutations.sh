#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 The Formality Project authors
# SPDX-License-Identifier: Apache-2.0
# mutations.sh — formality-oauth's hand mutations, repeatable.
#
# Each mutation is a plausible wrong implementation; each must BREAK the build
# of the `Oauth` library, where the theorems that rule it out are stated.
# Run inside `nix develop`, under a memory cap. The driver, its exit codes
# (0 / 1 survived / 2 stale / 3 duplicate label) and `retire` are
# formality-core/tool/mutation-driver.sh's; the gate runs `--check`. The
# mutations of this package's resource-client half are in an MCP client's own
# table.
MUT_LIBS=(Oauth)
mutations() {
# RFC 6749 §7.1 — "The client MUST NOT use an access token if it does not
# understand the token type." (`5.1/client-token-type`)
mutate "O1 the relying party's reader ignores token_type (the extractor before 2026-11-10)" Oauth/Rfc/Rfc6749.lean \
  "  match TokenType.ofWire? tt with
  | some .bearer => some tok
  | none => none" \
  "  match TokenType.ofWire? tt with
  | some .bearer => some tok
  | none => some tok" breaks
mutate "O2 every token_type is understood" Oauth/Rfc/Rfc6749.lean \
  "  if s.toList.map AuthHeaders.Authorization.lowerAscii = \"bearer\".toList then some .bearer else none" \
  "  some .bearer" breaks
# Re-targeted 2026-11-21: the success members are `ofSuccess`'s;
# the six-space spelling is now the counter `ofLookupBefore`'s.
mutate "O3 the resource client's reader assumes Bearer instead of reading token_type" Oauth/Rfc/Rfc6749.lean \
  "  | some tok =>
    let tt := (get.str \"token_type\").getD \"\"" \
  "  | some tok =>
    let tt := \"Bearer\"" breaks

# RFC 6749 §4.1.2 / §5.1 — the client MUST ignore unrecognized response
# parameters and value names. (`4.1.2/client-ignore-unknown`)
mutate "O4 the token-response reader acts on a member it does not define" Oauth/Rfc/Rfc6749.lean \
  "              scope := .read get \"scope\" JsonValue.asString?" \
  "              scope := match OptionalMember.read get \"scope\" JsonValue.asString? with
                | .absent => .read get \"scp\" JsonValue.asString?
                | r => r" breaks
# Re-targeted 2026-11-11: the one reader both clients share is readCallback.
mutate "O5 the authorization-response reader acts on a parameter it does not read" Oauth/Rfc/Rfc6749.lean \
  '        { error := e, description := (lookupParam params "error_description").bind NqsText.parse?' \
  '        { error := e, description := ((lookupParam params "error_description").orElse (fun _ => lookupParam params "error_uri")).bind NqsText.parse?' breaks

# RFC 6749 §3.1.2 / RFC 9700 §2.6 — the redirect URI a request carries.
# (§3.1.2 `client-redirect-uri-shape`, §3.1.2.1 `client-redirect-tls`)
mutate "O6 the request built on a String redirect URI" Oauth/Rfc/Rfc6749.lean \
  "  redirectUri : RedirectUri
  scopes : List String" \
  "  redirectUri : String
  scopes : List String" breaks
mutate "O6b the configuration's redirect URI a String again (checked per login, not at boot)" Oauth/Rfc/Rfc6749.lean \
  "      checked by \`OAuthConfig.startable\` at every login start. -/
  redirectUri : RedirectUri" \
  "      checked by \`OAuthConfig.startable\` at every login start. -/
  redirectUri : String" breaks
mutate "O7 the request's redirect URI from the configuration, not from the login" Oauth/Rfc/Rfc6749.lean \
  "  , redirectUri := login.redirectUri
  , scopes := cfg.scopes" \
  "  , redirectUri := cfg.redirectUri
  , scopes := cfg.scopes" breaks

# RFC 6749 §4.1.3 — the token request's `redirect_uri` is the one sent.
mutate "O8 the token request repeats the configuration's redirect URI instead of the login's" Oauth/Rfc/Rfc6749.lean \
  "  , (\"redirect_uri\", login.redirectUri.uri)
  , (\"client_id\", cfg.clientId)" \
  "  , (\"redirect_uri\", cfg.redirectUri.uri)
  , (\"client_id\", cfg.clientId)" breaks

# RFC 6749 §4.1.2 — the relying party's one authorization-response reader
# ignores what it does not recognise (\`4.1.2/client-ignore-unknown\`, the
# sign-in half).
mutate "O9 the callback reader falls back to a parameter it does not recognise" Oauth/Rfc/Rfc6749.lean \
  "      , iss := lookupParam params \"iss\", idToken := lookupParam params \"id_token\" })" \
  "      , iss := (lookupParam params \"iss\").orElse (fun _ => lookupParam params \"issuer\"), idToken := lookupParam params \"id_token\" })" breaks
mutate "O10 iss read but not among the recognised names (a repeated iss resolved, not refused)" Oauth/Rfc/Rfc6749.lean \
  'def callbackNames : List String := ["code", "state", "error", "error_description", "iss", "id_token"]' \
  'def callbackNames : List String := ["code", "state", "error", "error_description", "id_token"]' breaks
mutate "O11 the strict callback reader (refuses authuser) as the implementation" Oauth/Rfc/Rfc6749.lean \
  "  impl := readCallback
  satisfies := fun ps₁ ps₂ _ v hk => readCallback_ignores ps₁ ps₂ v hk" \
  "  impl := readCallbackStrict
  satisfies := fun ps₁ ps₂ _ v hk => readCallback_ignores ps₁ ps₂ v hk" breaks
# RFC 7519 §4.1.4/§4.1.5/§4 at the resource server and the assertion check —
# both on formality-jose's shared time window.
mutate "T1 the resource server's window forgets nbf (the earlier check)" Oauth/Rfc/Rfc9068/Core.lean \
  "  JwtTime.ofWhole d.claims.exp d.nbf (some (.ofNat d.claims.iat))" \
  "  JwtTime.ofWhole d.claims.exp none (some (.ofNat d.claims.iat))" breaks
mutate "T2 the resource server keeps a private exp rule instead of the shared check" Oauth/Rfc/Rfc9068/Core.lean \
  "  else match d.time.check x.timePolicy now with
    | .error e => .error (.time e)
    | .ok () => .ok d.claims" \
  "  else if d.claims.exp ≤ now then .error (.time (.expired d.claims.exp now))
  else .ok d.claims" breaks
mutate "T3 the access-token reader consults a claim it does not declare" Oauth/Rfc/Rfc9068/Core.lean \
  "  match c.lookup \"scope\" with
  | none => .ok ∅" \
  "  match (c.lookup \"scope\").orElse (fun _ => c.lookup \"scp\") with
  | none => .ok ∅" breaks
mutate "T4 the access-token reader rounds exp up" Oauth/Rfc/Rfc9068/Core.lean \
  "  | some e => match JwtTime.wholeSeconds? e.floor with" \
  "  | some e => match JwtTime.wholeSeconds? e.ceil with" breaks
mutate "T5 the replay store keeps a jti only until exp (an authorization server's earlier store)" Oauth/Rfc/Rfc7523.lean \
  "def AssertionClaims.replayHorizon (c : AssertionClaims) : Nat :=
  c.exp + timePolicy.leeway.seconds" \
  "def AssertionClaims.replayHorizon (c : AssertionClaims) : Nat :=
  c.exp" breaks
mutate "T6 the assertion check's window forgets nbf" Oauth/Rfc/Rfc7523.lean \
  "  JwtTime.ofWhole c.exp c.nbf c.iat" \
  "  JwtTime.ofWhole c.exp none c.iat" breaks
mutate "T7 the assertion reader rounds exp up" Oauth/Rfc/Rfc7523.lean \
  "  | some e => match JwtTime.wholeSeconds? e.floor with" \
  "  | some e => match JwtTime.wholeSeconds? e.ceil with" breaks

# The leeway a field of `Expected`, the introspection rules onto
# formality-jose, `typ` as a media type (T13).
mutate "T8 the resource server compares typ as a string again (refuses at+JWT)" Oauth/Rfc/Rfc9068/Core.lean \
  "  if TypHeader.is atJwtTyp d.typ = false then .error (.wrongType d.typ)" \
  "  if ¬(d.typ = some atJwtTyp ∨ d.typ = some \"application/at+jwt\") then .error (.wrongType d.typ)" breaks
mutate "T9 the media type is read without folding case" Oauth/TypHeader.lean \
  "  let l := typ.toList.map AuthHeaders.Authorization.lowerAscii" \
  "  let l := typ.toList" breaks
mutate "T10 the media type ignores the implied application/ prefix" Oauth/TypHeader.lean \
  "  if l.contains '/' then l else \"application/\".toList ++ l" \
  "  l" breaks
mutate "T11 the introspection answer's exp gets the RS's leeway" Oauth/Rfc/Rfc7662/Core.lean \
  "def introspectionPolicy : Jose.TimePolicy := { leeway := .zero, exp := .required }" \
  "def introspectionPolicy : Jose.TimePolicy := { leeway := .maximum, exp := .required }" breaks
mutate "T12 the signed answer's own window is not checked (a future iat admitted)" Oauth/Rfc/Rfc7662/Core.lean \
  "  else match e.time.check (envelopePolicy r) askedAt with
    | .error t => .error (.envelopeTime t)
    | .ok () => .ok ()" \
  "  else .ok ()" breaks
mutate "T13 the answer's age is measured from iat rounded up" Oauth/Rfc/Rfc7662/Core.lean \
  "  else if e.iat.floor + r.skew.seconds < askedAt then .error .stale" \
  "  else if e.iat.ceil + r.skew.seconds < askedAt then .error .stale" breaks
# RFC 6749 §3.2 / §2.3.1 — the token request's URI is the registered
# endpoint, query included, nothing added (`3.2/client-token-endpoint-query`,
# `2.3.1/client-no-credentials-in-uri`).
mutate "O12 urlPath? splits the string on / again (dropped ?tenant=a after an empty path, before the fix)" Oauth/Rfc/Rfc6749.lean \
  '    if (sch = "https" ∨ sch = "http") ∧ u.toComponents.authority.map (·.userinfo) = some none then
      some (HttpsIdentifier.originForm u.toComponents.path u.toComponents.query)
    else none' \
  '    match ((url.drop (if url.startsWith "https://" then 8 else 7)).toString.splitOn "/") with
    | _ :: parts => some ("/" ++ String.intercalate "/" parts)
    | [] => none' breaks
mutate "O13 the relying party's endpoint path drops the query" Oauth/Rfc/Rfc6749.lean \
  '  let path ← urlPath? url
  some { host, port, path }' \
  '  let path ← (urlPath? url).map (fun p => (p.splitOn "?").headD p)
  some { host, port, path }' breaks
mutate "O14 the request target drops the endpoint's query" Oauth/Identifier.lean \
  'def requestTarget (i : HttpsIdentifier) : String := originForm i.path i.query' \
  'def requestTarget (i : HttpsIdentifier) : String := originForm i.path none' breaks
mutate "O15 the token request is sent to the endpoint's origin and path" Oauth/TokenEndpoint.lean \
  'def uri (r : TokenHttpRequest) : String := r.endpoint.toString' \
  'def uri (r : TokenHttpRequest) : String := r.endpoint.origin ++ r.endpoint.path' breaks
mutate "O16 the token request carries its parameters in the URI (the GET-shaped request)" Oauth/TokenEndpoint.lean \
  'def uri (r : TokenHttpRequest) : String := r.endpoint.toString' \
  'def uri (r : TokenHttpRequest) : String := r.endpoint.toString ++ String.join (r.request.params.map fun kv => "&" ++ kv.1 ++ "=" ++ kv.2)' breaks
# RFC 8414 §4 / RFC 9728 §6 — the identifier is compared after the JSON
# escapes are removed (`4/unescape-first`, `6/unescape-first`).
mutate "O17 the AS metadata reader checks the issuer as spelled before parsing" Oauth/Rfc/Rfc8414.lean \
  '  let md ← AsMetadata.parseFields body
  let md ← (bindToExpected (·.issuer.toString) expected.toString md).mapError .identifierMismatch' \
  '  if (body.splitOn ("\"issuer\":\"" ++ expected.toString ++ "\"")).length < 2 then throw .badJson
  let md ← AsMetadata.parseFields body
  let md ← (bindToExpected (·.issuer.toString) expected.toString md).mapError .identifierMismatch' breaks
mutate "O18 the resource metadata reader checks the resource as spelled before parsing" Oauth/Rfc/Rfc9728.lean \
  '  let md ← ResourceMetadata.parseFields body
  (bindToExpected (·.resource.toString) expectedResource.toString md).mapError .identifierMismatch' \
  '  if (body.splitOn ("\"resource\":\"" ++ expectedResource.toString ++ "\"")).length < 2 then throw .badJson
  let md ← ResourceMetadata.parseFields body
  (bindToExpected (·.resource.toString) expectedResource.toString md).mapError .identifierMismatch' breaks
# RFC 9068 §4 — the RS verifies with the keys the AS provides
# (`4/as-keys`).
mutate "O19 the key source takes any document's jwks_uri, not only the expected issuer's" Oauth/AsKeys/Core.lean \
  '  if md.issuer = x.issuer then md.jwksUri else none' \
  '  md.jwksUri' breaks
mutate "O21 the Spec's impl is the guessed /jwks path" Oauth/AsKeys/Core.lean \
  '  impl := publishedJwksUri' \
  '  impl := literalJwksPath' breaks
# RFC 7662's two audiences. The envelope's `aud`
# (RFC 9701 §5) is a `List ClientId`; U1 is the swap the old `List String`
# admitted, written the only way it still compiles.
mutate "U1 the envelope's audience is held to the resource identifier (the swap)" Oauth/Rfc/Rfc7662/Core.lean \
  '  else if r.client ∉ e.aud then .error .wrongRecipient' \
  '  else if ClientId.ofWire r.expected.resource ∉ e.aud then .error .wrongRecipient' breaks:checkEnvelope_ok
mutate "U2 the envelope's recipient is not checked" Oauth/Rfc/Rfc7662/Core.lean \
  '  else if r.client ∉ e.aud then .error .wrongRecipient
' \
  '' breaks

mutate "N0 (negative control) a docstring-only edit" Oauth/Rfc/Rfc6749.lean \
  "/-- The members \`bearerAccessToken?\` reads. -/" \
  "/-- The members that \`bearerAccessToken?\` reads. -/" builds
# --- The token surface (`Oauth.TokenSurface`): the tokens channel of the deploy
# permit. S1–S4 break a theorem; S5–S7 are declarations the library cannot see,
# caught by the gate's `oauth-token-surface check` (S6, S7: the reader refuses
# what the declaration admits) or by the deploy permit's own suite (S5: a scope-stripping migration).
# S1: a stale copy is not a break — the names-and-kinds check. `breaksFormat_sound`.
mutate "S1 a claim compared with rewritten stored state is not a break" Oauth/TokenSurface.lean \
  '   | .stored fact => if !ws.isEmpty && stale.contains fact then [.stale id part rd.name fact] else []' \
  '   | .stored _ => []' breaks
# S2: the rollback judged in the forward direction. `rollback_sound`.
mutate "S2 the rollback is the forward rule" Oauth/TokenSurface.lean \
  'def rollbackBreaks (running new : Surface) : List Break := breaks new running []' \
  'def rollbackBreaks (running new : Surface) : List Break := breaks running new []' breaks
# S3: a required claim the writer may omit is not a break. `breaksFormat_sound`.
mutate "S3 a required claim the writer does not always write is no break" Oauth/TokenSurface.lean \
  '  (if rd.need = .required && !(ws.any (·.presence == .always)) then [.missing id part rd.name] else []) ++' \
  '  ([] : List Break) ++' breaks
# S4: the Spec's counter is the real check. `compatibleSpec.rejects`.
mutate "S4 the token Spec's counter is the real check" Oauth/TokenSurface.lean \
  '  counter := sameNames' \
  '  counter := compatible' breaks
mutate "S5 the access token's scope declared carried, not compared with the grant row (the deploy permit's suite: a scope-stripping migration)" Oauth/TokenFormats.lean \
  '  | "scope" => some ⟨"scope", [.string], .optional, .stored "grant.scopes"⟩' \
  '  | "scope" => some ⟨"scope", [.string], .optional, .carried⟩' builds
mutate "S6 grant_id declared to read any number (oauth-token-surface check: the reader refuses 7.5)" Oauth/TokenFormats.lean \
  '  | "grant_id" => some ⟨"grant_id", [.natural], .required, .stored "grant.row"⟩' \
  '  | "grant_id" => some ⟨"grant_id", [.number], .required, .stored "grant.row"⟩' builds
mutate "S7 the access token's typ declared an exact string (oauth-token-surface check: the reader reads AT+JWT)" Oauth/TokenFormats.lean \
  'def accessTypRule : TypRule := .mediaType atJwtTyp' \
  'def accessTypRule : TypRule := .exact [atJwtTyp]' builds
# --- CIMD: private key material and the client's authentication method ---
mutate "C1 private key material looked for only when token_endpoint_auth_method is absent (the earlier defect)" Oauth/Rfc/Cimd.lean \
  '  else if hasPrivateKey v then some "private key material in jwks (§4.1)"
  else match v.lookup "token_endpoint_auth_method" >>= JsonValue.asString? with
  | some m =>
    if m ∈ sharedSecretMethods then
      some s!"token_endpoint_auth_method {m} (§4.1: a shared symmetric secret)"
    else none
  | none => none' \
  '  else match v.lookup "token_endpoint_auth_method" >>= JsonValue.asString? with
  | some m =>
    if m ∈ sharedSecretMethods then
      some s!"token_endpoint_auth_method {m} (§4.1: a shared symmetric secret)"
    else none
  | none => if hasPrivateKey v then some "private key material in jwks (§4.1)" else none' breaks
mutate "C2 the client identifier's host re-split from the string (the F1 reader)" Oauth/Rfc/Cimd.lean \
  'def host (c : ClientIdUrl) : String := c.authority.host' \
  'def host (c : ClientIdUrl) : String := ((c.url.drop 8).toString.splitOn "/").headD ""' breaks
mutate "C3 dot segments compared without percent-decoding" Oauth/Rfc/Cimd.lean \
  '  decodeDots seg == ['"'"'.'"'"'] || decodeDots seg == ['"'"'.'"'"', '"'"'.'"'"']' \
  '  seg == ['"'"'.'"'"'] || seg == ['"'"'.'"'"', '"'"'.'"'"']' breaks
mutate "C4 the identifier case-folded before it is read (§3 says simple string comparison)" Oauth/Rfc/Cimd.lean \
  '  match HttpsIdentifier.parse s with
  | .error r => .error (.identifier r)' \
  '  match HttpsIdentifier.parse (Rfc3986.Normalize.lowerString s) with
  | .error r => .error (.identifier r)' breaks
# CIMD §3/§4 "comparisons MUST be made using simple string comparison", MCP
# `reg/client-id-url` / `reg/client-document`: the
# document's `client_id` is bound to the URL fetched byte for byte. C5 is the
# comparison a URL normaliser makes (`Oauth.normalising`'s, the rule itself
# changed — so every reader of the five standards pays for it, and the #guard
# over the real `validate` refuses the trailing-slash document); C6 is
# `Oauth.Cimd.clientIdExactSpec`'s own counter replaced by the right binder, so
# `rejects` would prove nothing.
mutate "C5 the self-identifier compared after trimming a trailing slash" Oauth/SelfIdentifier.lean \
  "  if declared doc = expected then .ok doc else .error ⟨expected, declared doc⟩" \
  "  if trimTrailingSlashes (declared doc) = trimTrailingSlashes expected then .ok doc else .error ⟨expected, declared doc⟩" breaks
mutate "C6 clientIdExactSpec's counter is the exact binder (the Spec would prove nothing)" Oauth/Rfc/Cimd.lean \
  '  counter := normalising ClientMetadata.clientId' \
  '  counter := bindToExpected ClientMetadata.clientId' breaks
# RFC 9207 §2.4 for error responses — one reader for both clients
# The error-first order itself is unrepresentable (`Attributed`, a sign-in
# layer's `ProviderRefusal`); these are the mistakes still writable.
mutate "I1 an error response read without its iss (the F1 reader)" Oauth/Rfc/Rfc6749.lean \
  '        , state := ⟨st⟩, iss := lookupParam params "iss" })' \
  '        , state := ⟨st⟩, iss := none })' breaks
mutate "I2 the error charset admits a double quote" Oauth/Rfc/Rfc6749Abnf.lean \
  "  c == ' ' || c == '!' || ('#' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~')" \
  "  c == ' ' || c == '!' || c == '\"' || ('#' ≤ c && c ≤ '[') || (']' ≤ c && c ≤ '~')" breaks
mutate "I3 a missing iss accepted from a server that promised it" Oauth/Rfc/Rfc9207.lean \
  '  | none => if advertised then .error .missing else .ok ()' \
  '  | none => .ok ()' breaks
mutate "I4 a matching iss from a non-advertising server discarded (the declared local policy reversed silently)" Oauth/Rfc/Rfc9207.lean \
  '    | .ok _ => .ok ()
    | .error m => .error (.mismatch m)' \
  '    | .ok _ => if advertised then .ok () else .error .missing
    | .error m => .error (.mismatch m)' breaks
# RFC 7591 §3.2 — the registration response, read with its status

mutate "O22 the registration read without its status (the earlier reader; registrationStatusSpec's counter)" Oauth/Rfc/Rfc7591.lean \
  '  if status = 201 then RegisteredClient.ofLookup issuer get
  else if status = 400 then .error (RegistrationError.ofLookup get)
  else .error (.unexpectedStatus status)' \
  '  RegisteredClient.ofLookup issuer get' breaks
mutate "O23 a 400 that carries a client_id read as a registration" Oauth/Rfc/Rfc7591.lean \
  '  else if status = 400 then .error (RegistrationError.ofLookup get)' \
  '  else if status = 400 then (match get.str "client_id" with
    | some _ => RegisteredClient.ofLookup issuer get
    | none => .error (RegistrationError.ofLookup get))' breaks
mutate "O24 the body reader called past the status test" Oauth/Rfc/Rfc7591.lean \
  '    | some v => readRegistrationFields issuer status v.lookup' \
  '    | some v => RegisteredClient.ofLookup issuer v.lookup' breaks
mutate "O25 the registration reader acts on a member it does not define" Oauth/Rfc/Rfc7591.lean \
  '    match get.str "client_id" with
    | none => .error .missingClientId' \
  '    match (get.str "client_id").orElse (fun _ => get.str "clientId") with
    | none => .error .missingClientId' breaks
mutate "O26 a cross-issuer refusal reported as a method this client lacks (F4)" Oauth/Rfc/Rfc7591.lean \
  '  if c.issuer ≠ issuer then .error (.otherIssuer c.issuer issuer)' \
  '  if c.issuer ≠ issuer then .error (.unsupportedAuthMethod s!"credentials belong to {c.issuer}")' breaks
mutate "O27 registrationStatusSpec's counter is the real reader" Oauth/Rfc/Rfc7591.lean \
  '  counter := fun issuer _ get => RegisteredClient.ofLookup issuer get' \
  '  counter := readRegistrationFields' breaks
# The emitters left `Lean.Json`; each lists its members sorted, the order `Json.mkObj` wrote them
# in, and `Oauth.LeanJsonBytes` proves the bytes are the old emitter's. A
# member out of place is a different byte string on a live wire.
mutate "O28 the access token's claims with jti before iss: every payload's bytes change" Oauth/Rfc/Rfc9068/Core.lean \
  '       , ("iss", .str c.iss.toString), ("jti", .str c.jti) ]' \
  '       , ("jti", .str c.jti), ("iss", .str c.iss.toString) ]' breaks
mutate "O29 the access token's header written alg, typ, kid (the old literal's list order)" Oauth/Rfc/Rfc9068/Core.lean \
  '  .obj [("alg", .str Jose.Alg.rs256.wire), ("kid", .str kid), ("typ", .str atJwtTyp)]' \
  '  .obj [("alg", .str Jose.Alg.rs256.wire), ("typ", .str atJwtTyp), ("kid", .str kid)]' breaks
mutate "O30 the introspection answer writes token_type before sub" Oauth/Rfc/Rfc7662/Core.lean \
  '      ++ [ ("sub", .str c.sub.wire), ("token_type", .str (tokenTypeOf c.cnf)) ]' \
  '      ++ [ ("token_type", .str (tokenTypeOf c.cnf)), ("sub", .str c.sub.wire) ]' breaks
mutate "O31 the CIMD document lists logo_uri before grant_types" Oauth/Rfc/Cimd.lean \
  '    ++ [ ("grant_types", strs m.grantTypes) ]
    ++ optStr "logo_uri" m.logoUri' \
  '    ++ optStr "logo_uri" m.logoUri
    ++ [ ("grant_types", strs m.grantTypes) ]' breaks
# Re-targeted 2026-11-22: `ResourceMetadata.names` moved above
# the record (the extension slot is indexed by it), so the mutation names the
# members table alone; `members_names` is the `rfl` that fails.
mutate "O32 the RFC 9728 table in the RFC's order (resource first): the served bytes change" Oauth/Rfc/Rfc9728.lean \
  "  [ .strs \"authorization_details_types_supported\" md.authorizationDetailsTypes
  , .strs \"authorization_servers\" md.authorizationServers.toStrings
  , .strs \"bearer_methods_supported\" md.bearerMethods
  , .str \"resource\" md.resource.toString
  , .opt \"resource_name\" md.resourceName
  , .strs \"scopes_supported\" md.scopesSupported ]" \
  "  [ .str \"resource\" md.resource.toString
  , .opt \"resource_name\" md.resourceName
  , .strs \"authorization_details_types_supported\" md.authorizationDetailsTypes
  , .strs \"authorization_servers\" md.authorizationServers.toStrings
  , .strs \"bearer_methods_supported\" md.bearerMethods
  , .strs \"scopes_supported\" md.scopesSupported ]" breaks:members_names
mutate "O33 the metadata document written in reverse table order" Oauth/MetadataMembers.lean \
  'def document (ms : List Member) : JsonValue := .obj (ms.filterMap Member.emit)' \
  'def document (ms : List Member) : JsonValue := .obj (ms.filterMap Member.emit).reverse' breaks
# 2026-11-28: `authorization_servers` is an
# `Oauth.AuthorizationServers`, so the empty list has no inhabitant; a
# *producer* mutant cannot be written. These are the two the type leaves
# writable: the encoder, and the Spec's counter.
mutate "O71 the published authorization_servers drops its first entry (toStrings_ne_nil)" Oauth/Rfc/Rfc9728.lean \
  'def toStrings (s : AuthorizationServers) : List String := s.toList.map Issuer.toString' \
  'def toStrings (s : AuthorizationServers) : List String := s.toList.tail.map Issuer.toString' breaks
# The Spec's counter is the pre-2026-11-22 reader (`acceptsStrings`), not the
# implementation; swapping them makes `rejects` unprovable. As C4 in
# the client package: an unnamed error there reads as the mutant failing to
# elaborate, so the target is named.
mutate "O72 the authorization_servers Spec's counter is the real reader (authorizationServersSpec)" Oauth/Rfc/Rfc9728.lean \
  '  satisfies := ResourceMetadata.ofLookup_namesServers
  counter := ResourceMetadata.acceptsStrings' \
  '  satisfies := ResourceMetadata.ofLookup_namesServers
  counter := fun get => (ResourceMetadata.ofLookup get).toBool' breaks:authorizationServersSpec
# RFC 9449 §4.3 — the DPoP proof check (`Oauth.Rfc9449`). P1–P17 must break the `Oauth` library, each at
# the theorem named; P19–P20 are run-time facts no theorem can see (RFC 3986
# normalisation is tested against the RFC's own vectors), killed by
# `authtest`. P18 was one until SHA-256 became a definition
# behind `Crypto.Sha256.Backend`, and `athOf_spec` kills it.
mutate "P1 the typ check accepts any typ" Oauth/Rfc/Rfc9449.lean \
  '  if TypHeader.is "dpop+jwt" h.typ then .ok () else .error .typ' \
  '  if true then .ok () else .error .typ' breaks:checkTyp_ok
mutate "P2 checkClaims never calls the typ check" Oauth/Rfc/Rfc9449.lean \
  '  checkTyp h
  let c ← readProofClaims claims' \
  '  let c ← readProofClaims claims' breaks:checkClaims_ok_iff
mutate "P3 an htu with a query is read (only a fragment refused)" Oauth/Rfc/Rfc9449.lean \
  '    if u.toComponents.query.isSome || u.toComponents.fragment.isSome then .error .htuQueryOrFragment' \
  '    if u.toComponents.fragment.isSome then .error .htuQueryOrFragment' breaks:readHtu_ok
mutate "P4 htu compared raw, without the comparison key" Oauth/Rfc/Rfc9449.lean \
  '  if htuKey u = htuKey r.target.toComponents then .ok () else .error .htu' \
  '  if u = r.target.toComponents then .ok () else .error .htu' breaks:checkHtu_ok
mutate "P5 checkClaims skips ath" Oauth/Rfc/Rfc9449.lean \
  '  checkAth r c
' \
  '' breaks:checkClaims_ok_iff
mutate "P6 the accepted proof is not recorded (the store consulted, the insert forgotten)" Oauth/Rfc/Rfc9449.lean \
  '  return (c, log.record (replayKey r c) (acceptableUntil p.window c) now)' \
  '  return (c, log)' breaks:checkClaims_ok_iff
mutate "P7 the record expires at iat, not after the window (a replay inside the window is accepted)" Oauth/Rfc/Rfc9449.lean \
  'def acceptableUntil (w : ProofWindow) (c : ProofClaims) : Int := c.iat.floor + w.maxAge' \
  'def acceptableUntil (w : ProofWindow) (c : ProofClaims) : Int := c.iat.floor' breaks:checkClaims_replay
mutate "P8 no age bound on iat" Oauth/Rfc/Rfc9449.lean \
  '  if (now : Int) > c.iat.floor + w.maxAge then .error .iatTooOld' \
  '  if False then .error .iatTooOld' breaks:checkIat_ok
mutate "P9 the future bound reads iat rounded down (a fraction widens it)" Oauth/Rfc/Rfc9449.lean \
  '  else if c.iat.ceil > (now : Int) + w.leeway.seconds then .error .iatInFuture' \
  '  else if c.iat.floor > (now : Int) + w.leeway.seconds then .error .iatInFuture' breaks:checkIat_ok
mutate "P10 a required nonce may be absent (§11.3's downgrade)" Oauth/Rfc/Rfc9449.lean \
  '    | none => .error .nonce' \
  '    | none => .ok ()' breaks:checkNonce_ok
mutate "P11 the proof's key is read, its signature never checked" Oauth/Rfc/Rfc9449.lean \
  '  let key ← (Jose.verifyWithHeaderJwkSpec p.algs jwt).mapError .signature' \
  '  let key ← (Jose.readHeaderJwk jwt.header).mapError (.signature ∘ .key)' breaks:verifyProof_ok_iff
mutate "P12 htm compared case-insensitively" Oauth/Rfc/Rfc9449.lean \
  '  if c.htm = r.method then .ok () else .error .htm' \
  '  if c.htm.toUpper = r.method.toUpper then .ok () else .error .htm' breaks:checkHtm_ok
mutate "P13 jti of any length" Oauth/Rfc/Rfc9449.lean \
  '  if c.jti.length ≤ maxJtiLength then .ok () else .error .jtiTooLong' \
  '  if true then .ok () else .error .jtiTooLong' breaks:checkJti_ok
mutate "P14 typSpec's implementation is the checker without typ" Oauth/Rfc/Rfc9449/Specs.lean \
  '  impl := checkClaims
  satisfies := fun _ _ _ _ _ _ _ h => (checkClaims_ok_iff.mp h).typ' \
  '  impl := checkClaimsNoTyp
  satisfies := fun _ _ _ _ _ _ _ h => (checkClaims_ok_iff.mp h).typ' breaks:typSpec
mutate "P15 athSpec's implementation is the checker without ath" Oauth/Rfc/Rfc9449/Specs.lean \
  '  impl := checkClaims
  satisfies := by
    intro p r now log h cl x hx t ht' \
  '  impl := checkClaimsNoAth
  satisfies := by
    intro p r now log h cl x hx t ht' breaks:athSpec
mutate "P16 replaySpec's implementation is the checker that does not record" Oauth/Rfc/Rfc9449/Specs.lean \
  '  impl := checkClaims
  satisfies := fun _ _ _ _ _ _ _ _ h now'"'"' x => checkClaims_replay h now'"'"' x' \
  '  impl := checkClaimsNoRecord
  satisfies := fun _ _ _ _ _ _ _ _ h now'"'"' x => checkClaims_replay h now'"'"' x' breaks:replaySpec
mutate "P17 htuQuerySpec's implementation is the lax checker" Oauth/Rfc/Rfc9449/Specs.lean \
  '  impl := checkClaims
  satisfies := by
    intro p r now log h cl x hx s hs u hu' \
  '  impl := checkClaimsLaxHtu
  satisfies := by
    intro p r now log h cl x hx s hs u hu' breaks:htuQuerySpec
mutate "P18 ath is the base64url of the token itself, not of its SHA-256 (RFC 9449 Figure 13 refutes it)" Oauth/Rfc/Rfc9449.lean \
  '  Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash accessToken.toUTF8)' \
  '  Rfc4648.encodeString .base64urlUnpadded accessToken.toUTF8' breaks:athOf_spec
# RFC 9449 §6, §7 — the resource server's half (`Oauth.DPoP.Resource`,
# `Oauth.Cnf`). R1–R3 are the
# three Specs' counters written into the implementation.
# R1 and R2 are on the generic rules
# (`Oauth.SenderConstraint`): every bearer path and every constraint's mint
# runs them, so the mutation reaches DPoP's decision, the native mints and
# a sign-in layer's judge at once. R3 stays DPoP's (SC-5, `liftCheck`).
mutate "R1 the unconstrained path ignores cnf (a bound token is a bearer token again, SC-1, RFC 9449 §7.2)" Oauth/SenderConstraint.lean \
  '    | some _ => .error bound
    | none => .ok a' \
  '    | some _ => .ok a
    | none => .ok a' breaks:refuseBound_ok
mutate "R2 a constrained path never compares the token's binding with the evidence's (SC-3, RFC 9449 §7.1)" Oauth/SenderConstraint.lean \
  "      | .ok b => if bindingOf b = k then .ok (a, b) else .error .keyMismatch" \
  "      | .ok b => .ok (a, b)" breaks:matchBinding_ok
mutate "R3 the proof checked for a request without the token, so ath is never read (§4.3 step 12)" Oauth/Rfc/Rfc9449/Resource.lean \
  '  fun v tok now log proof => pc (.presenting v.method v.target tok) now log proof' \
  '  fun v tok now log proof => pc (.withoutToken v.method v.target) now log proof' breaks:boundWith_ok
mutate "R5 the cnf reader takes its method and ignores a confirmation method beside it (RFC 7800 §3.1)" Oauth/Rfc/Rfc7800.lean \
  '  | .obj [(n, v)] => if n = m.name then m.readValue v else .error .unsupportedMethod' \
  '  | .obj ((n, v) :: _) => if n = m.name then m.readValue v else .error .unsupportedMethod' breaks:write_read
mutate "SC9 the unconstrained path reads no binding from the claims (SC-1 wired to nothing)" Oauth/SenderConstraint.lean \
  '  refuseBound AccessClaimsOf.cnf .boundToKey (check tok now)' \
  '  refuseBound (fun _ => (none : Option B)) .boundToKey (check tok now)' breaks:unconstrained_ok
mutate "SC10 a constrained path compares the token's binding with nothing it read (SC-3 wired to nothing)" Oauth/SenderConstraint.lean \
  '  matchBinding AccessClaimsOf.cnf Prod.fst (check tok now) (fun _ => pc v tok now st ev)' \
  '  matchBinding (fun _ => (none : Option C.Binding)) Prod.fst (check tok now) (fun _ => pc v tok now st ev)' breaks:constrained_complete
mutate "SC11 the jkt method writes a value its reader refuses (the Method laws)" Oauth/Rfc/Rfc7800.lean \
  '  writeValue t := .str t.wire' \
  '  writeValue t := .arr [.str t.wire]' breaks:jkt
mutate "R6 introspection says token_type Bearer for a bound token (RFC 9449 §6.2)" Oauth/Rfc/Rfc7662/Core.lean \
  '      ++ [ ("sub", .str c.sub.wire), ("token_type", .str (tokenTypeOf c.cnf)) ]' \
  '      ++ [ ("sub", .str c.sub.wire), ("token_type", .str "Bearer") ]' breaks:toJson_bound
mutate "R7 the access-token writer drops cnf" Oauth/Rfc/Rfc9068/Core.lean \
  '    ++ optMember "cnf" Cnf.write c.cnf
' \
  '' breaks:toJsonWith_cnf
mutate "R8 the access-token reader drops cnf (the binding read as absent)" Oauth/Rfc/Rfc9068/Core.lean \
  '  return ⟨typ, body.claims exp iat cnf, nbf⟩' \
  '  return ⟨typ, body.claims exp iat none, nbf⟩' breaks:claimsOfJson_ok
mutate "R9 the replay log keeps expired entries (the store grows without bound)" Oauth/Rfc/Rfc9449.lean \
  '  ⟨(k, expiry) :: log.entries.filter fun (_, e) => decide ((now : Int) ≤ e)⟩' \
  '  ⟨(k, expiry) :: log.entries⟩' breaks:record_live
# --- the token surface's files on formality-json.
# Named TS1/TS2: T1/T2 above name the RFC 9068
# window's first two entries, and a label names exactly one entry.
mutate "TS1 the token surface imports Lean.Data.Json again" Oauth/TokenSurface.lean \
  'public import Rfc8259.Pretty
' \
  'public import Rfc8259.Pretty
public import Lean.Data.Json.Basic
' breaks
mutate "TS2 the typ rule written under its Lean name, read under the file's" Oauth/TokenSurface.lean \
  '    | .mediaType m => .obj [("media_type", .str m)]' \
  '    | .mediaType m => .obj [("mediaType", .str m)]' breaks
# --- the run-time walk covers the second root, the gate
# executable's `main` (`Oauth.TokenSurface.Gate`, outside the umbrella), and states that the `Lean.Json` byte proofs are unreachable
# from either root.
mutate "T14 the gate module imports Lean.Data.Json (the root outside the umbrella)" Oauth/TokenSurface/Gate.lean \
  'public import Check
' \
  'public import Check
public import Lean.Data.Json.Basic
' breaks
mutate "T15 a run-time module imports the Lean.Json byte proofs" Oauth/TokenSurface/Gate.lean \
  'public import Check
' \
  'public import Check
public import Oauth.LeanJsonBytes
' breaks
# --- RFC 6749 §2.3.1's "percent-encoded halves are valid Basic halves".
# B1: the construction is
# `Oauth.clientSecretBasic` (`Oauth.ClientSecretBasic`), which
# `basicAuthCredentials` and a resource server's introspection request share.
mutate "B1 the client leaves ':' unencoded in the id it puts in a Basic credential" Oauth/ClientSecretBasic.lean \
  '  { userId := percentEncode clientId' \
  '  { userId := Url.percentEncodeStr clientId.toUTF8 (fun b => b == 58 || Url.isUnreserved b)' breaks:clientSecretBasic
# --- The certificate split. Each puts the native
# mint back on a certificate module's run-time closure — the shape the split
# removed — and the closure pin in `Oauth.All` refuses it.
mutate "K1 the access-token certificate's module imports the native check again" Oauth/Rfc/Rfc9068/Core.lean \
  'public import Jose.Rfc.Rfc7515.Core
' \
  'public import Jose.Rfc.Rfc7515
' breaks
mutate "K2 the introspection certificate's module imports the native access-token check" Oauth/Rfc/Rfc7662/Core.lean \
  'public import Oauth.Rfc.Rfc9068.Core
' \
  'public import Oauth.Rfc.Rfc9068
' breaks
mutate "K3 cnf.jkt is read through the module that hashes (OpenSSL's SHA-256)" Oauth/Rfc/Rfc7800.lean \
  'public import Jose.Rfc.Rfc7638.Core
' \
  'public import Jose.Rfc.Rfc7638
' breaks
# K4–K5: the resource server's metadata and keys
# off the relying party's flow and the native check.
mutate "K4 the AS-metadata reader links the relying party's flow again (Rfc9207 → Rfc6749 → State)" Oauth/Rfc/Rfc8414.lean \
  'public import Oauth.Rfc.Rfc9207Metadata
' \
  'public import Oauth.Rfc.Rfc9207
' breaks
mutate "K5 AsKeys.Core imports the RFC 9068 umbrella (the native check)" Oauth/AsKeys/Core.lean \
  'public import Oauth.Rfc.Rfc9068.Core
' \
  'public import Oauth.Rfc.Rfc9068
' breaks
# SHA-256 by the host's `Crypto.Sha256.Backend`.
# While the digest was OpenSSL's opaque only the suite could see H1 (and P18,
# above); the formulas are now theorems over FIPS 180-4's definition (and
# Appendix B's challenge is `appendixB_challenge`, by the kernel). H3 is the
# DPoP pin's own mutation.
mutate "H1 the S256 challenge is the base64url of the verifier, not of its SHA-256" Oauth/Rfc/Rfc7636.lean \
  '  { value := Rfc4648.encodeString .base64urlUnpadded (Crypto.Sha256.hash (ascii v.secret)) }' \
  '  { value := Rfc4648.encodeString .base64urlUnpadded (ascii v.secret) }' breaks:challengeOf_s256
mutate "H3 the DPoP check imports OpenSSL's SHA-256 backend to call it directly" Oauth/Rfc/Rfc9449.lean \
  'public import Crypto.Sha256
' \
  'public import Crypto.Sha256
public import Crypto.Sha256.Openssl
' breaks
# The differential comparison's findings M1, M2, T1–T3. The URL members are typed, so
# the `String` reader itself no longer compiles; these are the wrong versions
# that still do.
mutate "O34 a jwks_uri that is not an identifier read as absent (M1's malformation dropped)" Oauth/Rfc/Rfc8414.lean \
  '  | some s => some <$> (HttpsIdentifier.parse s).mapError (.notIdentifier name)' \
  '  | some s => pure (HttpsIdentifier.parse s).toOption' breaks
mutate "O35 the AS metadata reader compares the document's issuer with itself (M2's binder)" Oauth/Rfc/Rfc8414.lean \
  '  let md ← (bindToExpected (·.issuer.toString) expected.toString md).mapError .identifierMismatch' \
  '  let md ← (bindToExpected (·.issuer.toString) md.issuer.toString md).mapError .identifierMismatch' breaks
mutate "O36 a non-string error member read as a success (T3, the reader before 2026-11-21)" Oauth/Rfc/Rfc6749.lean \
  '      (.read get "error_description" JsonValue.asString?)
      (.read get "error_uri" JsonValue.asString?))
  | some x => .error (.malformedError x)' \
  '      (.read get "error_description" JsonValue.asString?)
      (.read get "error_uri" JsonValue.asString?))
  | some _ => TokenResponse.ofSuccess get' breaks
mutate "O37 a malformed expires_in read as absent (T1)" Oauth/Rfc/Rfc6749.lean \
  '              expiresIn := .read get "expires_in" JsonValue.asIntegralNat?' \
  '              expiresIn := .collapsing get "expires_in" JsonValue.asIntegralNat?' breaks
mutate "O38 a refresh_token outside 1*VSCHAR read as none issued (T2)" Oauth/Rfc/Rfc6749.lean \
  '              refreshToken := .read get "refresh_token" TokenResponse.decodeRefreshToken }' \
  '              refreshToken := .collapsing get "refresh_token" TokenResponse.decodeRefreshToken }' breaks
# The error response's two OPTIONAL members are read three ways, and a
# malformed description does not cost the error code. A label is how a mutation
# is cited, so two mutations cannot share one.
mutate "O49 a malformed error_description read as absent (the earlier reader)" Oauth/Rfc/Rfc6749.lean \
  '      (.read get "error_description" JsonValue.asString?)' \
  '      (.collapsing get "error_description" JsonValue.asString?)' breaks:ofLookup_errorMembers
mutate "O50 a malformed error_uri read as absent" Oauth/Rfc/Rfc6749.lean \
  '      (.read get "error_description" JsonValue.asString?)
      (.read get "error_uri" JsonValue.asString?))' \
  '      (.read get "error_description" JsonValue.asString?)
      (.collapsing get "error_uri" JsonValue.asString?))' breaks:ofLookup_errorMembers
mutate "O51 a malformed error_description refuses the response (losing the code)" Oauth/Rfc/Rfc6749.lean \
  '  | some (.str e) => .error (.errorResponse e
      (.read get "error_description" JsonValue.asString?)
      (.read get "error_uri" JsonValue.asString?))' \
  '  | some (.str e) =>
    match get "error_description" with
    | some x => match x.asString? with
      | some d => .error (.errorResponse e (.value d) (.read get "error_uri" JsonValue.asString?))
      | none => .error (.malformedError x)
    | none => .error (.errorResponse e .absent (.read get "error_uri" JsonValue.asString?))' breaks:ofLookup_errorCode_kept
# RFC 6749 §3.1 — an authorization endpoint's query
# is retained; one already naming a parameter the request sends is refused.
mutate "O39 every endpoint-query name refused (any query refused, as before the retention rule)" Oauth/Rfc/Rfc6749.lean \
  '    if keys.contains k || keys.any (fun r => asciiName r == n) then some (.collides k)' \
  '    if true then some (.collides k)' breaks:b2cEndpoint_accepted
mutate "O40 the collision check compares raw names only (client%5Fid gets through)" Oauth/Rfc/Rfc6749.lean \
  '    if keys.contains k || keys.any (fun r => asciiName r == n) then some (.collides k)' \
  '    if keys.contains k then some (.collides k)' breaks:collisionSpec
mutate "O41 the request URL drops the endpoint's query" Oauth/Rfc/Rfc6749.lean \
  '  Url.appendParams e.url ps' \
  '  Url.appendParams (String.ofList (e.url.toList.takeWhile (· != '"'"'?'"'"'))) ps' breaks:queryParams_withParams
mutate "O42 the request URL writes a second ? after the endpoint's query (the 2026-10-14 defect)" Oauth/Rfc/Rfc6749.lean \
  '  Url.appendParams e.url ps' \
  '  e.url ++ "?" ++ Url.joinParams ps' breaks:queryParams_withParams
# RFC 9728's `resource` and `authorization_servers`
# as identifiers. O43 is the M1/T1 shape one document over — the malformation
# dropped and the caller acting on what is left. (`identifiersSpec`'s counter is
# the `String` reader itself, rejected on a kernel-decided document.)
mutate "O43 the RFC 9728 reader drops an authorization server it cannot read" Oauth/Rfc/Rfc8414.lean \
  "    match Issuer.parse s with
    | .error e => .error (MetadataError.notIdentifier name e)" \
  "    match Issuer.parse s with
    | .error _ => issuersOf name rest" breaks
mutate "O44 the RFC 9728 reader reads the resource's origin, not the resource" Oauth/Rfc/Rfc9728.lean \
  '  let resource ← reqId get "resource"' \
  '  let resource ← HttpsIdentifier.originId <$> reqId get "resource"' breaks
# RFC 6749 §3.2's token-endpoint half, after §3.1's fix. The query is retained and never added to; the
# mistakes below are the ones this endpoint's path still admits.
mutate "O45 the request line normalises an empty query away (RFC 3986 §6.2.3's delimiter trap)" Oauth/TokenEndpoint.lean \
  'def target (r : TokenHttpRequest) : String := r.endpoint.requestTarget' \
  'def target (r : TokenHttpRequest) : String :=
  HttpsIdentifier.originForm r.endpoint.path
    (if r.endpoint.query = some "" then none else r.endpoint.query)' breaks:target_query_some
mutate "O46 the URL printer normalises an empty query away (the round trip loses the ?)" Oauth/Identifier.lean \
  'def queryPart : Option String → String
  | some q => "?" ++ q
  | none => ""' \
  'def queryPart : Option String → String
  | some q => if q = "" then "" else "?" ++ q
  | none => ""' breaks:toString_split
mutate "O47 the token request adds its parameters to the request line (the GET-shaped target)" Oauth/TokenEndpoint.lean \
  'def target (r : TokenHttpRequest) : String := r.endpoint.requestTarget' \
  'def target (r : TokenHttpRequest) : String := r.endpoint.requestTarget ++ String.join (r.request.params.map fun kv => "&" ++ kv.1 ++ "=" ++ kv.2)' breaks:target_request_independent
mutate "O48 the request-line Spec stated without the query (its own implementation refutes it)" Oauth/TokenEndpoint.lean \
  '  ∀ url ep t, HttpsIdentifier.parse url = .ok ep →
    targetOf ⟨ep, t⟩ = HttpsIdentifier.originForm ep.path ep.query' \
  '  ∀ url ep t, HttpsIdentifier.parse url = .ok ep →
    targetOf ⟨ep, t⟩ = HttpsIdentifier.originForm ep.path none' breaks:targetSpec
# `checkIssParam` takes the request's issuer as an
# `Oauth.Issuer` (RFC 9207 §2.4's expectation, which cannot be a string that is
# not an issuer) and compares the response's wire `iss` with it. O52 is the
# vacuous comparison the type cannot rule out: the response's `iss` with itself.
# A label names exactly one entry.
mutate "O52 the response's iss is compared with itself (RFC 9207 §2.4 vacuous)" Oauth/Rfc/Rfc9207.lean \
  '    match bindToExpected id expected.toString i with' \
  '    match bindToExpected id i i with' breaks:checkIssParam_foreign
# OIDC Core §3.1.2 — the authorization endpoint
# utilises TLS. The endpoint holds an `Oauth.HttpsIdentifier`, so the hole the
# old `String` had (a plain `http://` configuration) is unrepresentable: the
# well-formed wrong versions are the ones that serve the rule from somewhere
# else. O53 is the placement rule calling every `http` host this machine (its
# killer is one layer down — a change to `RedirectUri.lean` is reported there
# before `Rfc6749.lean` elaborates, hence `breaks` and not a named killer);
# O54 is the shortcut the type invites at the endpoint — "the provider
# published http, so assume https" — which fabricates an identifier for a
# *different* string, and `plainHttp_refused` is the kernel-decided witness it
# must fail.
#
# Two mutations cannot share a label, because a label is how a mutation is
# cited.
mutate "O53 http to any host classified as this machine (the authorization endpoint's TLS rule lost)" Oauth/RedirectUri.lean \
  '      | none => .error (.httpNotLoopback a.host)' \
  '      | none => .ok (.loopback .localhost)' breaks
mutate "O54 an http endpoint read as its https spelling (assume TLS rather than refuse)" Oauth/Rfc/Rfc6749.lean \
  '  match _hi : HttpsIdentifier.parse s with
  | .error r => .error (.identifier r)
  | .ok i => AuthorizationEndpoint.ofIdentifier keys i' \
  '  match _hi : HttpsIdentifier.parse
      (if s.startsWith "http://" then "https://" ++ (s.drop 7).toString else s) with
  | .error r => .error (.identifier r)
  | .ok i => AuthorizationEndpoint.ofIdentifier keys i' breaks:plainHttp_refused

# RFC 6749 §3.1 / §8.2 — the extension slot: an extension cannot redefine a
# base parameter, its values are encoded once, and a repeated own parameter is
# refused. A label is how a mutation is cited, so two cannot share one — the
# preflight answers DUPLICATE LABEL and runs nothing.
mutate "O55 freshness is vacuous (an extension may spell a base parameter)" Oauth/Extension.lean \
  "  fresh : ∀ n ∈ owned.map (·.wire), n ∉ base" \
  "  fresh : ∀ n ∈ owned.map (·.wire), n ∉ base ∨ True" breaks:render_names_fresh
mutate "O56 an extension's value reaches the URL unencoded (a \\& in it starts a parameter)" Oauth/Extension.lean \
  "  e.values.map fun kv => (kv.1, percentEncode kv.2)" \
  "  e.values" breaks:render_no_delims
mutate "O57 the extension's parameters are sent before the base's" Oauth/Rfc/Rfc6749.lean \
  "def AuthorizationRequest.params (r : AuthorizationRequest) : List (String × String) :=
  r.baseParams ++ r.extra.render" \
  "def AuthorizationRequest.params (r : AuthorizationRequest) : List (String × String) :=
  r.extra.render ++ r.baseParams" breaks:params_base
mutate "O58 read_once resolves a repeated parameter first-wins (the lookup this replaced)" Oauth/Extension.lean \
  "  match occurrences ps n with
  | [] => .ok none
  | [kv] => .ok (some kv.2)
  | _ => .error s!\"parameter {n.wire} appears more than once\"" \
  "  .ok ((occurrences ps n).head?.map Prod.snd)" breaks:read_once_some
mutate "O59 metadata freshness is vacuous (an extension may redefine a base member)" Oauth/MetadataMembers.lean \
  "  fresh : ∀ m ∈ members, m.name ∉ base" \
  "  fresh : ∀ m ∈ members, m.name ∉ base ∨ True" breaks:append_nodup
mutate "O60 the read-once Spec stated without its rule (its own counter refutes it)" Oauth/Extension.lean \
  "  prop := ReadsOnce
  impl := read_once" \
  "  prop := fun _ => True
  impl := read_once" breaks:readOnceSpec

# The grants a server offers, against the grants this
# client uses. O61 is the check dropped — the reader before the change, which
# accepts a server offering only the implicit grant (RFC 9700 §2.1.2 says a
# client should not use it). O62 is that decision reversed at the source: the
# implicit grant added to the client's set.
mutate "O61 the grant check dropped (a server offering only implicit is accepted)" Oauth/Rfc/Rfc8414.lean \
  "  if \"S256\" ∉ md.codeChallengeMethods then throw .missingS256
  md.checkGrants" \
  "  if \"S256\" ∉ md.codeChallengeMethods then throw .missingS256
  return md" breaks
mutate "O62 implicit read as a grant this client uses (RFC 9700 §2.1.2's decision lost)" Oauth/GrantType.lean \
  "def clientGrantTypes : List GrantType := [.authorizationCode, .refreshToken]" \
  "def clientGrantTypes : List GrantType := [.authorizationCode, .implicit, .refreshToken]" breaks

# The collision rule is per request — an endpoint
# presetting an optional name a login does not send is retained, not refused.
#
# O63 restores the family-wide rule at `startable`: the mutation is refused at
# the type, not by a theorem, because the `LoginStart` it would mint carries
# the per-request `noClash` proof and the family-wide question cannot discharge
# it ("made unrepresentable"). O64 is the regression theorem's own mutant:
# a well-formed `sentNames` that treats `login_hint` as always sent, which
# `startable_optional_preset` kernel-decides false.
mutate "O63 the collision check family-wide again (the LoginStart proof refuses it)" Oauth/Rfc/Rfc6749.lean \
  '    match h : ep.clashWith (AuthorizationRequest.sentNames cfg.responseType loginHint
        (Ext.none AuthorizationRequest.keys)) with' \
  '    match h : ep.clashWith AuthorizationRequest.keys with' unrepresentable
mutate "O64 sentNames treats login_hint as always sent (an optional preset refused with no hint)" Oauth/Rfc/Rfc6749.lean \
  '    ++ (match loginHint with
        | some _ => ["login_hint"]
        | none => [])' \
  '    ++ ["login_hint"]' breaks:startable_optional_preset
# The runtime half: `beginLogin` checks the endpoint against no hint but builds
# the login for the hint the caller asked for (the check and the wire disagree —
# the record's `noClash` proof is about `none`). The library still compiles, so
# only the suite sees it: `authtest`'s "a code login WITH a hint is refused where
# the endpoint presets login_hint" fails (308 passed, 1 failed).
mutate "O65 beginLogin checks the endpoint with no hint, then sends the caller's" Oauth/Rfc/Rfc6749.lean \
  '  let s ← match cfg.startable authorizationEndpoint loginHint with' \
  '  let s ← match cfg.startable authorizationEndpoint none with' suite:authtest ../formality-oauth-openssl:OauthOpenssl
# A metadata document that names a member twice is
# refused, the rule JOSE applies to its own objects (`duplicateName?`). O66 is
# the AS reader's gate dropped — the reader that resolves the repeat
# first-wins; O67 is
# the RFC 9728 reader's. Each must stop the build at the theorem that states
# the refusal (`parseAsMetadata_repeated` / `parseResourceMetadata_repeated`),
# which is what `breaks:<name>` pins.
mutate "O66 the duplicate gate dropped from the AS metadata reader (first-wins again)" Oauth/Rfc/Rfc8414.lean \
  "  match Metadata.distinctMembers f with
  | .error n => .error (.duplicateMember n)
  | .ok f => AsMetadata.ofLookup (Metadata.Lookup.ofFields f)" \
  "  AsMetadata.ofLookup (Metadata.Lookup.ofFields f)" breaks:parseObject_repeated
mutate "O67 the duplicate gate dropped from the protected-resource reader (first-wins again)" Oauth/Rfc/Rfc9728.lean \
  "  match Metadata.distinctMembers f with
  | .error n => .error (.duplicateMember n)
  | .ok f => ResourceMetadata.ofLookup (Metadata.Lookup.ofFields f)" \
  "  ResourceMetadata.ofLookup (Metadata.Lookup.ofFields f)" breaks:parseObject_repeated
# RFC 8414 §2's REQUIRED members are required when
# READING (`response_types_supported` was read as optional). O68 is that reader
# again, at the call; O69 is the shortcut inside `reqArr` (an absent member is
# `[]`); O70 drops the grants gate that now precedes the endpoints. Each must
# stop the build at the theorem that states the rule.
mutate "O68 response_types_supported read as optional again (an absent REQUIRED member accepted)" Oauth/Rfc/Rfc8414.lean \
  '  let responseTypes ← reqArr get "response_types_supported"' \
  '  let responseTypes ← optArr get "response_types_supported"' breaks:ofLookup_required
mutate "O69 reqArr reads an absent member as [] (the REQUIRED array defaulted)" Oauth/Rfc/Rfc8414.lean \
  '  | none => .error (.missingField name)
  | some x => match x.asStringArray? with
    | some l => .ok l
    | none => .error (.missingField name)

/-- What a REQUIRED array member read' \
  '  | none => .ok []
  | some x => match x.asStringArray? with
    | some l => .ok l
    | none => .error (.missingField name)

/-- What a REQUIRED array member read' breaks:reqArr_absent
mutate "O70 the grants gate dropped from the AS metadata reader (an implicit-only server passes ofLookup)" Oauth/Rfc/Rfc8414.lean \
  '    if AsMetadata.offersSupportedGrantOf (AsMetadata.offeredGrantsOf gs) then .ok gs
    else .error (.noSupportedGrant (AsMetadata.offeredGrantsOf gs))' \
  '    .ok gs' breaks:readGrants_ok
}
. "$(dirname "$0")/../../formality-core/tool/mutation-driver.sh"
mutation_main "$@"
