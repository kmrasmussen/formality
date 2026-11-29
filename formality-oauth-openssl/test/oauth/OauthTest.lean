-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import OauthOpenssl
public import Check
public import Jose.Rfc.Rfc7515.Sign
public import CryptoOpenssl.Es256Sign

public section
@[expose] section

/-!
# formality-oauth test suite

Exits NON-ZERO on any failure.

## What this suite is trying to be

The value of an auth test suite is almost entirely in its **negative** cases. A
validator that accepts good tokens but rejects nothing is indistinguishable from
`fun _ => true`, and that is a total authentication bypass — so most of what
follows is about rejection.

Sources of ground truth, rather than self-consistency:

* **RFC 7636 Appendix B** — the official PKCE S256 test vector, verbatim. If our
  challenge derivation disagrees with it, PKCE is broken.
* **`AuthHeaders.Authorization`**, the strict server-side parser, reading back the
  `client_secret_basic` header the client builds.

The JOSE checks are
formality-jose's `josetest` and the ID-token checks the OpenID Connect layer's
own `oidctest`; the sign-in glue's session checks are its suite, not this one.

## The harness is negative-controlled

An expected value was deliberately broken and the suite was confirmed to
report a failure and exit non-zero, rather than passing vacuously.
-/

open Oauth

/-- **This suite's SHA-256 is the pure backend** — FIPS 180-4's definition,
compiled. The suite tests OAuth against the specification; that
OpenSSL's SHA-256 is the specification is formality-crypto's to test
(`cryptotest`: NIST CAVP and the differential), and every backend is the pure
one (`Crypto.Sha256.Backend.eq_pure`), so nothing here depends on which. -/
instance : Crypto.Sha256.Backend := .pure

/-- The comparison is the host's, as the hash would be on a native path: the
suite exercises OpenSSL's `CRYPTO_memcmp` (whose *answer* the law ties to
equality; the timing claim is prose, and `cryptotest` checks the answer).
The native OAuth mints already pin `.openssl`
themselves; the instance is for the suite's own calls to `checkNonce`,
`verifyChallenge` and `Oauth.State.consume`. -/
instance : Crypto.TimingSafeEq := .openssl

abbrev Counters := IO.Ref (Nat × Nat)

def check (c : Counters) (name : String) (ok : Bool) : IO Unit := do
  let (p, f) ← c.get
  if ok then c.set (p + 1, f)
  else
    c.set (p, f + 1)
    IO.eprintln s!"  FAIL: {name}"

def checkEq {α : Type} [BEq α] [ToString α] (c : Counters) (name : String) (actual expected : α)
    : IO Unit := do
  if actual == expected then check c name true
  else
    check c name false
    IO.eprintln s!"    expected: {expected}"
    IO.eprintln s!"    actual:   {actual}"

/-! ## 1. PKCE against RFC 7636 Appendix B

The specification's own worked example. Reproduced verbatim from
`spec/rfc7636-pkce.txt`:

```
   code_verifier  = dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk
   code_challenge = E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM
```
-/

def rfc7636Verifier : String := "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXk"
def rfc7636Challenge : String := "E9Melhoa2OwvFrEMTJguCHaoeK1t8URWbuGJSstw-cM"

def runPkceTests (c : Counters) : IO Unit := do
  IO.println "PKCE (RFC 7636)"
  let some v := CodeVerifier.ofString? rfc7636Verifier
    | check c "RFC 7636 Appendix B verifier satisfies the section 4.1 ABNF" false
  check c "RFC 7636 Appendix B verifier satisfies the section 4.1 ABNF" true

  -- THE vector. If this fails, our S256 derivation is wrong.
  checkEq c "RFC 7636 Appendix B: S256 challenge matches the spec's worked example"
    (challengeOf v).value rfc7636Challenge
  checkEq c "RFC 7636 Appendix B verifier is 43 characters" v.secret.length 43
  -- The verifier `generateVerifier` would make from the appendix's octets.
  checkEq c "RFC 7636 Appendix B: verifierOfOctets gives the spec's verifier"
    (verifierOfOctets appendixBOctets).secret rfc7636Verifier

  -- The ABNF, at the boundary: 42 and 129 characters, and a reserved one.
  check c "a 42-character verifier is refused (section 4.1: 43*128)"
    (CodeVerifier.ofString? (String.ofList (List.replicate 42 'a'))).isNone
  check c "a 128-character verifier is accepted"
    (CodeVerifier.ofString? (String.ofList (List.replicate 128 'a'))).isSome
  check c "a 129-character verifier is refused"
    (CodeVerifier.ofString? (String.ofList (List.replicate 129 'a'))).isNone
  check c "a verifier with '+' is refused (not unreserved)"
    (CodeVerifier.ofString? ("+" ++ String.ofList (List.replicate 42 'a'))).isNone

  -- Verification succeeds for the right verifier...
  check c "verifyChallenge accepts the matching verifier"
    (verifyChallenge v { value := rfc7636Challenge })
  -- ...and fails for a wrong one. Without this the check is vacuous.
  let some wrong := CodeVerifier.ofString? "wrong-verifier-wrong-verifier-wrong-verifier"
    | check c "the wrong verifier is well formed" false
  check c "verifyChallenge REJECTS a non-matching verifier"
    (!verifyChallenge wrong { value := rfc7636Challenge })
  -- One character different.
  let some oneOff := CodeVerifier.ofString? "dBjftJeZ4CVP-mB92K27uhbUJU1p1r_wW1gFWFOEjXj"
    | check c "the one-off verifier is well formed" false
  check c "verifyChallenge REJECTS a verifier differing in one character"
    (!verifyChallenge oneOff { value := rfc7636Challenge })

  -- Determinism.
  checkEq c "challenge derivation is deterministic"
    (challengeOf v).value (challengeOf v).value

  -- Generated verifiers are well-formed and distinct.
  let g1 ← generateVerifier
  let g2 ← generateVerifier
  check c "generated verifier satisfies the RFC 7636 ABNF" (wellFormedVerifier g1.secret)
  checkEq c "generated verifier is 43 characters (32 random bytes)" g1.secret.length 43
  check c "two generated verifiers differ (CSPRNG is live)" (g1.secret != g2.secret)
  check c "a generated verifier verifies against its own challenge"
    (verifyChallenge g1 (challengeOf g1))
  check c "a generated verifier does NOT verify against another's challenge"
    (!verifyChallenge g1 (challengeOf g2))

/-! ## 7. The state store: CSRF and single use -/

def runStateTests (c : Counters) : IO Unit := do
  IO.println "state store (CSRF, single use)"
  let st ← generateState
  let other ← generateState
  let v ← generateVerifier
  check c "two generated states differ (CSPRNG is live)" (st.value != other.value)
  checkEq c "a generated state is 43 characters (32 random bytes)" st.value.length 43

  let login : PendingLogin :=
    { state := st, verifier := v, nonce := ⟨"n"⟩, redirectUri := .ofLiteral "https://app.test/cb"
    , issuer := .ofLiteral "https://as.example", issParameterRequired := false
    , expiresAt := 1000, returnTo := none }
  let store := StateStore.empty.insert login

  -- An unknown state is rejected.
  check c "an unknown state is rejected"
    (match (store.consume other 500).2 with | .error .unknownState => true | _ => false)

  -- The right state is accepted...
  let (store', r1) := store.consume st 500
  check c "the matching state is accepted"
    (match r1 with | .ok _ => true | _ => false)

  -- ...and is now SPENT. This is the replay test.
  check c "REPLAY: consuming the same state a second time FAILS"
    (match (store'.consume st 500).2 with | .error .unknownState => true | _ => false)

  -- The returned store no longer holds it.
  checkEq c "the consumed entry is gone from the store" store'.pending.length 0

  -- An expired entry is rejected AND consumed.
  let store2 := StateStore.empty.insert login
  let (store2', r2) := store2.consume st 5000
  check c "an expired login is rejected"
    (match r2 with | .error .expired => true | _ => false)
  check c "an expired login is consumed anyway (single use is unconditional)"
    (store2'.pending.isEmpty)

  -- prune drops expired entries.
  let store3 := (StateStore.empty.insert login).prune 5000
  check c "prune drops expired entries" store3.pending.isEmpty
  let store4 := (StateStore.empty.insert login).prune 500
  check c "prune keeps live entries" (store4.pending.length == 1)

/-! ## 8. Authorization URL and callback parsing -/

/-- The test provider: a fixture issuer with an authorization endpoint of its own,
listing the three response modes a deployed provider typically lists. -/
def testIssuer : Issuer := .ofLiteral "https://idp.test"

def testAuthorizationEndpoint : HttpsIdentifier := .ofLiteral "https://idp.test/o/v2/auth"

/-- A configuration for the test provider (`Oauth.providerConfig`, which every
provider package uses). -/
def testProviderConfig (clientId : String) (secret : ClientSecret) : OAuthConfig :=
  { providerConfig clientId secret (.ofLiteral "https://app.test/cb") testIssuer
      ["openid", "email", "profile"]
    with responseModesSupported := ["query", "fragment", "form_post"] }

def testConfig : OAuthConfig :=
  testProviderConfig "test-client-id" { secret := "test-secret" }

/-- Where the test client's credentials are read from (`Oauth.CredentialsSource`). -/
def testSource : CredentialsSource :=
  { clientIdVar := "TEST_CLIENT_ID", clientSecretVar := "TEST_CLIENT_SECRET"
  , redirectUriVar := "TEST_REDIRECT_URI" }

/-- An endpoint for the tests: the string read through the type the
configuration holds (`Oauth.HttpsIdentifier.parse`), refusing rather than
guessing. -/
def endpointOf (s : String) : IO Oauth.HttpsIdentifier :=
  match Oauth.HttpsIdentifier.parse s with
  | .ok i => pure i
  | .error e => throw (IO.userError s!"{s}: not an endpoint this client dials: {e.describe}")

def runFlowTests (c : Counters) : IO Unit := do
  IO.println "authorization URL and callback parsing"
  let (login, req) ← match ← beginLogin testConfig testAuthorizationEndpoint 1000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"beginLogin refused the test configuration: {e}")
  let url := req.url
  -- The typed request and the wire agree: what a server reads off the URL is
  -- the request's own parameter list (`AuthorizationRequest.queryParams_url`,
  -- here as a check on one value as well as a theorem over all of them).
  check c "the URL's query reads back as the request's params"
    (Url.queryParams url == req.endpoint.params ++ req.params)
  checkEq c "code_challenge_method is sent exactly once, as S256"
    (Url.paramValues url "code_challenge_method") ["S256"]
  -- RFC 6749 §3.1: an endpoint's query is retained. The Azure AD B2C shape names its user flow there.
  let b2c := "https://tenant.b2clogin.example/tenant.onmicrosoft.example/oauth2/v2.0/authorize?p=B2C_1_signin"
  let b2cId ← endpointOf b2c
  match ← beginLogin testConfig b2cId 1000 with
  | .error e => check c s!"an endpoint with a query (B2C) starts a login: {e}" false
  | .ok (_, r) =>
    check c "an endpoint with a query (B2C): the URL begins with the endpoint, byte for byte"
      (r.url.startsWith (b2c ++ "&"))
    checkEq c "...and the server reads the endpoint's p first, then the request's own"
      (((Url.queryParams r.url).take 2).map (·.1)) ["p", "response_type"]
    checkEq c "...and p is the endpoint's, retained verbatim"
      (Url.paramValues r.url "p") ["B2C_1_signin"]
  -- Per request: an endpoint presetting an *optional*
  -- parameter is a clash only for the login that sends it. A `code` login with
  -- no hint sends neither `login_hint` nor `response_mode`, so the endpoint is
  -- retained — the family-wide rule refused it for every request.
  let optEp ← endpointOf "https://as.test/auth?login_hint=preset&response_mode=query"
  match ← beginLogin testConfig optEp 1000 with
  | .error e => check c s!"a code login with no hint accepts an optional preset: {e}" false
  | .ok (_, r) =>
    checkEq c "...and the server reads the endpoint's own parameters first"
      (((Url.queryParams r.url).take 2).map (·.1)) ["login_hint", "response_mode"]
  check c "a code login WITH a hint is refused where the endpoint presets login_hint"
    (match ← beginLogin testConfig optEp 1000 (loginHint := some "u@example") with
     | .error (.endpoint (.collides "login_hint")) => true
     | _ => false)
  let modeEp ← endpointOf "https://as.test/auth?response_mode=query"
  check c "a front-channel login is refused where the endpoint presets response_mode"
    (match ← beginLogin { testConfig with responseType := .codeIdToken } modeEp 1000 with
     | .error (.endpoint (.collides "response_mode")) => true
     | _ => false)
  -- An endpoint ending in `?` (an empty query) gets no stray `&` or second `?`.
  let emptyQuery ← endpointOf "https://as.test/auth?"
  match ← beginLogin testConfig emptyQuery 1000 with
  | .error e => check c s!"an endpoint with an empty query starts a login: {e}" false
  | .ok (_, r) =>
    check c "an endpoint with an empty query: parameters follow the `?` directly"
      (r.url.startsWith "https://as.test/auth?response_type=")
  -- §3.1's collision rule: a query already naming a parameter the request
  -- sends would put it on the wire twice. Refused before any secret is minted,
  -- whether the name is spelled plainly or over-encoded.
  for (ep, name) in [ ("https://as.test/auth?client_id=evil", "client_id")
                    , ("https://as.test/auth?tenant=x&client%5Fid=evil", "client%5Fid")
                    , ("https://as.test/auth?code+challenge=x&state=s", "state") ] do
    let epId ← endpointOf ep
    check c s!"an endpoint whose query names {name} is refused as a collision"
      (match ← beginLogin testConfig epId 1000 with
       | .error (.endpoint (.collides n)) => n == name
       | _ => false)
  -- §3.1's fragment MUST NOT, OIDC Core §3.1.2's TLS MUST and the
  -- `application/x-www-form-urlencoded` reading of a name are the endpoint
  -- type's: none of these strings has a reading as an
  -- endpoint at all, so the refusal is the identifier's.
  check c "an authorization endpoint carrying a fragment has no reading"
    (match AuthorizationEndpoint.parse AuthorizationRequest.keys "https://as.test/auth#x" with
     | .error (.identifier _) => true
     | _ => false)
  check c "a plain-http authorization endpoint to another host has no reading"
    (match AuthorizationEndpoint.parse AuthorizationRequest.keys "http://evil.example/authorize" with
     | .error (.identifier (.place _)) => true
     | _ => false)
  check c "a query name that is not percent-decodable is not an endpoint at all"
    (match Oauth.HttpsIdentifier.parse "https://as.test/auth?client%u005Fid=x" with
     | .error .notAbsolute => true
     | _ => false)
  -- Response modes: a code request names none; a front-channel one
  -- asks for form_post, and is refused at a provider that does not list it.
  checkEq c "a code request carries no response_mode"
    (Url.paramValues url "response_mode") []
  let hybrid := { testConfig with responseType := .codeIdToken }
  match ← beginLogin hybrid testAuthorizationEndpoint 1000 with
  | .ok (_, hreq) =>
    checkEq c "a code id_token request carries response_mode=form_post, once"
      (Url.paramValues hreq.url "response_mode") ["form_post"]
  | .error e => check c s!"beginLogin refused code id_token at a provider that lists form_post: {e}" false
  let implicitNoFormPost := { testConfig with responseType := .idToken
                                             , responseModesSupported := defaultResponseModesSupported }
  check c "an id_token login at a provider without form_post is refused before it starts"
    (match ← beginLogin implicitNoFormPost testAuthorizationEndpoint 1000 with
     | .error (.responseModeUnsupported .formPost) => true | _ => false)
  let codeOnlyFormPost := { testConfig with responseModesSupported := ["form_post"] }
  check c "a code login is not refused over the provider's response modes"
    (match ← beginLogin codeOnlyFormPost testAuthorizationEndpoint 1000 with
     | .ok _ => true | _ => false)
  -- The redirect URI (RFC 6749 §3.1.2, RFC 9700 §2.6): the
  -- configuration's field is an `Oauth.RedirectUri`, so the refusal is where
  -- the configuration is built — the loader — and no login can start with one.
  let loadWith (r : String) : IO (Except ConfigError OAuthConfig) := do
    match ← loadClientCredentialsFrom testSource "/nonexistent/formality-oauth-test" (fun n => pure <|
      if n == testSource.clientIdVar then some "id"
      else if n == testSource.clientSecretVar then some "s" else none)
      (redirectUriOverride := some r) with
    | .error e => pure (.error e)
    | .ok creds => pure (.ok (creds.toConfig testIssuer))
  -- Provider-neutral: the loader reads the variables its `CredentialsSource`
  -- names and no others, and a missing one is named in the error.
  let otherSource : CredentialsSource :=
    { clientIdVar := "OTHER_ID", clientSecretVar := "OTHER_SECRET", redirectUriVar := "OTHER_CB" }
  let onlyTestVars : String → IO (Option String) := fun n => pure <|
    if n == testSource.clientIdVar || n == testSource.clientSecretVar then some "x"
    else if n == testSource.redirectUriVar then some "https://app.test/cb" else none
  check c "a source reads the variables it names"
    (match ← loadClientCredentialsFrom testSource "/nonexistent/formality-oauth-test" onlyTestVars with
     | .ok creds => creds.clientId == "x" && creds.redirectUri.uri == "https://app.test/cb" | _ => false)
  check c "…and not the variables another source names: the missing one is named"
    (match ← loadClientCredentialsFrom otherSource "/nonexistent/formality-oauth-test" onlyTestVars with
     | .error (.missing "OTHER_ID" _) => true | _ => false)
  check c "a plaintext redirect URI to another machine is not a configuration (RFC 9700 §2.6)"
    (match ← loadWith "http://app.test/cb" with
     | .error (.redirectUri _ (.httpNotLoopback "app.test")) => true | _ => false)
  check c "a relative redirect URI is not a configuration (RFC 6749 §3.1.2)"
    (match ← loadWith "/cb" with
     | .error (.redirectUri _ .relative) => true | _ => false)
  check c "a redirect URI with a fragment is not a configuration (RFC 6749 §3.1.2)"
    (match ← loadWith "https://app.test/cb#x" with
     | .error (.redirectUri _ .fragment) => true | _ => false)
  let loopbackStarts ← match ← loadWith "http://127.0.0.1:8080/cb" with
    | .ok cfg => do pure (match ← beginLogin cfg testAuthorizationEndpoint 1000 with
                          | .ok _ => true | _ => false)
    | _ => pure false
  check c "a loopback http redirect URI configures, and starts a login" loopbackStarts
  checkEq c "the request's redirect_uri is the login's, which the token request repeats"
    (req.redirectUri.uri, login.redirectUri.uri) ("https://app.test/cb", "https://app.test/cb")
  -- The return path is a LocalPath: a hostile one cannot even be constructed.
  check c "LocalPath refuses //evil.com" (Url.LocalPath.parse? "//evil.com").isNone
  check c "LocalPath refuses /\\evil.com" (Url.LocalPath.parse? "/\\evil.com").isNone
  -- (The return path's round trip through the signed pending cookie is the
  -- sign-in glue suite's.)

  -- Every REQUIRED parameter is present.
  for p in ["response_type=code", "client_id=test-client-id", "code_challenge=",
            "code_challenge_method=S256", "state=", "nonce=", "scope=", "redirect_uri="] do
    check c s!"authorization URL contains {p}" ((url.splitOn p).length > 1)

  check c "authorization URL targets the provider's authorization endpoint"
    (url.startsWith "https://idp.test/o/v2/auth?")
  -- The scope must contain openid, or it is not OpenID Connect at all.
  check c "scope includes openid" ((url.splitOn "openid").length > 1)
  -- The challenge in the URL is the one derived from the stored verifier.
  check c "the URL's code_challenge is derived from the stored verifier"
    ((url.splitOn (challengeOf login.verifier).value).length > 1)
  -- The client SECRET must never appear in a redirect URL.
  check c "the client secret does NOT appear in the authorization URL"
    ((url.splitOn "test-secret").length == 1)

  -- Percent-encoding.
  checkEq c "percentEncode escapes a space as %20" (percentEncode "a b") "a%20b"
  checkEq c "percentEncode escapes &" (percentEncode "a&b") "a%26b"
  checkEq c "percentEncode escapes =" (percentEncode "a=b") "a%3Db"
  checkEq c "percentEncode leaves unreserved characters alone"
    (percentEncode "aA0-._~") "aA0-._~"
  checkEq c "percentDecode inverts percentEncode on a hostile string"
    (percentDecode (percentEncode "a&b=c d%e")) (some "a&b=c d%e")
  check c "percentDecode rejects a truncated escape" (percentDecode "abc%2").isNone
  check c "percentDecode rejects a non-hex escape" (percentDecode "abc%zz").isNone

  -- Callback parsing.
  match parseCallback "code=abc123&state=xyz789" with
  | .ok (.success r) =>
    check c "callback parses a success" true
    checkEq c "callback code is decoded" r.code (some "abc123")
    checkEq c "callback state is decoded" r.state.value "xyz789"
  | _ => check c "callback parses a success" false
  -- RFC 6749 §4.1.2: unrecognised parameters are ignored (some providers send these).
  match parseCallback "code=abc123&authuser=0&state=xyz789&prompt=consent" with
  | .ok (.success r) =>
    checkEq c "a callback with authuser and prompt reads as the same code and state"
      (r.code, r.state.value) (some "abc123", "xyz789")
  | _ => check c "a callback with authuser and prompt reads as the same code and state" false

  match parseCallback "error=access_denied&state=xyz&iss=https%3A%2F%2Fas.example" with
  | .ok (.failure r) =>
    check c "callback parses an error response" true
    checkEq c "callback error code is decoded" r.error.value "access_denied"
    checkEq c "…with its state and iss, which decide whether it is ours (RFC 9207 §2.4)"
      (r.state.value, r.iss) ("xyz", some "https://as.example")
  | _ => check c "callback parses an error response" false
  check c "an error response without state is not one of ours (RFC 6749 §4.1.2.1)"
    (match parseCallback "error=access_denied" with
     | .error .missingState => true | _ => false)
  check c "an error outside RFC 6749 §A.7's set is not an error response"
    (match parseCallback "error=access_denied%22%3E&state=xyz" with
     | .error .malformedError => true | _ => false)
  check c "an empty error is not an error response (1*NQSCHAR)"
    (match parseCallback "error=&state=xyz" with
     | .error .malformedError => true | _ => false)
  check c "a description outside the set is dropped, the error kept"
    (match parseCallback "error=access_denied&error_description=say%20%22hi%22&state=xyz" with
     | .ok (.failure r) => r.description.isNone | _ => false)

  check c "a callback with a code but NO state is rejected"
    (match parseCallback "code=abc123" with
     | .error .missingState => true | _ => false)
  check c "a callback with neither state nor error is rejected"
    (match parseCallback "foo=bar" with | .error .missingState => true | _ => false)
  check c "an implicit response (id_token, no code) reads, with no code"
    (match parseCallback "id_token=x.y.z&state=s" with
     | .ok (.success r) => r.code.isNone && r.idToken == some "x.y.z" | _ => false)
  -- HTTP parameter pollution.
  check c "a callback with a DUPLICATED code parameter is rejected"
    (match parseCallback "code=good&code=evil&state=x" with
     | .error (.repeated "code") => true | _ => false)
  check c "a callback with a DUPLICATED state parameter is rejected"
    (match parseCallback "code=good&state=x&state=y" with
     | .error (.repeated "state") => true | _ => false)
  check c "a callback with a DUPLICATED iss parameter is rejected (RFC 9207)"
    (match parseCallback "code=c&state=x&iss=a&iss=b" with
     | .error (.repeated "iss") => true | _ => false)

  -- The token request body carries the PKCE verifier and the exact redirect_uri.
  let body := tokenRequestBody testConfig login "the-code"
  check c "token request body has grant_type=authorization_code"
    ((body.splitOn "grant_type=authorization_code").length > 1)
  check c "token request body carries the code_verifier"
    ((body.splitOn (percentEncode login.verifier.secret)).length > 1)
  check c "token request body repeats the exact redirect_uri"
    ((body.splitOn (percentEncode login.redirectUri.uri)).length > 1)

  -- client_secret_basic, read back by the STRICT server-side parser. An earlier
  -- header was base64url without padding (Crypto.Base64), which
  -- a strict provider refuses; `AuthHeaders.Authorization` is strict on purpose.
  let basicCfg := testProviderConfig "client-1" { secret := "s3cr3t+/=" }
  check c "client_secret_basic header parses under strict RFC 7617 + RFC 4648 §4"
    (match AuthHeaders.Authorization.parse (basicAuthHeader basicCfg) with
     | .ok (.basic b) =>
         b.userId == percentEncode "client-1" && b.password == percentEncode "s3cr3t+/="
     | _ => false)
  -- "test-client-id:test-secret" is 26 bytes, 26 % 3 = 2: standard base64
  -- ends in exactly one `=`; the old base64url encoder emitted none.
  check c "REGRESSION: the Basic token is padded standard base64"
    ((basicAuthHeader testConfig).endsWith "=" && !(basicAuthHeader testConfig).endsWith "==")

  -- Extracting the id_token from a token response.
  checkEq c "id_token is extracted from a token response"
    (extractIdToken "{\"access_token\":\"a\",\"id_token\":\"the.id.token\"}")
    (some "the.id.token")
  check c "extractIdToken returns none when there is no id_token"
    (extractIdToken "{\"access_token\":\"a\"}").isNone

  -- RFC 6749 §7.1: the relying party uses no token whose type it does not
  -- understand.
  checkEq c "a Bearer access token is extracted, its type read case-insensitively"
    (extractAccessToken "{\"access_token\":\"a\",\"token_type\":\"bEaReR\"}") (some "a")
  check c "REGRESSION: an access token of another type is not extracted (RFC 6749 §7.1)"
    (extractAccessToken "{\"access_token\":\"a\",\"token_type\":\"DPoP\"}").isNone
  check c "REGRESSION: an access token with no token_type is not extracted (RFC 6749 §5.1 REQUIRED)"
    (extractAccessToken "{\"access_token\":\"a\"}").isNone
  checkEq c "an unrecognized member changes nothing (RFC 6749 §5.1)"
    (extractAccessToken "{\"x-vendor\":{\"y\":1},\"access_token\":\"a\",\"token_type\":\"Bearer\"}") (some "a")

/-! ## 11. Config secrets never leak -/

def runConfigTests (c : Counters) : IO Unit := do
  IO.println "config"
  -- normalizeValue: trimming and empty-means-absent.
  checkEq c "normalizeValue trims a trailing newline"
    (normalizeValue "abc\n") (some "abc")
  checkEq c "normalizeValue trims CRLF" (normalizeValue "abc\r\n") (some "abc")
  check c "an empty value is treated as ABSENT" (normalizeValue "   ").isNone
  check c "an empty string is treated as ABSENT" (normalizeValue "").isNone
  checkEq c "normalizeValue takes only the first line"
    (normalizeValue "abc\ndef") (some "abc")

  -- Credentials-file parsing.
  let entries := parseCredentialsFile "# a comment\nTEST_CLIENT_ID=abc\n\nTEST_CLIENT_SECRET=s=ecret\n"
  checkEq c "credentials file skips comments and blanks" entries.length 2
  checkEq c "a value containing = is preserved"
    ((entries.find? (fun p => p.1 == "TEST_CLIENT_SECRET")).map Prod.snd)
    (some "s=ecret")

  -- The environment path, driven through the injected lookup (Lean 4.33 has no
  -- setEnv, which is why `findValue` takes the lookup as a parameter).
  let fakeEnv : String → IO (Option String) := fun n =>
    pure (if n == "TEST_CLIENT_ID" then some "env-client-id" else none)
  let v ← findValue "TEST_CLIENT_ID" [] fakeEnv
  checkEq c "a value is found in the environment" v (some "env-client-id")
  -- The environment wins over the file.
  let v2 ← findValue "TEST_CLIENT_ID" [("TEST_CLIENT_ID", "file-value")] fakeEnv
  checkEq c "the environment takes precedence over the file" v2 (some "env-client-id")
  -- Falls back to the file.
  let v3 ← findValue "TEST_CLIENT_SECRET" [("TEST_CLIENT_SECRET", "file-secret")] fakeEnv
  checkEq c "a value falls back to the credentials file" v3 (some "file-secret")
  -- An error message must never contain a secret. (The type prevents putting
  -- one there; this asserts the rendered message too.)
  let err := ConfigError.missing "TEST_CLIENT_SECRET" "/srv/app/credentials"
  check c "a ConfigError message contains no secret material"
    (((toString err).splitOn "file-secret").length == 1)

/-! ## 12. URL path extraction -/

def runUrlPathTests (c : Counters) : IO Unit := do
  IO.println "URL path extraction"
  checkEq c "urlPath? of an https URL with a path"
    (urlPath? "https://p.example:8443/test/a/x/jwks") (some "/test/a/x/jwks")
  checkEq c "urlPath? of a root URL" (urlPath? "https://p.example/") (some "/")
  checkEq c "urlPath? of an http URL" (urlPath? "http://p/j") (some "/j")
  -- Anything that is not an absolute URL returns none rather than a guess: a
  -- wrong path means fetching keys from somewhere the provider did not name.
  check c "urlPath? rejects a bare path" (urlPath? "/jwks").isNone
  check c "urlPath? rejects a hostname" (urlPath? "p.example/jwks").isNone
  check c "urlPath? rejects the empty string" (urlPath? "").isNone

/-! ## 12b. The token endpoint's query (RFC 6749 §3.2)

The type's theorems are `Oauth.TokenHttpRequest.uri_registered` (the URI is the
registered endpoint, byte for byte) and `target_registered` (the request line is
its own path and query); this checks the same facts through the parser and the
wire values both clients send. Two shapes are the ones a normaliser would lose:
an empty query, which RFC 3986 §6.2.3 forbids normalising away, and a query
after an empty path, the shape a normaliser would turn into `/`. -/

def runTokenEndpointTests (c : Counters) : IO Unit := do
  IO.println "token endpoint query (RFC 6749 §3.2)"
  let req : TokenRequest :=
    ⟨[("grant_type", "authorization_code"), ("code", "c"), ("client_id", "id")], []⟩
  for (url, target) in
      [ ("https://as.example/token?tenant=a", "/token?tenant=a")
      , ("https://as.example/token?", "/token?")
      , ("https://as.example?tenant=a", "/?tenant=a")
      , ("https://as.example/providers/t?p=B2C_1_signin", "/providers/t?p=B2C_1_signin") ] do
    match HttpsIdentifier.parse url with
    | .error e => check c s!"a token endpoint {url} parses: {e.describe}" false
    | .ok ep =>
      let r : TokenHttpRequest := { endpoint := ep, request := req }
      checkEq c s!"§3.2: the URI requested is {url}, byte for byte" r.uri url
      checkEq c s!"§3.2: the request line for {url} is {target}" r.target target
      -- Nothing in the request reaches either (RFC 6749 §2.3.1), and nothing of
      -- it is added to the query (§3.2's "when adding" has no instance here).
      let r' : TokenHttpRequest :=
        { endpoint := ep, request := ⟨[("client_secret", "s")], []⟩ }
      checkEq c s!"§2.3.1: another request to {url} has the same URI" r'.uri url
      checkEq c s!"§2.3.1: another request to {url} has the same target" r'.target target
  -- §3.2's other MUST: a fragment has no token endpoint (RFC 3986 §4.3's
  -- absolute-URI grammar is the type).
  check c "§3.2: a token endpoint with a fragment is not an identifier"
    ((HttpsIdentifier.parse "https://as.example/token#f").toBool == false)
  -- RFC 3986 §3.4 / §6.2.3: `?` with nothing after it is a query component,
  -- and the URL with it is not the URL without it.
  check c "§3.2 / RFC 3986 §6.2.3: an empty query is not no query"
    ((HttpsIdentifier.parse "https://as.example/token?").toOption.map (·.toString)
      != (HttpsIdentifier.parse "https://as.example/token").toOption.map (·.toString))


/-! ## 13. Self-declared identifiers (RFC 8414 §3.3, RFC 9728 §3.3, RFC 9207 §2.4)

The documents are produced by the PUBLISHING half of the same codec
(`toJson`/`render`), so a round trip also checks that what an authorization
server built on this package serves is something its own clients accept. -/

def sampleAsMetadata : AsMetadata :=
  { issuer := .ofLiteral "https://as.example", authorizationEndpoint := .ofLiteral "https://as.example/authorize"
  , tokenEndpoint := .ofLiteral "https://as.example/token", jwksUri := some (.ofLiteral "https://as.example/jwks")
  , registrationEndpoint := none, scopesSupported := []
  , responseTypes := ["code"], grantTypes := ["authorization_code"]
  , codeChallengeMethods := ["S256"], tokenEndpointAuthMethods := ["none"]
  , authorizationDetailsTypes := ["https://as.example/authz/contact-landlord"]
  , issParameterSupported := true, clientIdMetadataDocumentSupported := false
  , introspectionEndpoint := some (.ofLiteral "https://as.example/introspect")
  , introspectionAuthMethods := ["client_secret_basic"], introspectionSigningAlgs := ["RS256"] }

def sampleResource : ResourceMetadata :=
  { resource := .ofLiteral "https://rs.example/mcp", resourceName := some "Example notes"
  , authorizationServers := .singleton (.ofLiteral "https://as.example")
  , bearerMethods := ["header"], authorizationDetailsTypes := ["https://as.example/authz/contact-landlord"]
  , scopesSupported := [] }

def isOk {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def runSelfIdentifierTests (c : Counters) : IO Unit := do
  IO.println "self-declared identifiers (RFC 8414 / 9728 / 9207)"
  let wk (suffix id : String) : Option String :=
    (HttpsIdentifier.parse id).toOption.map (·.wellKnownUrl suffix)
  checkEq c "RFC 8414 well-known URL, no path"
    (wk "oauth-authorization-server" "https://as.example")
    (some "https://as.example/.well-known/oauth-authorization-server")
  checkEq c "RFC 8414 well-known URL inserts BEFORE the path"
    (wk "oauth-authorization-server" "https://as.example/tenant1")
    (some "https://as.example/.well-known/oauth-authorization-server/tenant1")
  checkEq c "RFC 9728 well-known URL drops a terminating slash"
    (wk "oauth-protected-resource" "https://rs.example/mcp/")
    (some "https://rs.example/.well-known/oauth-protected-resource/mcp")
  checkEq c "RFC 9728 §3.1: a resource's query follows the inserted path"
    (wk "oauth-protected-resource" "https://rs.example/mcp?tenant=1")
    (some "https://rs.example/.well-known/oauth-protected-resource/mcp?tenant=1")
  checkEq c "an identifier with a fragment is not one (RFC 8707 §2)"
    (wk "oauth-protected-resource" "https://rs.example/mcp#x") none
  checkEq c "http to a non-loopback host is not an identifier"
    (wk "oauth-protected-resource" "http://rs.example/mcp") none
  checkEq c "http to loopback is accepted (a declared exception), the port kept"
    (wk "oauth-authorization-server" "http://127.0.0.1:28400")
    (some "http://127.0.0.1:28400/.well-known/oauth-authorization-server")
  check c "an issuer with a query is refused (RFC 8414 §2)"
    (!isOk (Issuer.parse "https://as.example?x=1"))
  check c "a userinfo is refused (RFC 9110 §4.2.4)"
    (!isOk (HttpsIdentifier.parse "https://u@rs.example/mcp"))
  check c "MCP: an upper-case scheme and host name the same resource"
    (resourceMatches "HTTPS://RS.EXAMPLE/mcp" "https://rs.example/mcp")
  check c "...but an upper-case path does not"
    (!resourceMatches "https://rs.example/MCP" "https://rs.example/mcp")
  let asDoc := sampleAsMetadata.render
  check c "AS metadata: published document round-trips through the reader"
    ((parseAsMetadata (.ofLiteral "https://as.example") asDoc |>.toOption) == some sampleAsMetadata)
  check c "AS metadata: a document naming another issuer is refused"
    (!isOk (parseAsMetadata (.ofLiteral "https://other.example") asDoc))
  check c "AS metadata: trailing-slash variant of the issuer is refused (identical, not equivalent)"
    (!isOk (parseAsMetadata (.ofLiteral "https://as.example/") asDoc))
  check c "AS metadata: a server not advertising S256 is refused"
    (!isOk (parseAsMetadata (.ofLiteral "https://as.example")
      { sampleAsMetadata with codeChallengeMethods := ["plain"] }.render))
  -- A document that names a member twice is refused —
  -- the rule JOSE applies to its own objects (`duplicateName?`), not resolved
  -- first-wins. A peer reading the last occurrence acts on another endpoint.
  let dupAsDoc (issuer' : String) : String :=
    "{\"issuer\":\"https://as.example\",\"issuer\":\"" ++ issuer' ++ "\"," ++
    "\"authorization_endpoint\":\"https://as.example/authorize\"," ++
    "\"token_endpoint\":\"https://as.example/token\"," ++
    "\"response_types_supported\":[\"code\"]," ++
    "\"code_challenge_methods_supported\":[\"S256\"]}"
  checkEq c "AS metadata: a member named twice is refused, naming it"
    (match parseAsMetadata (.ofLiteral "https://as.example") (dupAsDoc "https://evil.example") with
     | .ok _ => "accepted" | .error e => s!"{repr e}")
    "Oauth.MetadataError.duplicateMember \"issuer\""
  check c "AS metadata: named twice with the SAME value is refused too (the name, not the value)"
    (!isOk (parseAsMetadata (.ofLiteral "https://as.example") (dupAsDoc "https://as.example")))
  check c "AS metadata: the refusal names the member, and says refused not resolved"
    (((MetadataError.duplicateMember "issuer").describe.splitOn "'issuer'").length == 2
      && (((MetadataError.duplicateMember "issuer").describe.splitOn "refused, not resolved").length == 2))
  let rsDoc := sampleResource.render
  check c "PR metadata: published document round-trips through the reader"
    ((parseResourceMetadata (.ofLiteral "https://rs.example/mcp") rsDoc |>.toOption) == some sampleResource)
  check c "PR metadata: a document naming another resource is refused"
    (!isOk (parseResourceMetadata (.ofLiteral "https://evil.example/mcp") rsDoc))
  -- RFC 8414 / RFC 9728 §3.2 (F1): a document with no RAR type publishes no
  -- empty array, and still round-trips (absent reads back as `[]`).
  let asNoRar := { sampleAsMetadata with authorizationDetailsTypes := [], introspectionAuthMethods := [] }
  check c "AS metadata: no RAR type, no empty array published"
    ((asNoRar.render.splitOn "[]").length == 1
      && (asNoRar.render.splitOn "authorization_details_types_supported").length == 1)
  check c "AS metadata: no RAR type round-trips through the reader"
    ((parseAsMetadata (.ofLiteral "https://as.example") asNoRar.render |>.toOption) == some asNoRar)
  let rsNoRar := { sampleResource with authorizationDetailsTypes := [], resourceName := none }
  check c "PR metadata: no RAR type, no empty array published"
    ((rsNoRar.render.splitOn "[]").length == 1
      && (rsNoRar.render.splitOn "authorization_details_types_supported").length == 1)
  check c "PR metadata: no RAR type round-trips through the reader"
    ((parseResourceMetadata (.ofLiteral "https://rs.example/mcp") rsNoRar.render |>.toOption) == some rsNoRar)
  check c "PR metadata: resource_name is published"
    ((sampleResource.render.splitOn "\"resource_name\":\"Example notes\"").length == 2)
  check c "PR metadata: no authorization_servers is refused"
    (!isOk (parseResourceMetadata (.ofLiteral "https://rs.example/mcp")
      "{\"resource\":\"https://rs.example/mcp\",\"resource_name\":\"Example notes\",\"authorization_servers\":[],\"bearer_methods_supported\":[\"header\"]}"))
  check c "RFC 9207: the expected iss is accepted"
    (isOk (checkIssParam (.ofLiteral "https://as.example") true (some "https://as.example")))
  check c "RFC 9207: another AS's iss is refused (mix-up)"
    (!isOk (checkIssParam (.ofLiteral "https://as.example") true (some "https://evil.example")))
  check c "RFC 9207: a missing iss is refused when the AS advertised it"
    (!isOk (checkIssParam (.ofLiteral "https://as.example") true none))
  check c "RFC 9207: a missing iss is tolerated when the AS never advertised it"
    (isOk (checkIssParam (.ofLiteral "https://as.example") false none))

/-! ## RFC 9207 over a whole response -/

def runIssResponseTests (c : Counters) : IO Unit := do
  IO.println "RFC 9207 iss in an authorization response"
  let resp (q : String) : List (String × String) := (parseQuery q).getD []
  let rec_ : RequestRecord :=
    { state := ⟨"s"⟩, issuer := .ofLiteral "https://as.example", issRequired := true }
  let unadv : RequestRecord := { rec_ with issRequired := false }
  let found (r : RequestRecord) : StateToken → Except Unit RequestRecord :=
    fun st => if st = r.state then .ok r else .error ()
  let verdict (r : RequestRecord) (q : String) : String :=
    match readAttributed (π := RequestRecord) (found r) (resp q) with
    | .ok a => match a.params with
      | .success _ => "code" | .failure e => s!"error:{e.error}"
    | .error (.iss e) => s!"iss:{repr e}"
    | .error (.unread e) => s!"unread:{repr e}"
    | .error (.unknownState _) => "unknownState"
    | .error .stateMismatch => "stateMismatch"
  checkEq c "RFC 9207: the response's iss, percent-decoded, is compared"
    (verdict rec_ "code=c&state=s&iss=https%3A%2F%2Fas.example") "code"
  check c "RFC 9207: a response naming another AS is refused even when iss was never advertised"
    ((verdict unadv "code=c&state=s&iss=https%3A%2F%2Fevil.example").startsWith "iss:Oauth.IssParamError.mismatch")
  checkEq c "RFC 9207: a repeated iss is refused, not resolved (RFC 6749 §3.1)"
    (verdict unadv "code=c&state=s&iss=https%3A%2F%2Fas.example&iss=https%3A%2F%2Fas.example")
    "unread:Oauth.CallbackError.repeated \"iss\""
  checkEq c "RFC 9207: no iss from an AS that promised one is refused"
    (verdict rec_ "code=c&state=s") "iss:Oauth.IssParamError.missing"
  check c "RFC 9207 §2.4: an ERROR response naming another AS is refused, its error not read"
    ((verdict rec_ "error=access_denied&state=s&iss=https%3A%2F%2Fevil.example").startsWith "iss:Oauth.IssParamError.mismatch")
  checkEq c "RFC 9207 §2.4: an error response without iss from an AS that promised one is refused"
    (verdict rec_ "error=access_denied&state=s") "iss:Oauth.IssParamError.missing"
  checkEq c "an error response for a state we did not send is not attributed"
    (verdict rec_ "error=access_denied&state=other&iss=https%3A%2F%2Fas.example") "unknownState"
  checkEq c "an error response with our state and our issuer's iss is attributed"
    (verdict rec_ "error=access_denied&state=s&iss=https%3A%2F%2Fas.example") "error:access_denied"
  checkEq c "a matching iss from an AS that never advertised it is accepted"
    (verdict unadv "code=c&state=s&iss=https%3A%2F%2Fas.example") "code"
  check c "RFC 9207 §3: the metadata member is read only when it is literally true"
    (match Jose.Json.parse "{\"authorization_response_iss_parameter_supported\":true}",
           Jose.Json.parse "{\"authorization_response_iss_parameter_supported\":\"true\"}",
           Jose.Json.parse "{}" with
     | some t, some s, some e =>
       issParameterSupported t && !issParameterSupported s && !issParameterSupported e
     | _, _, _ => false)
  let cfg : OAuthConfig :=
    { (providerConfig "id" ⟨"secret"⟩ (.ofLiteral "https://app.test/cb")
        (.ofLiteral "https://as.example"))
      with issParameterSupported := true }
  let login := pendingLoginFor cfg (← generateState) (← generateVerifier) ⟨"n"⟩ 1000 none
  checkEq c "a login records the issuer its request was built for" login.issuer.toString
    "https://as.example"
  check c "…and that this AS promised iss" login.issParameterRequired

/-! ## 14. The resource client's code flow (RFC 8707, RFC 9207, RFC 6750, RFC 7591)

Through the real functions, with a real PKCE verifier (SHA-256 via OpenSSL). -/

def runResourceClientTests (c : Counters) : IO Unit := do
  IO.println "resource client (RFC 8707 / 9207 / 6750 / 7591)"
  match h : AuthorizationEndpoint.ofString? PendingAuthorization.requiredKeys
      "https://as.example/authorize" with
  | none => check c "the resource client reads a bare endpoint" false
  | some ep =>
  let v ← generateVerifier
  -- A bare endpoint has no query, so it clashes with nothing: the per-request
  -- proof (`noClash`) is discharged from the URL the reader kept.
  have hnc : ∀ kv ∈ ep.params,
      paramRefusal (PendingAuthorization.sentNames ["files:read"] none [] none
        (Ext.none PendingAuthorization.keys)) kv.1 = none := by
    rw [AuthorizationEndpoint.params,
      AuthorizationEndpoint.parse_url (AuthorizationEndpoint.ofString?_eq_some.mp h)]
    kernel_decide
  let p : PendingAuthorization :=
    { issuer := .ofLiteral "https://as.example", issParameterSupported := true, endpoint := ep
      client := .publicClient "agent", redirectUri := .ofLiteral "http://127.0.0.1/callback"
      scopes := ["files:read"], state := ⟨"st-1"⟩, verifier := v
      resource := .ofLiteral "https://rs.example/mcp", noClash := hnc }
  let q := Url.queryParams p.url
  checkEq c "the authorization URL carries resource, percent-encoded"
    ((q.find? (·.1 == "resource")).map (·.2)) (some "https%3A%2F%2Frs.example%2Fmcp")
  -- RFC 6749 §3.1 / RFC 8414 §2: an AS publishing its endpoint with a query
  -- (the B2C shape) has it retained, and a query naming `resource` (a key
  -- this client sends) is refused rather than sent twice.
  match h' : AuthorizationEndpoint.parse PendingAuthorization.requiredKeys
      "https://login.example/tenant/oauth2/v2.0/authorize?p=B2C_1_signin" with
  | .error e => check c s!"the resource client accepts an endpoint with a query: {e}" false
  | .ok ep' =>
    checkEq c "the resource client retains the endpoint's query, first"
      ((Url.queryParams (ep'.withParams p.params)).head?) (some ("p", "B2C_1_signin"))
  check c "the resource client refuses an endpoint whose query names resource"
    (match AuthorizationEndpoint.parse PendingAuthorization.requiredKeys
        "https://as.example/authorize?resource=https%3A%2F%2Fevil.example" with
     | .error (.collides "resource") => true
     | _ => false)
  checkEq c "...and S256, and the derived challenge"
    (((q.find? (·.1 == "code_challenge_method")).map (·.2)), ((q.find? (·.1 == "code_challenge")).map (·.2)))
    (some "S256", some (percentEncode (challengeOf v).value))
  let t := p.redeem "the-code"
  checkEq c "the token request repeats resource and redirect_uri, sends the verifier"
    ((t.params.find? (·.1 == "resource")).map (·.2), (t.params.find? (·.1 == "redirect_uri")).map (·.2),
     (t.params.find? (·.1 == "code_verifier")).isSome)
    (some "https://rs.example/mcp", some "http://127.0.0.1/callback", true)
  let ok := fun (r : Except ResponseError AuthorizationResponse) => match r with
    | .ok (.code k) => k | .ok (.refused e _) => s!"refused:{e}" | .error e => s!"error:{repr e}"
  checkEq c "an error response with our state and issuer is read as the AS's refusal"
    (ok (p.readResponse [("error", "access_denied"), ("state", "st-1"), ("iss", "https://as.example")]))
    "refused:access_denied"
  checkEq c "a response naming our issuer and state yields its code"
    (ok (p.readResponse [("code", "k1"), ("state", "st-1"), ("iss", "https://as.example")])) "k1"
  checkEq c "an advertised-but-missing iss is refused"
    (ok (p.readResponse [("code", "k1"), ("state", "st-1")])) "error:Oauth.ResponseError.issuer (Oauth.IssParamError.missing)"
  check c "a wrong iss is refused, and its error is not read"
    ((ok (p.readResponse [("error", "access_denied"), ("state", "st-1"), ("iss", "https://evil.example")])).startsWith "error:Oauth.ResponseError.issuer")
  check c "a trailing-slash iss is not 'normalised' into a match (MCP: no normalisation)"
    ((ok (p.readResponse [("code", "k"), ("state", "st-1"), ("iss", "https://as.example/")])).startsWith "error:")
  checkEq c "another state is refused"
    (ok (p.readResponse [("code", "k1"), ("state", "st-2"), ("iss", "https://as.example")])) "error:Oauth.ResponseError.stateMismatch"
  checkEq c "a repeated code is refused, not resolved"
    (ok (p.readResponse [("code", "k1"), ("code", "k2"), ("state", "st-1"), ("iss", "https://as.example")]))
    "error:Oauth.ResponseError.repeated \"code\""
  let tr := readTokenResponse "{\"access_token\":\"abc.def-ghi\",\"token_type\":\"Bearer\",\"expires_in\":3600}"
  checkEq c "a Bearer token response is read"
    (match tr with | .ok r => r.token.credential.value ++ s!"/{repr r.expiresIn}" | .error _ => "")
    "abc.def-ghi/Oauth.Metadata.OptionalMember.value 3600"
  check c "a token_type the client does not understand is refused (RFC 6749 §7.1)"
    (match readTokenResponse "{\"access_token\":\"x\",\"token_type\":\"DPoP\"}" with
      | .error (.unsupportedTokenType _) => true | _ => false)
  check c "an access token that cannot travel as Bearer is refused"
    (match readTokenResponse "{\"access_token\":\"a b\",\"token_type\":\"bearer\"}" with
      | .error .notToken68 => true | _ => false)
  let ch : BearerChallenge := { resourceMetadata := some "https://rs.example/.well-known/oauth-protected-resource/mcp"
                                scope := [], error := some .invalidToken, errorDescription := some "expired" }
  check c "the challenge a resource server renders is the one a client reads"
    (BearerChallenge.read ch.render == some ch)
  check c "DCR: a public registration becomes a public client at its issuer only"
    (match readRegistration "https://as.example" 201 "{\"client_id\":\"c1\",\"token_endpoint_auth_method\":\"none\"}" with
      | .ok r => (match r.authFor "https://as.example", r.authFor "https://other.example" with
        | .ok (.publicClient "c1"), .error (.otherIssuer "https://as.example" "https://other.example") => true
        | _, _ => false)
      | .error _ => false)
  check c "DCR: a secret without a method means client_secret_basic"
    (match readRegistration "https://as.example" 201 "{\"client_id\":\"c1\",\"client_secret\":\"s\"}" with
      | .ok r => (match r.authFor "https://as.example" with | .ok (.basic "c1" _) => true | _ => false)
      | .error _ => false)
  -- RFC7591-MATRIX F2: the status decides, not the body.
  let refusal (iss : String) (status : Nat) (body : String) : Option RegistrationError :=
    match readRegistration iss status body with | .error e => some e | .ok _ => none
  check c "DCR: a 400 carrying a client_id and no error is not a registration (F2)"
    (refusal "https://as.example" 400 "{\"client_id\":\"c1\"}" == some .errorWithoutCode)
  check c "DCR: a 400 with a code §3.2.2 defines reads as it"
    (refusal "https://as.example" 400 "{\"error\":\"invalid_redirect_uri\",\"error_description\":\"no\",\"x\":1}"
      == some (.errorResponse .invalidRedirectUri (some "no")))
  check c "DCR: a 400 with an extension code carries it"
    (refusal "https://as.example" 400 "{\"error\":\"invalid_initial_token\"}"
      == some (.errorResponse (.other "invalid_initial_token") none))
  check c "DCR: a 200 is neither a registration nor read"
    (refusal "https://as.example" 200 "{\"client_id\":\"c1\"}" == some (.unexpectedStatus 200))
  check c "DCR: a 401 (an initial access token required) is refused by status"
    (refusal "https://as.example" 401 "not json" == some (.unexpectedStatus 401))
  check c "DCR: a 201 that names an error is believed about the error"
    (refusal "https://as.example" 201 "{\"client_id\":\"c1\",\"error\":\"invalid_client_metadata\"}"
      == some (.errorResponse .invalidClientMetadata none))
  check c "DCR: a 201 without client_id is refused"
    (refusal "https://as.example" 201 "{\"client_secret\":\"s\"}" == some .missingClientId)

/-! ## DPoP proofs (RFC 9449 §4.3)

Ground truth from the RFC: Figure 2 (a proof at the token endpoint) and
Figure 13 (a proof with an access token at a resource, its `ath` the hash of
`Kz~8mXK1EalYznwH-LC-1fBAo.4Ljp~zsPE_NeO.gxU`), both ES256 under the example
key whose `jkt` Figure 9 gives. Both signatures were checked with OpenSSL's
CLI when the RFC was vendored. Then, for the rules no RFC figure
breaks, proofs signed here under a fresh P-256 key (`Crypto.Es256.generate`,
signed by `Jose.SigningKey.sign`, so every one of them verifies) with exactly
one rule broken each. -/

namespace DPoPTests

open Oauth.DPoP

/-- RFC 9449 Figure 2. -/
def figure2 : String :=
  "eyJ0eXAiOiJkcG9wK2p3dCIsImFsZyI6IkVTMjU2IiwiandrIjp7Imt0eSI6IkVDIiwieCI6Imw4dEZyaHgtMzR0VjNoUklDUkRZOXpDa0RscEJoRjQyVVFVZldWQVdCRnMiLCJ5IjoiOVZFNGpmX09rX282NHpiVFRsY3VOSmFqSG10NnY5VERWclUwQ2R2R1JEQSIsImNydiI6IlAtMjU2In19.eyJqdGkiOiItQndDM0VTYzZhY2MybFRjIiwiaHRtIjoiUE9TVCIsImh0dSI6Imh0dHBzOi8vc2VydmVyLmV4YW1wbGUuY29tL3Rva2VuIiwiaWF0IjoxNTYyMjYyNjE2fQ.2-GxA6T8lP4vfrg8v-FdWP0A0zdrj8igiMLvqRMUvwnQg4PtFLbdLXiOSsX0x7NVY-FNyJK70nfbV37xRZT3Lg"

/-- RFC 9449 Figure 13. -/
def figure13 : String :=
  "eyJ0eXAiOiJkcG9wK2p3dCIsImFsZyI6IkVTMjU2IiwiandrIjp7Imt0eSI6IkVDIiwieCI6Imw4dEZyaHgtMzR0VjNoUklDUkRZOXpDa0RscEJoRjQyVVFVZldWQVdCRnMiLCJ5IjoiOVZFNGpmX09rX282NHpiVFRsY3VOSmFqSG10NnY5VERWclUwQ2R2R1JEQSIsImNydiI6IlAtMjU2In19.eyJqdGkiOiJlMWozVl9iS2ljOC1MQUVCIiwiaHRtIjoiR0VUIiwiaHR1IjoiaHR0cHM6Ly9yZXNvdXJjZS5leGFtcGxlLm9yZy9wcm90ZWN0ZWRyZXNvdXJjZSIsImlhdCI6MTU2MjI2MjYxOCwiYXRoIjoiZlVIeU8ycjJaM0RaNTNFc05yV0JiMHhXWG9hTnk1OUlpS0NBcWtzbVFFbyJ9.2oW9RP35yRqzhrtNP86L-Ey71EOptxRimPPToA1plemAgR6pxHF8y6-yqyVnmcw6Fy1dqd-jfxSYoMxhAJpLjA"

/-- Figure 13's access token, and Figures 8–9's `jkt` of the example key. -/
def figure13Token : String := "Kz~8mXK1EalYznwH-LC-1fBAo.4Ljp~zsPE_NeO.gxU"
def exampleJkt : String := "0ZcOCORZNYy-DWpqq30jZyJGHTN0d2HglBV3uiguA4I"

/-- Figure 2's `iat` and Figure 13's. -/
def iat2 : Nat := 1562262616
def iat13 : Nat := 1562262618

def policy : Policy := { algs := [.es256], window := { maxAge := 60 } }

def tokenRequestAt (target : String) (method : String := "POST") : Option Request :=
  (Rfc3986.AbsoluteUri.parse? target).map fun t => .withoutToken method t

def resourceRequest (token : Option String) : Option Request :=
  (Rfc3986.AbsoluteUri.parse? "https://resource.example.org/protectedresource").map fun t =>
    { method := "GET", target := t, ath := token.map athOf }

/-- The refusal of a check, if it refused. -/
def refusal {α : Type} (x : Except DPoPError α) : Option DPoPError :=
  match x with | .error e => some e | .ok _ => none

def b64 (s : String) : String := Rfc4648.encodeString .base64urlUnpadded s.toUTF8

/-- A proof signed here: the header and claims texts given, signed under `k`. -/
def signProof (k : Crypto.Es256.SigningKey) (header claims : String) : IO String := do
  let input := b64 header ++ "." ++ b64 claims
  let some sig ← (Jose.SigningKey.es256 (.openssl k)).sign input.toUTF8
    | throw (IO.userError "OpenSSL did not sign the proof")
  return input ++ "." ++ Rfc4648.encodeString .base64urlUnpadded sig.bytes

/-- The `jwk` header member of a fresh key, as an object text. -/
def jwkText (k : Crypto.Es256.SigningKey) (extra : String := "") : String :=
  let ms := (Jose.VerificationKey.es256 k.publicKey).publicMembers
  "{\"kty\":\"EC\"" ++ String.join (ms.map fun (n, v) => s!",\"{n}\":\"{v}\"") ++ extra ++ "}"

def runDPoPTests (c : Counters) : IO Unit := do
  IO.println "DPoP proofs (RFC 9449 §4.3)"
  let some tokenReq := tokenRequestAt "https://server.example.com/token"
    | check c "the token endpoint's URI parses" false
  -- Figure 2, at the token endpoint, at its own iat.
  match verify policy tokenReq iat2 {} figure2 with
  | .error e => check c s!"RFC 9449 Figure 2 is accepted at the token endpoint ({e})" false
  | .ok v =>
    checkEq c "Figure 2: the key's jkt is Figure 9's (RFC 7638 of the example key)" v.jkt.wire exampleJkt
    checkEq c "Figure 2: its jti" v.claims.jti "-BwC3ESc6acc2lTc"
    -- §11.1: once only, whenever it is presented again.
    checkEq c "Figure 2 replayed against the log its acceptance returned is refused"
      (refusal (verifyProof policy tokenReq iat2 v.after figure2)) (some .replayed)
    checkEq c "…and 60 s later, while it would still be young enough"
      (refusal (verifyProof policy tokenReq (iat2 + 60) v.after figure2)) (some .replayed)
    checkEq c "…and 61 s later it is too old anyway"
      (refusal (verifyProof policy tokenReq (iat2 + 61) v.after figure2)) (some .iatTooOld)
    check c "the log forgets it once it could not be accepted on age"
      (!(v.after.record ⟨htuKey tokenReq.target.toComponents, "other"⟩ 0 (iat2 + 61)).seen
        (replayKey tokenReq v.claims) (iat2 + 61))
  -- §4.3 steps 8, 9 and 11 on Figure 2.
  checkEq c "Figure 2 for GET is refused (htm)"
    (refusal (verifyProof policy { tokenReq with method := "GET" } iat2 {} figure2)) (some .htm)
  checkEq c "Figure 2 for post (lower case) is refused: methods are case-sensitive"
    (refusal (verifyProof policy { tokenReq with method := "post" } iat2 {} figure2)) (some .htm)
  match tokenRequestAt "https://server.example.com/other" with
  | some r =>
    checkEq c "Figure 2 at another path is refused (htu)" (refusal (verifyProof policy r iat2 {} figure2)) (some .htu)
  | none =>
    check c "a URI parses" false
  match tokenRequestAt "https://server.example.org/token" with
  | some r =>
    checkEq c "Figure 2 at another host is refused (htu)" (refusal (verifyProof policy r iat2 {} figure2)) (some .htu)
  | none =>
    check c "a URI parses" false
  for t in [ "https://server.example.com/token?client=1", "HTTPS://Server.Example.COM:443/token"
           , "https://server.example.com/./token", "https://server.example.com/%74oken" ] do
    match tokenRequestAt t with
    | some r =>
      check c s!"Figure 2 is accepted for the target {t} (query ignored, RFC 3986 §6.2.2–§6.2.3)"
          (verifyProof policy r iat2 {} figure2).toBool
    | none =>
      check c s!"{t} parses" false
  match tokenRequestAt "http://server.example.com/token" with
  | some r =>
    checkEq c "Figure 2 over http is refused (the scheme is part of htu)"
        (refusal (verifyProof policy r iat2 {} figure2)) (some .htu)
  | none =>
    check c "a URI parses" false
  checkEq c "Figure 2 a second after iat + 60 is too old"
    (refusal (verifyProof policy tokenReq (iat2 + 61) {} figure2)) (some .iatTooOld)
  check c "Figure 2 at exactly iat + 60 is accepted" (verifyProof policy tokenReq (iat2 + 60) {} figure2).toBool
  checkEq c "Figure 2 a second before its iat, with no leeway, is in the future"
    (refusal (verifyProof policy tokenReq (iat2 - 1) {} figure2)) (some .iatInFuture)
  check c "…and accepted under a 5 s leeway"
    (verifyProof { policy with window := { maxAge := 60, leeway := ⟨5, by decide⟩ } } tokenReq (iat2 - 5) {} figure2).toBool
  -- Step 5: the policy's algorithms.
  checkEq c "Figure 2 where only RS256 is allowed is refused (alg, local policy)"
    (refusal (verifyProof { policy with algs := [.rs256] } tokenReq iat2 {} figure2))
    (some (.signature (.algorithmNotAllowed .es256)))
  -- Step 10: the nonce.
  checkEq c "Figure 2 where the server requires a nonce is refused (no nonce claim)"
    (refusal (verifyProof { policy with nonce := .required ["n"] } tokenReq iat2 {} figure2)) (some .nonce)
  checkEq c "…with use_dpop_nonce (§8)" DPoPError.nonce.code "use_dpop_nonce"
  checkEq c "every other refusal is invalid_dpop_proof (§7.1)" DPoPError.htu.code "invalid_dpop_proof"
  -- Step 12, Figure 13 at the resource.
  let some resWith := resourceRequest (some figure13Token) | check c "the resource URI parses" false
  match verify policy resWith iat13 {} figure13 with
  | .ok v =>
    checkEq c "Figure 13: accepted with its access token; ath is the token's hash" v.claims.ath (some (athOf figure13Token))
    checkEq c "Figure 13: athOf the token is the RFC's ath" (athOf figure13Token) "fUHyO2r2Z3DZ53EsNrWBb0xWXoaNy59IiKCAqksmQEo"
    checkEq c "Figure 13: the same key, the same jkt" v.jkt.wire exampleJkt
  | .error e => check c s!"RFC 9449 Figure 13 is accepted at the resource ({e})" false
  checkEq c "Figure 13 with another access token is refused (ath)"
    (refusal (verifyProof policy { resWith with ath := some (athOf "another") } iat13 {} figure13)) (some .ath)
  match tokenRequestAt "https://server.example.com/token" with
  | some r =>
    checkEq c "Figure 2 with an access token presented is refused (no ath, §7)"
        (refusal (verifyProof policy { r with ath := some (athOf figure13Token) } iat2 {} figure2)) (some .athMissing)
  | none => pure ()
  match resourceRequest none with
  | some r =>
    check c "Figure 13 with no access token presented: ath is not read"
        (verifyProof policy r iat13 {} figure13).toBool
  | none => pure ()
  -- Tampering: Figure 2's header and signature over Figure 13's claims.
  let parts := figure2.splitOn "."
  let parts13 := figure13.splitOn "."
  let tampered := ".".intercalate [parts[0]!, parts13[1]!, parts[2]!]
  checkEq c "Figure 2's signature over Figure 13's claims is refused"
    (refusal (verifyProof policy resWith iat13 {} tampered)) (some (.signature .badSignature))
  -- Proofs made here, one rule broken in each.
  let k ← Crypto.Es256.generate
  let hdr (typ : String) (jwk : String := jwkText k) := s!"\{\"typ\":\"{typ}\",\"alg\":\"ES256\",\"jwk\":{jwk}}"
  let claims (htu : String := "https://server.example.com/token") (jti : String := "j-1") (iat : String := toString iat2)
      (extra : String := "") :=
    s!"\{\"jti\":\"{jti}\",\"htm\":\"POST\",\"htu\":\"{htu}\",\"iat\":{iat}{extra}}"
  let good ← signProof k (hdr "dpop+jwt") (claims)
  check c "a proof signed here under a fresh P-256 key is accepted" (verifyProof policy tokenReq iat2 {} good).toBool
  let p ← signProof k (hdr "JWT") (claims)
  checkEq c "typ JWT is refused (§4.3 step 4)" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .typ)
  let p ← signProof k (hdr "application/DPoP+JWT") (claims)
  check c "typ application/DPoP+JWT is the same media type (RFC 7515 §4.1.9)"
    (verifyProof policy tokenReq iat2 {} p).toBool
  let p ← signProof k (s!"\{\"alg\":\"ES256\",\"jwk\":{jwkText k}}") (claims)
  checkEq c "no typ is refused" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .typ)
  let p ← signProof k (hdr "dpop+jwt" (jwkText k ",\"d\":\"AA\"")) (claims)
  checkEq c "a jwk carrying d is refused (§4.3 step 7)" (refusal (verifyProof policy tokenReq iat2 {} p))
    (some (.signature (.key .privateKey)))
  let other ← Crypto.Es256.generate
  let p ← signProof k (hdr "dpop+jwt" (jwkText other)) (claims)
  checkEq c "a proof signed by one key naming another in jwk is refused (§4.3 step 6)"
    (refusal (verifyProof policy tokenReq iat2 {} p)) (some (.signature .badSignature))
  let p ← signProof k (hdr "dpop+jwt") (claims "https://server.example.com/token?x=1")
  checkEq c "an htu with a query is refused (§4.2)" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .htuQueryOrFragment)
  let p ← signProof k (hdr "dpop+jwt") (claims "https://server.example.com/token#f")
  checkEq c "an htu with a fragment is refused (§4.2)" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .htuQueryOrFragment)
  let p ← signProof k (hdr "dpop+jwt") (claims "/token")
  checkEq c "an htu that is not a URI is refused" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .htuNotUri)
  let p ← signProof k (hdr "dpop+jwt") (claims (jti := String.ofList (List.replicate 257 'a')))
  checkEq c "a 257-character jti is refused (§11.1)" (refusal (verifyProof policy tokenReq iat2 {} p)) (some .jtiTooLong)
  let p ← signProof k (hdr "dpop+jwt") (claims (iat := "\"1562262616\""))
  checkEq c "an iat that is a string is refused" (refusal (verifyProof policy tokenReq iat2 {} p))
    (some (.malformedClaim "iat"))
  let p ← signProof k (hdr "dpop+jwt") "{\"jti\":\"j\",\"htm\":\"POST\",\"htu\":\"https://server.example.com/token\"}"
  checkEq c "a proof without iat is refused (§4.3 step 3)" (refusal (verifyProof policy tokenReq iat2 {} p))
    (some (.missingClaim "iat"))
  let p ← signProof k (hdr "dpop+jwt") (claims (iat := "1562262616.5"))
  check c "a fractional iat is read exactly (RFC 7519 §2)" (verifyProof policy tokenReq (iat2 + 60) {} p).toBool
  checkEq c "…and rounded up against the future bound"
    (refusal (verifyProof policy tokenReq iat2 {} p)) (some .iatInFuture)
  let p ← signProof k (hdr "dpop+jwt") (claims (extra := ",\"nonce\":\"n1\""))
  check c "the server's nonce, required, is accepted"
    (verifyProof { policy with nonce := .required ["n0", "n1"] } tokenReq iat2 {} p).toBool
  checkEq c "a nonce the server no longer accepts is refused (use_dpop_nonce)"
    (refusal (verifyProof { policy with nonce := .required ["n2"] } tokenReq iat2 {} p)) (some .nonce)
  check c "a nonce claim, not required, is ignored" (verifyProof policy tokenReq iat2 {} p).toBool
  let p ← signProof k (hdr "dpop+jwt") (claims (extra := ",\"jti\":\"j-2\""))
  checkEq c "a repeated claim is refused (RFC 7519 §4)" (refusal (verifyProof policy tokenReq iat2 {} p))
    (some (.malformed (.duplicateMember "payload")))
  -- One store, two proofs: distinct jti both accepted, then each refused.
  match verify policy tokenReq iat2 {} good with
  | .ok v1 =>
    let good2 ← signProof k (hdr "dpop+jwt") (claims (jti := "j-2"))
    match verify policy tokenReq iat2 v1.after good2 with
    | .ok v2 =>
      checkEq c "the first proof is refused against the log after the second"
        (refusal (verifyProof policy tokenReq iat2 v2.after good)) (some .replayed)
      checkEq c "the second too" (refusal (verifyProof policy tokenReq iat2 v2.after good2)) (some .replayed)
    | .error e => check c s!"a second proof with another jti is accepted ({e})" false
  | .error e => check c s!"the proof made here is accepted ({e})" false

end DPoPTests

/-! ## 15. The OAuth farm's findings, as regression tests

The differential farm — a comparison of this layer's readers against authlib,
a Python OAuth implementation — found defects in how metadata and token responses were read; the cases
below are its, each checked against the reading the fix gives. The theorems
are in the library (`Oauth.endpointsSpec`, `Oauth.TokenResponse.errorSpec`,
`Oauth.TokenResponse.absentSpec`); these run the real reader on the farm's
bodies. -/

/-- A metadata document for `https://as.example` with one member replaced. -/
def asDocWith (name value : String) : String :=
  let base : List (String × String) :=
    [ ("issuer", "\"https://as.example\""), ("authorization_endpoint", "\"https://as.example/authorize\"")
    , ("token_endpoint", "\"https://as.example/token\""), ("jwks_uri", "\"https://as.example/jwks\"")
    , ("response_types_supported", "[\"code\"]")
    , ("code_challenge_methods_supported", "[\"S256\"]") ]
  let members := if base.any (·.1 == name) then base.map (fun (k, v) => if k == name then (k, value) else (k, v))
    else base ++ [(name, value)]
  "{" ++ ",".intercalate (members.map fun (k, v) => s!"\"{k}\":{v}") ++ "}"

def farmIssuer : Issuer := .ofLiteral "https://as.example"

/-- The refusal a document gets: the member named and the reason's kind. -/
def refusedAs (body : String) : String :=
  match parseAsMetadata farmIssuer body with
  | .ok _ => "accepted"
  | .error (.notIdentifier n _) => s!"notIdentifier {n}"
  | .error e => s!"{repr e}"

/-- Which of the three readings a member got. -/
def optKind {α : Type} : Metadata.OptionalMember α → String
  | .absent => "absent" | .malformed _ => "malformed" | .value _ => "value"

def runFarmTests (c : Counters) : IO Unit := do
  IO.println "the OAuth farm's findings"
  checkEq c "baseline: the farm's template is accepted" (refusedAs (asDocWith "issuer" "\"https://as.example\""))
    "accepted"
  -- every endpoint is an identifier (RFC 8414 §2 / RFC 6749 §3.1, §3.2).
  for (name, value) in
      [ ("token_endpoint", "\"http://evil.example/x\""), ("token_endpoint", "\"javascript:alert(1)\"")
      , ("token_endpoint", "\"https://\""), ("token_endpoint", "\"https://as.example/token#f\"")
      , ("token_endpoint", "\"https://u:p@as.example/token\""), ("authorization_endpoint", "\"http://evil.example/a\"")
      , ("jwks_uri", "\"http://evil.example/jwks\""), ("registration_endpoint", "\"http://evil.example/r\"")
      , ("revocation_endpoint", "\"ftp://as.example/r\""), ("introspection_endpoint", "\"//as.example/i\"") ] do
    checkEq c s!"{name} = {value} is refused, naming the member" (refusedAs (asDocWith name value))
      s!"notIdentifier {name}"
  checkEq c "a non-string endpoint is refused as before (missingField)"
    (refusedAs (asDocWith "token_endpoint" "1")) "Oauth.MetadataError.missingField \"token_endpoint\""
  checkEq c "an http endpoint to loopback is accepted"
    (refusedAs (asDocWith "token_endpoint" "\"http://127.0.0.1:8080/token\"")) "accepted"
  checkEq c "an endpoint with a query is accepted (RFC 6749 §3.2: MAY include one)"
    (refusedAs (asDocWith "token_endpoint" "\"https://as.example/token?tenant=1\"")) "accepted"
  checkEq c "an accepted document's token endpoint is the member, typed"
    ((parseAsMetadata farmIssuer (asDocWith "issuer" "\"https://as.example\"")).toOption.map (·.tokenEndpoint.toString))
    (some "https://as.example/token")
  -- the issuer is an `Issuer`, in the document and as expected.
  checkEq c "a document whose issuer has a query is refused (RFC 8414 §2)"
    (refusedAs (asDocWith "issuer" "\"https://as.example?x=1\"")) "notIdentifier issuer"
  checkEq c "a document whose issuer is http to another host is refused"
    (refusedAs (asDocWith "issuer" "\"http://as.example\"")) "notIdentifier issuer"
  check c "an issuer with a query cannot be expected at all (no such Issuer)"
    (!isOk (Issuer.parse "https://as.example?x=1"))
  check c "nor http to another host"
    (!isOk (Issuer.parse "http://as.example"))
  -- a response with an `error` member is an error response (RFC 6749 §5.2).
  for e in ["1", "null", "[\"invalid_grant\"]", "{}", "true"] do
    check c s!"error = {e} beside a well-formed token is refused, not a success"
      (match readTokenResponse s!"\{\"error\":{e},\"access_token\":\"t\",\"token_type\":\"Bearer\"}" with
        | .error (.malformedError _) => true | _ => false)
  check c "a string error is still the server's code"
    (match readTokenResponse "{\"error\":\"invalid_grant\",\"access_token\":\"t\",\"token_type\":\"Bearer\"}" with
      | .error (.errorResponse "invalid_grant" _ _) => true | _ => false)
  -- absent, malformed and a value are three readings.
  let member (extra : String) (f : TokenResponse → String) : String :=
    match readTokenResponse s!"\{\"access_token\":\"t\",\"token_type\":\"Bearer\"{extra}}" with
    | .ok r => f r | .error e => s!"refused {repr e}"
  checkEq c "no expires_in is absent" (member "" (optKind ·.expiresIn)) "absent"
  checkEq c "expires_in 3600 is the value" (member ",\"expires_in\":3600" (fun r => repr r.expiresIn |>.pretty))
    "Oauth.Metadata.OptionalMember.value 3600"
  -- `3600.0` is a JSON number equal to 3600; the reader is by value
  -- (`Jose.JsonValue.asIntegralNat?`), so an integral decimal is the same
  -- lifetime. A fraction is still malformed, never rounded.
  checkEq c "expires_in 3600.0 is the value 3600 (an integral decimal)"
    (member ",\"expires_in\":3600.0" (fun r => repr r.expiresIn |>.pretty))
    "Oauth.Metadata.OptionalMember.value 3600"
  for v in ["\"3600\"", "1.5", "-5", "true", "null", "100000000000000000000"] do
    checkEq c s!"expires_in {v} is malformed, not absent" (member s!",\"expires_in\":{v}" (optKind ·.expiresIn))
      "malformed"
  checkEq c "scope 1 is malformed, not absent" (member ",\"scope\":1" (optKind ·.scope)) "malformed"
  checkEq c "scope \"a b\" is the value" (member ",\"scope\":\"a b\"" (optKind ·.scope)) "value"
  checkEq c "a refresh_token outside 1*VSCHAR is malformed, not absent"
    (member ",\"refresh_token\":\"r\\u0001\"" (optKind ·.refreshToken)) "malformed"
  checkEq c "a refresh_token that is not a string is malformed"
    (member ",\"refresh_token\":5" (optKind ·.refreshToken)) "malformed"
  checkEq c "a 1*VSCHAR refresh_token is held" (member ",\"refresh_token\":\"r-1\"" (optKind ·.refreshToken)) "value"
  checkEq c "no refresh_token is absent" (member "" (optKind ·.refreshToken)) "absent"
  -- The error response's OPTIONAL members are read three ways,
  -- and a malformed description does not cost the error code (RFC 6749 §5.2).
  let errMembers (body : String) : String :=
    match readTokenResponse body with
    | .error (.errorResponse _ d u) => s!"{optKind d}/{optKind u}"
    | _ => "notErrorResponse"
  checkEq c "error_description 1 is malformed, not absent"
    (errMembers "{\"error\":\"invalid_grant\",\"error_description\":1}") "malformed/absent"
  check c "error_description 1 keeps the error code"
    (match readTokenResponse "{\"error\":\"invalid_grant\",\"error_description\":1}" with
      | .error (.errorResponse "invalid_grant" (.malformed _) _) => true | _ => false)
  checkEq c "error_description \"no\" is the value"
    (errMembers "{\"error\":\"invalid_grant\",\"error_description\":\"no\"}") "value/absent"
  checkEq c "no error_description is absent"
    (errMembers "{\"error\":\"invalid_grant\"}") "absent/absent"
  checkEq c "error_uri 1 is malformed, not absent"
    (errMembers "{\"error\":\"invalid_grant\",\"error_uri\":1}") "absent/malformed"
  checkEq c "error_uri \"https://as.example/e\" is the value"
    (errMembers "{\"error\":\"invalid_grant\",\"error_uri\":\"https://as.example/e\"}") "absent/value"

/-! ## 16. RFC 9728's identifiers, as regression tests

`resource` and `authorization_servers` were `String`s on every side of
`ResourceMetadata`, so a document fetched for `https://rs.example/mcp` could
name `http://evil.example/mcp` — the value a caller turns into the audience —
and be accepted. The theorem is `Oauth.identifiersSpec`, whose counter is that
`String` reader (kernel-rejected on `Oauth.plaintextResourceFields`); these run
the real reader on the documents the typed one must refuse. -/

/-- A protected-resource document with one member replaced. -/
def prDocWith (name value : String) : String :=
  let base : List (String × String) :=
    [ ("resource", "\"https://rs.example/mcp\""), ("authorization_servers", "[\"https://as.example\"]") ]
  let members := if base.any (·.1 == name) then base.map (fun (k, v) => if k == name then (k, value) else (k, v))
    else base ++ [(name, value)]
  "{" ++ ",".intercalate (members.map fun (k, v) => s!"\"{k}\":{v}") ++ "}"

def prExpected : ResourceIndicator := .ofLiteral "https://rs.example/mcp"

/-- The refusal a document gets: the member named and the reason's kind. -/
def prRefused (body : String) : String :=
  match parseResourceMetadata prExpected body with
  | .ok _ => "accepted"
  | .error (.notIdentifier n _) => s!"notIdentifier {n}"
  | .error e => s!"{repr e}"

def runResourceMetadataTests (c : Counters) : IO Unit := do
  IO.println "RFC 9728 metadata: resource and authorization_servers, typed"
  checkEq c "PRM baseline: the well-formed document is accepted"
    (prRefused (prDocWith "resource" "\"https://rs.example/mcp\"")) "accepted"
  -- The resource identifier, RFC 9728 §1.2 / RFC 8707 §2.
  for (value, why) in
      [ ("\"http://evil.example/mcp\"", "plaintext to another host")
      , ("\"https://rs.example/mcp#x\"", "a fragment")
      , ("\"https://u@rs.example/mcp\"", "a userinfo")
      , ("\"javascript:alert(1)\"", "not a URL") ] do
    checkEq c s!"PRM: resource {value} ({why}) is refused, naming resource"
      (prRefused (prDocWith "resource" value)) "notIdentifier resource"
  checkEq c "PRM: a loopback http resource is a resource"
    (match parseResourceMetadata (.ofLiteral "http://127.0.0.1:8080/mcp")
      (prDocWith "resource" "\"http://127.0.0.1:8080/mcp\"") with
      | .ok _ => "accepted" | .error e => s!"{repr e}") "accepted"
  check c "PRM: a document naming another resource is refused (§3.3)"
    ((prRefused (prDocWith "resource" "\"https://other.example/mcp\"")).startsWith
      "Oauth.MetadataError.identifierMismatch")
  -- The same rule, through the same one gate (`Metadata.distinctMembers`).
  checkEq c "PRM: a parameter named twice is refused, naming it"
    (prRefused ("{\"resource\":\"https://rs.example/mcp\"," ++
      "\"resource\":\"https://evil.example/mcp\"," ++
      "\"authorization_servers\":[\"https://as.example\"]}"))
    "Oauth.MetadataError.duplicateMember \"resource\""
  -- The authorization servers, RFC 9728 §2 / RFC 8414 §2.
  for value in
      [ "[\"https://as.example\",\"http://evil.example\"]"
      , "[\"https://as.example?x=1\"]"
      , "[\"https://as.example#f\"]"
      , "[\"not a URL\"]" ] do
    checkEq c s!"PRM: authorization_servers {value} is refused, naming the member"
      (prRefused (prDocWith "authorization_servers" value)) "notIdentifier authorization_servers"
  checkEq c "PRM: a non-string entry is refused as before (missingField)"
    (prRefused (prDocWith "authorization_servers" "[1]"))
    "Oauth.MetadataError.missingField \"authorization_servers\""
  checkEq c "PRM: no authorization server at all is refused (declared)"
    (prRefused (prDocWith "authorization_servers" "[]"))
    "Oauth.MetadataError.missingField \"authorization_servers\""
  checkEq c "PRM: an accepted document's members read back as typed identifiers"
    (match parseResourceMetadata prExpected
        (prDocWith "authorization_servers" "[\"https://as.example\",\"http://127.0.0.1:8080\"]") with
      | .ok md => s!"{md.resource.toString} {md.authorizationServers.toStrings}"
      | .error e => s!"{repr e}")
    "https://rs.example/mcp [https://as.example, http://127.0.0.1:8080]"

def main : IO UInt32 := do
  let c ← IO.mkRef (0, 0)
  runPkceTests c
  runStateTests c
  runFlowTests c
  runConfigTests c
  runUrlPathTests c
  runTokenEndpointTests c
  runSelfIdentifierTests c
  runIssResponseTests c

  runResourceClientTests c
  runFarmTests c
  runResourceMetadataTests c
  DPoPTests.runDPoPTests c
  let (passed, failed) ← c.get
  -- The count is reported as a typed `Check.Outcome`, not a log line.
  Check.reportCounts "formality-oauth" passed failed
