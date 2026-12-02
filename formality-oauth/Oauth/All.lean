-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import Oauth
import Oauth.LeanJsonBytes
import ImportGuard
-- The token-surface gate imports the suite harness, so `Oauth` does not
-- import it; rooted here so the package builds and audits it.
import Oauth.TokenSurface.Gate
import Mints
import Rfc8259.ListJsonDenote

/-!
# `Oauth.All` — the package's audits, and the gate's census root

Plain on purpose: `#forbid_imports` refuses inside a `module`, and
`Oauth` is a module. This file imports the whole package.
-/

/-! ## The layering, as a build-time fact

OAuth sits below OpenID Connect and below the sign-in glue: no module of this
package may reach `Oidc.*` or `Auth.*`, however a downstream build happens to
populate the shared `LEAN_PATH`. -/

/-- info: import closure clear of [Oidc, Auth] -/
#guard_msgs in
#forbid_imports Oidc Auth

/-! ## No provider package, ever

A package that makes one provider easy to use (a provider package) sits
ON TOP of the protocol layers; nothing here may reach it, however a downstream
build populates the shared `LEAN_PATH`. A provider is data a package above
supplies (`Oauth.CredentialsSource`, `Oauth.providerConfig`); a provider
constant in this package is the defect this pin refuses.

This is a closure check, not a search for provider names in the text: a name in a
docstring or a fixture is harmless, while a dependency is a reversal of the
layering. The package's own manifest does not require the provider package either, so
this is the second lock on the same door: it catches a require added to a
lakefile or a `LEAN_PATH` that reaches it by another route. -/

/-- info: import closure clear of [GoogleSignin] -/
#guard_msgs in
#forbid_imports GoogleSignin

/-! ## No OpenSSL package, ever

The release this package is part of carries no C. Its certificates are stated
over `Jose.VerifiedJwt`, whose mint is `Jose.verifyBy` over any host, and its
hashes and comparisons take formality-crypto's backends; the native mint and
every `Jose.verify` call live in the OpenSSL host packages. This pin makes an OpenSSL import a build error, so
the C-freedom is a fact of the build rather than of the lakefile a reviewer
reads. Seen failing: restoring `import CryptoOpenssl.Hmac` in
`Oauth.Rfc.Rfc7636`. -/

/-- info: import closure clear of [CryptoOpenssl, JoseOpenssl, OauthOpenssl, OidcOpenssl] -/
#guard_msgs in
#forbid_imports CryptoOpenssl JoseOpenssl OauthOpenssl OidcOpenssl

/-! ## The certificates without the native mint

`VerifiedAccess` and `IntrospectedAccess` are stated over a `Jose.VerifiedJwt`,
so the modules that define them reach no module of this tree that *evaluates*
an OpenSSL primitive — not formality-jose's or this package's native mints
(the `…Openssl` modules), not OpenSSL's SHA-256/HMAC (`Crypto.Hmac`), signing,
randomness, tokens, AEAD, TLS or SQLite. What they still reach of OpenSSL is
formality-jose's wall (the RSA and P-256 key types, `Jose.All`), which is
formality-crypto's to move. Seen failing before passing
(`tool/mutations.sh` K1–K3). -/

/--
info: run-time import closure of Oauth.Rfc.Rfc9068.Core clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 Oauth.Rfc.Rfc9068.Openssl,
 Oauth.Rfc.Rfc7662.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc9068.Core : JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  Oauth.Rfc.Rfc9068.Openssl Oauth.Rfc.Rfc7662.Openssl CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite

/--
info: run-time import closure of Oauth.Rfc.Rfc7662.Core clear of [JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 Oauth.Rfc.Rfc9068.Openssl,
 Oauth.Rfc.Rfc7662.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc7662.Core : JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl
  Oauth.Rfc.Rfc9068.Openssl Oauth.Rfc.Rfc7662.Openssl CryptoOpenssl.Hmac CryptoOpenssl.RsaSign CryptoOpenssl.Es256Sign
  Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls SQLite

/-! **The keys and the resource server's metadata, Worker-linkable**. `Oauth.AsKeys.Core` holds
`AsKeys` over the certificate's core and the AS-metadata reader; the native
check under the keys is `Oauth.AsKeys.Openssl`. Until this change the
metadata path `Rfc8414 → Rfc9207 → Rfc6749 → Oauth.State → Rfc7636` linked
the relying party's state store, PKCE (HMAC) and CSPRNG into every resource
server: RFC 8414's reader needed only RFC 9207 §3's member reader, now
`Oauth.Rfc.Rfc9207Metadata`. Seen failing: K4 (`tool/mutations.sh`,
`Oauth.Rfc8414` importing `Oauth.Rfc.Rfc9207` again), K5 (`AsKeys.Core`
importing the `Rfc9068` umbrella). -/

/--
info: run-time import closure of Oauth.AsKeys.Core clear of [Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 JoseOpenssl.Rfc.Rfc7515.Openssl,
 CryptoOpenssl.Sha256.Openssl,
 Oauth.Rfc.Rfc9068.Openssl,
 Oauth.Rfc.Rfc7662.Openssl,
 Oauth.AsKeys.Openssl,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.RsaSign,
 CryptoOpenssl.Es256Sign,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 CryptoOpenssl.Prim.Openssl,
 Tls,
 SQLite,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.AsKeys.Core : Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749
  Oauth.Rfc.Rfc9207 JoseOpenssl.Rfc.Rfc7515.Openssl CryptoOpenssl.Sha256.Openssl Oauth.Rfc.Rfc9068.Openssl
  Oauth.Rfc.Rfc7662.Openssl Oauth.AsKeys.Openssl CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac CryptoOpenssl.RsaSign
  CryptoOpenssl.Es256Sign Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead CryptoOpenssl.Prim.Openssl Tls SQLite Lean

/--
info: run-time import closure of Oauth.Rfc.Rfc9728 clear of [Oauth.State,
 Oauth.Rfc.Rfc7636,
 Oauth.Rfc.Rfc6749,
 Oauth.Rfc.Rfc9207,
 CryptoOpenssl.Rsa,
 CryptoOpenssl.Es256,
 CryptoOpenssl.Hmac,
 Crypto.Random,
 CryptoOpenssl.Token,
 CryptoOpenssl.Aead,
 Tls,
 SQLite,
 Lean]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc9728 : Oauth.State Oauth.Rfc.Rfc7636 Oauth.Rfc.Rfc6749
  Oauth.Rfc.Rfc9207 CryptoOpenssl.Rsa CryptoOpenssl.Es256 CryptoOpenssl.Hmac Crypto.Random CryptoOpenssl.Token CryptoOpenssl.Aead Tls
  SQLite Lean

/-! **SHA-256 by the host's backend, not OpenSSL's.**
PKCE's S256 (`Oauth.Rfc.Rfc7636`) and DPoP's `ath` and `jkt`
(`Oauth.Rfc.Rfc9449`, `Oauth.Rfc.Rfc9449.Resource`) hash with
`Crypto.Sha256.hash` under `[Crypto.Sha256.Backend]`; the host chooses OpenSSL
or the definition. So the modules that hash reach no OpenSSL SHA-256 backend.
The DPoP modules reach no OpenSSL at all — not `Crypto.Hmac` (the externs),
not the `Crypto.Prim` adapter. Since 2026-11-19 `Oauth.Rfc.Rfc7636` and
`Oauth.State` take `[Crypto.TimingSafeEq]` (formality-crypto) instead of
importing `Crypto.Hmac`, so they too reach no OpenSSL; `Crypto.Random`
(`generateVerifier`) is libuv's, the toolchain's C, not an OpenSSL package.
Seen failing: H3 (`tool/mutations.sh`), and the `#forbid_imports` above. -/

/-- info: run-time import closure of Oauth.Rfc.Rfc7636 clear of [CryptoOpenssl.Sha256.Openssl] -/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc7636 : CryptoOpenssl.Sha256.Openssl

/--
info: run-time import closure of Oauth.Rfc.Rfc9449 clear of [CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Prim.Openssl]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc9449 : CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.Prim.Openssl

/-! **The client's proof builder** (`Oauth.Rfc.Rfc9449.Proof`, W5, 2026-11-29)
links no OpenSSL host and not `Crypto.Hmac`: its agreement theorem is in
`Oauth.Rfc.Rfc9449.ProofTheory`, a module no run-time path imports, so a
client that makes proofs does not link what that proof's lemmas do (the HMAC
chain described below). Its closure does hold `Jose.Theory.Read` (the JWS
signer's own reader lemmas, through `Jose.Rfc.Rfc7515.Sign`), so the pin names
`Crypto.Hmac` rather than the whole `Jose.Theory` root — a first version named
the root and the pin refused the signer itself (seen failing 2026-11-29). -/

/--
info: run-time import closure of Oauth.Rfc.Rfc9449.Proof clear of [CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Hmac,
 CryptoOpenssl.Prim.Openssl,
 Crypto.Hmac]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc9449.Proof : CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Hmac CryptoOpenssl.Prim.Openssl Crypto.Hmac

/-! `Oauth.Rfc.Rfc9449.Resource` does reach `Crypto.Hmac`, but not for SHA-256:
`→ Oauth.Rfc.Rfc9449.Theory → Jose.Theory.HeaderJwk → Jose.Theory →
Crypto.Hmac`, a proof-only import chain (Jose.Theory's HS256 forgery
counter-examples evaluate HMAC). Lean's module system has no proof-only
import, so a run-time module importing a `Theory` for its lemmas links what
the theory's examples link. Its pin is therefore the SHA-256 backend and the
adapter only; the HMAC chain is reported, not fixed here. -/

/--
info: run-time import closure of Oauth.Rfc.Rfc9449.Resource clear of [CryptoOpenssl.Sha256.Openssl,
 CryptoOpenssl.Prim.Openssl]
-/
#guard_msgs in
#forbid_runtime_imports from Oauth.Rfc.Rfc9449.Resource : CryptoOpenssl.Sha256.Openssl CryptoOpenssl.Prim.Openssl

/-! ## The time window is formality-jose's (JOSE rung T5, adopted 2026-11-10)

The axioms the adoption's theorems rest on, and where the refinement theorems
stop, observed on claims sets. -/

#print axioms Oauth.JwtTime.check_ofWhole
#print axioms Oauth.AccessToken.claimsOfJson_checkTime
#print axioms Oauth.AccessToken.claimsOfJson_congr
#print axioms Oauth.AccessToken.refines_legacy
#print axioms Oauth.AccessToken.nbfSpec
#print axioms Oauth.AccessToken.VerifiedAccess.fresh
#print axioms Oauth.AccessToken.VerifiedAccess.notIssuedInFuture
#print axioms Oauth.ClientAssertion.claimsOfJson_checkTime
#print axioms Oauth.ClientAssertion.claimsOfJson_congr
#print axioms Oauth.ClientAssertion.refines_legacy
#print axioms Oauth.ClientAssertion.accepted_before_replayHorizon
#print axioms Oauth.ClientAssertion.replayHorizonSpec

namespace Oauth.TimeWindowExamples

open Oauth.AccessToken in
/-- An access token's claims set, with `extra` members appended. -/
def accessClaims (extra : String) : Jose.JsonValue :=
  (Jose.Json.parse ("{\"iss\":\"https://as.example\",\"sub\":\"1\",\"aud\":\"https://rs.example/mcp\"," ++
    "\"client_id\":\"c\",\"iat\":1700000000,\"jti\":\"j\",\"grant_id\":7" ++ extra ++ "}")).getD .null

def rs : Oauth.AccessToken.Expected := .ofRemote (.ofLiteral "https://as.example") (.ofLiteral "https://rs.example/mcp")

def newVerdict (c : Jose.JsonValue) (now : Nat) : Bool :=
  (Oauth.AccessToken.claimsOfJson (some "at+jwt") c >>= fun d => Oauth.AccessToken.validate rs d now).toBool

def legacyVerdict (c : Jose.JsonValue) (now : Nat) : Bool :=
  (Oauth.AccessToken.Legacy.claimsOfJson (some "at+jwt") c >>= fun d =>
    Oauth.AccessToken.Legacy.validateWith 0 Oauth.AccessToken.audienceContains rs d now).toBool

/-! Where `refines_legacy`'s reader hypothesis fails: a
fractional `exp` was refused (as no `exp`), and is now read, rounded down. -/
#guard !legacyVerdict (accessClaims ",\"exp\":1700003600.5") 1700000010
  && newVerdict (accessClaims ",\"exp\":1700003600.5") 1700000010

/-! RFC 7519 §4.1.5, the narrowing: a token used 2000 s before its `nbf` was
accepted, and is refused. -/
#guard legacyVerdict (accessClaims ",\"exp\":1700003600,\"nbf\":1700002000") 1700000010
  && !newVerdict (accessClaims ",\"exp\":1700003600,\"nbf\":1700002000") 1700000010

/-! An `iat` an hour ahead was accepted by the earlier check, and is refused. -/
#guard legacyVerdict ((Jose.Json.parse ("{\"iss\":\"https://as.example\",\"sub\":\"1\",\"aud\":\"https://rs.example/mcp\"," ++
    "\"client_id\":\"c\",\"iat\":1700003600,\"exp\":1700007200,\"jti\":\"j\",\"grant_id\":7}")).getD .null) 1700000010
  && !newVerdict ((Jose.Json.parse ("{\"iss\":\"https://as.example\",\"sub\":\"1\",\"aud\":\"https://rs.example/mcp\"," ++
    "\"client_id\":\"c\",\"iat\":1700003600,\"exp\":1700007200,\"jti\":\"j\",\"grant_id\":7}")).getD .null) 1700000010

/-! The leeway, the widening: 30 s past `exp` was refused, and is accepted. -/
#guard !legacyVerdict (accessClaims ",\"exp\":1700000000") 1700000030
  && newVerdict (accessClaims ",\"exp\":1700000000") 1700000030

/-! RFC 7519 §4: a claim the resource server does not understand changes nothing. -/
#guard newVerdict (accessClaims ",\"exp\":1700003600,\"x-unknown\":[1,2]") 1700000010
  && !newVerdict (accessClaims ",\"exp\":1700000000,\"x-unknown\":[1,2]") 1700000100

/-! The replay horizon: an assertion that expired at 100 is still accepted at
130 (inside the leeway) — after a store keyed on `exp` would have forgotten
its `jti`, before one keyed on `replayHorizon` does. -/
#guard
  let d : Oauth.ClientAssertion.Decoded :=
    ⟨none, ⟨"client-1", "client-1", ["https://as.example"], 100, "j", none, none⟩⟩
  match Oauth.ClientAssertion.validate Oauth.ClientAssertion.sampleExpected d 130 with
  | .ok c => decide (100 ≤ 130 ∧ 130 < c.replayHorizon)
  | .error _ => false

/-! T13 (RFC 7515 §4.1.9): `typ` names a media type. RFC 9068's own example
`at+JWT`, and every other case, is accepted now; the string comparison refused
it. An ID token's `JWT` is refused by both. -/
def typVerdict (typ : String) : Bool × Bool :=
  let c := accessClaims ",\"exp\":1700003600"
  ((Oauth.AccessToken.claimsOfJson (some typ) c >>= fun d => Oauth.AccessToken.validate rs d 1700000010).toBool,
   (Oauth.AccessToken.Legacy.claimsOfJson (some typ) c >>= fun d =>
     Oauth.AccessToken.Legacy.validateWith 0 Oauth.AccessToken.audienceContains rs d 1700000010).toBool)

#guard typVerdict "at+jwt" == (true, true)
#guard typVerdict "application/at+jwt" == (true, true)
#guard typVerdict "at+JWT" == (true, false)
#guard typVerdict "AT+JWT" == (true, false)
#guard typVerdict "Application/At+Jwt" == (true, false)
#guard typVerdict "JWT" == (false, false)
#guard typVerdict "x/at+jwt" == (false, false)
#guard typVerdict "at+jwt; v=1" == (false, false)

/-! The client assertion's `typ`, the same rule: `jwt` and
`Client-Authentication+JWT` are the accepted media types. -/
#guard Oauth.ClientAssertion.typAccepted "jwt" && Oauth.ClientAssertion.typAccepted "Client-Authentication+JWT"
  && Oauth.ClientAssertion.typAccepted "application/client-authentication+jwt"
  && !Oauth.ClientAssertion.typAccepted "at+jwt"

/-! The resource server's leeway is the deployment's: the same token 30 s past
`exp` is accepted under `ofRemote` (60 s), refused under no leeway. -/
#guard newVerdict (accessClaims ",\"exp\":1700000000") 1700000030
  && !((Oauth.AccessToken.claimsOfJson (some "at+jwt") (accessClaims ",\"exp\":1700000000") >>= fun d =>
      Oauth.AccessToken.validate { rs with leeway := .zero } d 1700000030).toBool)

/-! RFC 9701: the envelope's `iat`, read by formality-jose — a fractional `iat`
is read, where the old reader refused it. -/
def envelopeClaims (iat : String) : Jose.JsonValue :=
  (Jose.Json.parse ("{\"iss\":\"https://as.example\",\"aud\":\"rs\",\"iat\":" ++ iat ++
    ",\"token_introspection\":{\"active\":false}}")).getD .null

#guard (Oauth.Introspection.envelopeOfClaims (some "token-introspection+jwt") (envelopeClaims "1700000000.5")).toBool
  && !(Oauth.Introspection.Legacy.envelopeOfClaims (some "token-introspection+jwt") (envelopeClaims "1700000000.5")).toBool

end Oauth.TimeWindowExamples

/-! ## The time policy as a parameter; introspection on formality-jose; `typ` as a media type

(2026-11-10, agent-time-policy-param.) -/

#print axioms Oauth.TypHeader.is_of_legacy
#print axioms Oauth.AccessToken.typCaseSpec
#print axioms Oauth.AccessToken.typSpec
#print axioms Oauth.Introspection.admitWith_eq_legacy
#print axioms Oauth.Introspection.refines_legacy_envelope
#print axioms Oauth.Introspection.envelopeFutureSpec
#print axioms Oauth.Introspection.checkEnvelope_fresh
#print axioms Oauth.Introspection.checkEnvelope_notFuture
#print axioms Oauth.Introspection.IntrospectedAccess.fresh

/-! ## RFC 7662's two audiences cannot be swapped

The envelope's audience (`Oauth.Introspection.Envelope.aud`, RFC 9701 §5) names a client and is a `List ClientId`;
the token's (RFC 7662 §2.2) names resources. Each rule run on the other
audience is a type error now — pinned, so a refactor back to two
`List String`s fails here as well as in `Oauth.Introspection.recipientSpec`. -/

#print axioms Oauth.Introspection.checkEnvelope_addressedToUs
#print axioms Oauth.Introspection.recipientSpec
#print axioms Oauth.Introspection.introspectAudienceSpec

/--
error: failed to synthesize instance of type class
  Membership Oauth.ResourceIndicator (List Oauth.ClientId)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Oauth.Introspection.RsIdentity) (e : Oauth.Introspection.Envelope) : Prop :=
  r.expected.resource ∈ e.aud

/--
error: failed to synthesize instance of type class
  Membership Oauth.ClientId (List Oauth.Audience)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Oauth.Introspection.RsIdentity) (c : Oauth.Introspection.ActiveClaims Unit) : Prop :=
  r.client ∈ c.aud

/-! ## Protocol identifiers do not swap

Until this change the token's audience, issuer and subject, the resource
server's expected issuer and resource, and the authorization server's code
and client were `String`s, so every swap below compiled. Each is pinned in
both directions; a refactor back to `String` turns a pin's expected error
into silence and stops this file. The rule each swap broke:

* **the audience is a resource, not a client** (RFC 7662 §4, RFC 9068 §4,
  MCP's audience MUST) — `r.client.wire ∈ c.aud`
  compiled while `c.aud` was `List String`;
* **the account key is (issuer, subject)** (RFC 7519 §4.1.2, OIDC Core §2) —
  `Oauth.Principal`, whose `principalKeySpec` rejects the subject-only key;
* **the issuer is not an audience** (RFC 8707 §1: an AS naming itself in
  `aud` makes one token good at every resource server trusting it). -/

/--
error: failed to synthesize instance of type class
  Membership String (List Oauth.Audience)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (r : Oauth.Introspection.RsIdentity) (c : Oauth.Introspection.ActiveClaims Unit) : Prop :=
  r.client.wire ∈ c.aud

/--
error: failed to synthesize instance of type class
  Membership Oauth.ResourceIndicator (List Oauth.Audience)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (x : Oauth.AccessToken.Expected) (c : Oauth.AccessToken.AccessClaims) : Prop :=
  x.resource ∈ c.aud

/--
error: Application type mismatch: The argument
  c.clientId
has type
  Oauth.ClientId
but is expected to have type
  Oauth.Audience
in the application
  List.cons c.clientId
-/
#guard_msgs in
example (c : Oauth.AccessToken.AccessClaims) : Oauth.AccessToken.AccessClaims :=
  { c with aud := [c.clientId] }

/--
error: failed to synthesize instance of type class
  Membership Oauth.Issuer (List Oauth.Audience)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (x : Oauth.AccessToken.Expected) (c : Oauth.AccessToken.AccessClaims) : Prop :=
  x.issuer ∈ c.aud

/--
error: Application type mismatch: The argument
  c.sub
has type
  Oauth.Subject
but is expected to have type
  Oauth.Issuer
in the application
  Oauth.Principal.mk c.sub
-/
#guard_msgs in
example (c : Oauth.AccessToken.AccessClaims) : Oauth.Principal :=
  ⟨c.sub, c.iss⟩

/--
error: Type mismatch
  x.issuer
has type
  Oauth.Issuer
but is expected to have type
  Oauth.Subject
-/
#guard_msgs in
example (c : Oauth.Introspection.ActiveClaims Unit) (x : Oauth.AccessToken.Expected) : Prop :=
  c.sub = x.issuer

/--
error: Application type mismatch: The argument
  c.clientId
has type
  Oauth.ClientId
but is expected to have type
  Oauth.ResourceIndicator
in the application
  Oauth.AccessToken.Expected.ofRemote c.iss c.clientId
-/
#guard_msgs in
example (c : Oauth.AccessToken.AccessClaims) : Oauth.AccessToken.Expected :=
  .ofRemote c.iss c.clientId

#print axioms Oauth.Principal.principalKeySpec
#print axioms Oauth.Principal.eq_iff_wire
#print axioms Oauth.Audience.ofResource_injective
#print axioms Oauth.HttpsIdentifier.parse_toString
#print axioms Oauth.Issuer.toString_injective

/-! ### RFC 7519 §2 at the claims

`sub` is a `Jose.StringOrUri` by type; a peer's `sub`/`aud` is refused when it
contains `:` and is not a URI. Kernel-checked, no axioms beyond the standard
three. -/

#print axioms Oauth.colonNotUri_not_uri
#print axioms Oauth.Issuer.toClaim_value
#print axioms Oauth.Subject.ofWire?_isSome_iff
#print axioms Oauth.Subject.ofWire?_refuses_colon_not_uri
#print axioms Oauth.Subject.ofWire?_ofNoColon
#print axioms Oauth.Audience.ofWire?_isSome_iff
#print axioms Oauth.Audience.ofWire?_refuses_colon_not_uri
#print axioms Oauth.Audience.ofWire?_ofWire
#print axioms Oauth.AccessToken.audClaim_refuses_nonStringOrUri
#print axioms Oauth.AccessToken.subClaim_refuses_nonStringOrUri
#print axioms Oauth.AccessToken.audClaim_reads_colon_free
#print axioms Oauth.AccessToken.subClaim_reads_colon_free

/-! ## The token surface: the relation is sound, and
names are not compatibility. -/

#print axioms Oauth.TokenSurface.breaks_sound
#print axioms Oauth.TokenSurface.compatibleSpec
#print axioms Oauth.TokenSurface.offline_access_not_read

/-! ## RFC 8414 §4 / RFC 9728 §6 — the identifier is compared after its escapes are removed

(2026-11-11, agent-oauth-client-rows.) "Remove any JSON-applied escaping to
produce an array of Unicode code points", then compare code point to code
point. The readers compare the `String` `Jose.Json.parse` produced
(`Oauth.parseAsMetadata_issuerMember`, `Oauth.parseResourceMetadata_resourceMember`);
`Jose.Json.parse` is formality-rfc8259's `JsonValue.parse` (`Jose.Json.parse_eq`),
the member-list parser with spellings forgotten
(`Rfc8259.JsonValue.parse_eq_listJson`), and `ListJson.parse_denotes` says what every string it returns is: the
characters its token *denotes* (`Grammar.StringDenotes`, RFC 8259 §7 — every
escape removed, a surrogate pair one code point). So the comparison is on the
denotation, and these theorems say it in the body's own characters: an
accepted document **contains** an `"issuer"` member whose value token denotes
the expected issuer.

Here, in the plain census root, because formality-parse's denotation theorem
(`Rfc8259/ListJsonDenote.lean`) is a plain file and a module cannot import it
— `Jose/All.lean`'s grammar section is here for the same reason. -/

namespace Oauth.Metadata

open Rfc8259 (ListJson defaultMaxDepth)
open Rfc8259.Grammar (Text StringDenotes NameSeparator)

/-- **`name : value` is written in `body`**: a string token denoting `name`,
the name separator, and a string token denoting `value` — the escape-free
code points of RFC 8414 §4's step 1 — contiguous in the body's characters. -/
def StringMemberIn (body name value : String) : Prop :=
  ∃ k sep v, StringDenotes k name.toList ∧ NameSeparator sep ∧ StringDenotes v value.toList ∧
    (k ++ sep ++ v) <:+: body.toList

private theorem ofListJson_obj {w : ListJson} {f : List (String × Jose.JsonValue)}
    (h : ListJson.toValue w = .obj f) : ∃ ms, w = .obj ms ∧ f = ListJson.toValueMembers ms := by
  cases w <;> simp [ListJson.toValue] at h
  exact ⟨_, rfl, h.symm⟩

private theorem ofListJson_str {x : ListJson} {s : String}
    (h : ListJson.toValue x = .str s) : x = .str s := by
  cases x <;> simp [ListJson.toValue] at h
  rw [h]

private theorem lookup_ofMembers {name s : String} :
    ∀ {ms : List (String × ListJson)},
      Jose.JsonValue.lookup.go name (ListJson.toValueMembers ms) = some (.str s) → (name, ListJson.str s) ∈ ms
  | [], h => by simp [ListJson.toValueMembers, Jose.JsonValue.lookup.go] at h
  | (k, x) :: ms, h => by
    simp only [ListJson.toValueMembers, Jose.JsonValue.lookup.go] at h
    split at h
    · rename_i hk
      have : k = name := by simpa using hk
      subst this
      rw [ofListJson_str (Option.some.inj h)]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ofMembers h)

private theorem sepStarDen_mem {α : Type} {E : Text → α → Prop} {r : Text} {xs : List α}
    (hr : ListJson.SepStarDen E r xs) : ∀ x ∈ xs, ∃ u, E u x ∧ u <:+: r := by
  induction hr with
  | nil => intro x hx; simp at hx
  | @cons s w r x xs _ hw _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨w, hw, ⟨s, r, by simp⟩⟩
    · obtain ⟨u, hu, hi⟩ := ih y hy
      exact ⟨u, hu, hi.trans ⟨s ++ w, [], by simp⟩⟩

private theorem elemsDen_mem {α : Type} {E : Text → α → Prop} {es : Text} {xs : List α}
    (he : ListJson.ElemsDen E es xs) : ∀ x ∈ xs, ∃ u, E u x ∧ u <:+: es := by
  rcases he with ⟨-, rfl⟩ | ⟨v, x, r, xr, hv, hr, rfl, rfl⟩
  · intro x hx; simp at hx
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨v, hv, ⟨[], r, by simp⟩⟩
    · obtain ⟨u, hu, hi⟩ := sepStarDen_mem hr y hy
      exact ⟨u, hu, hi.trans ⟨v, [], by simp⟩⟩

private theorem den_str {d : Nat} {t : Text} {s : String} (h : ListJson.Den d t (.str s)) :
    StringDenotes t s.toList := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    simp only [ListJson.Den] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨s', h, hs⟩
    all_goals (cases h; try exact hs)

/-- **The core: a string member a reader looked up is written in the body.**
If `Jose.Json.parse` read `body` as an object whose member `name` (first
occurrence) is the string `s`, then `name : s` is written in `body` — as
tokens that denote `name` and `s`, whatever escapes they spell them with. -/
theorem lookup_str_written {body name s : String} {f : List (String × Jose.JsonValue)}
    (hb : Jose.Json.parse body = some (.obj f)) (hl : Lookup.ofFields f name = some (.str s)) :
    StringMemberIn body name s := by
  rw [Jose.Json.parse_eq, Rfc8259.JsonValue.parse_eq_listJson] at hb
  cases hw : ListJson.parse body with
  | error e => rw [hw] at hb; cases hb
  | ok w =>
    rw [hw] at hb
    simp only [Except.map, Except.toOption, Option.some.injEq] at hb
    obtain ⟨ms, rfl, rfl⟩ := ofListJson_obj hb
    have hmem := lookup_ofMembers hl
    obtain ⟨w₁, v, w₂, -, hv, -, hbody⟩ := ListJson.parse_denotes hw
    rw [show defaultMaxDepth = 511 + 1 from rfl, ListJson.Den] at hv
    rcases hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨ms', h, hc⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩ | ⟨_, h, -⟩
    all_goals try cases h
    obtain ⟨b, es, e, -, -, hes, rfl⟩ := hc
    obtain ⟨u, ⟨k, sep, t, hk, hsep, ht, rfl⟩, hi⟩ := elemsDen_mem hes _ hmem
    refine ⟨k, sep, t, hk, hsep, den_str ht, ?_⟩
    rw [hbody]
    exact hi.trans (⟨b, e, rfl⟩ : es <:+: b ++ es ++ e) |>.trans ⟨w₁, w₂, rfl⟩

end Oauth.Metadata

namespace Oauth

open Metadata (StringMemberIn)

/-- **RFC 8414 §4, as a theorem**: every document `parseAsMetadata` accepts
for `expected` has an `"issuer"` member written in it whose value token
*denotes* `expected` — its escapes removed (`https:\/\/as.example` denotes
`https://as.example`), compared code point by code point. -/
theorem parseAsMetadata_issuer_denotes {expected : Issuer} {body : String} {md : AsMetadata}
    (h : parseAsMetadata expected body = .ok md) : StringMemberIn body "issuer" expected.toString := by
  obtain ⟨f, hb, hl⟩ := parseAsMetadata_issuerMember h
  exact Metadata.lookup_str_written hb hl

/-- **RFC 9728 §6, as a theorem**: likewise the `"resource"` member. -/
theorem parseResourceMetadata_resource_denotes {expected : ResourceIndicator} {body : String}
    {md : ResourceMetadata}
    (h : parseResourceMetadata expected body = .ok md) :
    StringMemberIn body "resource" expected.toString := by
  obtain ⟨f, hb, hl⟩ := parseResourceMetadata_resourceMember h
  exact Metadata.lookup_str_written hb hl

/-! ### With teeth: the comparator over the raw spelling

The plausible wrong reader compares the identifier *as spelled*: it finds
`"issuer":"` in the body and compares what follows up to the next `"` — a
regex or substring check in front of the parser, or a lazy JSON reader that
keeps strings as written. Its real failure is the refusal: PHP's `json_encode`
writes every `/` as `\/` unless told not to, so a conforming server's document
says `"issuer":"https:\/\/as.example"`, and the raw comparator refuses a
document that names exactly the issuer it was fetched for.

The Spec's `rejects` shows the two documents are *one value* to the real
reader by `kernel_decide` on `Jose.Json.parse`: equality of `Jose.JsonValue`
is the value type's own instance (formality-rfc8259's `decEq`, `@[expose]`d so
the kernel reduces it; pinned in `Jose.Json.parse_escaped_slash_eq` and
`parse_distinct_numbers_ne`, and here in `parse_plainAsDocument_eq_escaped`).
This file carried its own `jeq`/`jeqs`/`jeqm` and `jeq_sound` for that until
2026-11-23 — deleted, because one value type has one equality. -/

namespace Metadata

/-- `name`'s value as spelled after the first `"name":"` in the text, up to
the next `"`: no JSON reading at all. -/
def spelledMember? (name : String) : List Char → Option String
  | [] => none
  | c :: cs =>
    let pat := ("\"" ++ name ++ "\":\"").toList
    if pat.isPrefixOf (c :: cs) then some (String.ofList (((c :: cs).drop pat.length).takeWhile (· ≠ '"')))
    else spelledMember? name cs

end Metadata

/-- The comparator over the raw spelling, in front of the real reader. -/
def spelledIssuerReader (expected : Issuer) (body : String) : Except MetadataError AsMetadata :=
  match Metadata.spelledMember? "issuer" body.toList with
  | some raw => if raw = expected.toString then parseAsMetadata expected body
    else .error (.identifierMismatch ⟨expected.toString, raw⟩)
  | none => .error (.missingField "issuer")

/-- A conforming document for `https://as.example`, its issuer spelled plainly. -/
def plainAsDocument : String :=
  "{\"issuer\":\"https://as.example\",\"authorization_endpoint\":\"https://as.example/authorize\"," ++
  "\"token_endpoint\":\"https://as.example/token\",\"response_types_supported\":[\"code\"],\"code_challenge_methods_supported\":[\"S256\"]}"

/-- The same document as `json_encode` writes it: every `/` in the issuer escaped. -/
def escapedAsDocument : String :=
  "{\"issuer\":\"https:\\/\\/as.example\",\"authorization_endpoint\":\"https://as.example/authorize\"," ++
  "\"token_endpoint\":\"https://as.example/token\",\"response_types_supported\":[\"code\"],\"code_challenge_methods_supported\":[\"S256\"]}"

/-- **Two spellings of one document are one value**: `\/` denotes `/` (RFC 8259
§7), so the `json_encode` spelling parses to the plain one. Decided by the
kernel through `Jose.JsonValue`'s own `DecidableEq` — there is no second
equality in this package to decide it with. -/
theorem parse_plainAsDocument_eq_escaped :
    Jose.Json.parse plainAsDocument = Jose.Json.parse escapedAsDocument := by
  kernel_decide

/-- **The escaped document is accepted** for the issuer it names. -/
theorem escapedAsDocument_accepted :
    (parseAsMetadata (.ofLiteral "https://as.example") escapedAsDocument).toBool = true := by
  kernel_decide

/-- **RFC 8414 §4, with teeth.** The rule: the verdict depends on the body only
through what it denotes (`Jose.Json.parse`), and an accepted document's
`issuer` token denotes the expected issuer (`parseAsMetadata_issuer_denotes`).
The counter, comparing the spelling, accepts `plainAsDocument` and refuses
`escapedAsDocument` — two spellings of one value. -/
def unescapeFirstSpec : Formality.Spec (Issuer → String → Except MetadataError AsMetadata) where
  prop r := (∀ e s s', Jose.Json.parse s = Jose.Json.parse s' → r e s = r e s') ∧
    (∀ e s md, r e s = .ok md → StringMemberIn s "issuer" e.toString)
  impl := parseAsMetadata
  satisfies := ⟨fun _ _ _ h => parseAsMetadata_congr h, fun _ _ _ h => parseAsMetadata_issuer_denotes h⟩
  counter := spelledIssuerReader
  rejects := by
    intro ⟨h, _⟩
    have hsame := h (.ofLiteral "https://as.example") _ _ parse_plainAsDocument_eq_escaped
    have h1 : (spelledIssuerReader (.ofLiteral "https://as.example") plainAsDocument).toBool = true := by
      kernel_decide
    have h2 : (spelledIssuerReader (.ofLiteral "https://as.example") escapedAsDocument).toBool = false := by
      kernel_decide
    rw [hsame, h2] at h1
    cases h1

/-- The comparator over the raw spelling, for a protected resource's document. -/
def spelledResourceReader (expected : ResourceIndicator) (body : String) :
    Except MetadataError ResourceMetadata :=
  match Metadata.spelledMember? "resource" body.toList with
  | some raw => if raw = expected.toString then parseResourceMetadata expected body
    else .error (.identifierMismatch ⟨expected.toString, raw⟩)
  | none => .error (.missingField "resource")

/-- A conforming RFC 9728 document, its resource spelled plainly… -/
def plainResourceDocument : String :=
  "{\"resource\":\"https://rs.example/mcp\",\"authorization_servers\":[\"https://as.example\"]}"

/-- …and with every `/` of the resource escaped. -/
def escapedResourceDocument : String :=
  "{\"resource\":\"https:\\/\\/rs.example\\/mcp\",\"authorization_servers\":[\"https://as.example\"]}"

/-- **Two spellings of one RFC 9728 document are one value**, as
`parse_plainAsDocument_eq_escaped` — with the escapes on both `/` and a `/` in
the path, so the walk sees an array member beside the string. -/
theorem parse_plainResourceDocument_eq_escaped :
    Jose.Json.parse plainResourceDocument = Jose.Json.parse escapedResourceDocument := by
  kernel_decide

theorem escapedResourceDocument_accepted :
    (parseResourceMetadata (.ofLiteral "https://rs.example/mcp") escapedResourceDocument).toBool = true := by
  kernel_decide

/-- **RFC 9728 §6, with teeth**: as `unescapeFirstSpec`, for `resource`. -/
def resourceUnescapeFirstSpec :
    Formality.Spec (ResourceIndicator → String → Except MetadataError ResourceMetadata) where
  prop r := (∀ e s s', Jose.Json.parse s = Jose.Json.parse s' → r e s = r e s') ∧
    (∀ e s md, r e s = .ok md → StringMemberIn s "resource" e.toString)
  impl := parseResourceMetadata
  satisfies := ⟨fun _ _ _ h => parseResourceMetadata_congr h,
    fun _ _ _ h => parseResourceMetadata_resource_denotes h⟩
  counter := spelledResourceReader
  rejects := by
    intro ⟨h, _⟩
    have hsame := h (.ofLiteral "https://rs.example/mcp") _ _ parse_plainResourceDocument_eq_escaped
    have h1 : (spelledResourceReader (.ofLiteral "https://rs.example/mcp")
      plainResourceDocument).toBool = true := by
      kernel_decide
    have h2 : (spelledResourceReader (.ofLiteral "https://rs.example/mcp")
      escapedResourceDocument).toBool = false := by
      kernel_decide
    rw [hsame, h2] at h1
    cases h1

end Oauth

#print axioms Oauth.parseAsMetadata_issuer_denotes
#print axioms Oauth.parseResourceMetadata_resource_denotes
#print axioms Oauth.unescapeFirstSpec
#print axioms Oauth.resourceUnescapeFirstSpec
#print axioms Oauth.queryRetainedSpec
#print axioms Oauth.credentialsNotInUriSpec
#print axioms Oauth.targetSpec
#print axioms Oauth.TokenHttpRequest.target_query_some
#print axioms Oauth.parseEndpoint?_path

/-! ## RFC 9068 §4: keys published by one issuer do not verify another's tokens

`VerifiedAccess.verifyPublished x k` takes `k : AsKeys x.issuer` — the keys'
index is the issuer the resource server expects. This is the refusal that
says so: a set published by `https://other.example` handed to a resource
server expecting `https://as.example` does not elaborate. Mutation O20
(`tool/mutations.sh`) relaxes the index, and this block stops the build. -/

namespace Oauth.AsKeysPin
/-- The issuers and resource the pin below is stated at. -/
def asIssuer : Oauth.Issuer := .ofLiteral "https://as.example"
def otherIssuer : Oauth.Issuer := .ofLiteral "https://other.example"
def resource : Oauth.ResourceIndicator := .ofLiteral "https://rs.example"
end Oauth.AsKeysPin

#print axioms Oauth.AccessToken.asKeysSpec
#print axioms Oauth.AccessToken.VerifiedAccess.published_issuer

/-! ## CIMD: the identifier on RFC 3986, private keys refused whatever the method (2026-11-11)

`ClientIdUrl` refines `HttpsIdentifier` (CIMD-MATRIX F1, M1); `prohibited`
looks for private key material on every branch (F2, M5). The F1 regression
is decided by kernel reduction of the RFC 3986 parser (`kernel_decide`: no
`Lean.ofReduceBool`, no compiled code trusted); its axioms are the three
standard ones the parser's definitions use. -/

/-- info: 'Oauth.Cimd.clientIdUrl_backslash_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Oauth.Cimd.clientIdUrl_backslash_refused
#print axioms Oauth.Cimd.ClientIdUrl.parse_identifier
#print axioms Oauth.Cimd.ClientIdUrl.parse_url
#print axioms Oauth.Cimd.ClientIdUrl.url_startsWith
#print axioms Oauth.Cimd.ClientIdUrl.no_dot_segments
#print axioms Oauth.Cimd.validate_privateKey_refused

/-! ## The emitters moved off `Lean.Json`; the bytes did not change

`Oauth.LeanJsonBytes` keeps each old `Json.mkObj` emitter verbatim and proves
the Lean-free one prints the same string, for every input. Pinned with
`#guard_msgs`: a `sorry` (or `Lean.ofReduceBool`) here would change the
list. `kernel_decide` compares member names by kernel reduction. -/

/-- info: 'Oauth.LeanJsonBytes.AccessToken.printD_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.AccessToken.printD_claims
/-- info: 'Oauth.LeanJsonBytes.AccessToken.printD_mintHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.AccessToken.printD_mintHeader
/-- info: 'Oauth.LeanJsonBytes.Introspection.printsAs_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.Introspection.printsAs_response
/-- info: 'Oauth.LeanJsonBytes.Introspection.printsAs_jwtClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.Introspection.printsAs_jwtClaims
/-- info: 'Oauth.LeanJsonBytes.Introspection.printD_jwtHeader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.Introspection.printD_jwtHeader
/-- info: 'Oauth.LeanJsonBytes.Cimd.render_eq_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.Cimd.render_eq_legacy
/-- info: 'Oauth.LeanJsonBytes.AsMetadata.render_eq_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.AsMetadata.render_eq_legacy
/-- info: 'Oauth.LeanJsonBytes.AsMetadata.served_eq_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.AsMetadata.served_eq_legacy
/-- info: 'Oauth.LeanJsonBytes.ResourceMetadata.render_eq_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.ResourceMetadata.render_eq_legacy
/-- info: 'Oauth.LeanJsonBytes.ResourceMetadata.served_eq_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.LeanJsonBytes.ResourceMetadata.served_eq_legacy

/-! ## DPoP (RFC 9449): `VerifiedDPoP`'s mint set, the refused forgery, the axioms

`#mints` sees what this file imports — the whole package. The only
declaration that builds a `VerifiedDPoP` is `Oauth.DPoP.verifyBy` (the native
`Oauth.DPoP.verify` is `verifyBy Jose.opensslCheck`, in the host package); a
`by constructor` forgery or an `extends` anywhere adds a line and fails the
build. The forgery below arrives at the `certified` obligation for a proof
nobody checked. The theorems rest on Lean's three axioms only: a signature's
verdict enters as a *value* the check computed, never as an assumption the
theorems make. -/

/--
info: mints of Oauth.DPoP.VerifiedDPoP (constructor private to Oauth.Rfc.Rfc9449):
  Oauth.DPoP.verifyBy
-/
#guard_msgs in
#mints Oauth.DPoP.VerifiedDPoP

/--
error: unsolved goals
case certified
p : Oauth.DPoP.Policy
r : Oauth.DPoP.Request
proof : String
now : Nat
log : Oauth.DPoP.ReplayLog
k : Jose.VerificationKey
c : Oauth.DPoP.ProofClaims
⊢ Oauth.DPoP.verifyProofSpec p r now log proof = Except.ok (k, c, log)
-/
#guard_msgs in
example (p : Oauth.DPoP.Policy) (r : Oauth.DPoP.Request) (proof : String) (now : Nat)
    (log : Oauth.DPoP.ReplayLog) (k : Jose.VerificationKey) (c : Oauth.DPoP.ProofClaims) :
    Oauth.DPoP.VerifiedDPoP p r := by
  constructor
  case proof => exact proof
  case checkedAt => exact now
  case before => exact log
  case key => exact k
  case claims => exact c
  case after => exact log

/-- info: 'Oauth.DPoP.verifyProof_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.verifyProof_ok_iff
/-- info: 'Oauth.DPoP.checkClaims_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.checkClaims_ok_iff
/-! ## A host cannot lie about a signature (the Verdict carries the proof)

`Jose.SigCheck` answers a `SigVerdict`: a `Bool` together with the proof that
it is `VerificationKey.verify`'s. So the host that answers `true` without
asking its primitive — the shape a `Bool`-returning evaluator would have — has
no inhabitant. The same plant is J47 in formality-jose's `tool/mutations.sh`.

The `⟨true, rfl⟩` below is the shortest spelling of that lie; the error is the
obligation it owes. -/

/--
error: Application type mismatch: The argument
  rfl
has type
  ?m.7 = ?m.7
but is expected to have type
  true = x✝².verify x✝¹ x✝
in the application
  ⟨true, ⋯⟩
-/
#guard_msgs in
example : Jose.SigCheck Id := fun _ _ _ => ⟨true, rfl⟩

/-- info: 'Oauth.DPoP.VerifiedDPoP.passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.passed
/-! `signed`, `jwk_public`, `DPoPAccess.verify_eq`/`ath` and
`VerifiedAccess.verifyBearer_eq` name OpenSSL's two VERIFIER axioms since
formality-crypto specifies the verifiers: `Jose.VerificationKey.verify` is the
standards' specification now, not OpenSSL, and these statements are about
paths that evaluate it natively (`verifyWithHeaderJwk`, `Jose.verify`), whose
link to the specification is `rs256Verify_standard`/`es256Verify_standard`. They
always rested on OpenSSL's verifier being right; `#print axioms` now says so.
The certificate cores (`Rfc9068.Core`, `Rfc7662.Core`) are unaffected. -/

/-- info: 'Oauth.DPoP.VerifiedDPoP.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.signed
/-- info: 'Oauth.DPoP.VerifiedDPoP.jwk_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.jwk_public
/-- info: 'Oauth.DPoP.VerifiedDPoP.htu_no_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.htu_no_query
/-- info: 'Oauth.DPoP.VerifiedDPoP.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.replay
/-- info: 'Oauth.DPoP.VerifiedDPoP.replay_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.VerifiedDPoP.replay_of_mem
/-- info: 'Oauth.DPoP.checkClaims_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.checkClaims_replay
/-- info: 'Oauth.DPoP.Specs.typSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Specs.typSpec
/-- info: 'Oauth.DPoP.Specs.htuQuerySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Specs.htuQuerySpec
/-- info: 'Oauth.DPoP.Specs.athSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Specs.athSpec
/-- info: 'Oauth.DPoP.Specs.replaySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Specs.replaySpec

/-! ## DPoP at the resource server (RFC 9449 §6, §7): `DPoPAccess`'s mint set, the refused forgery, the axioms

`DPoPAccess`'s constructor is public; the discipline is its fields, and
`ofVerified` is the mint every host shares (a native server after `Jose.verify`,
a Worker after the crypto effect). A `by constructor` forgery arrives at the
§7.1 obligations for a pair nobody checked together. -/

/--
info: mints of Oauth.DPoP.DPoPAccess (constructor PUBLIC: any module may apply it, so this list is not a closed set):
  Oauth.DPoP.DPoPAccess.ofVerified
-/
#guard_msgs in
#mints Oauth.DPoP.DPoPAccess

/--
error: unsolved goals
case presented
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
r : Oauth.DPoP.Request
a : Oauth.AccessToken.VerifiedAccess jwks x
d : Oauth.DPoP.VerifiedDPoP p r
⊢ ∃ vj, Oauth.AccessToken.accessOf x vj a.verifiedAt = Except.ok a.claims ∧ r.ath = some (Oauth.DPoP.athOf vj.token)

case sameInstant
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
r : Oauth.DPoP.Request
a : Oauth.AccessToken.VerifiedAccess jwks x
d : Oauth.DPoP.VerifiedDPoP p r
⊢ d.checkedAt = a.verifiedAt

case bound
inst✝ : Crypto.Sha256.Backend
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
p : Oauth.DPoP.Policy
r : Oauth.DPoP.Request
a : Oauth.AccessToken.VerifiedAccess jwks x
d : Oauth.DPoP.VerifiedDPoP p r
⊢ a.claims.cnf = some d.jkt
-/
#guard_msgs in
example [Crypto.Sha256.Backend] (jwks : Jose.JwkSet) (x : Oauth.AccessToken.Expected) (p : Oauth.DPoP.Policy) (r : Oauth.DPoP.Request)
    (a : Oauth.AccessToken.VerifiedAccess jwks x) (d : Oauth.DPoP.VerifiedDPoP p r) :
    Oauth.DPoP.DPoPAccess jwks x p := by
  constructor
  case access => exact a
  case request => exact r
  case proof => exact d

/-- info: 'Oauth.DPoP.DPoPAccess.ath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.DPoPAccess.ath

/-- info: 'Oauth.DPoP.ResourceSpecs.downgradeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.ResourceSpecs.downgradeSpec
/-- info: 'Oauth.DPoP.ResourceSpecs.keyBindingSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.ResourceSpecs.keyBindingSpec
/-- info: 'Oauth.DPoP.ResourceSpecs.athBindingSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.ResourceSpecs.athBindingSpec
/-- info: 'Oauth.AccessToken.cnfClaim_toJsonWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AccessToken.cnfClaim_toJsonWith
/-- info: 'Oauth.Cnf.write_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.Cnf.write_read
/-- info: 'Oauth.Introspection.Response.toJson_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.Introspection.Response.toJson_bound

/-! ## The sender-constraint interface: the generic rules' Specs,
and DPoP's behaviour kept, for every input (`Oauth.DPoP.Legacy`) -/
/-- info: 'Oauth.SenderConstraint.Specs.downgradeSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.SenderConstraint.Specs.downgradeSpec
/-- info: 'Oauth.SenderConstraint.Specs.keyBindingSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.SenderConstraint.Specs.keyBindingSpec
/-- info: 'Oauth.SenderConstraint.matchBinding_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms Oauth.SenderConstraint.matchBinding_map
/-- info: 'Oauth.Cnf.Method.write_read' depends on axioms: [propext] -/
#guard_msgs in #print axioms Oauth.Cnf.Method.write_read
/-- info: 'Oauth.DPoP.ResourceSpecs.keyBindingSpecGeneric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.ResourceSpecs.keyBindingSpecGeneric
/-- info: 'Oauth.DPoP.Legacy.bearerWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.bearerWith_eq
/-- info: 'Oauth.DPoP.Legacy.boundWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.boundWith_eq
/-- info: 'Oauth.DPoP.Legacy.cnfRead_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.cnfRead_eq
/-- info: 'Oauth.DPoP.Legacy.tokenTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.tokenTypeOf_eq

/-! ## OAuth links no `Lean` at run time, and its `Lean.Json` proofs are off
every wire

The last run-time `Lean*` import was `Oauth.TokenSurface`'s `Lean.Data.Json`
(the token surface's files); it carries `#lean_free_at_runtime` now.

**Two run-time roots, not one.** `Oauth` is what a service imports.
`Oauth.TokenSurface.Gate` is the gate executable's `main`, kept out of the
umbrella so a service does not pull the suite harness in — a
walk from `Oauth` alone does not see it, and the section below walked only
`Oauth` until 2026-11-19. Every module reachable from neither root is a proof
or an audit, not code that runs. The binary half of the same fact is the
manifest's `slim` declaration for `authtest` and `oauth-token-surface`,
judged from the linked symbols by the workspace's slim check.

**`Oauth.LeanJsonBytes` is proof, not code.** It keeps the old `Json.mkObj`
emitters verbatim and proves the Lean-free printer writes the same bytes. Its
theorems are *about* `Lean.Json` — the left side of each is a `Lean.Json`
value — so restating them over `JsonValue` alone would have nothing to compare:
the equality of the two printers IS the statement. It is imported by this file
and by two downstream proof modules (`OauthAs.AccessTokenLegacy`,
`AuthzExample.LeanJsonBytes`); the walks below say that no run-time root
reaches it. -/

/-- info: run-time import closure of Oauth clear of [Oauth.LeanJsonBytes] -/
#guard_msgs in
#forbid_runtime_imports from Oauth : Oauth.LeanJsonBytes

/-- info: run-time import closure of Oauth.TokenSurface.Gate clear of [Oauth.LeanJsonBytes] -/
#guard_msgs in
#forbid_runtime_imports from Oauth.TokenSurface.Gate : Oauth.LeanJsonBytes

/-- info: run-time import closure of Oauth clear of [Lean, Lake] -/
#guard_msgs in
#forbid_runtime_imports from Oauth : Lean Lake

/-- info: run-time import closure of Oauth.TokenSurface.Gate clear of [Lean, Lake] -/
#guard_msgs in
#forbid_runtime_imports from Oauth.TokenSurface.Gate : Lean Lake

/-! ## The generic certificate: `ConstrainedAccess`'s mint set, the refused forgery, the axioms

`ConstrainedAccess`'s constructor is private to `Oauth.SenderConstraint`; its
one mint is `ConstrainedAccess.ofJwt` (the generic decision over the two
checks). A native host (`Oauth.DPoP.constrainedVerify`) reaches it through
`ofJwt` and a `cast` along its check's equation, so it adds no line here. A
`by constructor` forgery arrives at SC-5's and SC-3's obligations for a
token and evidence nobody checked together. -/

/--
info: mints of Oauth.SenderConstraint.ConstrainedAccess (constructor private to Oauth.SenderConstraint):
  Oauth.SenderConstraint.ConstrainedAccess.ofJwt
-/
#guard_msgs in
#mints Oauth.SenderConstraint.ConstrainedAccess

/--
error: unsolved goals
case checked
C : Oauth.SenderConstraint
spec : C.Check
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
a : Oauth.AccessToken.VerifiedAccessOf C.method jwks x
v : C.View
st : C.State
b : C.Binding
⊢ ∃ vj ev,
    Oauth.AccessToken.accessOfWith C.method x vj a.verifiedAt = Except.ok a.claims ∧
      spec v vj.token a.verifiedAt st ev = Except.ok (b, st)

case bound
C : Oauth.SenderConstraint
spec : C.Check
jwks : Jose.JwkSet
x : Oauth.AccessToken.Expected
a : Oauth.AccessToken.VerifiedAccessOf C.method jwks x
v : C.View
st : C.State
b : C.Binding
⊢ a.claims.cnf = some b
-/
#guard_msgs in
example (C : Oauth.SenderConstraint) (spec : C.Check) (jwks : Jose.JwkSet) (x : Oauth.AccessToken.Expected)
    (a : Oauth.AccessToken.VerifiedAccessOf C.method jwks x) (v : C.View) (st : C.State) (b : C.Binding) :
    Oauth.SenderConstraint.ConstrainedAccess C spec jwks x := by
  constructor
  case access => exact a
  case view => exact v
  case before => exact st
  case binding => exact b
  case after => exact st

/-- info: 'Oauth.SenderConstraint.ConstrainedAccess.ofJwt_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.SenderConstraint.ConstrainedAccess.ofJwt_map
/-- info: 'Oauth.SenderConstraint.ConstrainedAccess.key_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.SenderConstraint.ConstrainedAccess.key_binding
/-- info: 'Oauth.DPoP.Legacy.claimsOfJson_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.claimsOfJson_eq
/-- info: 'Oauth.DPoP.Legacy.accessOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.DPoP.Legacy.accessOf_eq
/-- info: 'Oauth.AccessToken.VerifiedAccessOf.audience' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AccessToken.VerifiedAccessOf.audience

/-! ## The OAuth farm's findings M1, M2, T1–T3, closed (2026-11-21)

Found by a differential comparison against authlib. M1/M2: the metadata
reader's URLs are identifiers (`Oauth.endpointsSpec`, counter the `String`
reader). T3: a non-string `error` is not a success (`TokenResponse.errorSpec`).
T1/T2: an OPTIONAL member is absent only when it is not there
(`TokenResponse.absentSpec`). The counters are the readers these replaced;
the decisions are kernel reductions (`kernel_decide`) and the axioms the
three standard ones. -/

/-- info: 'Oauth.endpointsSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.endpointsSpec
/-- info: 'Oauth.parseAsMetadata_endpoints_https' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseAsMetadata_endpoints_https
/-- info: 'Oauth.parseAsMetadata_issuer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseAsMetadata_issuer
/-- info: 'Oauth.TokenResponse.errorSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.TokenResponse.errorSpec
/-- info: 'Oauth.TokenResponse.absentSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.TokenResponse.absentSpec
/-- info: 'Oauth.TokenResponse.ofLookup_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.TokenResponse.ofLookup_members

/-! ## Refusing a server that offers no grant this client uses

RFC 8414 §2's `grant_types_supported`, after §2's default, must name at least
one grant of `Oauth.clientGrantTypes` — today the authorization code grant and
the refresh token. `parseAsMetadata_supportedGrant` is that property of every
accepted document; `grantOfferSpec`'s counter is "accept any metadata"; and
`onlyImplicit_refused` / `onlyClientCredentials_notYetSupported` are the two
cases, kept apart because they are not the same claim: `implicit` is not used
(RFC 9700 §2.1.2), `client_credentials` is not supported **yet**, never forbidden.

The message itself is pinned below by the evaluator (`#guard`), not the
kernel: `MetadataError.describe` builds it with `joinNames`, a structural
printer chosen because `String.intercalate`'s nested recursion is not one the
kernel reduces. The supported list it writes is `Oauth.clientGrantTypesText`,
whose value is the theorem `clientGrantTypesText_eq`. -/

/-- info: 'Oauth.parseAsMetadata_supportedGrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseAsMetadata_supportedGrant
/-- info: 'Oauth.grantOfferSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.grantOfferSpec
/-- info: 'Oauth.implicit_notSupported' depends on axioms: [propext] -/
#guard_msgs in #print axioms Oauth.implicit_notSupported
#guard (Oauth.MetadataError.noSupportedGrant ["implicit"]).describe ==
  "the authorization server offers no grant this client supports \
    (supported: authorization_code, refresh_token; offered: implicit)"

/-! ## A metadata document that names a member twice is refused

The rule's two directions, its refinement of the first-wins reader, and the two
`Spec`s (`asReaderDuplicateSpec` for RFC 8414, `resourceReaderDuplicateSpec`
for RFC 9728), on the same axioms as the readers they are stated of: nothing
here rests on an FFI, an `opaque`, or a `sorry`. `MetadataReader` is where the
one detector and the one gate live; `asReaderDuplicateSpec`'s counter is the
reader this replaced. -/

/-- info: 'Oauth.parseAsMetadata_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseAsMetadata_repeated
/-- info: 'Oauth.parseAsMetadata_noRepeatedMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseAsMetadata_noRepeatedMember
/-- info: 'Oauth.AsMetadata.parseObject_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AsMetadata.parseObject_iff
/-- info: 'Oauth.asReaderDuplicateSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.asReaderDuplicateSpec
/-- info: 'Oauth.parseResourceMetadata_repeated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.parseResourceMetadata_repeated
/-- info: 'Oauth.resourceReaderDuplicateSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.resourceReaderDuplicateSpec

/-! ## An authorization endpoint's query, retained

RFC 6749 §3.1: an endpoint "MAY include" a query, "which MUST be retained when
adding additional query parameters"; a fragment is a MUST NOT; and no
parameter may be included twice. Until today a query was refused outright.
`readerSpec`'s counter is that reader (it refuses the Azure AD B2C shape);
`collisionSpec`'s accepts any query (it lets `client%5Fid` through);
`retainSpec`'s builder drops the endpoint's query. The witnesses are decided by
kernel reduction (`kernel_decide`), the axioms the three standard ones. -/

/-- info: 'Oauth.AuthorizationEndpoint.readerSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationEndpoint.readerSpec
/-- info: 'Oauth.AuthorizationEndpoint.collisionSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationEndpoint.collisionSpec
/-- info: 'Oauth.AuthorizationRequest.retainSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationRequest.retainSpec
/-- info: 'Oauth.AuthorizationRequest.nodup_url_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationRequest.nodup_url_iff
/-- info: 'Oauth.PendingAuthorization.nodup_url_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.PendingAuthorization.nodup_url_iff
/-- info: 'Oauth.AuthorizationEndpoint.parse_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationEndpoint.parse_ok_iff

/-! ## The authorization endpoint utilises TLS (OIDC Core §3.1.2, 2026-11-22)

The endpoint holds an `Oauth.HttpsIdentifier`, so `https` or loopback `http` is
the type's; `endpointSpec` states the reader's half with the acceptor that was
in force while the endpoint was a `String` as its counter, and
`plainHttp_refused` is the kernel-decided witness (mutation O54 restores the
hole at `parse`; O53 is the placement rule one layer down). -/

/-- info: 'Oauth.AuthorizationEndpoint.endpointSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationEndpoint.endpointSpec
/-- info: 'Oauth.AuthorizationEndpoint.id_place' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.AuthorizationEndpoint.id_place
/-- info: 'Oauth.HttpsIdentifier.toString_noHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Oauth.HttpsIdentifier.toString_noHash
