-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

import HttpClient
import HttpClient.Live
import HttpClient.Registration
import HttpClient.Live.Http1
import HttpClient.Live.Confidential
import HttpClient.Live.Bearer
import HttpClient.Live.Peer
import HttpClient.Live.Fetch
import Mints
import ImportGuard

/-!
# `HttpClient.Audit` — the axiom footprint of the headline results, pinned

Plain, not a `module`: `#print axioms` inside a module reads only the exported
summary. Every result below rests on the kernel's own axioms
(`propext`, `Quot.sound`, `Classical.choice`) and nothing else — in particular
**not** on `Tls.opensslVerifiesPeer`, formality-tls's stated assumption about
OpenSSL, and not on `sorryAx`. The policy is proved about what this client
*decides*; what the network does is the live connector's, and is tested
(`test/HttpClientTest.lean`), not proved.

A new axiom in any of these — an `opensslVerifiesPeer` reached through a
refactor, a `sorry` — changes a message below, and the build fails.
-/

/-- info: 'HttpClient.Endpoint.peer_https' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.peer_https

/-- info: 'HttpClient.Endpoint.port_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.port_admitted

/-- info: 'HttpClient.Endpoint.parse_url' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_url

/-- info: 'HttpClient.Endpoint.components_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.components_valid

/-- info: 'HttpClient.Declared.op_decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Declared.op_decode_encode

/-- info: 'HttpClient.Declared.reply_ofOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Declared.reply_ofOutcome

/-- info: 'HttpClient.Declared.decoderSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Declared.decoderSpec

/-- info: 'HttpClient.Endpoint.http_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.http_loopback

/-- info: 'HttpClient.Endpoint.dialPlan_peer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.dialPlan_peer

/-- info: 'HttpClient.Endpoint.parse_fragment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_fragment

/-- info: 'HttpClient.Endpoint.example_peer_loopback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.example_peer_loopback

/-- info: 'HttpClient.Endpoint.parse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_sound

/-- info: 'HttpClient.Endpoint.parse_emptyHost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_emptyHost

/-- info: 'HttpClient.Endpoint.parse_userinfo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_userinfo

/-- info: 'HttpClient.Endpoint.host_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.host_ne_empty

/-- info: 'HttpClient.Endpoint.host_no_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.host_no_at

/-- info: 'HttpClient.Endpoint.dialPlan_https' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.dialPlan_https

/-- info: 'HttpClient.audienceSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.audienceSpec

/-! **The bearer a server presents is one it minted** (MCP authorization,
§access-token-privilege-restriction) — on the standard axioms, like the rest. -/

/-- info: 'HttpClient.noPassthroughSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.noPassthroughSpec

/-- info: 'HttpClient.spendMinted_minted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms HttpClient.spendMinted_minted

/-- info: 'HttpClient.Credential.forUpstream_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Credential.forUpstream_renders

/-- info: 'HttpClient.redirectSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.redirectSpec

/-- info: 'HttpClient.Draft.render_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Draft.render_wire

/-- info: 'HttpClient.Draft.toHttp_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Draft.toHttp_independent

/-- info: 'HttpClient.limitsSpec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.limitsSpec

/-- info: 'HttpClient.exchangeSpec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms HttpClient.exchangeSpec

/-- info: 'HttpClient.exchange_trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms HttpClient.exchange_trace

/-- info: 'HttpClient.reads_after_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms HttpClient.reads_after_write

/-- info: 'HttpClient.interp_record' depends on axioms: [propext] -/
#guard_msgs in
#print axioms HttpClient.interp_record

/-- info: 'HttpClient.retrySpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.retrySpec

/-- info: 'HttpClient.send_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.send_calls

/-- info: 'HttpClient.ofDialer_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.ofDialer_program

/-- info: 'HttpClient.scriptedReceived_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.scriptedReceived_eq

/-- info: 'HttpClient.Live.live_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Live.live_eq

/-! ## Outbound HTTP as a registered primitive

`HttpClient.registration` is this package's one `Effects.Registration`: where
the live client's `IO` becomes an operation a program (a server route) can
perform. Its mints and its registrations are pinned, so a second registration
or a forgery anywhere in this package is a failing diff here. -/

/-- info: 'HttpClient.registrationSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.registrationSpec

/-- info: 'HttpClient.Call.safe_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Call.safe_method

/-- info: 'HttpClient.prepare_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.prepare_request

-- The certificate failure class, the head bound (rfc9110-2.3-2) and SNI
-- (RFC 6066 §3).

/-- info: 'HttpClient.certificateSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.certificateSpec

/-- info: 'HttpClient.sendOnce_certificateOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.sendOnce_certificateOnce

/-- info: 'HttpClient.reply_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.reply_certificate

/-- info: 'HttpClient.reply_notSent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.reply_notSent

/-- info: 'HttpClient.Draft.render_head_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Draft.render_head_fits

/-- info: 'HttpClient.Draft.render_builder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Draft.render_builder

/-- info: 'HttpClient.headSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.headSpec

/-- info: 'HttpClient.Endpoint.sni_ipLiteral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.sni_ipLiteral

/-- info: 'HttpClient.Endpoint.DialPlan.sni_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.DialPlan.sni_isSome_iff

/-- info: 'Tls.sniSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tls.sniSpec

/-- info: 'Tls.ofHost?_ipLiteral_noSni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tls.ofHost?_ipLiteral_noSni

-- A host TLS can name, refused at parse; the address refusal class; each
-- field name once (rfc9110-5.3-3); `rejected 0` unrepresentable.

/-- info: 'HttpClient.Endpoint.hostSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.hostSpec

/-- info: 'HttpClient.Endpoint.parse_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_named

/-- info: 'HttpClient.Endpoint.parse_unnamable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.parse_unnamable

/-- info: 'HttpClient.Endpoint.named_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.named_eq

/-- info: 'HttpClient.Endpoint.DialPlan.tlsHost?_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Endpoint.DialPlan.tlsHost?_named

/-- info: 'HttpClient.Live.dial_verifying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Live.dial_verifying

/-- info: 'HttpClient.Live.dialPinned_verifying' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Live.dialPinned_verifying

/-- info: 'HttpClient.addressSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.addressSpec

/-- info: 'HttpClient.reply_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.reply_address

/-- info: 'HttpClient.Draft.render_names_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HttpClient.Draft.render_names_distinct

/-- info: 'Http.Request.render_names_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Http.Request.render_names_distinct

/-- info: 'Http.distinctSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Http.distinctSpec

/-- info: 'Tls.CertFailure.problem_ne_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Tls.CertFailure.problem_ne_ok

/--
info: mints of Effects.Registration (constructor private to Effects.Registry):
  Effects.Registration.register
-/
#guard_msgs in
#mints Effects.Registration

/--
info: uses of Effects.Registration.register (declarations whose value applies it; theorems excluded):
  HttpClient.declaredRegistration  [HttpClient.Registration]
  HttpClient.registration  [HttpClient.Registration]
-/
#guard_msgs in
#uses Effects.Registration.register

/-! ## The HTTP client that was formality-tls's

These pins were formality-tls's `PolicyAudit` until the HTTP client moved
here (2026-11-19); the theorems and their axioms are unchanged.

**The trust boundary, carried into the exchange.** A credential's connectors
(`Tls.connectConfidential`, `Tls.connectVetted`) return a `Tls.Conn host`
whose TLS case is authenticated for `host`, relative to formality-tls's
stated assumption about OpenSSL. A response is a `Http.Received host`: the
response and the `Tls.Conn host` it was read over. A fetched document is a
`Fetch.Fetched p.tls host`, holding the `Tls.ConnectionTo p.tls host` it was
read over. Each has one mint — the function that ran `Http.session` over that
connection — so the evidence a response carries is the evidence of the
connection it came over (`Http.sessionSpec`). A new mint — a response wrapped
with any connection, a document from a cache labelled as fetched — changes
these listings (mutations E5, E6, `tool/mutations.sh`). -/

/--
info: 'Tls.connectConfidential_verifiedTls_authenticates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tls.opensslVerifiesPeer]
-/
#guard_msgs in
#print axioms Tls.connectConfidential_verifiedTls_authenticates

/--
info: 'Tls.connectVetted_verifiedTls_authenticates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Tls.opensslVerifiesPeer]
-/
#guard_msgs in
#print axioms Tls.connectVetted_verifiedTls_authenticates

/--
info: mints of Http.Received (constructor private to HttpClient.Live.Http1):
  Http.exchangeOn
-/
#guard_msgs in
#mints Http.Received

/--
info: mints of Fetch.Fetched (constructor private to HttpClient.Live.Fetch):
  Fetch.exchange
-/
#guard_msgs in
#mints Fetch.Fetched

/-- info: 'Http.exchange_authenticated' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Http.exchange_authenticated

/-- info: 'Fetch.Fetched.authenticated' depends on axioms: [propext, Classical.choice, Quot.sound, Tls.opensslVerifiesPeer] -/
#guard_msgs in
#print axioms Fetch.Fetched.authenticated

/-! What the exchange adds is about our code and must *not* rest on the
axiom: that a response is reported with a connection its connector returned
(`exchangeOn_over`), and with the one it was read over (`sessionSpec`). -/

/-- info: 'Http.exchangeOn_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Http.exchangeOn_over

/-- info: 'Http.sessionSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms Http.sessionSpec

/-! ## Each pure module links no OpenSSL and no socket

The HTTP cores — the framing and builder (`HttpClient.Http1`), a credential's
transport (`HttpClient.Confidential`), the bearer presentation
(`HttpClient.Bearer`), the URL rules (`HttpClient.Peer`), the special-use
address registries (`HttpClient.SpecialUse`) — each reach, at run time, no
module of formality-tls's binding (`Tls`), no socket (`Plain`, `Std.Async`,
`Std.Internal.UV`), no native formality-tls module (`Policy`, `Transport`),
nothing under `HttpClient.Live` (this package's code that dials), and no
`Lean`. Until 2026-11-19 these were formality-tls's `HttpCore`,
`ConfidentialCore`, `BearerCore`, `PeerCore` and `Fetch.SpecialUse`, pinned
there; the native halves were named `Http`, `Confidential`, `Bearer`, `Peer`
and `Fetch`, so a pin had to list each, and `Fetch` could not be forbidden
without forbidding `Fetch.SpecialUse`. Under one root the natives are one
prefix, `HttpClient.Live`, and that clash is gone. Seen failing:
`HttpClient.Bearer` importing
`HttpClient.Live.Http1`. -/

/--
info: run-time import closure of HttpClient.Http1 clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.Http1 : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live Std.Async Std.Internal.UV Lean

/--
info: run-time import closure of HttpClient.Confidential clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.Confidential : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live Std.Async Std.Internal.UV Lean

/--
info: run-time import closure of HttpClient.Bearer clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.Bearer : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live Std.Async Std.Internal.UV Lean

/--
info: run-time import closure of HttpClient.Peer clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.Peer : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live Std.Async Std.Internal.UV Lean

/--
info: run-time import closure of HttpClient.SpecialUse clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.SpecialUse : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live Std.Async Std.Internal.UV Lean

/-! ## The policy layer links no OpenSSL and no socket

`HttpClient` — endpoints, credentials, the request policy, the exchange as a
program, the `Transport` seam, `http.fetch` declared — is what a Cloudflare
Worker links. Its run-time closure reaches formality-tls only through the
pure halves (`Tls.TransportCore`, `Tls.Core`, `Tls.ServerIdentity`,
`Tls.ReadModel`): no binding (`Tls.Native`), no socket (`Tls.Plain`, libuv's
`Std.Async`/`Std.Internal.UV`),
no native module above them, no OpenSSL module of formality-crypto, no
`Lean`. Before the split it reached the binding as `HttpClient.Endpoint → Peer →
Bearer → Http → Transport → Plain → Tls`, and linked into WebAssembly only
because no live code called an extern. Everything under `HttpClient.Live`
does dial, and the control below says so. Seen failing: `HttpClient.Endpoint`
importing `Peer` (now `HttpClient.Live.Peer`) again. -/

/--
info: run-time import closure of HttpClient clear of [Tls.Native, Tls.Plain, Tls.Policy, Tls.Transport, HttpClient.Live, Std.Async, Std.Internal.UV, CryptoOpenssl.Aead.Openssl, CryptoOpenssl.Prim.Openssl, CryptoOpenssl.Rsa, CryptoOpenssl.RsaSign, CryptoOpenssl.Es256, CryptoOpenssl.Es256Sign, CryptoOpenssl.Hmac, CryptoOpenssl.Token, Lean]
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient : Tls.Native Tls.Plain Tls.Policy Tls.Transport HttpClient.Live
  Std.Async Std.Internal.UV CryptoOpenssl.Aead.Openssl CryptoOpenssl.Prim.Openssl CryptoOpenssl.Rsa
  CryptoOpenssl.RsaSign CryptoOpenssl.Es256 CryptoOpenssl.Es256Sign CryptoOpenssl.Hmac CryptoOpenssl.Token Lean

/--
error: layering violation: the run-time import closure of HttpClient.Live contains
[Tls.Native], under forbidden root(s) [Tls.Native]; the first is reached as
HttpClient.Live → HttpClient.Live.Confidential → Tls.Transport → Tls.Plain → Tls → Tls.Native
-/
#guard_msgs (whitespace := lax) in
#forbid_runtime_imports from HttpClient.Live : Tls.Native
