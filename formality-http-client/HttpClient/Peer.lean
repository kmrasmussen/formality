-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Confidential
public import Spec
public import Url.Loopback
import KernelDecide
meta import KernelDecide

public section
@[expose] section

/-!
# `HttpClient.Peer` — where a credential-carrying server-to-server request goes, parsed once

formality-tls's `PeerCore` until 2026-11-19; declarations
unchanged (`Tls.Peer`, `Tls.LoopbackName`).

## The defect (2026-11-07 audit: RFC9700-MATRIX F9, MCP-AUTHORIZATION-MATRIX F1)

Two applications in this workspace chose their back channel's transport like
this, and the second is in production:

```lean
if s.backchannel.startsWith "http://" then
  .plaintext "the authorization server on this host, reached on loopback"
else .tls .verifying
```

The reason says "loopback"; nothing checked it. Every request on that channel
carries a caller's access token and the resource server's own client secret
(`Basic`), so a typo, or a later split of the AS onto another machine, sends
both in the clear under a reason that is false (RFC 9700 §4.9.3, RFC 6749
§2.3.1, RFC 6750 §5.3).

## The rule (2026-11-09)

*Plaintext only to loopback, where loopback means: an IP literal or the name
`localhost`; resolve the host once, check that EVERY resolved address is in
`127.0.0.0/8` or is `::1`, and dial exactly those addresses. Anything else is
refused at startup with a clear message.*

Two layers enforce it, and this module joins them into one value:

1. **The written host** — `Url.LoopbackHost` (formality-parse, the classifier
   other callers in this workspace read too) over the URL's host as an RFC
   3986 value, never a prefix: `127.0.0.0/8` literals and `localhost` (any
   case). `http://evil.example`, `http://203.0.113.5` and
   `http://127.0.0.1.evil.example` are refused here, by a pure function,
   before any lookup.
2. **The addresses dialled** — `Tls.Confidential.loopback` (formality-tls):
   `connectLoopback` resolves once, `vetLoopback` refuses the whole list unless
   every address is loopback (`vetLoopback_ok`, `vetLoopback_refuses`), and
   `Plain.connectAddrs` dials exactly those. So a `localhost` that `/etc/hosts`
   maps somewhere else is refused at dial time, and `Peer.vet` runs the same
   check at startup so the refusal is a boot error, not a first-request one.

A `Peer` is `.tls host port` — `Confidential.verifiedTls`, chain and name
checked; there is no `Peer` over unverified TLS (no credential over unverified
TLS, by type) — or `.loopback l port`, with `l : LoopbackName`
carrying the proof of layer 1; its transport is `Confidential.loopback`, so
every request is dialled by layer 2. "Plaintext to a host whose written form is
not loopback" has no inhabitant (`confidential_loopback_written`).

## Decisions recorded here

* **`127.0.0.0/8`, not only `127.0.0.1`** — RFC 1122 §3.2.1.3; one notion of
  loopback, `Url.LoopbackHost`'s and `Fetch.isLoopback`'s.
* **`[::1]` is refused, as undialable, for now.** It is loopback by both
  layers, but `Http.authorityFor` writes `Host: ::1:port` unbracketed (the gap
  a client's URL record) and the resolver is handed `[::1]`. Lifting it is
  a formality-tls change (a bracketed authority beside the dial host); then
  `LoopbackName.dialable` goes.
* **A name other than `localhost` whose records are all loopback** is admitted
  by `Confidential` alone but refused here (layer 1): the rule names
  literals and `localhost`.

## "TLS even on loopback" is one definition

`plaintextHost?` is the only place a `LoopbackName` is built from a string at
run time. Make it `fun _ => none` and every `http://` URL is refused by `parse`;
every theorem below still holds and only the `example_*` theorems change. (Deleting
`Confidential.loopback` instead makes every plaintext credential path in the
tree a compile error — the module note there.)

## What dials

This module is the value and its parser, with no connection. `Peer.lean`
runs them — `Peer.vet` at startup, `Peer.get`/`Peer.post` over
`Http.Bearer` — and re-exports this module, so every name is where it was.
formality-http-client's `Endpoint`, which a Worker links, imports this one.

TheoDD-comment-required: made unrepresentable — a plaintext `Peer` is
`.loopback l port` with `l : LoopbackName` carrying the proof that its written
host is loopback, its transport is `Confidential.loopback` (every resolved
address vetted, exactly those dialled), and an introspection client
holds a `Peer` instead of an independent `transport`/`host` pair.
`plaintextLoopbackSpec` pins it against the old prefix check (counter:
`http://evil.example/introspect` in the clear); mutation-checked.
-/

namespace Tls

/-- The value a written host denotes (RFC 3986 §3.2.2, §7.4): an IPv4 or IPv6
address as a number, or a normalized registered name. -/
def hostValueOf (host : String) : Rfc3986.HostValue :=
  ({ host } : Rfc3986.Authority).hostValue

/-- **A written host plaintext may be addressed to**: one `Url.LoopbackHost`
classifies as loopback — an IPv4 literal in `127.0.0.0/8`, or `localhost` —
and that formality-tls can dial (not, for now, `[::1]`). What it *resolves* to
is checked again at every dial (`Tls.connectLoopback`). -/
structure LoopbackName where
  /-- The host as written in the URL, and as handed to the resolver. -/
  host : String
  /-- What `Url.LoopbackHost` says it is. -/
  kind : Url.LoopbackHost
  written : Url.LoopbackHost.ofHostValue? (hostValueOf host) = some kind
  /-- An IPv6 literal is not dialled by formality-tls yet (module note). -/
  dialable : kind ≠ .ipv6

instance : Repr LoopbackName := ⟨fun l _ => repr l.host⟩

set_option maxRecDepth 100000 in
/-- `127.0.0.1`, for a caller that names the address in code rather than
reading a URL (a demo resource server asking its own authorization server). -/
def LoopbackName.canonical : LoopbackName :=
  ⟨"127.0.0.1", .ipv4 2130706433, by kernel_decide, by intro e; cases e⟩

/-- **The one place plaintext is permitted** — a written host that is an IPv4
loopback literal or `localhost`. Everything else (another name, another
address, an IPv6 literal) is `none`.

To require TLS even on loopback, make this `fun _ => none`: see the module
note. -/
def plaintextHost? (host : String) : Option LoopbackName :=
  match h : Url.LoopbackHost.ofHostValue? (hostValueOf host) with
  | some (.ipv4 n) => some ⟨host, .ipv4 n, h, by intro e; cases e⟩
  | some .localhost => some ⟨host, .localhost, h, by intro e; cases e⟩
  | _ => none

/-- `plaintextHost?` keeps the host it was given. -/
theorem plaintextHost?_host {host : String} {l : LoopbackName} (e : plaintextHost? host = some l) :
    l.host = host := by
  unfold plaintextHost? at e
  -- `try`: under "TLS even on loopback" (`fun _ => none`) there is nothing
  -- to split, and `cases e` closes `none = some l` alone.
  (try split at e) <;> cases e <;> rfl

/-- **Where a credential-carrying request goes.** Verifying TLS to any host, or
plaintext to a loopback-written host whose every resolved address is checked
at the dial; nothing else. -/
inductive Peer where
  /-- Verifying TLS (`Confidential.verifiedTls`) to `host`. -/
  | tls (host : String) (port : UInt16)
  /-- Plaintext (`Confidential.loopback`) to a loopback-written host. -/
  | loopback (host : LoopbackName) (port : UInt16)
  deriving Repr

namespace Peer

/-- The host as written, and as resolved. -/
def host : Peer → String
  | .tls h _ => h
  | .loopback l _ => l.host

/-- The port dialled. -/
def port : Peer → UInt16
  | .tls _ p => p
  | .loopback _ p => p

/-- The transport, decided by the constructor and so by the host. -/
def confidential : Peer → Confidential
  | .tls .. => .verifiedTls
  | .loopback .. => .loopback

/-- `scheme://host:port`, for messages. -/
def origin (p : Peer) : String :=
  (if p.confidential.toTransport.encrypted then "https://" else "http://") ++ p.host ++ ":" ++ toString p.port

/-- **Plaintext is addressed only to a loopback-written host**: an unencrypted
peer's host is classified by `Url.LoopbackHost` as an IPv4 loopback literal
or `localhost`, and its dial is `Confidential.loopback`'s (every resolved
address vetted). -/
theorem confidential_loopback_written (p : Peer) (h : p.confidential.toTransport.encrypted = false) :
    p.confidential = .loopback ∧
      ∃ k, Url.LoopbackHost.ofHostValue? (hostValueOf p.host) = some k ∧ k ≠ .ipv6 := by
  cases p with
  | tls => simp [confidential, Confidential.toTransport, Transport.encrypted] at h
  | loopback l _ => exact ⟨rfl, l.kind, l.written, l.dialable⟩

/-- **Every other peer is verifying TLS** — never TLS under an insecure
policy. -/
theorem confidential_encrypted_verifying (p : Peer) (h : p.confidential.toTransport.encrypted = true) :
    p.confidential = .verifiedTls := by
  cases p with
  | tls => rfl
  | loopback => simp [confidential, Confidential.toTransport, Transport.encrypted] at h

/-- **No `Peer` holds a `Tls.Waiver`** (main's "insecure TLS is test-only by
type", 2026-11-09): its policy is `verifying` or there is none (plaintext to
loopback). `Policy.insecure` needs a `Waiver`, which only `Tls.Testing` mints;
this module does not import it, and this theorem says `Peer` never builds
such a policy anyway. -/
theorem policy_verifying (p : Peer) :
    p.confidential.toTransport.policy? = some .verifying ∨ p.confidential.toTransport.policy? = none := by
  cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## From a URL -/

/-- Why a URL is not a peer. -/
inductive Error where
  /-- Not a URI (RFC 3986 Appendix A). -/
  | notUri
  /-- A scheme other than `http`/`https`. -/
  | notHttp (scheme : String)
  /-- Refused by RFC 3986's dereference checks (§3.2.2, §7.2, §7.5). -/
  | refused (r : Rfc3986.Refusal)
  /-- RFC 9110 §4.2.4: userinfo in an `http(s)` URI. -/
  | userinfo
  /-- RFC 9110 §4.2.1: an empty host. -/
  | emptyHost
  /-- A host formality-tls cannot dial: an IPv6 literal, or a percent-encoded name. -/
  | undialableHost (host : String)
  /-- Not a TCP port. -/
  | portRange (port : Nat)
  /-- `http` to a host not written as loopback. -/
  | plaintextNotLoopback (host : String)
  deriving DecidableEq, Repr

def Error.toString : Error → String
  | .notUri => "not a URI"
  | .notHttp s => s!"scheme {s} is not http or https"
  | .refused (.addressMechanismNotSupported h) => s!"address mechanism not supported: {h}"
  | .refused .noAuthority => "no authority"
  | .refused .password => "a password in the userinfo"
  | .refused (.wellKnownPort p) => s!"well-known port {p} is not the scheme's own"
  | .userinfo => "userinfo in an http(s) URI"
  | .emptyHost => "an empty host"
  | .undialableHost h => s!"host {h} cannot be dialed (an IPv6 literal or a percent-encoded name)"
  | .portRange p => s!"port {p} is not a TCP port"
  | .plaintextNotLoopback h =>
    s!"http:// is sent in the clear, so only to loopback (a 127.0.0.0/8 literal or localhost); \
       {h} is not: use https://"

instance : ToString Error := ⟨Error.toString⟩

/-- The request target (RFC 9112 §3.2.1, origin-form): the path and query as
written (RFC 3986 §7.2), `/` for an empty path. -/
def requestTarget (u : Rfc3986.Uri) : String :=
  if u.toComponents.path.isEmpty then "/" ++ u.pathAndQuery else u.pathAndQuery

/-- `https://host[:port]/path` or `http://<loopback host>[:port]/path`: the
peer, and the request target. Pure: what the host resolves to is `vet`'s and
the dial's. -/
def parse (url : String) : Except Error (Peer × String) :=
  match Rfc3986.Uri.parse? url with
  | none => .error .notUri
  | some u =>
    let scheme := Rfc3986.Normalize.lowerString u.scheme
    let secure? : Option (Bool × Nat) :=
      if scheme == "https" then some (true, 443) else if scheme == "http" then some (false, 80) else none
    match secure? with
    | none => .error (.notHttp u.scheme)
    | some (secure, dflt) =>
      match u.dereference {} dflt with
      | .error r => .error (.refused r)
      | .ok t =>
        if t.authority.userinfo.isSome then .error .userinfo
        else if t.authority.host.isEmpty then .error .emptyHost
        else if !(match t.host with
                    | .ipv4 _ => true
                    | .regName _ => !t.authority.host.toList.contains '%'
                    | _ => false) then .error (.undialableHost t.authority.host)
        else if t.port = 0 ∨ 65535 < t.port then .error (.portRange t.port)
        else
          let port := t.port.toUInt16
          if secure then .ok (.tls t.authority.host port, requestTarget u)
          else match plaintextHost? t.authority.host with
            | some l => .ok (.loopback l port, requestTarget u)
            | none => .error (.plaintextNotLoopback t.authority.host)

/-! ## The property, with teeth -/

/-- What a request to a URL is addressed to: transport, written host, port.
The shape both the old code and `parse` can be read as, so the property can
compare them. -/
abbrev DialPlan := String → Option (Transport × String × UInt16)

/-- **Every request sent in plaintext is addressed to a loopback-written
host.** (That it then reaches only loopback addresses is
`Confidential.loopback`'s dial, `vetLoopback_ok`.) -/
def PlaintextOnlyToLoopback (f : DialPlan) : Prop :=
  ∀ url tr host port, f url = some (tr, host, port) → tr.encrypted = false →
    (Url.LoopbackHost.ofHostValue? (hostValueOf host)).isSome

/-- What `parse` addresses. -/
def dialPlan : DialPlan := fun url =>
  match parse url with
  | .ok (p, _) => some (p.confidential.toTransport, p.host, p.port)
  | .error _ => none

/-- **The pre-2026-11-09 choice** (two applications in this workspace made
it): plaintext whenever the URL starts with
`http://`, whatever the host. Read here on the parsed scheme (`u.scheme ==
"http"`, the same verdict as `startsWith "http://"` on a URI with an
authority) so the kernel can evaluate it. -/
def prefixPlan : DialPlan := fun url =>
  (Rfc3986.Uri.parse? url).bind fun u => u.toComponents.authority.map fun a =>
    let plain := u.scheme == "http"
    ( if plain then .plaintext "the authorization server on this host, reached on loopback"
      else .tls .verifying
    , a.host, (a.port?.getD (if plain then 80 else 443)).toUInt16)

theorem dialPlan_plaintextOnlyToLoopback : PlaintextOnlyToLoopback dialPlan := by
  intro url tr host port h hp
  unfold dialPlan at h
  split at h
  · rename_i p _ _
    cases h
    obtain ⟨-, k, hk, -⟩ := confidential_loopback_written p hp
    rw [hk]; rfl
  · cases h

set_option maxRecDepth 100000 in
/-- The old choice sends `http://evil.example/introspect` in the clear. -/
theorem prefixPlan_evil :
    prefixPlan "http://evil.example/introspect"
      = some (.plaintext "the authorization server on this host, reached on loopback", "evil.example", 80) := by
  kernel_decide

set_option maxRecDepth 100000 in
theorem evil_not_loopback : Url.LoopbackHost.ofHostValue? (hostValueOf "evil.example") = none := by
  kernel_decide

/-- **`Formality.Spec`: plaintext only to loopback.** The counter is the code
this replaced: a prefix check that sends a token and a client secret to
`evil.example` in plaintext under a reason saying "loopback". -/
def plaintextLoopbackSpec : Formality.Spec DialPlan where
  prop := PlaintextOnlyToLoopback
  impl := dialPlan
  satisfies := dialPlan_plaintextOnlyToLoopback
  counter := prefixPlan
  rejects := by
    intro h
    have hn := h _ _ _ _ prefixPlan_evil rfl
    rw [evil_not_loopback] at hn
    cases hn

/-! ## Today's policy, evaluated

These document the choice `plaintextHost?` makes; they are the only lines that
change if it becomes `fun _ => none` (TLS even on loopback). -/

/-- `parse` accepts `url` as this peer: encrypted?, host, port, target. -/
def accepts (url : String) (encrypted : Bool) (host : String) (port : Nat) (target : String) : Bool :=
  match parse url with
  | .ok (p, t) => p.confidential.toTransport.encrypted == encrypted && p.host == host
      && p.port.toNat == port && t == target
  | .error _ => false

/-- `parse` refuses `url` with `e`. -/
def refuses (url : String) (e : Error) : Bool :=
  match parse url with
  | .ok _ => false
  | .error e' => e' == e

/- `kernel_decide`, never `decide +kernel`, and one theorem per example: these
are meant to turn FALSE under the "TLS even on loopback" flip, and a false
15-way `&&` under `decide +kernel` was OOM-killed at a 16 GB cap (measured
2026-11-09 by mutating `confidential`) — the unbounded failure diagnosis
formality-core's `KernelDecide` documents. -/
set_option maxRecDepth 100000 in
theorem example_loopback_literal : accepts "http://127.0.0.1:28400/jwks" false "127.0.0.1" 28400 "/jwks" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_loopback_block : accepts "http://127.1.2.3:1024" false "127.1.2.3" 1024 "/" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_localhost : accepts "http://localhost:28400" false "localhost" 28400 "/" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_localhost_case : accepts "http://LocalHost:28400/jwks" false "LocalHost" 28400 "/jwks" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_wellKnown : refuses "http://127.1.2.3:9" (.refused (.wellKnownPort 9)) = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_https : accepts "https://as.example/introspect/jwt" true "as.example" 443 "/introspect/jwt" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_https_localhost : accepts "https://localhost:8443/jwks" true "localhost" 8443 "/jwks" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_evil : refuses "http://evil.example/introspect" (.plaintextNotLoopback "evil.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_localhost_suffix : refuses "http://localhost.evil.example/" (.plaintextNotLoopback "localhost.evil.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_literal_prefix : refuses "http://127.0.0.1.evil.example/" (.plaintextNotLoopback "127.0.0.1.evil.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_outside_block : refuses "http://128.0.0.1/" (.plaintextNotLoopback "128.0.0.1") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_offLoopback : refuses "http://203.0.113.5:28400/" (.plaintextNotLoopback "203.0.113.5") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_ipv6 : refuses "http://[::1]:28400/" (.undialableHost "[::1]") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_userinfo : refuses "http://u@127.0.0.1:28400/" .userinfo = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_notHttp : refuses "ftp://127.0.0.1/" (.notHttp "ftp") = true := by kernel_decide

end Peer

end Tls
