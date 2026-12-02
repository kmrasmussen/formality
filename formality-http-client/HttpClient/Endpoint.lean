-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Peer
public import HttpClient.SpecialUse
public import KernelDecide
public meta import KernelDecide
public import HttpClient.OriginForm

public section
@[expose] section

/-!
# `HttpClient.Endpoint` — where a request goes, and who chose it

An `Endpoint p` is a parsed URL — scheme, host, port, origin-form target —
indexed by its **provenance** `p`:

* `operator` — configuration a person wrote: an environment variable, a config
  file, a literal in code;
* `peer` — a URL that arrived over the network: a metadata document's
  `jwks_uri`, a `Location`, a `WWW-Authenticate` parameter, a CIMD `client_id`.

Provenance decides two things, both by type:

1. **Plaintext.** `loopback` builds only an `Endpoint .operator`: a peer cannot
   steer this client onto its own loopback interface in the clear
   (`peer_https`). Nothing here waives verification for a peer URL, even in
   development: local conformance runs over TLS with a test CA.
2. **Which addresses the dial may reach** (`dialPlan`). A peer endpoint is
   dialled by resolving once, vetting every address with
   `Fetch.SpecialUse.vet` under the client's `AddressPolicy` (production:
   `publicOnly`), and dialling exactly those, pinned. An operator `https`
   endpoint may name an internal host on purpose. An operator loopback endpoint
   is dialled by `Tls.connectLoopback`: every resolved address must be
   loopback.

## Adopted, not redefined

The URL rules are `Tls.Peer.parse`'s — RFC 3986 via formality-rfc3986, RFC
9110 §4.2.1 (empty host), §4.2.4 (userinfo), the dialable-host rule, the port
range — and the plaintext rule is the one `Tls.Peer` implements: `Url.LoopbackHost` on the written host (`Tls.LoopbackName`),
then `Tls.Confidential`'s every-address vet at the dial. This module adds
what an endpoint needs beyond a `Tls.Peer`:

* **provenance**, the index above;
* **a fragment is refused, not dropped** (a declared strengthening): RFC 3986 §3.1
  — "flag the reference as an error rather than ignore the unused parts".
  `Tls.Peer.parse` drops one silently (its `requestTarget` is the path and
  query); that is closed for every endpoint here, and for `Tls.Peer` when it
  retires;
* **the target as a `Rfc9112.RequestTarget`**, origin-form by type.

TheoDD-comment-required: made unrepresentable — a plaintext endpoint from a
peer has no constructor (`loopback : … → Endpoint .operator`), so
`peer_https` is `cases` with one case; and a peer endpoint's dial plan is
`tlsVetted` under the client's address policy (`dialPlan_peer`), so a URL a
server chose is dialled only to addresses `Fetch.vet` admitted.
-/

namespace HttpClient

open Rfc9112 (RequestTarget)

/-- Who chose the URL. -/
inductive Provenance where
  /-- Configuration a person wrote. -/
  | operator
  /-- A URL that arrived over the network. -/
  | peer
  deriving DecidableEq, Repr

/-- The scheme of an origin. -/
inductive Scheme where
  | https
  | http
  deriving DecidableEq, Repr

/-- The scheme's name, as a URI writes it. -/
def Scheme.name : Scheme → String
  | .https => "https"
  | .http => "http"

/-- The scheme's own port (RFC 9110 §4.2.1, §4.2.2). -/
def Scheme.defaultPort : Scheme → Nat
  | .https => 443
  | .http => 80

/-- **A port this client dials for scheme `s`: exactly the ports `parse`
admits** — not 0, and outside the well-known range (below 1024) only the
scheme's own (RFC 3986 §7.2, `Rfc3986.PortPolicy.permits` with the empty
policy, which `Tls.Peer.parse` applies). An `Endpoint` carries the proof:
before, `Endpoint.https h 80 t` was an endpoint the native
client dialled and `parse` — so a re-validating decoder on the Worker — refused
(`example_url_wellKnownPort`). -/
def portAdmitted (s : Scheme) (n : UInt16) : Bool :=
  n.toNat != 0 && Rfc3986.PortPolicy.permits {} s.defaultPort n.toNat

/-- **An origin** (RFC 6454 §4): scheme, host, port. The host is an
`Rfc3986.HostValue` — numeric for an IP literal, lower-cased for a name
(RFC 3986 §6.2.2.1, §7.4) — so `API.example` and `api.example` are one origin,
and `127.0.0.1.evil.example` is a name, not an address. The port is explicit:
the scheme's default made concrete, so `https://a` and `https://a:443` are
one origin. -/
structure Origin where
  scheme : Scheme
  host : Rfc3986.HostValue
  port : UInt16
  deriving DecidableEq, Repr

/-! ## The host, as this client writes it

RFC 9110 §4.2.1 and §4.2.2: "A sender MUST NOT generate an "http" [or
"https"] URI with an empty host identifier"; §4.2.4: "A sender MUST NOT
generate the userinfo subcomponent (and its "@" delimiter)". The host of an
endpoint is what this client writes in `Host` (RFC 9112 §3.2: the target
URI's authority, `Http.hostHeader`) and hands to the resolver and to TLS's
name check, so the two MUSTs are facts about one string.

Until 2026-11-10 `Endpoint.https` took any `String` and only `parse` checked
it: `.https "" 443 t` and `.https "u@h" 443 t`
compiled, and the first would have sent `Host: ` — a request whose target URI
has an empty host. Now both constructors carry the check, so a host written
in code is checked where it is written, by `decide`.

`hostOk` is a character class, not RFC 3986's `host` rule: the hosts
formality-tls dials (`Tls.Peer.parse`: an IPv4 literal, or a `reg-name` with no
percent-encoding) are spelled in `unreserved / sub-delims` alone, so the class
is exactly the alphabet of a dialable host, and every delimiter of the
authority and of the URI around it — `@`, `:`, `/`, `?`, `#`, `[`, `]`, `%` —
is outside it.

TheoDD-comment-required: made unrepresentable — `Endpoint.https` takes a
`Host` and `Endpoint.loopback` a proof of `hostOk`, so an endpoint whose host
is empty or holds a userinfo has no inhabitant (`host_ne_empty`, `host_no_at`);
`parse` refuses one with `Error.host`, a branch `Tls.Peer.parse`'s own checks
already make unreachable for a URL (`parse_sound`).

### The host is one TLS can name

`hostOk` admits `_` and RFC 3986's sub-delims, which no DNS name has; so
`https://under_score.example/`, `https://0177.0.0.1/` (glibc reads octal) and
`https://2130706433/` were endpoints, and formality-tls's `Tls.named` refused
them at the dial, after a request had been prepared, rendered and handed to
the transport (`Tls.ServerName.ofHost?`; formality-tls states the same rule
for its own peer type). A host that can never be dialled is a URL error, and
belongs where URLs are read.

So a `Host` carries a **`Tls.ServerName`**: `named` is the proof that
formality-tls's one classifier names it — an RFC 1123 DNS host name, or an
IPv4 literal (an IPv6 literal is excluded by `hostOk`, which has no `:`, so
no IPv6 endpoint is built). `parse` refuses any other host with `Error.unnamable`
(`parse_named`, `hostSpec`), and since every endpoint has a server name
(`ofHost?_host`), formality-tls's refusal is unreachable for it: the dial
plan carries the `Host` (`DialPlan.tlsName?`), and `HttpClient.Live` dials
with the name already in hand (`Tls.connectNamed`, which has no refusal in
it; `Tls.connect_named`: it is the handshake `connect` would have run).

TheoDD-comment-required: made unrepresentable — `Host.named`, so an endpoint
whose host has no `Tls.ServerName` has no inhabitant, and `Tls.unnamable` has
no caller in this package; `hostSpec` (counter: `hostOk` alone, the rule
until 2026-11-10, which admits `under_score.example`) pins the parse-time
rule; mutation-checked. -/

/-- RFC 3986 §2.3 `unreserved` and §2.2 `sub-delims`: the characters of a
`reg-name` other than a percent-encoding, and of an IPv4 literal. -/
def isHostChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') ||
    "-._~!$&'()*+,;=".toList.contains c

/-- **A host this client writes**: not empty, every character `isHostChar`. -/
def hostOk (s : String) : Bool := !s.toList.isEmpty && s.toList.all isHostChar

/-- **A host this client writes and can dial**: checked by `hostOk` (from a
literal, by `decide`), and named by formality-tls's classifier — a DNS host
name or an IP literal, never a string TLS would refuse to name (from a
literal, by `kernel_decide`). -/
structure Host where
  value : String
  valid : hostOk value = true := by decide
  /-- `Tls.ServerName.ofHost?` names it: what SNI carries and the certificate
  is checked for (`serverName`). -/
  named : (Tls.ServerName.ofHost? value).isSome = true := by kernel_decide

instance : Repr Host := ⟨fun h _ => repr h.value⟩

/-- The name TLS asks for and checks the certificate against. -/
def Host.serverName (h : Host) : Tls.ServerName := (Tls.ServerName.ofHost? h.value).get h.named

/-- **The host's server name is the classifier's**: the one `Tls.connect`
would compute, so dialling with it is dialling as `connect` would. -/
theorem Host.ofHost?_value (h : Host) : Tls.ServerName.ofHost? h.value = some h.serverName := by
  simp [Host.serverName]

/-- The admission rule a `Host` is: both checks. -/
def Host.admits (s : String) : Bool := hostOk s && (Tls.ServerName.ofHost? s).isSome

/-- A host from a string: `none` unless `admits`. -/
def Host.ofString? (s : String) : Option Host :=
  if h : hostOk s = true then
    if hn : (Tls.ServerName.ofHost? s).isSome = true then some ⟨s, h, hn⟩ else none
  else none

theorem hostOk_ne_empty {s : String} (h : hostOk s = true) : s ≠ "" := by
  rintro rfl; simp [hostOk] at h

theorem hostOk_chars {s : String} (h : hostOk s = true) : ∀ c ∈ s.toList, isHostChar c = true := by
  simp only [hostOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- No authority delimiter is a host character: in particular `@`, which would
make what follows it the host and what precedes it a userinfo. -/
theorem delimiters_not_hostChar :
    ∀ c ∈ ['@', ':', '/', '?', '#', '[', ']', '%', ' '], isHostChar c = false := by decide

theorem hostOk_no_at {s : String} (h : hostOk s = true) : '@' ∉ s.toList := fun hm => by
  have := hostOk_chars h '@' hm
  rw [delimiters_not_hostChar '@' (by simp)] at this
  cases this

/-- **Where a request goes.** `https` to any host, from anyone; plaintext only
to a loopback-written host (`Tls.LoopbackName`), and only when an operator
wrote the URL. Either way the host is one `hostOk` admits. -/
inductive Endpoint : Provenance → Type where
  /-- Verifying TLS to `host:port` (there is no `Policy.insecure` here, so no
  credential ever travels over unverified TLS, by type). -/
  | https {p : Provenance} (host : Host) (port : UInt16) (target : RequestTarget)
      (portOk : portAdmitted .https port = true := by decide) : Endpoint p
  /-- Plaintext to a loopback-written host, every resolved address checked at
  the dial (`Tls.connectLoopback`). Operator only. -/
  | loopback (host : Tls.LoopbackName) (port : UInt16) (target : RequestTarget)
      (hostOk : hostOk host.host = true)
      (named : (Tls.ServerName.ofHost? host.host).isSome = true)
      (portOk : portAdmitted .http port = true := by decide) : Endpoint .operator

namespace Endpoint

variable {p : Provenance}

/-- The host, with its checks: for a loopback endpoint, its written name
as a `Host`. -/
def hostName : Endpoint p → Host
  | .https h _ _ _ => h
  | .loopback l _ _ hl hn _ => ⟨l.host, hl, hn⟩

/-- The host as written: what the resolver and TLS's SNI and name check get. -/
def host (e : Endpoint p) : String := e.hostName.value

/-- The name TLS asks for and checks the certificate against. -/
def serverName (e : Endpoint p) : Tls.ServerName := e.hostName.serverName

/-- **Every endpoint's host has a server name, and it is the classifier's**
— whoever built the endpoint, `parse` included. So `Tls.named` never refuses
an endpoint's host (`named_eq`). -/
theorem ofHost?_host (e : Endpoint p) : Tls.ServerName.ofHost? e.host = some e.serverName :=
  e.hostName.ofHost?_value

/-- **The dial-time refusal is unreachable for every endpoint**: formality-tls's
`named` runs the handshake for the endpoint's server name, whatever the
handshake is. -/
theorem named_eq {α : Type} (e : Endpoint p) (k : Tls.ServerName → IO (Except Tls.TlsError α)) :
    Tls.named e.host k = k e.serverName :=
  Tls.named_some e.ofHost?_host k

def port : Endpoint p → UInt16
  | .https _ port _ _ => port
  | .loopback _ port _ _ _ _ => port

def target : Endpoint p → RequestTarget
  | .https _ _ t _ => t
  | .loopback _ _ t _ _ _ => t

def scheme : Endpoint p → Scheme
  | .https .. => .https
  | .loopback .. => .http

/-- The origin, as a value. -/
def origin (e : Endpoint p) : Origin := ⟨e.scheme, Tls.hostValueOf e.host, e.port⟩

/-- The `Tls.Peer` this endpoint is dialled as: the existing confidential
transport, unchanged (`Tls.Peer.confidential`). -/
def peer : Endpoint p → Tls.Peer
  | .https h port _ _ => .tls h.value port
  | .loopback l port _ _ _ _ => .loopback l port

/-- The same endpoint with another target (same origin, so the same
credential audience: `withTarget_origin`). -/
def withTarget : Endpoint p → RequestTarget → Endpoint p
  | .https h port _ hp, t => .https h port t hp
  | .loopback l port _ hl hn hp, t => .loopback l port t hl hn hp

theorem withTarget_origin (e : Endpoint p) (t : RequestTarget) : (e.withTarget t).origin = e.origin := by
  cases e <;> rfl

/-! ## The endpoint as a URI

An endpoint is rendered **through `Rfc3986.Uri`**, from its parts and the
proof that each is in its RFC 3986 rule — never by concatenating strings — so
`Rfc3986.Uri.parse?_toString` reads it back (`parse_url`). The port is always
written (`https://h:443/…`), so the origin is explicit in the URL as it is in
`Origin`. -/

/-- The authority this client writes: `host ":" port`, the port in decimal,
and no userinfo (RFC 9110 §4.2.4). -/
def authority (e : Endpoint p) : Rfc3986.Authority :=
  { host := e.host, port := some (toString e.port.toNat) }

/-- The URI's five components: the scheme, the authority, the target's path
and query (split at its first `?`), and no fragment. -/
def components (e : Endpoint p) : Rfc3986.Components :=
  { scheme := some e.scheme.name, authority := some e.authority,
    path := String.ofList e.target.pathChars, query := e.target.queryChars?.map String.ofList }

/-- Every host character is a `reg-name` character (RFC 3986 §3.2.2): the two
classes agree on the 128 ASCII characters, by `decide`. -/
theorem isRegNameChar_of_host {c : Char} (h : isHostChar c = true) : Rfc3986.isRegNameChar c = true := by
  have hascii : c.toNat < 128 := by
    simp only [isHostChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | h
    · exact Rfc3986.ascii_of_le h (by decide)
    · exact Rfc3986.ascii_of_le h (by decide)
    · exact Rfc3986.ascii_of_le h (by decide)
    · exact Rfc3986.ascii_of_contains (by decide) h
  have key : ∀ n, n < 128 → isHostChar (Char.ofNat n) = true →
      Rfc3986.isRegNameChar (Char.ofNat n) = true := by decide
  rw [← Char.ofNat_toNat c] at h ⊢
  exact key _ hascii h

theorem authority_valid (e : Endpoint p) : e.authority.Valid where
  userinfo := trivial
  host := Or.inr (Or.inr (Rfc3986.regName_of_chars fun c hc =>
    isRegNameChar_of_host (hostOk_chars e.hostName.valid c hc)))
  port := Rfc3986.port_toString _

/-- **Every endpoint's components are a URI's** (RFC 3986 Appendix A): the
scheme, a `reg-name` host (`hostOk` is `unreserved / sub-delims`), a decimal
`port`, an `origin-form` target's path (`path-abempty`) and query. -/
theorem components_valid (e : Endpoint p) : e.components.Valid where
  scheme := by
    show Rfc3986.Grammar.scheme.Lang e.scheme.name.toList
    cases e.scheme
    · exact (Rfc3986.Abnf.accepts_iff Rfc3986.Grammar.scheme_wf).mp (by decide)
    · exact (Rfc3986.Abnf.accepts_iff Rfc3986.Grammar.scheme_wf).mp (by decide)
  authority := fun a ha => by
    cases ha
    exact e.authority_valid
  path := by
    show Rfc3986.Grammar.pathAbempty.Lang (String.ofList e.target.pathChars).toList
    rw [String.toList_ofList]
    exact e.target.pathAbempty_path
  query := e.target.query_query
  fragment := trivial

/-- **The endpoint as an RFC 3986 URI.** -/
def uri (e : Endpoint p) : Rfc3986.Uri := ⟨⟨e.components, e.components_valid⟩, rfl⟩

/-- `scheme://host:port/target`, as a URL — the base a `Location` is resolved
against (RFC 9110 §10.2.2): the URI's recomposition (RFC 3986 §5.3). -/
def url (e : Endpoint p) : String := e.uri.toString

/-- What the URL is, character for character. -/
theorem url_toList (e : Endpoint p) :
    e.url.toList = e.scheme.name.toList ++ ':' :: '/' :: '/' :: e.host.toList ++ ':' ::
      (toString e.port.toNat).toList ++ e.target.value.toList := by
  have := e.target.toChars_split
  simp only [url, uri, Rfc3986.Uri.toString, Rfc3986.UriReference.toList_toString, components,
    Rfc3986.Components.toChars, Rfc3986.schemePart, Rfc3986.authorityPart, authority,
    Rfc3986.Authority.toChars, Rfc3986.delimited, String.toList_ofList]
  rw [← this]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  cases e.target.queryChars? <;> simp [Rfc3986.delimited]

/-- **Every endpoint's host is one `hostOk` admits**, whoever built it. -/
theorem host_ok (e : Endpoint p) : hostOk e.host = true := e.hostName.valid

/-- **rfc9110-4.2.1-1, rfc9110-4.2.2-1, client: no endpoint has an empty host**,
so no request this client sends names a target URI with an empty host. -/
theorem host_ne_empty (e : Endpoint p) : e.host ≠ "" := hostOk_ne_empty e.host_ok

/-- **rfc9110-4.2.4-1, client: no endpoint's host holds `@`**, so the `Host`
this client writes carries no userinfo. -/
theorem host_no_at (e : Endpoint p) : '@' ∉ e.host.toList := hostOk_no_at e.host_ok

/-- **A peer-supplied endpoint is https.** By type: `loopback` builds only an
`Endpoint .operator`, so there is no other case. -/
theorem peer_https (e : Endpoint .peer) : e.scheme = .https := by
  cases e with
  | https => rfl

/-- **Plaintext goes only to a loopback-written host**, for every provenance:
an `http` endpoint's host is one `Url.LoopbackHost` classifies as this
machine (and not, for now, `[::1]`: `Tls.LoopbackName.dialable`). -/
theorem http_loopback (e : Endpoint p) (h : e.scheme = .http) :
    p = .operator ∧ ∃ k, Url.LoopbackHost.ofHostValue? (Tls.hostValueOf e.host) = some k ∧ k ≠ .ipv6 := by
  cases e with
  | https => cases h
  | loopback l _ _ _ _ _ => exact ⟨rfl, l.kind, l.written, l.dialable⟩

/-- **No endpoint is dialled over unverified TLS**: its `Tls.Peer`'s transport
is verifying TLS or the loopback one (`Tls.Peer.policy_verifying`). -/
theorem policy_verifying (e : Endpoint p) :
    e.peer.confidential.toTransport.policy? = some .verifying ∨ e.peer.confidential.toTransport.policy? = none :=
  Tls.Peer.policy_verifying e.peer

/-- Forget the provenance: a peer endpoint used where an operator one is
expected is still https (the converse has no function: an operator loopback
endpoint is not a peer one). -/
def ofPeer : Endpoint .peer → Endpoint .operator
  | .https h port t hp => .https h port t hp

theorem ofPeer_origin (e : Endpoint .peer) : (ofPeer e).origin = e.origin := by
  cases e; rfl

/-! ## From a URL -/

/-- Why a string is not an endpoint. -/
inductive Error where
  /-- `Tls.Peer.parse`'s refusal: not a URI, not http(s), userinfo, an empty
  host, an undialable host, a port out of range, `http` to a host not written
  as loopback, or RFC 3986's dereference checks. -/
  | peer (e : Tls.Peer.Error)
  /-- RFC 3986 §3.1: a fragment is flagged, not dropped. -/
  | fragment
  /-- `http` in a URL from the network: a peer cannot choose plaintext (§3.3). -/
  | plaintextFromPeer (host : String)
  /-- The path and query are not an origin-form request-target (RFC 9112
  §3.2.1) — a character outside `VCHAR` that RFC 3986 admits nowhere, say. -/
  | target (target : String)
  /-- A host `hostOk` does not admit. Unreachable from a URL (`Tls.Peer.parse`
  refuses an empty host, a userinfo and a percent-encoded name first); kept as
  a refusal rather than an assumption, as `target` is. -/
  | host (host : String)
  /-- A host formality-tls cannot name (`Tls.ServerName.ofHost?`): neither an
  RFC 1123 DNS host name nor an IP literal — `under_score.example`,
  `0177.0.0.1`, `2130706433`. No certificate binds it and no SNI can carry it,
  so it could never be dialled; refused here, where the URL is read, rather
  than by `Tls.named` at the dial. -/
  | unnamable (host : String)
  /-- A port `portAdmitted` refuses. Unreachable from a URL (`Tls.Peer.parse`
  refuses port 0 and a foreign well-known port first); kept as a refusal
  rather than an assumption, as `host` is. -/
  | port (port : Nat)
  deriving DecidableEq, Repr

def Error.toString : Error → String
  | .peer e => e.toString
  | .fragment => "a URL with a fragment is refused, not truncated (RFC 3986 §3.1)"
  | .plaintextFromPeer h =>
    s!"http://{h} came from the network; a URL a peer chose is dialled over https only"
  | .target t => s!"not an origin-form request-target: {t.quote}"
  | .host h => s!"not a host this client writes: {h.quote}"
  | .unnamable h => s!"{h.quote} is neither a DNS host name (RFC 1123 §2.1) nor an IP literal \
      (RFC 3986 §3.2.2): TLS has no name to ask for or to check a certificate against"
  | .port n => s!"port {n} is 0, or a well-known port other than the scheme's own (RFC 3986 §7.2)"

instance : ToString Error := ⟨Error.toString⟩

/-- Does the URL carry a fragment? -/
def hasFragment (url : String) : Bool :=
  match Rfc3986.Uri.parse? url with
  | some u => u.toComponents.fragment.isSome
  | none => false

/-- The parts every endpoint is made of, by `Tls.Peer.parse`'s rules, with
the fragment refused. -/
def parts (url : String) :
    Except Error ({ pe : Tls.Peer // hostOk pe.host = true ∧ (Tls.ServerName.ofHost? pe.host).isSome = true } ×
      RequestTarget) :=
  if hasFragment url then .error .fragment
  else match Tls.Peer.parse url with
    | .error e => .error (.peer e)
    | .ok (pe, t) =>
      match RequestTarget.ofString? t with
      | none => .error (.target t)
      | some rt =>
        if hh : hostOk pe.host = true then
          if hn : (Tls.ServerName.ofHost? pe.host).isSome = true then .ok (⟨pe, hh, hn⟩, rt)
          else .error (.unnamable pe.host)
        else .error (.host pe.host)

/-- **Parse a URL as an endpoint of provenance `p`.** The one constructor from
a string. -/
def parse : (p : Provenance) → String → Except Error (Endpoint p)
  | .operator, url => do
    let (pe, t) ← parts url
    match pe with
    | ⟨.tls h port, hh, hn⟩ =>
      if hp : portAdmitted .https port = true then pure (.https ⟨h, hh, hn⟩ port t hp)
      else throw (.port port.toNat)
    | ⟨.loopback l port, hh, hn⟩ =>
      if hp : portAdmitted .http port = true then pure (.loopback l port t hh hn hp)
      else throw (.port port.toNat)
  | .peer, url => do
    let (pe, t) ← (parts url).mapError fun
      | .peer (.plaintextNotLoopback h) => .plaintextFromPeer h
      | e => e
    match pe with
    | ⟨.tls h port, hh, hn⟩ =>
      if hp : portAdmitted .https port = true then pure (.https ⟨h, hh, hn⟩ port t hp)
      else throw (.port port.toNat)
    | ⟨.loopback l _, _⟩ => throw (.plaintextFromPeer l.host)

/-! ## What an endpoint's URL is: RFC 9110 §4.2

`Tls.Peer.parse` checks the http(s) URI rules on the authority RFC 3986's
dereferencer acts on; these are the statements of what it checks, quantified
over every URL, so the rules are theorems of the one reader rather than
`if`s someone has to find. -/

/-- **What `Tls.Peer.parse` accepts.** The URL is an RFC 3986 URI with an
authority whose userinfo is absent and whose host is not empty, and the peer's
host is that host as written. -/
theorem peerParse_sound {url : String} {pe : Tls.Peer} {s : String}
    (h : Tls.Peer.parse url = .ok (pe, s)) :
    ∃ u a, Rfc3986.Uri.parse? url = some u ∧ u.toComponents.authority = some a ∧
      a.userinfo = none ∧ a.host ≠ "" ∧ pe.host = a.host := by
  unfold Tls.Peer.parse at h
  split at h
  · cases h
  · rename_i u hu
    simp only at h
    split at h
    · cases h
    · rename_i sd d hsd
      split at h
      · cases h
      · rename_i t ht
        have hd := Rfc3986.Uri.dereference_ok ht
        split at h
        · cases h
        · rename_i hui
          split at h
          · cases h
          · rename_i hne
            refine ⟨u, t.authority, hu, hd.1, by simpa using hui, by simpa using hne, ?_⟩
            -- The port test first, by hand: `split` would unfold its `Decidable (_ ∨ _)`.
            by_cases hpo : t.port = 0 ∨ 65535 < t.port
            · simp only [ite_eq_left hpo] at h
              repeat' split at h
              all_goals cases h
            · simp only [ite_eq_right hpo] at h
              cases sd
              · simp only [Bool.false_eq_true, ite_false] at h
                repeat' split at h
                all_goals first
                  | (cases h; done)
                  | (cases h; exact Tls.plaintextHost?_host (by assumption))
              · simp only [ite_true] at h
                repeat' split at h
                all_goals first | (cases h; done) | (cases h; rfl)

/-- **What `parse` accepts** (RFC 9110 §4.2.1, §4.2.2, §4.2.4): an `http` or
`https` URI whose authority has no userinfo and a host that is not empty —
and the endpoint's host is that host. For both provenances. -/
theorem parse_sound {p : Provenance} {url : String} {e : Endpoint p} (h : parse p url = .ok e) :
    ∃ u a, Rfc3986.Uri.parse? url = some u ∧ u.toComponents.authority = some a ∧
      a.userinfo = none ∧ a.host ≠ "" ∧ e.host = a.host := by
  -- Both provenances go through `parts`, and every constructor keeps its peer's host.
  have key : ∀ pe t, parts url = .ok (pe, t) → pe.1.host = e.host →
      ∃ u a, Rfc3986.Uri.parse? url = some u ∧ u.toComponents.authority = some a ∧
        a.userinfo = none ∧ a.host ≠ "" ∧ e.host = a.host := by
    intro pe t hp he
    unfold parts at hp
    split at hp
    · cases hp
    · split at hp
      · cases hp
      · rename_i pe' s hpe
        split at hp
        · cases hp
        · split at hp
          · split at hp
            · cases hp
              obtain ⟨u, a, hu, ha, hui, hne, hh⟩ := peerParse_sound hpe
              exact ⟨u, a, hu, ha, hui, hne, he ▸ hh⟩
            · cases hp
          · cases hp
  cases p with
  | operator =>
    simp only [parse, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i x hx
      obtain ⟨⟨pe, hh⟩, t⟩ := x
      refine key _ t hx ?_
      cases pe with
      | tls hst prt =>
        by_cases hp : portAdmitted .https prt = true
        · simp only [hp, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true] at h; cases h
      | loopback l prt =>
        by_cases hp : portAdmitted .http prt = true
        · simp only [hp, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true] at h; cases h
  | peer =>
    simp only [parse, bind, Except.bind, Except.mapError] at h
    split at h
    · cases h
    · rename_i x hx
      obtain ⟨⟨pe, hh⟩, t⟩ := x
      have hp : parts url = .ok (⟨pe, hh⟩, t) := by
        revert hx; cases parts url <;> simp
      refine key _ t hp ?_
      cases pe with
      | tls hst prt =>
        by_cases hp : portAdmitted .https prt = true
        · simp only [hp, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
        · simp only [hp, ↓reduceDIte, Bool.false_eq_true] at h; cases h
      | loopback => cases h

/-- **rfc9110-4.2.1-2, rfc9110-4.2.2-2: an `http` or `https` URI with an empty
host is refused**, never an endpoint. -/
theorem parse_emptyHost (p : Provenance) {url : String} {u : Rfc3986.Uri} {a : Rfc3986.Authority}
    (hu : Rfc3986.Uri.parse? url = some u) (ha : u.toComponents.authority = some a)
    (hempty : a.host = "") : ∀ e, parse p url ≠ .ok e := by
  intro e h
  obtain ⟨u', a', hu', ha', -, hne, -⟩ := parse_sound h
  rw [hu] at hu'; cases hu'
  rw [ha] at ha'; cases ha'
  exact hne hempty

/-- **rfc9110-4.2.4-2: a URL with a userinfo is refused** — from a peer, where
RFC 9110 §4.2.4 names the phishing it serves, and from an operator too. -/
theorem parse_userinfo (p : Provenance) {url : String} {u : Rfc3986.Uri} {a : Rfc3986.Authority}
    (hu : Rfc3986.Uri.parse? url = some u) (ha : u.toComponents.authority = some a)
    (hui : a.userinfo.isSome) : ∀ e, parse p url ≠ .ok e := by
  intro e h
  obtain ⟨u', a', hu', ha', hnone, -, -⟩ := parse_sound h
  rw [hu] at hu'; cases hu'
  rw [ha] at ha'; cases ha'
  simp [hnone] at hui

/-- **A fragment is never an endpoint**, of either provenance. -/
theorem parse_fragment (p : Provenance) {url : String} (h : hasFragment url = true) :
    ∀ e, parse p url ≠ .ok e := by
  intro e he
  cases p <;> simp [parse, parts, h, bind, Except.bind, Except.mapError] at he

/-- **Every parsed endpoint's host has a server name**, the classifier's:
the statement `parse` was changed to make true (by type: `Host.named`). -/
theorem parse_named {p : Provenance} {url : String} {e : Endpoint p} (_ : parse p url = .ok e) :
    Tls.ServerName.ofHost? e.host = some e.serverName :=
  e.ofHost?_host

/-- **A URL whose host formality-tls cannot name is refused at parse** — for
both provenances — never handed to a transport to be refused at the dial. -/
theorem parse_unnamable (p : Provenance) {url : String} {u : Rfc3986.Uri} {a : Rfc3986.Authority}
    (hu : Rfc3986.Uri.parse? url = some u) (ha : u.toComponents.authority = some a)
    (hn : Tls.ServerName.ofHost? a.host = none) : ∀ e, parse p url ≠ .ok e := by
  intro e h
  obtain ⟨u', a', hu', ha', -, -, he⟩ := parse_sound h
  rw [hu] at hu'; cases hu'
  rw [ha] at ha'; cases ha'
  have := e.ofHost?_host
  rw [he, hn] at this
  cases this

/-! ### The rule has teeth -/

/-- A rule for which written hosts an endpoint may have. -/
abbrev HostRule := String → Bool

/-- The property: every host the rule admits is one TLS can name. -/
def NamesEveryHost (f : HostRule) : Prop :=
  ∀ s, f s = true → (Tls.ServerName.ofHost? s).isSome = true

theorem admits_names : NamesEveryHost Host.admits := by
  intro s h
  simp only [Host.admits, Bool.and_eq_true] at h
  exact h.2

/-- What every parsed endpoint's host satisfies. -/
theorem parse_admits {p : Provenance} {url : String} {e : Endpoint p} (_ : parse p url = .ok e) :
    Host.admits e.host = true := by
  simp [Host.admits, e.host_ok, e.ofHost?_host]

theorem underscore_hostOk : hostOk "under_score.example" = true := by decide
theorem underscore_unnamable : Tls.ServerName.ofHost? "under_score.example" = none := by kernel_decide

/-- **`Formality.Spec`: an endpoint's host is one TLS can name.** The counter
is the rule until 2026-11-10, `hostOk` alone, which admits
`under_score.example` — a host formality-tls refuses at every dial. -/
def hostSpec : Formality.Spec HostRule where
  prop := NamesEveryHost
  impl := Host.admits
  satisfies := admits_names
  counter := hostOk
  rejects := fun h => by
    have := h _ underscore_hostOk
    rw [underscore_unnamable] at this
    cases this

/-! ## Today's rules, evaluated

`kernel_decide`, never `decide +kernel`: one theorem per example, so a rule
change turns exactly the affected lines false, and a false one fails fast
(formality-core's `KernelDecide`). -/

/-- `parse p url` succeeds with this scheme, host, port and target. -/
def accepts (p : Provenance) (url : String) (s : Scheme) (host : String) (port : Nat) (target : String) : Bool :=
  match parse p url with
  | .ok e => e.scheme == s && e.host == host && e.port.toNat == port && e.target.value == target
  | .error _ => false

/-- `parse p url` refuses with `err`. -/
def refuses (p : Provenance) (url : String) (err : Error) : Bool :=
  match parse p url with
  | .ok _ => false
  | .error e => e == err

set_option maxRecDepth 100000 in
theorem example_https : accepts .peer "https://as.example/jwks?k=1" .https "as.example" 443 "/jwks?k=1" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_https_root : accepts .operator "https://as.example:8443" .https "as.example" 8443 "/" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_loopback : accepts .operator "http://127.0.0.1:28400/token" .http "127.0.0.1" 28400 "/token" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_localhost : accepts .operator "http://localhost:4566/b" .http "localhost" 4566 "/b" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_peer_loopback : refuses .peer "http://127.0.0.1:28400/jwks" (.plaintextFromPeer "127.0.0.1") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_peer_localhost : refuses .peer "http://localhost/x" (.plaintextFromPeer "localhost") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_peer_plaintext : refuses .peer "http://evil.example/" (.plaintextFromPeer "evil.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_fragment : refuses .operator "https://as.example/jwks#k" .fragment = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_fragment_empty : refuses .peer "https://as.example/#" .fragment = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_evil : refuses .operator "http://evil.example/" (.peer (.plaintextNotLoopback "evil.example")) = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_emptyHost : refuses .peer "https:///jwks" (.peer .emptyHost) = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_emptyHost_http : refuses .operator "http://:8080/" (.peer .emptyHost) = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_userinfo : refuses .peer "https://u@as.example/" (.peer .userinfo) = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_underscore : refuses .peer "https://under_score.example/" (.unnamable "under_score.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
/-- glibc dials `0177.0.0.1` as `127.0.0.1`; RFC 3986 reads it as a name,
and it is not one (its last label is all digits). -/
theorem example_octal : refuses .operator "https://0177.0.0.1/" (.unnamable "0177.0.0.1") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_integer : refuses .operator "https://2130706433:8443/" (.unnamable "2130706433") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_subdelim : refuses .peer "https://a!b.example/" (.unnamable "a!b.example") = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_ipv4 : accepts .peer "https://203.0.113.7/dns-query" .https "203.0.113.7" 443 "/dns-query" = true := by kernel_decide
set_option maxRecDepth 100000 in
theorem example_trailingDot : accepts .peer "https://as.example./jwks" .https "as.example." 443 "/jwks" = true := by kernel_decide

/-! ### The round trip a re-validating decoder needs

A declared `fetch`'s decoder re-validates the URL through
`parse`, and the round trip `parse p e.url = .ok e` is to be PROVED. It was
false for endpoints the type admitted: an `Endpoint`'s port was any
`UInt16`, and `parse` refuses a well-known port (below 1024) other than the
scheme's own (RFC 3986 §7.2, `Tls.Peer.parse` with the empty `PortPolicy`),
and port 0 — so `Endpoint.https h 80 t` was dialled natively and could not
have been decoded on the Worker. Now an endpoint carries `portAdmitted`
(made unrepresentable), and these pin both halves: the URL is refused, and
the port is no longer an endpoint's. The round trip itself is
`HttpClient.Endpoint.parse_url` (`HttpClient.RoundTrip`). -/

set_option maxRecDepth 100000 in
theorem example_url_wellKnownPort :
    refuses .operator "https://api.example:80/" (.peer (.refused (.wellKnownPort 80))) = true := by
  kernel_decide

/-- …and port 80 is not an `https` endpoint's: `Endpoint.https h 80 t` does
not compile. -/
theorem port80_not_admitted : portAdmitted .https 80 = false := by decide
theorem port0_not_admitted : portAdmitted .https 0 = false := by decide
theorem port443_admitted : portAdmitted .https 443 = true := by decide
theorem port8443_admitted : portAdmitted .https 8443 = true := by decide

/-- **Every endpoint's port is one `parse` admits** — whoever built it. -/
theorem port_admitted (e : Endpoint p) : portAdmitted e.scheme e.port = true := by
  cases e with
  | https _ _ _ hp => exact hp
  | loopback _ _ _ _ _ hp => exact hp

/-! ## The dial plan -/

/-- **How an endpoint is dialled.** There is no plan for unverified TLS and
none for plaintext to an arbitrary host. -/
inductive DialPlan where
  /-- Verifying TLS to whatever `host` resolves to (`Tls.connect`):
  an operator chose the host, internal ones included. -/
  | tlsAnyAddress (host : Host) (port : UInt16)
  /-- Resolve once, `Fetch.vet` every address under `policy`, dial exactly the
  admitted addresses pinned (`Tls.connectPinnedNamed`): a peer chose the
  host. -/
  | tlsVetted (policy : Fetch.AddressPolicy) (host : Host) (port : UInt16)
  /-- Plaintext, every resolved address loopback (`Tls.connectLoopback`). -/
  | loopbackOnly (host : Tls.LoopbackName) (port : UInt16)

namespace DialPlan

/-- The host a TLS plan's handshake is for, with its server name; none for
plaintext. -/
def tlsName? : DialPlan → Option Host
  | .tlsAnyAddress h _ | .tlsVetted _ h _ => some h
  | .loopbackOnly .. => none

/-- The host a TLS plan's handshake is for, as written; none for plaintext. -/
def tlsHost? (p : DialPlan) : Option String := p.tlsName?.map (·.value)

/-- **Every TLS plan's host has a server name** — by type: a plan carries a
`Host`. So no plan reaches `Tls.named`'s refusal. -/
theorem tlsHost?_named (p : DialPlan) (h : String) (hh : p.tlsHost? = some h) :
    ∃ n, Tls.ServerName.ofHost? h = some n := by
  unfold tlsHost? at hh
  cases hn : p.tlsName? with
  | none => rw [hn] at hh; cases hh
  | some x =>
    rw [hn] at hh
    cases hh
    exact ⟨x.serverName, x.ofHost?_value⟩

/-- **The SNI a plan's handshake sends**: formality-tls's `Tls.chooseSni` of
its host — what `Tls.connect` and `Tls.connectPinned` hand the FFI, both
through `Tls.named` — and none for plaintext. -/
def sni (p : DialPlan) : Option String := p.tlsHost?.bind Tls.chooseSni

/-- **SNI is present iff the plan is TLS to a DNS name** (RFC 6066 §3). -/
theorem sni_isSome_iff (p : DialPlan) :
    p.sni.isSome ↔ ∃ h d, p.tlsHost? = some h ∧ Tls.ServerName.ofHost? h = some (.dns d) := by
  unfold sni
  cases hp : p.tlsHost? with
  | none => simp
  | some h =>
    simp only [Option.bind_some, Tls.chooseSni, Option.some.injEq, exists_and_left, exists_eq_left']
    exact Tls.ofHost?_sni_isSome_iff h

/-- **No plan sends an IP literal as SNI.** -/
theorem sni_ipLiteral (p : DialPlan) (h : String) (hh : p.tlsHost? = some h)
    (hip : Tls.IsIpLiteral h) : p.sni = none := by
  simp only [sni, hh, Option.bind_some]
  exact Tls.chooseSni_rule.1 h hip

end DialPlan

/-- The plan for an endpoint, under the client's policy for peer addresses. -/
def dialPlan (peerAddresses : Fetch.AddressPolicy) : {p : Provenance} → Endpoint p → DialPlan
  | .peer, .https h port _ _ => .tlsVetted peerAddresses h port
  | .operator, .https h port _ _ => .tlsAnyAddress h port
  | .operator, .loopback l port _ _ _ _ => .loopbackOnly l port

/-- **A URL a peer chose is dialled only through the SSRF vet**, under the
client's address policy. -/
theorem dialPlan_peer (pa : Fetch.AddressPolicy) (e : Endpoint .peer) :
    e.dialPlan pa = .tlsVetted pa e.hostName e.port := by
  cases e; rfl

/-- **rfc9110-4.2.2-3: an `https` endpoint is dialled over TLS**, never in the
clear: its plan is one of the two TLS plans, each of which `HttpClient.Live`
dials with `.verifying` (it has no policy argument), and the response is read
on that connection (`HttpClient.exchange`: one write, then reads, then close,
on the connection the dial returned). -/
theorem dialPlan_https (pa : Fetch.AddressPolicy) (e : Endpoint p) (h : e.scheme = .https) :
    e.dialPlan pa = .tlsAnyAddress e.hostName e.port ∨ e.dialPlan pa = .tlsVetted pa e.hostName e.port := by
  cases e with
  | https => cases p <;> first | exact .inl rfl | exact .inr rfl
  | loopback => cases h

/-- **Plaintext plans are loopback plans, and only for an operator URL.** -/
theorem dialPlan_loopback (pa : Fetch.AddressPolicy) (e : Endpoint p) (l : Tls.LoopbackName) (port : UInt16)
    (h : e.dialPlan pa = .loopbackOnly l port) : p = .operator ∧ e.scheme = .http := by
  cases e with
  | https => cases p <;> cases h
  | loopback => exact ⟨rfl, rfl⟩

/-- **An endpoint whose host is an IP literal is dialled without SNI**, under
every address policy — `https://203.0.113.7/` is verified as an IP-ID, and
`203.0.113.7` is never sent as a `HostName` (RFC 6066 §3). -/
theorem sni_ipLiteral (pa : Fetch.AddressPolicy) (e : Endpoint p) (hip : Tls.IsIpLiteral e.host) :
    (e.dialPlan pa).sni = none := by
  cases e with
  | https h port t => cases p <;> exact DialPlan.sni_ipLiteral _ h.value rfl hip
  | loopback => rfl

end Endpoint

end HttpClient
