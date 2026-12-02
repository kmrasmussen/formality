-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import HttpClient.Live.Bearer
public import Rfc3986.Dereference

meta import LeanFree -- shake: keep (`#lean_free_at_runtime` below)

-- No `Lean*` module at run time, here or below.
#lean_free_at_runtime

public section
@[expose] section

/-!
# `McpHttpClient.Url` — an `http(s)` URL, parsed by formality-rfc3986, for formality-tls

The scheme decides the transport and is never defaulted. **The transport is a
`Tls.Confidential`** (formality-tls): `https` is verifying TLS, and `http` is
the loopback transport — plaintext to an address that is loopback, every one
the name resolves to, or nothing is dialled. Shared by the MCP channel and the
authorization flow (metadata, authorization, token and registration
requests), so both reach a URL the same way, and neither reaches one in the
clear across a network.

Until 2026-11-07 `http` meant `Tls.Transport.plaintext` with a reason this file
wrote for itself, to any host, and the channel attached the bearer token over
it: RFC 6750 §5.3, "Clients MUST always use TLS (https) or equivalent
transport security when making requests with bearer tokens" (RFC 6750 §5.3).
That a loopback peer is "equivalent transport security" is what the
default `Tls.Confidential.loopback` documents.
**A Formality strengthening, declared:** the same rule covers a request that
carries no token — an unprotected MCP server at a non-loopback `http://` URL
is refused too. The MCP authorization spec already requires HTTPS for every
authorization-server endpoint; for the MCP endpoint itself, a server that
answers `401` later in the session would otherwise be sent the token over
the connection the first request established in the clear.

**The URL is parsed by formality-rfc3986** (`Rfc3986.Uri.parse?`: Appendix A,
every component) and checked by its `Uri.dereference` — the generic checks of
RFC 3986 §3.2.2, §7.2 and §7.5 — before the `http`/`https` rules below are
applied. Until 2026-10-30 this file split the string itself (`splitOn "/"`,
`splitOn ":"`), which sent a fragment as part of the request target
(`http://h/p#f` → `GET /p#f`), read `http://h?q` as the host `h?q`, and
accepted characters no URI may contain.

The scheme-specific rules (RFC 3986 §3.1: *"the scheme-specific resolution
process should flag the reference as an error rather than ignore the unused
parts"*), each an `EndpointError`, never a part dropped:

* the scheme is `http` or `https` (either case, §3.1);
* RFC 9110 §4.2.4: *"a recipient SHOULD parse for userinfo and treat its
  presence as an error"* — any userinfo is refused (`parseE_userinfo`), which
  is stricter than §7.5's password rule the library applies;
* RFC 9110 §4.2.1: an empty host is refused;
* formality-tls dials a DNS name or an IPv4 address: an IPv6 literal and a
  percent-encoded registered name (a non-DNS name, §3.2.2) are refused rather
  than dialed in a form the resolver cannot take; an IPvFuture literal is the
  library's *"address mechanism not supported"* (`parseE_ipvFuture`);
* the port is a TCP port (1–65535), and a well-known one only the scheme's own
  or one the caller's `Rfc3986.PortPolicy` lists (RFC 3986 §7.2,
  `parseWith_port`);
* the request target is the path and query **as written** (RFC 3986 §7.2:
  percent-encodings *"must not be decoded before transmission"*), `/` for an
  empty path (RFC 9112 §3.2.1) — `parseWith_path_as_written`. The fragment is
  not sent.
-/

namespace McpHttpClient

/-- An endpoint URL, split. -/
structure Endpoint where
  transport : Tls.Confidential
  host : String
  port : UInt16
  path : String

/-- Why a URL is not an endpoint. -/
inductive EndpointError where
  /-- Not a URI (RFC 3986 Appendix A), or a URI with no scheme. -/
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
  deriving DecidableEq, Repr

def EndpointError.toString : EndpointError → String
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

instance : ToString EndpointError := ⟨EndpointError.toString⟩

/-- The transport and default port of `http` and `https` (RFC 9110 §4.2.1,
§4.2.2): verifying TLS, or plaintext to loopback only. The `http` arm is where
the loopback decision is taken for the MCP client (`Tls.Confidential.loopback`). -/
def schemeTransport (scheme : String) : Option (Tls.Confidential × Nat) :=
  match Rfc3986.Normalize.lowerString scheme with
  | "https" => some (.verifiedTls, 443)
  | "http" => some (.loopback, 80)
  | _ => none

/-- **An `http` URL is reached on loopback only, an `https` one over verifying
TLS** — there is no third transport an MCP endpoint can have. -/
theorem schemeTransport_confidential {s : String} {c : Tls.Confidential} {n : Nat}
    (h : schemeTransport s = some (c, n)) :
    (c = .verifiedTls ∧ n = 443) ∨ (c = .loopback ∧ n = 80) := by
  unfold schemeTransport at h
  split at h
  · cases h; exact Or.inl ⟨rfl, rfl⟩
  · cases h; exact Or.inr ⟨rfl, rfl⟩
  · cases h

/-- The request target (RFC 9112 §3.2.1, origin-form): the path and query as
written, `/` for an empty path. -/
def requestTarget (u : Rfc3986.Uri) : String :=
  if u.toComponents.path.isEmpty then "/" ++ u.pathAndQuery else u.pathAndQuery

/-- **rfc9112-3.2.1-2: an empty path is sent as `/`.** RFC 9112 §3.2.1: "If the
target URI's path component is empty, the client MUST send \"/\" as the path
within the origin-form of request-target" — before the query, if there is one
(`shape_query_no_path`). -/
theorem requestTarget_empty_path (u : Rfc3986.Uri) (h : u.toComponents.path.isEmpty = true) :
    requestTarget u = "/" ++ u.pathAndQuery := by
  simp [requestTarget, h]

/-- Can formality-tls dial this host? A DNS name as written, or an IPv4 address. -/
def dialable (t : Rfc3986.Target) : Bool :=
  match t.host with
  | .ipv4 _ => true
  | .regName _ => !t.authority.host.toList.contains '%'
  | _ => false

/-- The `http`/`https` rules on what `Uri.dereference` handed back. -/
def Endpoint.ofTarget (transport : Tls.Confidential) (u : Rfc3986.Uri) (t : Rfc3986.Target) :
    Except EndpointError Endpoint :=
  if t.authority.userinfo.isSome then .error .userinfo
  else if t.authority.host.isEmpty then .error .emptyHost
  else if !dialable t then .error (.undialableHost t.authority.host)
  else if t.port = 0 ∨ 65535 < t.port then .error (.portRange t.port)
  else .ok { transport, host := t.authority.host, port := t.port.toUInt16, path := requestTarget u }

/-- A parsed URI as an endpoint. -/
def Endpoint.ofUri (ports : Rfc3986.PortPolicy) (u : Rfc3986.Uri) : Except EndpointError Endpoint :=
  match schemeTransport u.scheme with
  | none => .error (.notHttp u.scheme)
  | some (transport, dflt) =>
    match u.dereference ports dflt with
    | .error r => .error (.refused r)
    | .ok t => Endpoint.ofTarget transport u t

/-- `http://host[:port]/path` or `https://…`, with the reason it is not one. -/
def Endpoint.parseE (ports : Rfc3986.PortPolicy) (url : String) : Except EndpointError Endpoint :=
  match Rfc3986.Uri.parse? url with
  | none => .error .notUri
  | some u => Endpoint.ofUri ports u

/-- `http://host[:port]/path` or `https://…`, under a port policy. -/
def Endpoint.parseWith (ports : Rfc3986.PortPolicy) (url : String) : Option Endpoint :=
  (Endpoint.parseE ports url).toOption

/-- `http://host[:port]/path` or `https://…`. The scheme decides the
transport: verifying TLS, or loopback only. No well-known port but the
scheme's own. -/
def Endpoint.parse (url : String) : Option Endpoint := Endpoint.parseWith {} url

/-! ## What an endpoint is -/

theorem Endpoint.parseE_ok {ports : Rfc3986.PortPolicy} {url : String} {e : Endpoint}
    (h : Endpoint.parseE ports url = .ok e) :
    ∃ u transport dflt t, Rfc3986.Uri.parse? url = some u
      ∧ schemeTransport u.scheme = some (transport, dflt)
      ∧ u.dereference ports dflt = .ok t ∧ t.authority.userinfo = none
      ∧ e.host = t.authority.host ∧ e.port.toNat = t.port ∧ e.path = requestTarget u := by
  unfold Endpoint.parseE at h
  split at h
  · cases h
  · rename_i u hu
    unfold Endpoint.ofUri at h
    split at h
    · cases h
    · rename_i transport dflt hs
      split at h
      · cases h
      · rename_i t ht
        unfold Endpoint.ofTarget at h
        split at h
        · cases h
        · rename_i hui
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i hp
                cases h
                refine ⟨u, transport, dflt, t, hu, hs, ht, by simpa using hui, rfl, ?_, rfl⟩
                simp only [Nat.toUInt16, UInt16.toNat_ofNat']
                omega

/-- **A parsed URI's endpoint requests its path and query as written**
(`requestTarget`): what `parseE_ok` says of a string, for a URI already
parsed — the token endpoint the authorization flow holds as an
`Oauth.HttpsIdentifier` (`Auth.tokenEndpointOf`). -/
theorem Endpoint.ofUri_path {ports : Rfc3986.PortPolicy} {u : Rfc3986.Uri} {e : Endpoint}
    (h : Endpoint.ofUri ports u = .ok e) : e.path = requestTarget u := by
  unfold Endpoint.ofUri at h
  split at h
  · cases h
  · split at h
    · cases h
    · unfold Endpoint.ofTarget at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; rfl

/-- **RFC 3986 §3.1 / RFC 9110 §4.2.4: userinfo is flagged, not ignored.** -/
theorem Endpoint.parseE_userinfo {ports : Rfc3986.PortPolicy} {url : String} {u : Rfc3986.Uri}
    {a : Rfc3986.Authority} (hu : Rfc3986.Uri.parse? url = some u)
    (ha : u.toComponents.authority = some a) (hui : a.userinfo.isSome) :
    ∀ e, Endpoint.parseE ports url ≠ .ok e := by
  intro e h
  obtain ⟨u', _transport, _dflt, t, hu', _hs, ht, hnone, _⟩ := Endpoint.parseE_ok h
  rw [hu] at hu'
  cases hu'
  rw [Option.some.inj (ha.symm.trans (Rfc3986.Uri.dereference_ok ht).1)] at hui
  simp [hnone] at hui

/-- **RFC 3986 §3.2.2: an IPvFuture host is "address mechanism not supported"**
— the error the client reports, for an `http(s)` URL. -/
theorem Endpoint.parseE_ipvFuture {ports : Rfc3986.PortPolicy} {url : String} {u : Rfc3986.Uri}
    {a : Rfc3986.Authority} {h : String} {transport : Tls.Confidential} {dflt : Nat}
    (hu : Rfc3986.Uri.parse? url = some u) (hs : schemeTransport u.scheme = some (transport, dflt))
    (ha : u.toComponents.authority = some a) (hv : a.hostValue = .ipvFuture h) :
    Endpoint.parseE ports url = .error (.refused (.addressMechanismNotSupported h)) := by
  simp [Endpoint.parseE, hu, Endpoint.ofUri, hs, Rfc3986.Uri.dereference_ipvFuture ha hv]

/-- **RFC 3986 §7.2: a well-known port is the scheme's own, or configured.** -/
theorem Endpoint.parseWith_port {ports : Rfc3986.PortPolicy} {url : String} {e : Endpoint}
    (h : Endpoint.parseWith ports url = some e) (hlt : e.port.toNat < 1024) :
    e.port.toNat = 80 ∨ e.port.toNat = 443 ∨ e.port.toNat ∈ ports.allowed := by
  have h' : Endpoint.parseE ports url = .ok e := by
    unfold Endpoint.parseWith at h
    cases hp : Endpoint.parseE ports url <;> simp_all [Except.toOption]
  obtain ⟨u, transport, dflt, t, -, hs, ht, -, -, hport, -⟩ := Endpoint.parseE_ok h'
  have hd : dflt = 80 ∨ dflt = 443 := by
    unfold schemeTransport at hs
    split at hs <;> simp_all
  rw [hport] at hlt ⊢
  by_cases hdef : t.port = dflt
  · rcases hd with rfl | rfl
    · exact Or.inl hdef
    · exact Or.inr (Or.inl hdef)
  · exact Or.inr (Or.inr (Rfc3986.Uri.dereference_wellKnown ht hlt hdef))

/-- **RFC 3986 §7.2: the request target is sent as written** — a piece of the
URL itself (after the `/` RFC 9112 §3.2.1 puts before an empty path), so no
percent-encoding in it was decoded. -/
theorem Endpoint.parseWith_path_as_written {ports : Rfc3986.PortPolicy} {url : String} {e : Endpoint}
    (h : Endpoint.parseWith ports url = some e) :
    ∃ q, q <:+: url.toList ∧ (e.path.toList = q ∨ e.path.toList = '/' :: q) := by
  have h' : Endpoint.parseE ports url = .ok e := by
    unfold Endpoint.parseWith at h
    cases hp : Endpoint.parseE ports url <;> simp_all [Except.toOption]
  obtain ⟨u, -, -, -, hu, -, -, -, -, -, hpath⟩ := Endpoint.parseE_ok h'
  refine ⟨u.pathAndQuery.toList, Rfc3986.Uri.pathAndQuery_infix_of_parse hu, ?_⟩
  rw [hpath]
  unfold requestTarget
  split
  · exact Or.inr (by simp)
  · exact Or.inl rfl

/-! ## Examples, evaluated by the kernel -/

namespace Endpoint

/-- What `parseE` makes of a URL: host, port and request target, or the error. -/
def shape (url : String) : EndpointError ⊕ (String × Nat × String) :=
  match Endpoint.parseE {} url with
  | .ok e => .inr (e.host, e.port.toNat, e.path)
  | .error r => .inl r

set_option maxRecDepth 100000

/-- the scheme's port, the path -/
theorem shape_https_default : shape "https://mcp.example/mcp" = .inr ("mcp.example", 443, "/mcp") := by decide +kernel

/-- an empty path is sent as `/` (RFC 9112 §3.2.1) -/
theorem shape_empty_path : shape "http://127.0.0.1:9099" = .inr ("127.0.0.1", 9099, "/") := by decide +kernel

/-- either-case scheme; the target as written, no fragment (RFC 3986 §7.2) -/
theorem shape_as_written : shape "HTTP://h/a%2Fb?x=%0D%0A#frag" = .inr ("h", 80, "/a%2Fb?x=%0D%0A") := by decide +kernel

/-- a query after an empty path is the query, not the host -/
theorem shape_query_no_path : shape "http://h?q" = .inr ("h", 80, "/?q") := by decide +kernel

/-- userinfo is an error (RFC 9110 §4.2.4) -/
theorem shape_userinfo : shape "http://u@h/" = .inl .userinfo := by decide +kernel

/-- a password is an error (RFC 3986 §7.5) -/
theorem shape_password : shape "http://u:pw@h/" = .inl (.refused .password) := by decide +kernel

/-- address mechanism not supported (RFC 3986 §3.2.2) -/
theorem shape_ipvFuture : shape "http://[v1.x]/" = .inl (.refused (.addressMechanismNotSupported "[v1.x]")) := by decide +kernel

/-- formality-tls does not dial an IPv6 literal -/
theorem shape_ipv6 : shape "http://[::1]/" = .inl (.undialableHost "[::1]") := by decide +kernel

/-- SMTP's port is not HTTPS's (RFC 3986 §7.2) -/
theorem shape_wellKnown : shape "https://h:25/" = .inl (.refused (.wellKnownPort 25)) := by decide +kernel

/-- not a TCP port -/
theorem shape_portRange : shape "http://h:70000/" = .inl (.portRange 70000) := by decide +kernel

/-- an empty host (RFC 9110 §4.2.1) -/
theorem shape_emptyHost : shape "http:///p" = .inl .emptyHost := by decide +kernel

/-- not http(s) -/
theorem shape_notHttp : shape "ftp://h/" = .inl (.notHttp "ftp") := by decide +kernel

/-- not a URI -/
theorem shape_notUri : shape "http://a b/" = .inl .notUri := by decide +kernel

end Endpoint

/-! ## Requests, by who chose the URL

The authorization flow dereferences URLs it did not choose: the
`resource_metadata` a `WWW-Authenticate` header names, the authorization server
a protected-resource document names, and every endpoint in that server's own
metadata. Each is `.peer`, dialled only to addresses a `Fetch.AddressPolicy`
admits (`Tls.connectVetted`, `Tls.vettedSpec`) — so a malicious MCP server
cannot make this client its proxy into the client's private network, its
loopback services or a cloud metadata service. The provenance is a required
argument: there is no default for a call site to forget. -/

/-- A request to `url`, chosen by `prov`: the URL parsed into an endpoint
(`Endpoint.parseE`), then `Http.Bearer.requestFrom` with exactly this method,
these headers and this body. Redirects are NOT followed: a metadata document
or a token response that redirects is refused by the caller, not chased. -/
def request (prov : Tls.Provenance) (method : Rfc9110.Method) (url : String)
    (headers : List (String × String)) (body : Option ByteArray) (ports : Rfc3986.PortPolicy := {}) :
    IO (Except String Http.Response) := do
  match Endpoint.parseE ports url with
  | .error e => return .error s!"refused URL {url}: {e}"
  | .ok e => requestAt prov e method headers body

where
  /-- A request to an endpoint already parsed: its transport, host, port and
  request target, exactly. -/
  requestAt (prov : Tls.Provenance) (e : Endpoint) (method : Rfc9110.Method)
      (headers : List (String × String)) (body : Option ByteArray) : IO (Except String Http.Response) := do
    match ← Http.Bearer.requestFrom prov e.transport e.host e.port method e.path headers body with
    | .ok r => return .ok r
    | .error err => return .error (Http.HttpError.toString err)

/-- `GET url`, to a URL chosen by `prov`. -/
def get (prov : Tls.Provenance) (url : String) (ports : Rfc3986.PortPolicy := {}) :
    IO (Except String Http.Response) :=
  request prov .get url [] none ports

/-- **`get` sends a `GET`, with no header of its own and no body** — stated, so
a `get` that sent another method, a header or a body changes this equation.
The metadata steps of the authorization flow hold only this function
(`Auth.MetadataGet`): RFC 8414 §3.1 and RFC 9728 §3.1, "MUST be queried using
an HTTP GET request". -/
theorem get_eq (prov : Tls.Provenance) (url : String) (ports : Rfc3986.PortPolicy) :
    get prov url ports = request prov .get url [] none ports := rfl

/-- `POST url` with a body, its content type and extra headers, to a URL
chosen by `prov`. -/
def post (prov : Tls.Provenance) (url body contentType : String)
    (headers : Array (String × String) := #[]) (ports : Rfc3986.PortPolicy := {}) :
    IO (Except String Http.Response) :=
  request prov .post url (("content-type", contentType) :: headers.toList) (some body.toUTF8) ports

end McpHttpClient
