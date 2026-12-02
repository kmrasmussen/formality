-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Http.Data.Headers.Value
public import Std.Http.Data.URI.Basic
import Std.Http.Data.Headers.Basic

public section
-- Not `@[expose]`: `Origin`'s constructor is private, and a private
-- constructor's derived instances cannot be exposed. Bodies stay visible to
-- the (plain) importers.

/-!
# `Ndugueo.Origin`: an RFC 6454 origin as a value, not a string

*Built 2026-10-11.*

## Why this exists

`BaseUrl` used to be `{ scheme : String, authority : String }`. The authority
was never parsed. Every question about it was therefore a question about
characters, and characters are the wrong level for it:

* `Example.COM` and `example.com` are the same host (RFC 3986 §3.2.2: hosts
  are case-insensitive). As strings they differ.
* `http://h:80` and `http://h` are the same origin (RFC 3986 §6.2.3). As
  strings they differ.
* `BaseUrl.mismatchWarning?` read the host with `authority.splitOn ":"`. That
  returns `"["` for `[::1]:8200`, so the diagnostic silently said nothing for
  any IPv6 base URL.

The canonical-origin gate (`Ndugueo.Deployment`) compares the origin a request
names with the origin the operator configured. A string comparison there would
be exactly the stringly-typed agreement-by-convention that this framework exists
to refuse.

## What this module does

It **parses with `Std.Http`'s URI parser** (`URI.Parser.parseHostHeader`, the
same parser that validates every request's `Host` header in
`Std.Http.Protocol.H1`) and keeps the result as a structure with decidable
equality. Equality of `Origin` *is* same-origin, because the two normalisations
happen at the mint:

* the host comes from Std's `URI.Host`, whose domain-name case is
  lower-cased by construction (`DomainName` carries an `IsLowerCase` proof);
* an omitted port is filled in with the scheme's default port.

No second authority parser is written here. The project's rule against
reimplementing what exists applies, and Std's parser is the one the server
already trusts for every request.

TheoDD-comment-required: made unrepresentable. `OriginHost` is a sum of a
  lower-cased name, an `IPv4Addr` and an `IPv6Addr`, so "split the authority on
  ':' and hope" has nothing to split. The IPv6 `mismatchWarning?` defect has no
  inhabitant: the host is never a string with a colon in it.

## What the scheme is, and what it is not

`Scheme` here is the scheme **the browser uses to reach the deployment**. It is
a claim the operator makes, not something the process observes. Under the only
trust model this tree supports (`HostSource.direct`, see `Ndugueo.Deployment`)
the process cannot see whether TLS was terminated in front of it, so the
scheme is never read off a request.
-/

namespace Ndugueo

open Std Std.Http Std.Net

/-- The two schemes a browser-facing origin can have. -/
inductive Scheme where
  | http
  | https
  deriving DecidableEq, Repr, Inhabited

def Scheme.render : Scheme → String
  | .http => "http"
  | .https => "https"

/-- RFC 9110 §4.2.1 and §4.2.2. -/
def Scheme.defaultPort : Scheme → UInt16
  | .http => 80
  | .https => 443

/-- A host, normalised: a lower-cased DNS name, or an IP address as a value.

This is `Std.Http.URI.Host` with `DecidableEq`. Std's type derives only `BEq`,
and a theorem about origin equality needs `=`. The constructors correspond
one to one, and `ofStd` is the only way in from a parse. -/
inductive OriginHost where
  /-- A DNS name. Lower-case, because it came through `URI.DomainName`. -/
  | name (lower : String)
  | ipv4 (addr : IPv4Addr)
  | ipv6 (addr : IPv6Addr)
  deriving DecidableEq, Inhabited

def OriginHost.ofStd : URI.Host → OriginHost
  | .name n => .name n.val
  | .ipv4 a => .ipv4 a
  | .ipv6 a => .ipv6 a

private def hex16 (n : UInt16) : String :=
  String.ofList (Nat.toDigits 16 n.toNat)

/-- For log lines and for the `Location` of a non-public origin. **Pure**,
unlike `toString` on `IPv4Addr`/`IPv6Addr`, which call `inet_ntop` through FFI
and so cannot appear in a kernel-checked statement.

An IPv6 address is rendered uncompressed (`[0:0:0:0:0:0:0:1]`). That is a
valid spelling (RFC 4291 §2.2), but not the RFC 5952 canonical one. Nothing
that matches a string byte for byte, such as a `redirect_uri`, is built from
this function: `BaseUrl` keeps the operator's spelling for that. -/
def OriginHost.render : OriginHost → String
  | .name s => s
  | .ipv4 a => s!"{a.octets[0]}.{a.octets[1]}.{a.octets[2]}.{a.octets[3]}"
  | .ipv6 a => "[" ++ ":".intercalate (a.segments.toList.map hex16) ++ "]"

instance : Repr OriginHost where
  reprPrec h _ := .text h.render

/-- The loopback names a browser treats as **different origins** while a human
reads them as interchangeable: `localhost`, `127.0.0.0/8` and `::1`. This is
exactly the mechanism of the 2026-09-16 incident. -/
def OriginHost.isLoopback : OriginHost → Bool
  | .name s => s == "localhost"
  | .ipv4 a => a.octets[0] == 127
  | .ipv6 a => a == IPv6Addr.ofParts 0 0 0 0 0 0 0 1

/-- An origin (RFC 6454 §4): scheme, host and port, normalised so that `=` is
same-origin.

`private mk ::`, and the mints are `parse?` and `ofParts`. Both fill in an
omitted port, so `{http, h, 80}` has one representation and not two. -/
structure Origin where
  private mk ::
  scheme : Scheme
  host : OriginHost
  /-- Always explicit. An omitted port was filled in with the scheme default. -/
  port : UInt16
  deriving DecidableEq, Repr, Inhabited

/-- Build an origin from Std's parsed pieces.

`.empty` (`host:` with nothing after the colon) is refused here. RFC 3986
§6.2.3 says it is equivalent to an omitted port, and a request carrying it is
handled by `RequestHost.port`. But a *configured* origin is a string an
operator typed and that ends up in a `redirect_uri` compared byte for byte.
One spelling, refused loudly, is the same rule `BaseUrl.parse?` applies to a
trailing slash. -/
def Origin.ofParts (s : Scheme) (h : URI.Host) : URI.Port → Option Origin
  | .value n => some ⟨s, .ofStd h, n⟩
  | .omitted => some ⟨s, .ofStd h, s.defaultPort⟩
  | .empty => none

/-- Parse `host[:port]` with **Std's** `Host`-header parser, which is the one
`Std.Http` already uses to validate every request. -/
def parseAuthority? (s : String) : Option (URI.Host × URI.Port) :=
  ((URI.Parser.parseHostHeader <* Std.Internal.Parsec.eof).run s.toUTF8).toOption

/-- Split `scheme://rest`, accepting only `http` and `https`. -/
def splitScheme? (s : String) : Option (Scheme × String) :=
  if s.startsWith "https://" then some (.https, (s.drop 8).toString)
  else if s.startsWith "http://" then some (.http, (s.drop 7).toString)
  else none

/-- **Parse an origin**, `scheme://host[:port]`, with no path, no trailing
slash, no userinfo, no query and no fragment.

Each refusal is a spelling that would otherwise be quietly reinterpreted.
`parseHostHeader` does not accept `/`, `?`, `#` or `@` before end of input, so
`eof` is what refuses them. -/
def Origin.parse? (s : String) : Option Origin := do
  let (scheme, rest) ← splitScheme? s
  let (h, p) ← parseAuthority? rest
  Origin.ofParts scheme h p

/-- `scheme://host[:port]`, with the port left out when it is the default. -/
def Origin.render (o : Origin) : String :=
  s!"{o.scheme.render}://{o.host.render}" ++
    (if o.port == o.scheme.defaultPort then "" else s!":{o.port}")

/-- A comma-separated list of origins, **every one** of which must parse.

`none` on any failure, never "the ones that parsed". A list that silently loses
an entry is a configuration in which a probe gets `308` for a reason nobody
can see. Empty entries are refused for the same reason. -/
def Origin.parseList? (s : String) : Option (List Origin) :=
  (s.splitOn ",").mapM fun part => Origin.parse? part.trimAscii.toString

/-! ## The origin a request names

RFC 9110 §7.1 reconstructs a request's target URI from the request-target and
`Host`. Ndugueo sits behind no TLS of its own, so it cannot observe the
scheme (see the module docstring). What it *can* observe is the **authority**:
the absolute-form target's authority when there is one (RFC 9112 §3.2.2), and
otherwise the single `Host` field that `Std.Http` has already validated.

So this is a host and a port, kept as `URI.Port`. Whether an omitted port means
80 or 443 depends on which origin the request is being compared against, and
that comparison is `Origin.namedBy`. -/

/-- The authority a request names. -/
structure RequestHost where
  host : OriginHost
  port : URI.Port

/-- **The request's effective authority** (RFC 9110 §7.1, RFC 9112 §3.2.2).

The absolute-form authority wins. Otherwise it is the `Host` field, which
`Std.Http.Protocol.H1` has already required to be present exactly once on
HTTP/1.1 and well-formed (`hasSingleAcceptedHostHeader`). `none` covers the
remaining cases: no authority at all (HTTP/1.0 without `Host`, or an empty
`Host` value). Such a request names no origin, and the gate treats it as
naming none of ours. -/
def RequestHost.of? (target : RequestTarget) (hostFields : Array Header.Value)
    : Option RequestHost :=
  match target.authority? with
  | some a => some { host := .ofStd a.host, port := a.port }
  | none =>
      match hostFields with
      | #[v] => (Header.Host.parse v).map fun h => { host := .ofStd h.host, port := h.port }
      | _ => none

/-- The port this request names, **read against `o`'s scheme**. An omitted or
empty port means `o`'s default port (RFC 3986 §6.2.3). -/
def RequestHost.portFor (r : RequestHost) (o : Origin) : UInt16 :=
  match r.port with
  | .value n => n
  | .omitted | .empty => o.scheme.defaultPort

/-- Does this request name `o`? Host and port. The scheme is not observable
(module docstring), so it is not compared. -/
def Origin.namedBy (o : Origin) (r : RequestHost) : Bool :=
  decide (r.host = o.host) && r.portFor o == o.port

/-- The `RequestHost` a browser sends for `o`: the host, with the port written
out. A browser omits a default port, and `portFor` reads `.omitted` back as
that same default, so either spelling names `o`. This one is used to state
convergence (`Deployment.redirect_converges`). -/
def Origin.asRequestHost (o : Origin) : RequestHost :=
  { host := o.host, port := .value o.port }

end Ndugueo
