-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Std.Http.Data.Headers
public import Ndugueo.OpenApi
public import Ndugueo.Reads
public import Ndugueo.CacheControl
public import Rfc3986.Reference

public section
@[expose] section

/-!
# `Ndugueo.ResponseFields` — the response fields the framework owns, and the typed ones a route may set

The response-side vocabulary that is not about security (`Ndugueo.SecurityHeaders`)
or cookies (`Rfc6265`): which field names belong to the framework, and
the small closed set of fields a route may set with a typed value.

## Why (RFC 9110 §5.3, found 2026-11-10)

`Envelope.headers : List (String × String)` is the untyped channel. Until
2026-11-10 it was guarded by a deny-list of names that have a typed channel
(`Set-Cookie`, `Location`, the security headers) and nothing else, which left
two defects representable, both found while auditing the RFC 9110 rows (row
`rfc9110-5.3-3`, "a sender MUST NOT generate multiple field lines with the same
name"):

* **`Content-Type` twice.** `Std.Http`'s body builders (`json`, `text`) set the
  content type with `Headers.insert`, which is `IndexMultiMap.insert` — an
  append (`entries.push`). A route writing `("content-type", "text/html")` into
  `headers` sent two `Content-Type` fields, and the browser chose.
* **Any name twice.** Nothing stopped `headers` from repeating a name, or from
  repeating one of the fields the framework writes itself.

## The framework-owned fields

`frameworkFieldNames` below: the fields whose value is decided by the
framework or by `Std.Http` beneath it, never by a route.

* `Content-Type` — from the body (`Envelope.body`'s media type, or JSON), in
  the one field `Envelope.typedFields` writes.
* `Content-Length`, `Transfer-Encoding` — the framing, chosen by `Std.Http`
  from the body (`normalizeFramingHeaders`, `Protocol/H1.lean`: erase, then
  insert). A route's value was silently erased; refusing it says so.
* `Connection`, `Keep-Alive` — connection management, `Std.Http`'s (it erases
  a handler's `Connection` and writes its own). Hop-by-hop (RFC 9110 §7.6.1):
  not a property of the representation, so not a route's.
* `Date` — the server's clock (RFC 9110 §6.6.1: an origin server with a clock
  MUST generate it). `Std.Http` inserts it **only if absent**, so a route's
  `Date` replaced the clock's: a route could backdate its own response. Since
  2026-11-11 the dispatcher writes it on every routed response, from the
  request's `RequestTime` (`Ndugueo.ResponseDate`).
* `Server` — `Std.Http` inserts its product token only if absent; a route
  overriding it made one route identify differently from the rest of the
  server.
* `X-Accel-Buffering` — a stream's (`Ndugueo.Stream`): whether a proxy may
  buffer an event stream is the stream machinery's decision.
* `Server-Timing` — the request observer's (`Ndugueo.serveObserved`), written
  after the response is built; reserved 2026-11-10 (`observerFieldNames`).

`Std.Http` has a constant for each of these (`Header.Name.date`, …), and this
module spelled the list with them for an hour. They are spelled as literals
instead, for a reason worth keeping: `Std.Http`'s definitions are not exposed
to importers, so a kernel-reduced proof in a downstream package (a sign-in library's
`bounceEnvelope_carries_policy` decides `isReservedHeader` on its own header)
could not see through them and failed. `Ndugueo.WireFieldsTheory` pins the
spellings against `Std.Http`'s constants (`stdHttpFieldNames_spelling`), so
the two cannot drift. `Content-Type` is `contentTypeFieldName`, the one
spelling `Ndugueo.Reads` already has.

## The typed fields

`CacheControl` and `Allow`: the two fields routes in this tree actually write
through the untyped channel today (a sign-in library, a passkey layer,
a demo authorization server: `Cache-Control`; the protocol layer: `Allow`).
Each is an
`Option` field of `Envelope`, so a route can set each **at most once by
construction** — the same shape as `csp`, `referrer`, `framing`.

Both are reserved from the untyped channel (`reservedHeaderNames`) since
2026-11-10, so each has exactly one source, its typed field
(`Ndugueo.WireFieldsTheory.wireFields_cacheControl`, `wireFields_allow`). Until
then four packages wrote them through `headers` (a sign-in library's bounce page,
a passkey layer, a demo authorization server, the protocol layer's `405`), and a
reservation would have been a runtime refusal they met in production, not a
compile error; a route setting one in both channels was refused by the
distinct-names check instead. All four moved first, then the names were
reserved.
-/

namespace Ndugueo
open Std.Http

/-! ## Names, each spelled once -/

/-- `Cache-Control` (RFC 9111 §5.2). -/
def cacheControlFieldName : Header.Name := ⟨"cache-control", by decide, by decide⟩
/-- `X-Accel-Buffering`: tells a buffering proxy (nginx) not to hold an event
stream back. Not a standard field; framework-owned. -/
def accelBufferingFieldName : Header.Name := ⟨"x-accel-buffering", by decide, by decide⟩
/-- `Allow` (RFC 9110 §10.2.1). -/
def allowFieldName : Header.Name := ⟨"allow", by decide, by decide⟩

/-- **The fields `Std.Http` writes after `applyEnvelope`**: the framing
(`Content-Length`, `Transfer-Encoding`), connection management (`Connection`,
`Keep-Alive`) and `Server`. Ndugueo never writes them
(`wireFields_no_stdHttp`), so each is `Std.Http`'s alone. (`Date` was here
until 2026-11-11: it is the dispatcher's now, `dispatcherFieldNames`.) -/
def stdHttpFieldNames : List String :=
  ["content-length", "transfer-encoding", "connection", "keep-alive", "server"]

/-- `Date` (RFC 9110 §6.6.1), lower-case as `Std.Http` stores it. Spelled as a
literal for the reason `stdHttpFieldNames` is; `stdHttpFieldNames_spelling`
pins it to `Std.Http`'s `Header.Name.date`. -/
def dateFieldName : String := "date"

/-- **The field the dispatcher writes after the envelope is planned**: `Date`,
from the request's own reading of the clock (`Ndugueo.ResponseDate`,
`routedResponse`; 2026-11-11). Until then `Std.Http` inserted it — from its
own clock, as `+0000` where RFC 9110 §5.6.7 requires `GMT`. Reserved like the
rest (`frameworkFieldNames`): a route cannot backdate its response. -/
def dispatcherFieldNames : List String := [dateFieldName]

/-- **The field the request observer writes**: `Server-Timing`
(`Ndugueo.serveObserved`, W3C Server Timing), appended with `Headers.insert`
after `handle` has built the response — so after every list the theorems are
about. Spelled as a literal for the reason `stdHttpFieldNames` is;
`Ndugueo.ResponseTheory.observerFieldNames_spelling` pins it to
`serverTimingFieldName`.

Reserved since 2026-11-10. Until then a route writing `server-timing` into
`Envelope.headers` went out with **two** `Server-Timing` lines, its own and the
observer's: §5.3 permits that for a list-valued field, but Ndugueo's declared
strengthening (`mayRepeat`: nothing repeats but `Set-Cookie`) does not, and
A load-measuring harness reads the first line only, so a route could feed it a
timing of
its choosing. -/
def observerFieldNames : List String := ["server-timing"]

/-- **The field the TLS front writes**: `Strict-Transport-Security` (RFC
6797). Ndugueo never terminates TLS — the native server speaks plain HTTP to a
front (Caddy, Cloudflare), and a Worker's response leaves through Cloudflare's
edge — so it cannot know that a response is "conveyed over secure transport"
(§7.1), and RFC 6797 §7.2 says "An HSTS Host MUST NOT include the STS header
field in HTTP responses conveyed over non-secure transport". The host that
speaks TLS to the user agent is the one that sends it, once (§7.1's "MUST
include only one such header field"). Reserved since 2026-11-14
: a route that wrote one would send it on every plain-HTTP
deployment, and a second one behind a front that sends its own.
the standards catalogue's RFC 6797 matrix records the decision. -/
def frontFieldNames : List String := ["strict-transport-security"]

/-- **The fields written after a response is planned**, by the layers beneath
the plan: `Std.Http`'s (`stdHttpFieldNames`), the observer's
(`observerFieldNames`) and the TLS front's (`frontFieldNames`, since
2026-11-14). No response Ndugueo plans carries one
(`Ndugueo.WireResponse.Disciplined`), so each is on the wire once, written by
its owner. (`Date` is not among them since 2026-11-11: the dispatcher plans it,
`dispatcherFieldNames`.) -/
def laterFieldNames : List String := stdHttpFieldNames ++ observerFieldNames ++ frontFieldNames

/-- **The fields the framework owns**: a route cannot set them through
`Envelope.headers` (`isReservedHeader`; refused with a 500,
`Envelope.fieldsRefused`). Ndugueo's own (`Content-Type`, from the body;
`X-Accel-Buffering`, a stream's), the dispatcher's (`Date`,
`dispatcherFieldNames`), `Std.Http`'s (`stdHttpFieldNames`) and the
observer's (`observerFieldNames`). See the module docstring for each one's
reason. Lower-case, as `Std.Http` stores names. -/
def frameworkFieldNames : List String :=
  [contentTypeFieldName.value, accelBufferingFieldName.value] ++ dispatcherFieldNames ++ laterFieldNames

/-- Is this one of `frameworkFieldNames`? Case-insensitive. -/
def isFrameworkField (name : String) : Bool := frameworkFieldNames.contains name.toLower

/-! ## Fields of another role (RFC 9110 §2.2)

"Within a given message, a sender MUST NOT generate protocol elements or
syntax alternatives that are only allowed to be generated by participants in
other roles (i.e., a role that the sender does not have for that message)"
(rfc9110-2.2-3). A Ndugueo response is sent by an **origin server**. The
fields below are defined for another party: a request's (the user agent's),
or an intermediary's — a proxy's or a cache's. Each is reserved from the
untyped channel (`isReservedHeader`), so `applyEnvelope` refuses a response
naming one with a `500`, and no response Ndugueo plans carries one
(`Ndugueo.WireResponse.Disciplined.serverRole`). Found 2026-11-11: until then
`Envelope.headers` admitted `("authorization", …)` or `("host", …)` on a
response, refused by nothing.

`Upgrade` is absent on purpose: a server sends it with `101`/`426` (§7.8).
`Content-Range` too: it is a response field (§14.4) as well as a request one
on `PUT`. A field defined for both roles is not a field of *another* role.

TheoDD-comment-required: regression theorem added — `wireFields_no_otherRole`
(`Ndugueo.WireFieldsTheory`) and `Disciplined.serverRole`
(`Ndugueo.ResponseTheory`), and it fails under mutation (checked: W1,
`isOtherRoleField` out of `isReservedHeader`). -/

/-- **The fields an origin server's response never carries**: request fields
(RFC 9110 §7.2 `Host`, §10.1 `Expect`/`From`/`Referer`/`TE`/`User-Agent`,
§7.6.2 `Max-Forwards`, §11.6.2 and §11.7.2 the two authorizations, §12.5 the
`Accept-*` family, §13.1 the preconditions, §14.2 `Range`; RFC 6265 §5.4
`Cookie`; RFC 6454 §7 `Origin`) and intermediary fields (§7.6.3 `Via`,
§11.7.1 and §11.7.3 a proxy's challenge and its info; RFC 9111 §5.1 `Age`;
RFC 7239 `Forwarded`). Lower-case, as `Std.Http` stores names. -/
def otherRoleFieldNames : List String :=
  [ "host", "user-agent", "referer", "from", "expect", "max-forwards", "te"
  , "authorization", "proxy-authorization"
  , "accept", "accept-charset", "accept-encoding", "accept-language"
  , "if-match", "if-none-match", "if-modified-since", "if-unmodified-since", "if-range", "range"
  , cookieFieldName.value, "origin"
  , "via", "proxy-authenticate", "proxy-authentication-info", "age", "forwarded" ]

/-- Is this a field of another role? Case-insensitive. -/
def isOtherRoleField (name : String) : Bool := otherRoleFieldNames.contains name.toLower

/-! ## `Location`: a URI reference a sender may generate (RFC 9110 §4.2, §10.2.2)

`Envelope.location` is an `Option String`: 66 call sites in 14 packages set
one, so typing the field is a cross-package change. What the dispatcher can do today, for every one of them at once, is
refuse to SEND a value that breaks a sender MUST, the way it refuses a
reserved field: `Envelope.response` answers `500` rather than write it.

The sender rules a `Location` value is held to:

* `Location = URI-reference` (§10.2.2), so it parses with RFC 3986's grammar
  (`Rfc3986.UriReference.parse?`, which is exactly Appendix A:
  `Rfc3986.UriReference.parse?_isSome_iff`) — rfc9110-2.2-2 for this field;
* an `http` or `https` URI has a non-empty host (§4.2.1, §4.2.2: "A sender
  MUST NOT generate an "http(s)" URI with an empty host identifier");
* and no userinfo (§4.2.4: "A sender MUST NOT generate the userinfo
  subcomponent (and its "@" delimiter) when an "http" or "https" URI
  reference is generated within a message as a target URI or field value").

A network-path reference (`//host/p`, no scheme) is resolved against the
response's own URI (§10.2.2, RFC 3986 §5.2.2) — an `http(s)` one, since this
is an HTTP server — so its authority is held to the same rules. A reference
with another scheme (a native app's `com.example:/cb`) has no http(s)
authority to judge.

TheoDD-comment-required: regression theorem added — `envelopeResponse_location`
and `locationSpec` (`Ndugueo.ResponseTheory`; counter: the planner without the
check), and they fail under mutation (checked: W2, W3, W4). Not yet
unrepresentable: that is the typed `Location`, a 14-package change. -/

/-- Is this scheme `http` or `https`? Case-insensitive (RFC 3986 §3.1). -/
def isHttpScheme (s : String) : Bool := s.toLower == "http" || s.toLower == "https"

/-- **An authority an http(s) URI may be generated with**: no userinfo, and a
host that is not empty. -/
def authorityGeneratable (a : Rfc3986.Authority) : Bool := a.userinfo.isNone && !a.host.isEmpty

/-- **Does this reference keep §4.2's sender rules?** An `http`/`https` URI
must have an authority that passes `authorityGeneratable`; so must a
network-path reference; any other reference has no http(s) authority. -/
def referenceGeneratable (u : Rfc3986.UriReference) : Bool :=
  match u.scheme, u.authority with
  | some s, a => if isHttpScheme s then (a.map authorityGeneratable).getD false else true
  | none, some a => authorityGeneratable a
  | none, none => true

/-- **A `Location` value Ndugueo will send**: an RFC 3986 URI reference that
keeps §4.2's sender rules. -/
def locationValueOk (v : String) : Bool :=
  match Rfc3986.UriReference.parse? v with
  | some u => referenceGeneratable u
  | none => false

/-! ## `Cache-Control` -/

-- `CacheControl` and `CacheControl.render` are in `Ndugueo.CacheControl`
-- (imported above), beneath `Ndugueo.Error`, so a refusal can carry one too.

/-! ## `Allow` -/

/-- `Allow`'s value: the methods, comma-separated (RFC 9110 §10.2.1's
`#method`). Moved here from `NdugueoNative.Server` on 2026-11-10 so the envelope's
typed `allow` field and the dispatcher's own `405` render it the same way. -/
def allowValue (ms : List Method) : String := String.intercalate ", " (ms.map Method.httpName)

end Ndugueo
