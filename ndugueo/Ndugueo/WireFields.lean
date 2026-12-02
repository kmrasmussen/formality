-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Status

public section
@[expose] section
open Std.Http

/-!
# `Ndugueo.WireFields` — every field a routed response is sent with, each name once

RFC 9110 §5.3 (row `rfc9110-5.3-3`): "a sender MUST NOT generate multiple field
lines with the same name in a message … unless that field's definition allows
multiple field line values to be recombined as a comma-separated list". Found
MISSING on 2026-11-10 while auditing the RFC 9110 rows, with two defects
representable
on Ndugueo's side:

* a route writing `("content-type", …)` into `Envelope.headers` sent **two**
  `Content-Type` fields, because `Std.Http`'s `json`/`text` builders set the
  type with `Headers.insert`, an append (`IndexMultiMap.insert` is
  `entries.push`);
* `Envelope.headers` could repeat any name, or repeat a name the framework
  writes itself.

## What changed

1. **The content type is in the list.** `applyEnvelope` used to fold
   `responseHeaders env` onto the builder and then let `Std.Http`'s `json` /
   `text` / the stream add `Content-Type` (and, for a stream, `Cache-Control`
   and `X-Accel-Buffering`) out of sight. Now the body is planned as data
   (`Envelope.bodyPlan`), its fields are `Envelope.typedFields`, and the body
   is written with `fromBytes`, which adds no field. So `Envelope.wireFields`
   — `responseHeaders`, `typedFields`, then the content's `Content-Type`
   (`contentTypeField`) — is **every field `applyEnvelope` puts on the
   builder**, and the theorems below are about that list.
2. **The framework-owned names are reserved** (`isFrameworkField`,
   `Ndugueo.ResponseFields`): `Content-Type`, `Content-Length`,
   `Transfer-Encoding`, `Connection`, `Keep-Alive`, `Date`, `Server`,
   `X-Accel-Buffering`, and (since the second pass, below) `Server-Timing`.
3. **The untyped channel is refused, not filtered.** `Envelope.fieldsRefused`:
   a reserved name, a field `Std.Http` would not send as written (a name it
   would rewrite, a value it would trim or drop — `untypedFieldSendable`), or
   any name twice on the wire, and `applyEnvelope` answers `500`. Until
   2026-11-10 a reserved name was dropped by `safeHeaders` and the response
   went out without it; a route that tried to set its own `Content-Type` then
   shipped its page under the framework's, which is the "HTML served as
   `text/plain`" failure `Envelope.body`'s docstring records, made silent.
   `safeHeaders` stays in `responseHeaders` — on an admitted envelope it is
   the identity, and it keeps every theorem about `responseHeaders` true of
   every envelope, refused or not.
4. **Two typed fields**, `Envelope.cacheControl` and `Envelope.allow`
   (`Ndugueo.ResponseFields`), the two that routes in this tree write by hand.

## Second pass (2026-11-10): every response is data

5. **A response is a `WireResponse`** — status, fields, content — and
   `Envelope.response` is `applyEnvelope`'s every decision as a pure function
   (the `500`s included). `WireResponse.send` (`NdugueoNative.Server`) is the one
   place a response meets `Std.Http`, and the framework's own writers — method
   refusals, `/openapi.json`, `/docs`, static files, `404`, the `400`s, the
   handler-threw `500`, a stream's `503` — plan a `WireResponse` too, where
   each was a builder chain no theorem reached. `Ndugueo.ResponseTheory`
   proves one discipline of all of them, and M6 (a JSON route's success is
   `200 application/json`, its codec's output).
6. **`Content-Type` is derived, not set**: `WireResponse` has no field for it;
   `WireResponse.lines` adds the content's. So it was moved out of
   `typedFields` and to the end of `wireFields`.
7. **A line is sent exactly, or the response is refused** (`exactField?`):
   no trim, so the line checked is the line sent, and the kernel decides it —
   the trim bypass (defect 4) is now a kernel theorem
   (`untypedFieldSendable_trimmed`), not only a wire check. One check over
   every line replaces the two over cookies and typed values, and covers
   `Location` and `WWW-Authenticate`, which a fold could drop silently.

## The `Set-Cookie` exception, and a declared strengthening

§5.3 names one exception, `Set-Cookie` (its value contains commas, so its
lines cannot be recombined; RFC 6265 §3: one field per cookie). It is the only
name that may repeat (`mayRepeat`). §5.3 also permits repeating a field whose
definition is a list (`Vary`, `Cache-Control`); **Ndugueo does not generate
that either** — strict in what we produce, which costs no peer anything. That
is a Formality strengthening (it narrows what we send, never what we accept),
and is stated where it is implemented.

## The theorems

* `wireFields_distinct` — **an admitted envelope's fields have distinct names,
  `Set-Cookie` aside**: the 5.3-3 MUST, over the list `applyEnvelope` folds.
* `typedFields_never_refused` — **an envelope that does not use the untyped
  channel is never refused**: the framework's own channels (location, the
  security headers, `WWW-Authenticate`, the content type, caching, `Allow`,
  cookies) never collide, for every envelope. This is the theorem with teeth:
  `wireFields_distinct` alone is satisfied by a refusal of everything.
* `wireFields_one_contentType` — **exactly one `Content-Type`, for every
  envelope**, refused or not, and it is the planned body's.
* `wireFields_no_later` / `wireFields_no_stdHttp` — no name a later layer
  writes is in the list; so `Server`, `Connection` and the framing are
  `Std.Http`'s alone (below), and `Server-Timing` the observer's.
  `wireFields_no_date`: nor `Date`, which the dispatcher adds after the
  envelope since 2026-11-11 (`Ndugueo.ResponseDate.routedResponse`).
* `untyped_sent_as_written` — each untyped field of an admitted envelope goes
  out under its own name, lower-cased, which is not reserved, with its value
  unchanged.
* `fieldsSpec` — a `Formality.Spec` whose counter is the append-only merge
  this framework had until 2026-11-10.

## What is not proved, and why

* **That `WireResponse.send` folds `lines`** and writes the content with
  `fromBytes`. It runs in `ContextAsync`; the theorems pin the list (and,
  since the second pass, everything else `applyEnvelope` decides), and the
  fold is one function (the "you cannot prove a function is called" limit).
  `statustest` checks the wire.
* **What `Std.Http` adds after the fold**, read in v4.35.0's source, not
  proved (its machine is `private`): `Date` and `Server` are inserted only if
  absent (`Server/Connection.lean` `prepareResponseHead`, `Protocol/H1.lean`
  identity), `Connection` is erased then set, `Content-Length` /
  `Transfer-Encoding` erased then set (`normalizeFramingHeaders`). With none
  of those names in `wireFields` (`wireFields_no_stdHttp`), each of them occurs
  at most once on the wire.
* **`Location` is still a `String`** (66 call sites, a separate branch).
  Since the second pass one that `Std.Http`
  would not send as written is refused with a `500` rather than dropped, but
  what it may point at is still each caller's business.

TheoDD-comment-required: regression theorem added — `wireFields_one_contentType`
  (exactly one `Content-Type` for every envelope) and `wireFields_distinct` /
  `typedFields_never_refused`, pinned by `fieldsSpec` whose counter is the
  append-only merge; each fails under mutation (checked: M1–M4). Defect 4 (the trim bypass), since the second
  pass: regression theorem added — `untypedFieldSendable_trimmed`, kernel
  checked, fails under mutation (M17).
-/

namespace Ndugueo

/-! ## The body, as data -/

/-- **How a response's content is written**: these characters as this media
type, these bytes as this media type, a stream a host runs while it is sent, or
a stream whose frames are a value. The text case covers JSON, a page, the
framework's own text answers and the empty content of a redirect or a
`204`/`205`/`304`; the binary case is a static file; `events` is
`Content.events` (`EventBatch`: a `text/event-stream` a host sends without
running anything). -/
inductive BodyPlan where
  | bytes (mediaType : Rfc9110.MediaType) (text : String)
  | binary (mediaType : Rfc9110.MediaType) (data : ByteArray)
  | stream (s : ResponseStream)
  | events (frames : List Whatwg.EventStream.Frame)

/-- The plan for an envelope and the route's serialised `Out`. The decisions
`applyEnvelope` made inline until 2026-11-10, in the same order: a redirect
whose body is `null` sends no content; a status that generates none (`204`,
`205`, `304`, `Envelope.generatesContent`) sends none; otherwise the
envelope's own content, or the JSON. -/
def Envelope.bodyPlan (env : Envelope) (body : String) : BodyPlan :=
  if env.location.isSome && body == "null" then .bytes .plain ""
  else if !env.generatesContent then .bytes .plain ""
  else match env.body with
    | some (.stream s) => .stream s
    | some (.events fs) => .events fs
    | some (.bytes ct p) => .bytes ct p
    | none => .bytes .json body

/-- The content's media type. -/
def BodyPlan.mediaType : BodyPlan → Rfc9110.MediaType
  | .bytes ct _ => ct
  | .binary ct _ => ct
  | .stream _ => .eventStream
  | .events _ => .eventStream

def BodyPlan.isStream : BodyPlan → Bool
  | .stream _ => true
  | .events _ => true
  | .bytes .. | .binary .. => false

/-- **The `Content-Type` field of a planned content** — the only way a
`Content-Type` gets onto a response (`WireResponse.lines`). -/
def contentTypeField (plan : BodyPlan) : String × String :=
  (contentTypeFieldName.value, plan.mediaType.render)

/-! ## The fields -/

/-- The `Cache-Control` part: the envelope's policy, or an event stream's
default (`streamCacheControl`), or none. One field at most, by construction:
a stream's default yields to a stated policy instead of being sent beside it. -/
def Envelope.cacheControlFields (env : Envelope) (plan : BodyPlan) : List (String × String) :=
  match env.cacheControl, plan.isStream with
  | some cc, _ => [(cacheControlFieldName.value, cc.render)]
  | none, true => [(cacheControlFieldName.value, streamCacheControl.render)]
  | none, false => []

/-- **The typed fields `applyEnvelope` adds after `responseHeaders`**: the
caching policy, a stream's `X-Accel-Buffering`, and `Allow`. All typed; none
from the untyped channel. (`Content-Type` is not among them since 2026-11-10:
it is the planned content's, `contentTypeField`, added by `WireResponse.lines`
to every response alike.) -/
def Envelope.typedFields (env : Envelope) (plan : BodyPlan) : List (String × String) :=
  env.cacheControlFields plan
  ++ (if plan.isStream then [(accelBufferingFieldName.value, streamAccelBuffering)] else [])
  ++ (env.allow.map fun ms => (allowFieldName.value, allowValue ms)).toList

/-- **Every field a routed response is sent with, in order**: the typed
fields, `responseHeaders` (whose last part is the security headers), the
content's `Content-Type` — exactly `WireResponse.lines` of the response
(`Envelope.response`), whose `fields` are the typed fields and
`Envelope.otherHeaders`, and whose `security` renders the rest. (Until
2026-11-14 the typed fields came after `responseHeaders`; they moved before it
when the security headers became the response's own field, rendered after its
other fields, so that this list is still the one sent.) -/
def Envelope.wireFields (env : Envelope) (body : String) : List (String × String) :=
  env.typedFields (env.bodyPlan body) ++ responseHeaders env ++ [contentTypeField (env.bodyPlan body)]

/-- **May a field line with this (lower-case) name occur more than once?**
`Set-Cookie` only: RFC 9110 §5.3's "well-known exception". -/
def mayRepeat (name : String) : Bool := name == setCookieFieldName

/-- The names of the fields that may occur once, lower-cased, in order. -/
def singletonNames (fs : List (String × String)) : List String :=
  (fs.map (·.1.toLower)).filter (!mayRepeat ·)

/-! ## A field, exactly as it is sent -/

/-- **The `Std.Http` field a line is sent as — exactly, or not at all.** The
name lower-cased (as `Std.Http` stores every name), and then neither part
changed: the name must already be a token, the value already a field value
(RFC 9110 §5.5: no leading or trailing whitespace, no control characters).

Not `Header.Name.ofString?` / `Header.Value.ofString?`, which is what the fold
used until 2026-11-10. Those **trim** before they validate, so the line that was
checked and the line that was sent could differ: `(" set-cookie", "sid=evil")`
was not a reserved name, and went out as `Set-Cookie` (defect 4). And the trim goes through `String.Slice`, which the kernel
does not reduce, so nothing about a response's fields could be decided — not
even that `Content-Type: application/json` survives the fold. This is the same
validation `Std.Http`'s `Name`/`Value` structures carry as proofs
(`IsValidHeaderName`, `IsLowerCase`, `IsValidHeaderValue`, all over
`String.toList`), with the trim left out: so it decides in the kernel, and a
line it accepts is handed to `Response.Builder.header` as it is. -/
def exactField? (f : String × String) : Option (Header.Name × Header.Value) :=
  let n := f.1.toLower
  if hn : Header.IsValidHeaderName n ∧ Internal.IsLowerCase n then
    if hv : Header.IsValidHeaderValue f.2 then some (⟨n, hn.1, hn.2⟩, ⟨f.2, hv⟩) else none
  else none

/-- Is this line sent exactly as written (name lower-cased)? -/
def fieldExact (f : String × String) : Bool := (exactField? f).isSome

/-- **Is this untyped field sent as written?** `fieldExact`: its name, lower-cased,
is a field name as it stands, and its value a field value as it stands.

The trim is the reason this exists. `Header.Name.ofString?` trims ASCII
whitespace before it lower-cases, and `isReservedHeader` only lower-cases: so
`(" set-cookie", "sid=evil")` was **not reserved** (`" set-cookie"` is not
`"set-cookie"`) and was then sent by the fold as `set-cookie` — the forged
cookie `reservedHeaderNames` exists to stop, through a leading space. Latent
(no route in the tree writes one); found 2026-11-10 while writing this check.
Since the fold sends exactly `exactField?`'s field, the name that is checked
and the name that is sent are one name (`untypedFieldSendable_trimmed`). -/
def untypedFieldSendable (f : String × String) : Bool := fieldExact f

/-- **Is this envelope refused?** `applyEnvelope` answers `500` when one of the
untyped fields is reserved or would not be sent as written, or when a name
other than `Set-Cookie` occurs twice among the fields it would send. -/
def Envelope.fieldsRefused (env : Envelope) (body : String) : Bool :=
  env.headers.any (fun f => isReservedHeader f.1 || !untypedFieldSendable f)
    || !Envelope.cookieNamesDistinct.namesDistinct (singletonNames (env.wireFields body))

/-- **Is this envelope's `Location` one Ndugueo will not send?** A value that
is not an RFC 3986 URI reference, or an `http(s)` reference with an empty host
or a userinfo (`locationValueOk`, `Ndugueo.ResponseFields`; RFC 9110 §4.2.1,
§4.2.2, §4.2.4, §10.2.2). `Location` has one source, `Envelope.location`
(`Ndugueo.WireFieldsTheory.wireFields_location`), so this is a check of every
`Location` line the response would carry. -/
def Envelope.locationRefused (env : Envelope) : Bool :=
  match env.location with
  | some l => !locationValueOk l
  | none => false

/-- **The untyped fields a response uses, by name** — the escape hatch,
counted. `handle` emits `Event.untypedFields` with these names (never the
values) and the route's target for every routed response that uses it, so the
debt is a query over the event log rather than a grep across packages. Empty
when the envelope uses typed channels only. -/
def untypedFieldNames (env : Envelope) : List String :=
  env.headers.map (·.1.toLower)

/-! ## A response, as data -/

/-- **A response, planned**: its status, its fields, its content. Every
response Ndugueo writes is one of these, sent by one function
(`WireResponse.send`, `NdugueoNative.Server`) — the routed ones (`envelopeResponse`)
and the framework's own: method refusals, `/openapi.json`, `/docs`, static
files, `404`, the `400` refusals, a stream's `503`, the handler-threw `500`.

**There is no `Content-Type` field to set.** `lines` derives it from `content`,
so a response whose type disagrees with its content, or that has none, has no
inhabitant; what remains to prove is that `fields` adds no second one, which
`Disciplined.one_contentType` gets from distinct names. -/
structure WireResponse where
  status : Status
  /-- Every field but `Content-Type` and the security headers, in order. -/
  fields : List (String × String)
  content : BodyPlan
  /-- **The security the response is sent under** (`Ndugueo.SecurityHeaders`,
  2026-11-14). Not optional, and rendered by `lines` whatever it is: a
  response without `X-Frame-Options`, `Content-Security-Policy` and
  `X-Content-Type-Options: nosniff` has no inhabitant. The default is
  `ResponseSecurity.locked` (`default-src 'none'`), what the framework's own
  answers are sent under; a routed response carries its envelope's
  (`Envelope.response`), a static file its app's (`staticResponse`). -/
  security : ResponseSecurity := .locked

/-- **Every field line the response is sent with**, in order: its fields, its
security headers (`ResponseSecurity.lines`), then its content's
`Content-Type`. `WireResponse.send` folds exactly this list; so does the
Workers host (the Worker host's `sentLines`). -/
def WireResponse.lines (w : WireResponse) : List (String × String) :=
  w.fields ++ w.security.lines ++ [contentTypeField w.content]

/-- A short text answer: this status, no field but `Content-Type: text/plain;
charset=utf-8`. What `Std.Http`'s `.text` builder wrote, now as data. -/
def WireResponse.text (status : Status) (msg : String) : WireResponse :=
  { status, fields := [], content := .bytes .plain msg }

/-- **What a routed response is sent as.** The decisions `applyEnvelope` made
inline until 2026-11-10, in the same order, now a pure function:

1. a non-final status → `500` (`Ndugueo.Status`);
2. the untyped channel carrying a reserved name, a field not sent as written,
   or any name but `Set-Cookie` twice (`fieldsRefused`) → `500`;
3. two cookies with one cookie-name (RFC 6265 §4.1.1) → `500`;
3½. a `Location` that is not an RFC 3986 URI reference, or an `http(s)` one
   with an empty host or a userinfo (`locationRefused`; RFC 9110 §4.2,
   §10.2.2; 2026-11-11) → `500`;
4. any line not sent exactly as written — a cookie, a security header, a
   `Location`, a challenge, a typed field (`fieldExact`) → `500`;
5. otherwise the envelope's status, `responseHeaders` and the typed fields, and
   the planned content.

Step 4 is one check over every line where there were two (cookie values, then
the security headers and typed fields), and it now covers `Location` and
`WWW-Authenticate` too: until 2026-11-10 a `Location` the fold refused was
dropped, and the redirect went out without one. -/
def Envelope.response (env : Envelope) (body : String) : WireResponse :=
  if env.statusRefused then
    .text .internalServerError
      s!"internal error: a route set the non-final status {Envelope.statusCode env.requestedStatus}"
  else if env.fieldsRefused body then
    .text .internalServerError
      "internal error: a route set a response field the framework owns, a field the HTTP layer would not send as written, or one field name twice"
  else if !env.cookieNamesDistinct then
    .text .internalServerError
      "internal error: two Set-Cookie fields with one cookie-name"
  else if env.locationRefused then
    .text .internalServerError
      "internal error: a Location that is not a URI reference, or an http(s) URI with an empty host or a userinfo"
  else if !(env.wireFields body).all fieldExact then
    .text .internalServerError
      "internal error: a response field the HTTP layer would not send as written (a cookie, a security header, a Location, a challenge or a typed field)"
  else
    { status := env.wireStatus
    , fields := env.typedFields (env.bodyPlan body) ++ env.otherHeaders
    , content := env.bodyPlan body
    , security := env.security }

/-- The refusal a stream over budget gets: `503`, `Retry-After` of one
heartbeat, and a JSON body saying why. Sent by `ResponseStream.respond` when no
slot is free. -/
def ResponseStream.busyResponse (rs : ResponseStream) : WireResponse :=
  { status := streamBusyStatus
  , fields := [(retryAfterFieldName.value, toString rs.budget.policy.retryAfterSecs)]
  , content := .bytes .json streamBusyBody }

/-- **What a route's result is sent as**: its envelope's response, for its body. -/
def envelopeResponse (res : RouteResult) : WireResponse :=
  res.envelope.response res.body

end Ndugueo
