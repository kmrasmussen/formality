-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

-- A refusal's body is the stack's JSON value; it was
-- `Lean.Json`, which put all of `Lean` in every server's run-time closure.
public import Ndugueo.JsonText
public import Std.Http.Data.Status
public import AuthHeaders.WwwAuthenticate
public import Ndugueo.CacheControl
-- `Status.toCode`'s body, for `toCode_eq_401`: the invariant is stated on the
-- constructor, the theorem on the code a client reads.
import all Std.Http.Data.Status

public section
@[expose] section
open Std.Http
open Rfc8259 (JsonValue)

namespace Ndugueo

def badJsonJson (m : String) : JsonValue := strObj [("error", "bad_json"), ("message", m)]
def schemaViolationJson (m : String) : JsonValue :=
  strObj [("error", "schema_violation"), ("message", m)]
def badFormJson (m : String) : JsonValue := strObj [("error", "bad_form"), ("message", m)]
def badQueryJson (m : String) : JsonValue := strObj [("error", "bad_query"), ("message", m)]
def internalErrorJson : JsonValue := strObj [("error", "internal_error")]

inductive FrameworkError where
    | badJson (message : String)
    | schemaViolation (message : String)
    /-- A route declared `BodyFormat.form` and the body is not a well-formed
    `application/x-www-form-urlencoded` document of UTF-8 text. -/
    | badForm (message : String)
    /-- A bodyless route's query string cannot be read as its input: a declared
    parameter is given more than once (`Ndugueo.decodeQueryInput`). -/
    | badQuery (message : String)

/-- A refusal, as sent.

**The header channel (2026-09-27).** Until then this was status and body only,
so no refusal could carry a header — and RFC 9110 §11.6.1 says a `401` MUST
carry `WWW-Authenticate`. Every `401` in the stack was non-conformant for want
of a field, and a page that should *redirect* to a login could not say where.

The two fields added are the two the success path already has, and they are
applied by the SAME function (`Ndugueo.applyEnvelope`), so the protections the
success path has hold here too: `location` is the one way to redirect, and
`headers` may not carry `Set-Cookie`, `Location` or any other reserved or
framework-owned field, a name twice, nor a value `Std.Http` would not send as
written — such an error response is refused with a `500`
(`Ndugueo.Envelope.fieldsRefused`, 2026-11-10). An error response cannot set a cookie by the side
door any more than a success can.

**A `401` without a challenge has no inhabitant (2026-11-05).** The header
channel made a conformant `401` *possible*; it did not make a non-conformant one
impossible — `{ status := .unauthorized, body := … }` compiled, and so did the
`Basic` challenge spelled by string interpolation beside it. Now the challenges
are a field of their own, typed (`AuthHeaders.WwwAuthenticate.Challenge`, rendered by
the one renderer whose output `AuthHeaders.WwwAuthenticate.parse_render` reads back),
and `challenged` is the obligation RFC 9110 §11.6.1 / §15.5.2 put on the server:
a status whose code is 401 carries at least one. For a literal status other
than 401 the default proof discharges it; a `401` names its challenge
(`HttpErrorResponse.unauthorized`), and an error type that carries its status in
a field proves its statuses are not 401 or says which challenge a 401 gets
(`HttpErrorResponse.ofStatus`).

TheoDD-comment-required: made unrepresentable — the `challenged` field, so the
`401` the triage of 2026-11-05 found representable no longer type-checks;
`wireHeaders_challenge` states that the header `errorResult` sends carries the
challenges. -/
structure HttpErrorResponse where
    status : Status
    body : JsonValue
    /-- The `WWW-Authenticate` challenges (RFC 9110 §11.6.1), sent as one field
    rendered by `AuthHeaders.WwwAuthenticate.render` (`wireHeaders`). Empty: no
    field. Not limited to a `401`: RFC 6750 §3 puts a challenge on its `400` and
    `403` too. -/
    challenges : List AuthHeaders.WwwAuthenticate.Challenge := []
    /-- Extra response headers — the untyped channel, held to the same rules
    as the success path's (`Ndugueo.Envelope.fieldsRefused`). A challenge goes
    in `challenges`, not here. -/
    headers : List (String × String) := []
    /-- **The refusal's caching policy** (RFC 9111 §5.2.2), if it states one:
    one `Cache-Control` field, the same typed channel as a success's
    (`Ndugueo.Envelope.cacheControl`, to which `errorResult` hands it). Added
    2026-11-10 for RFC 6749 §5.1's `no-store` on token-endpoint refusals,
    which until then travelled in `headers`. -/
    cacheControl : Option CacheControl := none
    /-- Redirect target, for a refusal that sends a browser somewhere (a page
    that needs a session sends it to the login). -/
    location : Option String := none
    /-- Ask the server to bring the browser back here afterwards: the refused
    request's own path and query is appended to `location` as `next=…`
    (`Ndugueo.withReturn`). Only when both are `LocalPath`s, so the result is
    one too (`withReturn_location`), and only for a refused `GET` or `HEAD`
    (`withReturn_safe_only`): the browser comes back with a `GET`. Set by a
    sign-in refusal; the login route reads `next` back as a `LocalPath`. -/
    returnHere : Bool := false
    /-- **RFC 9110 §11.6.1: a `401` carries at least one challenge.** -/
    challenged : status = .unauthorized → challenges.isEmpty = false := by simp


/-- The `WWW-Authenticate` header name, once. -/
def wwwAuthenticateHeader : String := "www-authenticate"

/-- An RFC 9110 §11.3 challenge: `auth-scheme` with one `realm` parameter.

The realm is a quoted-string, escaped by `AuthHeaders.WwwAuthenticate.render`; a realm
with a character a quoted-string cannot carry (a control character) is dropped
rather than sent, so the header can never be malformed by a value someone
passed in. Realms here are constants. Until 2026-11-05 this spelled the header
by string interpolation and returned it as a raw `(name, value)` pair. -/
def challenge (scheme : String) (realm : String) : AuthHeaders.WwwAuthenticate.Challenge :=
  { scheme := scheme.toList
  , body := .params (if realm.toList.all AuthHeaders.WwwAuthenticate.isQChar
      then [{ name := "realm".toList, value := realm.toList }] else []) }

/-- **A `401`, with the challenge it must carry.** The constructor for the
status: there is no way to write a `401` that does not name one. -/
def HttpErrorResponse.unauthorized (challenge : AuthHeaders.WwwAuthenticate.Challenge)
    (body : JsonValue) (more : List AuthHeaders.WwwAuthenticate.Challenge := [])
    (headers : List (String × String) := []) : HttpErrorResponse :=
  { status := .unauthorized, body, challenges := challenge :: more, headers }

/-- A refusal at a status chosen at run time — an error type that carries its
status in a field — where a `401` gets `onUnauthorized`. -/
def HttpErrorResponse.ofStatus (status : Status) (body : JsonValue)
    (onUnauthorized : AuthHeaders.WwwAuthenticate.Challenge)
    (headers : List (String × String) := [])
    (cacheControl : Option CacheControl := none) : HttpErrorResponse :=
  { status, body, headers, cacheControl
  , challenges := match status with | .unauthorized => [onUnauthorized] | _ => []
  , challenged := fun h => by subst h; rfl }

/-- The headers a refusal is sent with: `WWW-Authenticate` with every
challenge (one field, RFC 9110 §11.6.1's `#challenge` list), then `headers`.
The same fields `Ndugueo.errorResult` sends, since 2026-11-07 through the
envelope's typed `challenges` channel (`Envelope.challengeHeaders`) rather
than this list; kept as the refusal's own view, for tests and logs. -/
def HttpErrorResponse.wireHeaders (e : HttpErrorResponse) : List (String × String) :=
  (if e.challenges.isEmpty then [] else
    [(wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render e.challenges)]) ++ e.headers

/-- **The only status whose code is 401 is `.unauthorized`.** `Status.other`
cannot be one: its code is not a known one (`CustomStatus.validUnknown`), and 401
is. So `challenged`, stated on the constructor, covers the code on the wire. -/
theorem toCode_eq_401 {s : Status} (h : s.toCode = 401) : s = .unauthorized := by
  cases s <;> simp_all [Status.toCode]
  rename_i c
  exact c.validUnknown (h ▸ by decide)

/-- **Every `401` is sent with its challenges in `WWW-Authenticate`** (RFC 9110
§11.6.1, §15.5.2): at least one, rendered by the renderer
`AuthHeaders.WwwAuthenticate.parse_render` proves a client reads back. -/
theorem wireHeaders_challenge (e : HttpErrorResponse) (h : e.status.toCode = 401) :
    e.challenges ≠ [] ∧
      (wwwAuthenticateHeader, AuthHeaders.WwwAuthenticate.render e.challenges) ∈ e.wireHeaders := by
  have hne := e.challenged (toCode_eq_401 h)
  refine ⟨fun h0 => by simp [h0] at hne, ?_⟩
  simp [HttpErrorResponse.wireHeaders, hne]

class ApiErrorLike (E : Type) where
    toHttpErrorResponse : E -> HttpErrorResponse

instance : ApiErrorLike FrameworkError where
    toHttpErrorResponse
    | FrameworkError.badJson m =>
        {
            status := Status.badRequest,
            body := badJsonJson m
        }
    | FrameworkError.schemaViolation m =>
        {
            status := Status.unprocessableEntity,
            body := schemaViolationJson m
        }
    | FrameworkError.badForm m =>
        {
            status := Status.badRequest,
            body := badFormJson m
        }
    | FrameworkError.badQuery m =>
        {
            status := Status.badRequest,
            body := badQueryJson m
        }

instance : ApiErrorLike Empty where
    toHttpErrorResponse := fun e => e.elim

end Ndugueo