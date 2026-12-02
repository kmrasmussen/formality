-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Route

public section
@[expose] section

/-!
# `Ndugueo.Page` — mounting a route whose response is an HTML page

Before this module, every site that served a page wrote the same eleven lines:
a one-field `PageOut` structure (so the route's `Out` has a JSON schema), two
hand-written JSON instances, and a `pageEnvelope` that sets
`body := some (.bytes MediaType.html _)`. Two applications' servers carried
byte-identical copies, down to the docstring, and a third was being written.

## There is ONE page type, and it is `HtmlPage`

This module first arrived with its
own `structure Page where html : String`. In parallel, the typed-headers work
added `Ndugueo.HtmlPage` (`Ndugueo/Reads.lean`) with the same single field. Two
agents built the same type at the same time, and a textual merge would have
kept both.

They were NOT interchangeable, and that is why this note exists. `HtmlPage`
carries an instance `ResponseKind HtmlPage := ⟨.page⟩`; every other type
defaults to `.api`. The kind decides how a route REFUSES: a page whose required
read is missing (no session) redirects the browser to sign in, while an API
answers `401`. `Page` had no such instance. So moving a session-guarded page
onto `Page` — which the merge did, for one app's compose page — would have
compiled cleanly and turned "you are sent to log in" into a bare `401`.

So `Page` is gone and everything here is stated over `HtmlPage`. A second reason
not to keep the name: an app already has its own pagination type `Page`, and
a framework `Page` makes `open Ndugueo` ambiguous.

TheoDD-comment-required: made unrepresentable — there is now a single page
type, and it is the one that carries `ResponseKind .page`, so "a page that
refuses like an API" has no inhabitant to be written with.
`HtmlPage_is_a_page` pins the instance, and fails if the instance is removed
(the low-priority `.api` default would then win).

## Why `Out` is still a structure and not `Unit`

`Route`'s `Out` must have a schema, and the OpenAPI document describes it. A
page's honest schema is "an object with an `html` string" — which is what the
route would return if a client asked for JSON — so the document stays true.
-/

namespace Ndugueo

/-- **A page is sent as HTML, byte for byte.** The two facts a caller relies on:
the body is exactly the page, and the media type is HTML. An envelope that
forgot the media type (falling back to the JSON serialisation) or sent
`MediaType.plain` fails this. -/
theorem HtmlPage.envelope_body (p : HtmlPage) :
    (HtmlPage.envelope p).body = some (.bytes Rfc9110.MediaType.html p.html) := rfl

/-- **`HtmlPage` is a page, not an API.** This is the fact the two parallel page
types disagreed on, so it is stated rather than left to an instance nobody
reads: a session-guarded page refuses by redirecting to sign in, not with `401`.
Removing the instance in `Reads.lean` makes the low-priority `.api` default
apply, and this stops holding. -/
theorem HtmlPage_is_a_page : (ResponseKind.kind (Out := HtmlPage)) = .page := rfl

/-- Mount a page route: `anyRouteWith` with the page envelope. -/
def pageRoute {Env Deps In Err : Type} [ApiType In] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In HtmlPage Err) : AnyRoute Env :=
  anyRouteWith provide HtmlPage.envelope r

/-! ## A page with a status, or a redirect — `PageResponse`

`HtmlPage` is always `200`. A form-driven site says three other things all the
time: *"no such thing: 404, and here is a page saying so"*, *"this form was
refused: 422, here it is again with the errors"*, and *"done: 303 to the thing
you made"*. One site's listings wrote this type app-locally
(`Listings/Routes.lean`, marked `FRAMEWORK GAP`), and its messaging feature
needed the same three things the day it was written. A second user is the
signal the docstring named, so it moved here.

**Generic over the URL type `Loc`.** Ndugueo does not depend on
`formality-html`, and a redirect target must not regress to `String` on the way
in: the site's `seeOther (Route.listing id).url` names its target by the
app's route vocabulary, and a `String` would admit an off-site URL. So the app
keeps its typed URL and supplies how it is written (`ToString Loc`) — the
string exists only inside `envelope`, where it becomes a `Location` header. -/

/-- The statuses a page is sent with. Named, rather than a raw code, so the set
of things a page route can say is one closed list. -/
inductive PageStatus where
  | ok | badRequest | forbidden | notFound | unprocessable | serverError
  deriving DecidableEq, Repr

def PageStatus.toStatus : PageStatus → Std.Http.Status
  | .ok => .ok
  | .badRequest => .badRequest
  | .forbidden => .forbidden
  | .notFound => .notFound
  | .unprocessable => .unprocessableEntity
  | .serverError => .internalServerError

def PageStatus.code : PageStatus → String
  | .ok => "ok" | .badRequest => "bad_request" | .forbidden => "forbidden"
  | .notFound => "not_found" | .unprocessable => "unprocessable"
  | .serverError => "server_error"

/-- What a page route produces: a page with a status, or a redirect to a URL of
the app's own type. -/
inductive PageResponse (Loc : Type) where
  | page (status : PageStatus) (html : String)
  /-- `303 See Other` — the answer to a successful POST (RFC 9110 §15.4.4: the
  client GETs the target, whatever the method was). -/
  | seeOther (location : Loc)

/-- A `PageResponse` is a page: a missing session redirects to sign in rather
than answering `401` (`run`'s refusal is resolved by this kind). -/
instance {Loc : Type} : ResponseKind (PageResponse Loc) := ⟨.page⟩

/-- The JSON field a `PageResponse`'s schema names its redirect target by. It is
a field of the route's DOCUMENTED output, not the HTTP `Location` header (which
`Envelope.location` sets, from `PageResponse.envelope`), so it is deliberately
not spelled like the header — and spelled once, here. -/
def PageResponse.redirectField : String := "redirect_to"

/-- A `PageResponse`'s JSON form, the route's documented output: `{"status",
"html"}` for a page, `{"redirect_to"}` for a redirect. Nothing decodes one; a
client receives HTML or a redirect, never this JSON. -/
instance {Loc : Type} [ToString Loc] : ApiType (PageResponse Loc) where
  encode
    | .page st html => strObj [("status", st.code), ("html", html)]
    | .seeOther to => strObj [(PageResponse.redirectField, toString to)]
  decode _ := .error (.here (.other "PageResponse is a page, not a value a client sends"))
  schema := Json.Schema.anyOfSchemas
    [strObjSchema ["status", "html"], strObjSchema [PageResponse.redirectField]]

/-- Its schema is true of it: `strObj_valid` in each alternative. -/
instance {Loc : Type} [ToString Loc] : Json.Schema.Conforms (PageResponse Loc) where
  valid
    | .page st html => Json.Schema.validateJson_anyOf_correct _ _ _ (List.Mem.head _)
        (strObj_valid [("status", st.code), ("html", html)] (by simp)) none
    | .seeOther to => Json.Schema.validateJson_anyOf_correct _ _ _ (List.Mem.tail _ (List.Mem.head _))
        (strObj_valid [(PageResponse.redirectField, toString to)] (by simp)) none

/-- How a `PageResponse` is sent. -/
def PageResponse.envelope {Loc : Type} [ToString Loc] : PageResponse Loc → Envelope
  | .page st html => { status := some st.toStatus
                     , body := some (.bytes Rfc9110.MediaType.html html)
                     , challenged := fun h => by cases st <;> cases h }
  | .seeOther to => Envelope.redirect (toString to)

/-- **A redirect is a 303 to exactly the rendered target**, and carries no body
that a browser could render instead of following it. -/
theorem PageResponse.envelope_seeOther {Loc : Type} [ToString Loc] (to : Loc) :
    (PageResponse.seeOther to).envelope.location = some (toString to)
    ∧ (PageResponse.seeOther to).envelope.status = some .seeOther
    ∧ (PageResponse.seeOther to).envelope.body = none := ⟨rfl, rfl, rfl⟩

/-- `PageResponse` refuses like a page. Removing the instance above makes the
low-priority `.api` default apply, and this stops holding — the same pin as
`HtmlPage_is_a_page`. -/
theorem PageResponse_is_a_page {Loc : Type} : (ResponseKind.kind (Out := PageResponse Loc)) = .page := rfl

/-- Mount a route producing a `PageResponse`. -/
def pageResponseRoute {Env Deps In Err Loc : Type} [ToString Loc] [ApiType In] [ApiErrorLike Err]
    (provide : Env → Deps) (r : Route Deps In (PageResponse Loc) Err) : AnyRoute Env :=
  anyRouteWith provide PageResponse.envelope r

end Ndugueo
