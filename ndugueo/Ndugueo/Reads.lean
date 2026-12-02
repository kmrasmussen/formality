-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Rfc6265
public import AuthHeaders.Presentation
public import Ndugueo.Error
public import Ndugueo.Credential
public import Ndugueo.OpenApi
public import Ndugueo.RequestTime
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Lemmas
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.ToString.Basic
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.Nat.ToString
public import Std.Http.Data.Headers.Name
-- `deriving Json.Encode … Json.Schema.Conforms` below: the codec and schema
-- handlers (`JsonSchema2020.Derive` registers the schema ones and meta-imports
-- `Json.Derive`, which registers the codec ones), not the whole
-- `JsonSchema2020` aggregator. Lean records no use of a deriving handler's
-- module (`Lean.ExtraModUses`), so `lake shake` and fl-needless see none: hence
-- `shake: keep` (reported upstream).
public import JsonSchema2020.Derive -- shake: keep (the `deriving` handlers below)

public section
@[expose] section

/-!
# Declared reads: the headers and cookies a route may see

## The defect this closes

A handler reached request headers through `RequestContext.cookieHeaders :
Array String` and cookies through `RequestContext.cookie? (name : String)`.
Three things were wrong with that, and they compound:

1. **A cookie was named by a `String`.** `cookie? "sesion"` compiles and
   returns `none`, and `none` reads as "not signed in" — silent, and in the
   permissive direction for anything that treats absence as a default.
2. **Nothing said which cookies a route reads.** The OpenAPI document was
   silent about every cookie and header.
3. **Cookies were parsed more than once.** The sign-in library re-parsed the raw
   header with the same fold in three places — several cookie parsers in one
   process, the request-smuggling shape.

And every request header other than `Cookie:` was dropped at the edge, so a
route could not read `Authorization` at all.

## The design

**A route declares what it reads** — `Route.reads : Reads`, a list of `Read`s —
and **the handler's context is indexed by that declaration**:
`RequestContext reads`. Every accessor takes a proof that the name it asks for
is declared, discharged by `decide` at the call site. Reading an undeclared name
is a **compile error**: there is no term that reads one, so there is nothing to
prove about one (`test/UndeclaredRead.lean` pins the refusals).

The same declaration is:

1. **what the server captures** (`capture`). Header fields: only declared ones
   are consulted. Cookies: only pieces that *claim* a declared name are kept.
   `capture_congr` is the non-interference statement — two requests that agree
   on what the route declared produce the same context — and its hypotheses are
   stated against the SAME predicates the accessors' `decide` checks
   (`declaresField`, `claims`), not against the helper `capture` happens to use;
2. **what the handler can read** (the accessors);
3. **what the OpenAPI document says** (`Reads.parameters`, `Reads.security`,
   `Reads.securitySchemes`, `Reads.cookieFamilies`).

## Cookies: comprehensive — may skip, never silently drop

A `Cookie:` line is parsed **pair by pair** (`Rfc6265.splitSemis`,
`parsePair`). Each piece is admitted or rejected with a reason, and nothing
vanishes (`Rfc6265.partition_complete`). A rejected piece whose claimed
name is a declared cookie makes that read **`malformed`** — not `absent`, and
not silently resolved to another copy — so it fails closed for that name
(`cookie_malformed`). A rejected piece claiming nothing declared cannot affect
the handler at all (`capture_ignores_undeclared`, `run_congr_undeclared`); it is
logged at the edge by `Server.handle`, by reason and length only.

`RequestContext.rejectedCookies` counts the rejections the route *can* see —
those claiming a declared name. A count over ALL rejections would let undeclared
junk change what a handler observes; `rejectionCountSpec` is exactly that
design, rejected.

## Refusals belong to reads

A `required` read cannot be constructed without a `Refusal` — `Need.required`
takes one, and `Refusal` has no default. Libraries ship the refusal with the
read (`Auth.sessionRead`), and **page vs API is derived from the route's output
type** (`ResponseKind`): a route producing `HtmlPage` gets the refusal's `page`
form (a redirect to sign in), anything else its `api` form (a `401` with
`WWW-Authenticate`). Nobody picks, so nobody picks wrong; `Read.withRefusal` is
the named override for a route that genuinely needs something else — for a
plain read; a credential read's refusal is a `CredentialRefusal`
(`Ndugueo.Credential`), and a route that needs another declares the read with
it.

## Duplicates

* **Cookies**: every value, in order (`RequestContext.cookies`), classified by
  `RequestContext.cookie` as `absent` / `one` / `repeated` / `malformed`. First
  wins only where written: `(ctx.cookies n).bind List.head?`.
* **Singleton headers** (`Authorization`, and plain headers declared
  `.singleton`): two lines are `repeated`, whatever they say (RFC 9110 §5.3).
  List-valued headers (`.list`) are read line by line with `headerValues`; the
  `Single` view is not offered for them, because several lines of a list-valued
  field are one value, not an attack.

## The trust boundary

`capture` takes the request's header fields as a function
`Header.Name → List String`. Its theorems say the context is exactly what that
function reported. Whether that is what arrived on the wire is `Std.Http`'s
parser; `Rfc9112`'s verified head parser is the replacement in waiting.
-/

namespace Ndugueo

open Std.Http

/-! ## Typed names -/

/-- An RFC 6265 `cookie-name`: an RFC 9110 `token`, case-sensitive, checked by
`decide` on the literal. The character-level token predicate is proved equal to
the cookie parser's byte class (`Rfc6265.tokenChar_is_cookie_token`). -/
structure CookieName where
  value : String
  valid : Rfc9110.isToken value.toList = true := by
    first | decide | fail "not a cookie name: RFC 6265 requires an RFC 9110 token (non-empty; letters, digits and !#$%&'*+-.^_`|~ only)"

/-- The name's bytes, as the cookie parser sees them. -/
def CookieName.bytes (n : CookieName) : List UInt8 := n.value.toUTF8.data.toList

/-- The prefix shared by a family of cookie names, such as `oidc_state_` for the
per-login pending cookies whose full name carries the state token. -/
structure CookiePrefix where
  value : String
  valid : Rfc9110.isToken value.toList = true := by
    first | decide | fail "not a cookie-name prefix: it must itself be a non-empty RFC 9110 token"

def CookiePrefix.bytes (p : CookiePrefix) : List UInt8 := p.value.toUTF8.data.toList

/-- The full name of the family member with this suffix. -/
def CookiePrefix.member (p : CookiePrefix) (suffix : String) : String := p.value ++ suffix

theorem CookiePrefix.member_bytes (p : CookiePrefix) (suffix : String) :
    (p.member suffix).toUTF8.data.toList = p.bytes ++ suffix.toUTF8.data.toList := by
  simp [member, bytes, String.toUTF8_eq_toByteArray, String.toByteArray_append]

/-! ## The request header names this module owns

Defined once, as `Header.Name`s; exempt from the stringly-typed gate by
definition prefix (`test/StringlyTyped.lean`). -/

def cookieFieldName : Header.Name := ⟨"cookie", by decide, by decide⟩
def authorizationFieldName : Header.Name := ⟨"authorization", by decide, by decide⟩
def acceptFieldName : Header.Name := ⟨"accept", by decide, by decide⟩
def contentTypeFieldName : Header.Name := ⟨"content-type", by decide, by decide⟩
/-- `Content-Range` (RFC 9110 §14.4): read by the dispatcher alone, to refuse a
partial PUT (`Ndugueo.partialPut`). -/
def contentRangeFieldName : Header.Name := ⟨"content-range", by decide, by decide⟩
/-- `From` (RFC 9110 §10.1.2): read by nothing. -/
def fromFieldName : Header.Name := ⟨"from", by decide, by decide⟩

/-- Request header names that may NOT be declared as plain string headers.

* `cookie` — read through the cookie channel, parsed once.
* `authorization` — read through `Read.authorization`, parsed into a typed
  credential. A plain read would be the untyped bypass.
* `accept`, `content-type` — content negotiation; OpenAPI 3.1 ignores a
  parameter with these names (§4.8.12.1), and the framework decides the body's
  media type at the route (`Route.bodyFormat`), not the client.
* `content-length`, `transfer-encoding`, `host`, `connection`, `te`,
  `expect`, `upgrade`, `trailer`, `keep-alive`, `proxy-connection` — message
  framing and hop-by-hop fields (RFC 9110 §7.6.1, RFC 9112 §6). They describe
  the connection, not the request; a handler that branched on
  `Content-Length` or `Transfer-Encoding` would be a second opinion about
  framing, which is the disagreement request smuggling is built on.
* `content-range` — Ndugueo supports no partial PUT, so the dispatcher refuses
  every PUT that carries one with `400` before any handler runs (RFC 9110
  §14.5, `handleAdmitted_partialPut`). Reserved so that no route can read it
  and half-implement one: a route that applied a partial body as a whole
  replacement is the corruption §14.5 warns of.
* `from` — RFC 9110 §10.1.2: "A server SHOULD NOT use the From header field
  for access control or authentication", since its value is visible to anyone
  observing the request and is often logged. Unreadable by a route, so no
  route can use it for anything (`Theory.run_ignores_from`). A guardrail:
  the field is an unauthenticated claim a developer might mistake for an
  identity.

Reserved, not merely unsupported: when one gets a typed read it moves out of
this list and into a `Read` constructor. -/
def reservedRequestHeaders : List Header.Name :=
  [ cookieFieldName, authorizationFieldName, acceptFieldName, contentTypeFieldName
  , ⟨"content-length", by decide, by decide⟩, ⟨"transfer-encoding", by decide, by decide⟩
  , ⟨"host", by decide, by decide⟩, ⟨"connection", by decide, by decide⟩
  , ⟨"te", by decide, by decide⟩, ⟨"expect", by decide, by decide⟩
  , ⟨"upgrade", by decide, by decide⟩, ⟨"trailer", by decide, by decide⟩
  , ⟨"keep-alive", by decide, by decide⟩, ⟨"proxy-connection", by decide, by decide⟩
  , contentRangeFieldName, fromFieldName ]

/-- May this name be declared as a plain string header? -/
def plainHeaderOk (n : Header.Name) : Bool :=
  !reservedRequestHeaders.any (·.value == n.value)

/-- Security Scheme keys must match `^[a-zA-Z0-9\.\-_]+$` (OpenAPI 3.1 §4.8.7.1),
and a credential cookie's key is `cookie_<name>`. So a credential cookie's name
is restricted further — by a proof at the declaration, not by escaping, because
an escape that is not injective would let two cookies share a scheme. -/
def schemeKeyOk (l : List Char) : Bool :=
  l.all fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')
    || c == '.' || c == '-' || c == '_'

/-! ## Page or API — derived from the output type -/

/-- What a route produces, for the purpose of refusing it. -/
inductive Kind where
  /-- A document a browser renders. A refusal redirects. -/
  | page
  /-- A value a program reads. A refusal is a status with a machine-readable
  body and, for `401`, a challenge. -/
  | api
  /-- A sequence of values sent over time as `text/event-stream`
  (`Ndugueo.EventStream`). Refused in the API form: an `EventSource` follows a
  redirect, and the sign-in page at the end of it is HTML it cannot read, so a
  redirect would turn "you are not signed in" into a stream that silently
  never starts. -/
  | eventStream
  deriving DecidableEq, Repr

/-- The kind of response a route's `Out` type is.

Every type is `api`, by a low-priority instance, except `HtmlPage`, which is
`page`. So the kind follows from the type a route declares; there is no
per-route switch to forget. -/
class ResponseKind (Out : Type) where
  kind : Kind

instance (priority := low) instResponseKindApi {Out : Type} : ResponseKind Out := ⟨.api⟩

/-- A rendered HTML page, as a route's output. The framework's one type that
means "a browser reads this" — which is what makes a missing session a redirect
to sign in rather than a `401`. Sent with `text/html` by `HtmlPage.envelope`. -/
structure HtmlPage where
  html : String
  deriving Json.Encode, Json.Decode, Json.LawfulCodec, Json.Schema.HasSchema, Json.Schema.Conforms

instance : ResponseKind HtmlPage := ⟨.page⟩

/-! ## Refusals -/

/-- How a route refuses a request that lacks a required read — in both forms,
chosen by the route's `Kind`. No default: a required read names its refusal. -/
structure Refusal where
  /-- For a route producing a page. Typically a `303` to where the missing
  thing can be obtained (a login). -/
  page : HttpErrorResponse
  /-- For a route producing a value. Typically `401` with `WWW-Authenticate`,
  or `400`. -/
  api : HttpErrorResponse

/-- The same refusal whatever the route produces. -/
def Refusal.uniform (e : HttpErrorResponse) : Refusal := ⟨e, e⟩

/-- The form for a route of this kind. -/
def Refusal.pick (r : Refusal) : Kind → HttpErrorResponse
  | .page => r.page
  | .api | .eventStream => r.api

/-- A plain `400` naming the missing read — for an ordinary required header or
cookie. Named, so a route that uses it has said so. -/
def Refusal.badRequest (name : String) : Refusal :=
  .uniform { status := .badRequest
           , body := strObj [("error", "missing_required_read"), ("name", name)] }

/-! ### The shape of a refusal, as the OpenAPI document publishes it

(2026-11-11.)
A refusal's body is the route's business; what a client must be told is the
status it may answer, whether it then carries `WWW-Authenticate` (RFC 9110
§11.6.1: a `401` always does, `CredentialRefusal`'s `400`/`403` may) and
whether it redirects. That is a `ResponseShape`: what `AnyRoute.toOperation`
publishes of a refusal, and what a route DECLARES of a check whose refusals
cannot be read off its value — a screen or a guard is a function — so that
the declaration is both the document's source and a proof obligation
(`Route.screenDeclared`, `AnyRoute.guardDeclared`). -/

/-- What the document publishes of one response a route may send instead of
its success: the status code, the auth-scheme of each `WWW-Authenticate`
challenge (empty: no such field), and whether it carries `Location`. Body and
challenge parameters are left out on purpose — they may name the request
(`error_description`, `scope`), so a declaration fixing them would forbid what
RFC 6750 §3 asks a resource server to send. -/
structure ResponseShape where
  code : UInt16
  challenges : List String := []
  redirects : Bool := false
  deriving DecidableEq, Repr

/-- The shape of a response as sent: `errorResult` sends `status`, one
`WWW-Authenticate` with `challenges` when there are any, and `Location` when
`location` is set (`HttpErrorResponse.wireHeaders`, `Ndugueo.errorResult`). -/
def HttpErrorResponse.shape (e : HttpErrorResponse) : ResponseShape :=
  { code := e.status.toCode
  , challenges := e.challenges.map fun c => String.ofList c.scheme
  , redirects := e.location.isSome }

/-- The shape's challenges are empty exactly when the response's are: the
document describes `WWW-Authenticate` for a shape exactly when the response
sends one. -/
theorem HttpErrorResponse.shape_challenges_eq_nil (e : HttpErrorResponse) :
    e.shape.challenges = [] ↔ e.challenges = [] := by
  simp [HttpErrorResponse.shape]

/-- A `Refusal`'s shape, in both forms. -/
structure RefusalShape where
  page : ResponseShape
  api : ResponseShape
  deriving DecidableEq, Repr

/-- The same shape whatever the route produces (`Refusal.uniform`'s). -/
def RefusalShape.uniform (s : ResponseShape) : RefusalShape := ⟨s, s⟩

/-- The form a route of this kind sends — `Refusal.pick`'s choice. -/
def RefusalShape.pick (s : RefusalShape) : Kind → ResponseShape
  | .page => s.page
  | .api | .eventStream => s.api

def Refusal.shape (f : Refusal) : RefusalShape := ⟨f.page.shape, f.api.shape⟩

/-- **Picking commutes with taking the shape**: the shape of what a route of
`k` sends is the declared shape's `k` form. -/
@[simp] theorem Refusal.shape_pick (f : Refusal) (k : Kind) : (f.pick k).shape = f.shape.pick k := by
  cases k <;> rfl

/-- **What a guard declares it may refuse with.** `undeclared` is the guard
written before declarations existed (2026-11-11): its refusals are a
function's, not readable off its value, so the document says so (a `default`
response) instead of listing statuses it cannot know. `declared shapes`
is a promise the route's type holds it to (`AnyRoute.guardDeclared`). -/
inductive RefusalDecl where
  | undeclared
  | declared (shapes : List RefusalShape)
  deriving DecidableEq, Repr

/-- The shapes the declaration admits: every shape, when undeclared. -/
def RefusalDecl.Admits : RefusalDecl → RefusalShape → Prop
  | .undeclared, _ => True
  | .declared ss, s => s ∈ ss

/-- The shapes the declaration lists (none, when undeclared). -/
def RefusalDecl.shapes : RefusalDecl → List RefusalShape
  | .undeclared => []
  | .declared ss => ss

def RefusalDecl.isDeclared : RefusalDecl → Bool
  | .undeclared => false
  | .declared _ => true

/-- A declared declaration admits only the shapes it lists. -/
theorem RefusalDecl.mem_of_admits {d : RefusalDecl} {s : RefusalShape}
    (hd : d.isDeclared = true) (h : d.Admits s) : s ∈ d.shapes := by
  cases d with
  | undeclared => cases hd
  | declared ss => exact h

/-- Whether the framework refuses a request that lacks the read, and how. -/
inductive Need where
  | required (refusal : Refusal)
  | optional

def Need.isRequired : Need → Bool
  | .required _ => true
  | .optional => false

/-! ### Credential reads: refused by type (rfc9110-11.4-1, 2026-11-11)

A credential read's refusal is not a `Refusal` but a `CredentialRefusal` for
the read's own channel (`Ndugueo.Credential`), refusing a `missing`
credential: so its API form is a `401` with a challenge that fits the read,
by construction. A `400` or a `403` for a missing credential — what a
`Refusal` admitted — has no inhabitant. -/

/-- The two forms of a credential refusal, as the `Refusal` a route's kind
picks from. -/
def CredentialRefusal.toRefusal {k : CredentialKind} (r : CredentialRefusal k) : Refusal :=
  ⟨r.page, r.api⟩

/-- A route that is not a page gets the API form. -/
theorem CredentialRefusal.pick_api {k : CredentialKind} (r : CredentialRefusal k)
    (kind : Kind) (h : kind ≠ .page) : r.toRefusal.pick kind = r.api := by
  cases kind with
  | page => exact absurd rfl h
  | api => rfl
  | eventStream => rfl

/-- **Whether a credential read is required, and how its absence is refused**:
with a `CredentialRefusal` for the read's channel whose fault is `missing`
(`by rfl` where it is written). -/
inductive CredentialNeed (k : CredentialKind) where
  | required (refusal : CredentialRefusal k)
      (missing : refusal.fault = .missing := by
        first | rfl | fail "a required credential read refuses a MISSING credential (RFC 9110 §11.4): its refusal's fault is `.missing`, a 401")
  | optional

def CredentialNeed.isRequired {k : CredentialKind} : CredentialNeed k → Bool
  | .required .. => true
  | .optional => false

/-- The need, as the generic `Need` the dispatcher's presence check reads. -/
def CredentialNeed.toNeed {k : CredentialKind} : CredentialNeed k → Need
  | .required r _ => .required r.toRefusal
  | .optional => .optional

theorem CredentialNeed.toNeed_isRequired {k : CredentialKind} (n : CredentialNeed k) :
    n.toNeed.isRequired = n.isRequired := by
  cases n <;> rfl

/-- **A `Need` as a credential need, when its refusal is one** — the bridge for
a credential read still written with a `Refusal` (`Read.auth`). The API form
must be a `401` whose first challenge fits `k`, sent as written, with no other
field; the page form either a `303` to a location (the sign-in), or a `401` of
the same shape — then the page form becomes the API form. The body is the API
form's. `none` for anything else: such a `Need` is not a credential refusal,
and `Read.auth`'s proof obligation fails at the declaration. -/
def Need.credential? (k : CredentialKind) : Need → Option (CredentialNeed k)
  | .optional => some .optional
  | .required f =>
    match hs : f.api.status, hc : f.api.challenges with
    | .unauthorized, c :: more =>
      if hfit : k.fits c = true then
        if hsend : challengesSendable (c :: more) = true then
          if f.api.headers.isEmpty && f.api.cacheControl.isNone && f.api.location.isNone
              && !f.api.returnHere then
            let signIn? : Option (Option SignIn) :=
              match f.page.status, f.page.location with
              | .seeOther, some l =>
                if f.page.challenges.isEmpty && f.page.headers.isEmpty && f.page.cacheControl.isNone
                then some (some { location := l, returnHere := f.page.returnHere }) else none
              | .unauthorized, none =>
                if f.page.challenges == f.api.challenges && f.page.headers.isEmpty
                    && f.page.cacheControl.isNone && !f.page.returnHere
                then some none else none
              | _, _ => none
            signIn?.map fun s =>
              .required { fault := .missing, challenge := c, more, body := f.api.body, signIn := s
                        , fits := hfit, sendable := hsend }
          else none
        else none
      else none
    | _, _ => none

/-! ## What a route declares -/

/-- Whether a header field may appear on several lines as one value. -/
inductive Arity where
  /-- RFC 9110 §5.3: one line. A second line is an error. -/
  | singleton
  /-- A comma-separated list; several lines are one value in order. -/
  | list
  deriving DecidableEq, Repr

/-- One header or cookie a route reads. -/
inductive Read where
  /-- An ordinary cookie. Documented as an `in: cookie` parameter. -/
  | cookie (name : CookieName) (need : Need) (description : Option String)
  /-- A credential carried in a cookie, under any ONE of these names. Several
  names so a deployment can accept `__Host-session` behind TLS and `session`
  on plain http without either being a variable `decide` cannot see. Documented
  as one `apiKey` scheme per name, any one of which satisfies the requirement. -/
  | credentialCookie (names : List CookieName) (need : CredentialNeed .cookie) (description : String)
      (keyOk : names.all (fun n => schemeKeyOk n.value.toList) = true)
      (nonempty : names.isEmpty = false)
  /-- Every cookie whose name starts with this prefix. Never required: a family
  has no single member whose absence could be refused. -/
  | cookieFamily (pre : CookiePrefix) (description : String)
  /-- An ordinary header, read as a string. The name may not be reserved. -/
  | header (name : Header.Name) (arity : Arity) (need : Need) (description : Option String)
      (plain : plainHeaderOk name = true)
  /-- The `Authorization` header, parsed into a typed credential. A well-formed
  credential under a scheme not listed is `undeclaredScheme`. -/
  | authorization (schemes : List AuthHeaders.Authorization.Scheme)
      (need : CredentialNeed (.authorization schemes))
      (nonempty : schemes.isEmpty = false)

def Read.plainCookie (name : CookieName) (need : Need := .optional)
    (description : Option String := none) : Read := .cookie name need description

def Read.session (names : List CookieName) (need : CredentialNeed .cookie) (description : String)
    (keyOk : names.all (fun n => schemeKeyOk n.value.toList) = true := by
      first | decide | fail "a credential cookie's name must match [A-Za-z0-9._-]+ so it can key an OpenAPI security scheme")
    (nonempty : names.isEmpty = false := by decide) : Read :=
  .credentialCookie names need description keyOk nonempty

def Read.family (pre : CookiePrefix) (description : String) : Read := .cookieFamily pre description

def Read.plainHeader (name : Header.Name) (arity : Arity := .singleton) (need : Need := .optional)
    (description : Option String := none)
    (plain : plainHeaderOk name = true := by
      first | decide | fail "this header is reserved (cookie, authorization, content negotiation, framing or hop-by-hop) and cannot be read as a plain string") :
    Read := .header name arity need description plain

/-- An `Authorization` read whose refusal is typed: a `CredentialRefusal` for
these schemes. -/
def Read.credentialAuthorization (schemes : List AuthHeaders.Authorization.Scheme)
    (need : CredentialNeed (.authorization schemes))
    (nonempty : schemes.isEmpty = false := by decide) : Read :=
  .authorization schemes need nonempty

/-- An `Authorization` read written with a `Need`. A required one's refusal
must be a credential refusal for these schemes (`Need.credential?`): a `401`
whose challenge names one of them — checked by `decide` where the read is
declared, so a `400` or `403` for a missing credential does not compile. -/
def Read.auth (schemes : List AuthHeaders.Authorization.Scheme) (need : Need)
    (nonempty : schemes.isEmpty = false := by decide)
    (credential : (need.credential? (.authorization schemes)).isSome = true := by
      first | decide | fail "a required `Authorization` read is refused with a credential refusal (RFC 9110 §11.4): a 401 whose first challenge names one of the read's schemes, sent as written, with no other field — use `CredentialRefusal`") :
    Read :=
  .authorization schemes ((need.credential? _).get credential) nonempty

/-- The read's need. -/
def Read.need? : Read → Option Need
  | .cookie _ n _ | .header _ _ n _ _ => some n
  | .credentialCookie _ n _ _ _ | .authorization _ n _ => some n.toNeed
  | .cookieFamily .. => none

/-- The credential channel a read reads, if it is a credential read. -/
def Read.credentialKind? : Read → Option CredentialKind
  | .credentialCookie .. => some .cookie
  | .authorization s _ _ => some (.authorization s)
  | _ => none

/-- **A credential read's required refusal is a credential refusal for its own
channel, refusing a missing credential** — for every read, by the
constructors' types. -/
theorem Read.credential_refusal (r : Read) {k : CredentialKind} (hk : r.credentialKind? = some k)
    {f : Refusal} (h : r.need? = some (.required f)) :
    ∃ cr : CredentialRefusal k, cr.fault = .missing ∧ f = cr.toRefusal := by
  cases r with
  | credentialCookie ns need d ok ne =>
    simp only [Read.credentialKind?, Option.some.injEq] at hk; subst hk
    cases need with
    | required cr hm =>
      simp only [Read.need?, CredentialNeed.toNeed, Option.some.injEq, Need.required.injEq] at h
      exact ⟨cr, hm, h.symm⟩
    | optional => simp [Read.need?, CredentialNeed.toNeed] at h
  | authorization s need ne =>
    simp only [Read.credentialKind?, Option.some.injEq] at hk; subst hk
    cases need with
    | required cr hm =>
      simp only [Read.need?, CredentialNeed.toNeed, Option.some.injEq, Need.required.injEq] at h
      exact ⟨cr, hm, h.symm⟩
    | optional => simp [Read.need?, CredentialNeed.toNeed] at h
  | _ => simp [Read.credentialKind?] at hk

/-- **The override.** Replace a required read's refusal — for a route that
genuinely needs a different answer than the library's. Named, so that it is
visible in review; an optional read is returned unchanged. -/
def Read.withRefusal (r : Read) (refusal : Refusal)
    (_plain : r.credentialKind? = none := by
      first | rfl | fail "a credential read's refusal is a `CredentialRefusal` (RFC 9110 §11.4): declare the read with the one you want") :
    Read :=
  let swap : Need → Need := fun | .required _ => .required refusal | .optional => .optional
  match r with
  | .cookie n need d => .cookie n (swap need) d
  | .cookieFamily p d => .cookieFamily p d
  | .header n a need d p => .header n a (swap need) d p
  -- Unreachable by `_plain`: a credential read's refusal is a
  -- `CredentialRefusal`, and a `Refusal` could be the `403` it rules out.
  | .credentialCookie .. | .authorization .. => r

/-- A route's declaration. -/
abbrev Reads := List Read

/-! ### Membership, as `Bool`s `decide` can evaluate on a literal declaration -/

/-- The exact cookie names a read names. -/
def Read.exactCookieNames : Read → List String
  | .cookie n _ _ => [n.value]
  | .credentialCookie ns _ _ _ _ => ns.map (·.value)
  | _ => []

def Reads.declaresCookie (rs : Reads) (n : CookieName) : Bool :=
  rs.any fun r => r.exactCookieNames.contains n.value

def Reads.declaresFamily (rs : Reads) (p : CookiePrefix) : Bool :=
  rs.any fun r => match r with
    | .cookieFamily q _ => q.value == p.value
    | _ => false

def Reads.declaresHeader (rs : Reads) (n : Header.Name) : Bool :=
  rs.any fun r => match r with
    | .header m _ _ _ _ => m.value == n.value
    | _ => false

def Reads.declaresSingletonHeader (rs : Reads) (n : Header.Name) : Bool :=
  rs.any fun r => match r with
    | .header m .singleton _ _ _ => m.value == n.value
    | _ => false

def Reads.declaresAuthorization (rs : Reads) : Bool :=
  rs.any fun r => match r with
    | .authorization .. => true
    | _ => false

/-- **A non-cookie header field the route declared.** The predicate the
header-edge theorems are stated against — built from the same `declaresHeader`
and `declaresAuthorization` the accessors demand, not from the list `capture`
iterates. -/
def Reads.declaresField (rs : Reads) (n : Header.Name) : Bool :=
  rs.declaresHeader n || (n.value == authorizationFieldName.value && rs.declaresAuthorization)

def Reads.authorizationSchemes (rs : Reads) : List AuthHeaders.Authorization.Scheme :=
  rs.flatMap fun r => match r with
    | .authorization s _ _ => s
    | _ => []

def Reads.readsCookies (rs : Reads) : Bool :=
  rs.any fun r => match r with
    | .cookie .. | .credentialCookie .. | .cookieFamily .. => true
    | _ => false

/-- **Does a cookie piece claiming these name bytes concern the route?** Exactly
a declared name, or inside a declared family. The predicate the cookie-edge
theorems are stated against. -/
def Reads.claims (rs : Reads) (nm : List UInt8) : Bool :=
  rs.any fun r => match r with
    | .cookie n _ _ => n.bytes == nm
    | .credentialCookie ns _ _ _ _ => ns.any (·.bytes == nm)
    | .cookieFamily p _ => p.bytes.isPrefixOf nm
    | _ => false

/-- The header fields `capture` consults, other than `Cookie:`. -/
def Reads.fieldNames (rs : Reads) : List Header.Name :=
  rs.filterMap fun r => match r with
    | .header n _ _ _ _ => some n
    | .authorization .. => some authorizationFieldName
    | _ => none

/-! ### Well-formedness, checked where the route is written

`Route.readsOk` demands this, by `decide`, so a declaration that documents one
thing twice or lets a family swallow a declared name does not compile. -/

def Read.prefixes : Read → List String
  | .cookieFamily p _ => [p.value]
  | _ => []

def Read.headerValue? : Read → Option String
  | .header n _ _ _ _ => some n.value
  | _ => none

def Read.isAuthorization : Read → Bool
  | .authorization .. => true
  | _ => false

/-- A declaration is well-formed when:

* no cookie name is declared twice — not as two plain cookies, and not as a
  plain cookie and a credential (the same cookie as both a parameter and a
  security scheme);
* no family prefix is a prefix of a declared exact name (the family would
  alias it: family `s` reads `session`), nor of another family;
* no header is declared twice (a duplicate `(name, in)` parameter);
* `Authorization` is declared at most once. -/
def Reads.wellFormed (rs : Reads) : Bool :=
  let exact := rs.flatMap Read.exactCookieNames
  let fams := rs.flatMap Read.prefixes
  let hdrs := rs.filterMap Read.headerValue?
  decide exact.Nodup
  && fams.all (fun p => exact.all fun e => !p.toList.isPrefixOf e.toList)
  && decide (fams.Pairwise fun a b => !a.toList.isPrefixOf b.toList && !b.toList.isPrefixOf a.toList)
  && decide hdrs.Nodup
  && decide ((rs.filter Read.isAuthorization).length ≤ 1)

/-! ## What a handler is given for a read -/

/-- A single-valued read, with the duplicate and malformed cases kept visible. -/
inductive Single (α : Type) where
  | absent
  | one (v : α)
  /-- Two or more. The values are withheld: which one is "right" is the
  question an attacker who planted the second one wants answered in their
  favour. -/
  | repeated (count : Nat)
  /-- Present, but at least one copy did not parse. Never resolved to another
  copy. -/
  | malformed
  deriving Repr, DecidableEq

def Single.ofList {α : Type} : List α → Single α
  | [] => .absent
  | [v] => .one v
  | vs => .repeated vs.length

def Single.toOption {α : Type} : Single α → Option α
  | .one v => some v
  | _ => none

/-- Classify the `Authorization` field lines a request carried. -/
def classifyAuthorization (schemes : List AuthHeaders.Authorization.Scheme) :
    List String → AuthHeaders.Authorization.Presentation
  | [] => .absent
  | [v] =>
    match AuthHeaders.Authorization.parse v with
    | .error e => .invalid e
    | .ok c => if schemes.contains c.scheme then .present c else .undeclaredScheme c.scheme
  | _ :: _ :: rest => .repeated (rest.length + 2)

/-! ## The cookie edge -/

/-- Every piece of every `Cookie:` line, in order. HTTP/2 may split cookies
across lines (RFC 9113 §8.2.3), so lines are concatenated. -/
def cookieSegments (lines : List String) : List (List UInt8) :=
  lines.flatMap fun l => Rfc6265.splitSemis l.toUTF8.data.toList

/-- The pieces the route may see: those claiming a declared name. -/
def relevantSegments (rs : Reads) (segs : List (List UInt8)) : List (List UInt8) :=
  segs.filter fun p => rs.claims (Rfc6265.claimedName p)

/-- The pieces claiming exactly this name. -/
def ownSegments (nm : List UInt8) (segs : List (List UInt8)) : List (List UInt8) :=
  segs.filter fun p => Rfc6265.claimedName p == nm

/-- An admitted piece's value. `none` for a rejected piece (and, defensively,
for a value that is not UTF-8 — impossible for `cookie-octet`s, which are ASCII,
but a `none` here fails closed rather than asserting that). -/
def okValue (p : List UInt8) : Option String :=
  match Rfc6265.parsePair p with
  | .ok (_, v) => String.fromUTF8? (ByteArray.mk v.toArray)
  | .error _ => none

/-- **What a request says about one cookie name**: every value in order, or
`none` if any piece claiming the name was rejected. -/
def readingOf (nm : List UInt8) (segs : List (List UInt8)) : Option (List String) :=
  let own := ownSegments nm segs
  if own.all (fun p => (okValue p).isSome) then some (own.filterMap okValue) else none

/-! ## The context a handler receives -/

/-- What a handler can learn about the request beyond its typed input, **indexed
by what its route declared**.

The constructor is private: the only way to build one is `capture`, the function
the dispatcher calls. The captured fields are private too, so the accessors —
each demanding a membership proof — are the only way in. -/
structure RequestContext (reads : Reads) where
  private mk ::
  /-- Decoded query parameters, in the order they appeared. -/
  query : Array (String × String)
  /-- The request body, exactly as received. See `Route.bodyFormat`. -/
  rawBody : String
  private segs : List (List UInt8)
  private fields : List (Header.Name × List String)
  /-- **The dispatcher's reading of the clocks for this request**
  (`Ndugueo.RequestTime`), or `none` for a context the dispatcher did not
  build — a test's `capture`, say. Never a default: `RequestTime` has no value
  but a reading, so an expiry check that wants "now" takes it from here and,
  given `none`, has nothing to compare with but its own refusal
  (`RequestContext.isBefore`). The context `AnyRoute.run` builds carries the
  `RawRequest`'s (`Ndugueo.AnyRoute.prepare_time`), which `handleAdmitted`
  stamps with the reading it took (2026-11-10). -/
  time? : Option RequestTime

/-- **The server edge.** `fieldLines n` is every field line under `n`, in order.
Only declared fields are consulted, and only cookie pieces that claim a declared
name are kept. No reading of the clocks (`time? = none`): what a test builds,
and every expiry check on it refuses. The dispatcher's is `captureAt`. -/
@[no_expose] def capture (reads : Reads) (query : Array (String × String))
    (fieldLines : Header.Name → List String) (rawBody : String) : RequestContext reads :=
  ⟨query, rawBody,
   if reads.readsCookies then relevantSegments reads (cookieSegments (fieldLines cookieFieldName))
   else [],
   reads.fieldNames.map fun n => (n, fieldLines n), none⟩

/-- **The server edge, at a time** — what the dispatcher builds
(`RawRequest.context`): what `capture` captures, carrying the given reading.
Public, and harmless: a `RequestTime` cannot be made, only passed on. The
non-interference theorems below (`capture_congr`,
`capture_ignores_undeclared`) are stated for it, at every time. -/
@[no_expose] def captureAt (time? : Option RequestTime) (reads : Reads)
    (query : Array (String × String)) (fieldLines : Header.Name → List String)
    (rawBody : String) : RequestContext reads :=
  ⟨query, rawBody,
   if reads.readsCookies then relevantSegments reads (cookieSegments (fieldLines cookieFieldName))
   else [],
   reads.fieldNames.map fun n => (n, fieldLines n), time?⟩

/-- **The body a context carries is the body captured**, unread: a handler's
form or JSON decoding sees exactly the request's bytes. -/
theorem capture_rawBody (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) : (capture rs q f b).rawBody = b := by
  unfold capture; rfl

/-- **`capture` is `captureAt` without a reading.** -/
theorem capture_eq_captureAt (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) : capture rs q f b = captureAt none rs q f b := by
  unfold capture captureAt; rfl

/-- **The context carries the reading it was given.** -/
theorem captureAt_time (t : Option RequestTime) (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) : (captureAt t rs q f b).time? = t := by
  unfold captureAt; rfl

/-- **…and a test's carries none**, so an expiry check on it refuses. -/
theorem capture_time (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) : (capture rs q f b).time? = none := by
  unfold capture; rfl

/-- A context carrying nothing. -/
def RequestContext.empty (reads : Reads) : RequestContext reads :=
  capture reads #[] (fun _ => []) ""

/-- **Is this request strictly before `deadline`** (Unix seconds, the world's
clock — `RequestTime.isBefore`)? The dispatcher's reading for this request,
and **`false` when the context carries none**: a check made on a context the
dispatcher did not stamp refuses, rather than comparing with a default.

The expiry check a guard makes — `ctx.isBefore exp` — for which the
environment-field pattern (`now : Nat := 0`, refreshed per request) compared
with the Unix epoch whenever the refresh was missing, and so accepted every
token (`Ndugueo.TimeTheory.expirySpec`, whose counter is that clock). -/
def RequestContext.isBefore {reads : Reads} (c : RequestContext reads) (deadline : Nat) : Bool :=
  match c.time? with
  | some t => t.isBefore deadline
  | none => false

private def lookupField (fields : List (Header.Name × List String)) (n : Header.Name) :
    List String :=
  match fields.find? (·.1 == n) with
  | some (_, vs) => vs
  | none => []

namespace RequestContext

variable {rs : Reads}

/-- Every value of a declared cookie, in order; `none` if a piece claiming the
name was rejected (the read is malformed). First-wins, where genuinely wanted,
is `(ctx.cookies n).bind List.head?` — visibly a choice. -/
@[no_expose] def cookies (c : RequestContext rs) (n : CookieName)
    (_h : rs.declaresCookie n = true := by
      first | decide | fail "this route does not declare this cookie — add it to the route's `reads`") :
    Option (List String) :=
  readingOf n.bytes c.segs

/-- A declared cookie, classified. -/
def cookie (c : RequestContext rs) (n : CookieName)
    (h : rs.declaresCookie n = true := by
      first | decide | fail "this route does not declare this cookie — add it to the route's `reads`") :
    Single String :=
  match c.cookies n h with
  | none => .malformed
  | some vs => .ofList vs

/-- Every value of the family member `p.member suffix`; `none` if malformed. -/
@[no_expose] def familyCookies (c : RequestContext rs) (p : CookiePrefix) (suffix : String)
    (_h : rs.declaresFamily p = true := by
      first | decide | fail "this route does not declare this cookie family — add it to the route's `reads`") :
    Option (List String) :=
  readingOf (p.member suffix).toUTF8.data.toList c.segs

/-- A family member, classified. -/
def familyCookie (c : RequestContext rs) (p : CookiePrefix) (suffix : String)
    (h : rs.declaresFamily p = true := by
      first | decide | fail "this route does not declare this cookie family — add it to the route's `reads`") :
    Single String :=
  match c.familyCookies p suffix h with
  | none => .malformed
  | some vs => .ofList vs

/-- How many cookie pieces claiming a declared name were rejected. Undeclared
junk is not counted here — it is logged at the edge — because counting it would
let it change what a handler observes (`rejectionCountSpec`). -/
@[no_expose] def rejectedCookies (c : RequestContext rs) : Nat :=
  (c.segs.filter fun p => (okValue p).isNone).length

/-- Every line of a declared header, in order. -/
@[no_expose] def headerValues (c : RequestContext rs) (n : Header.Name)
    (_h : rs.declaresHeader n = true := by
      first | decide | fail "this route does not declare this header — add it to the route's `reads`") :
    List String :=
  lookupField c.fields n

/-- A declared singleton header, classified. Not offered for list-valued
headers, whose several lines are one value. -/
@[no_expose] def header (c : RequestContext rs) (n : Header.Name)
    (_h : rs.declaresSingletonHeader n = true := by
      first | decide | fail "this route does not declare this header as a singleton — declare it, or read a list-valued header with `headerValues`") :
    Single String :=
  .ofList (lookupField c.fields n)

/-- The `Authorization` field, parsed and classified. -/
@[no_expose] def authorization (c : RequestContext rs)
    (_h : rs.declaresAuthorization = true := by
      first | decide | fail "this route does not declare `Authorization` — add `Read.auth` to the route's `reads`") :
    AuthHeaders.Authorization.Presentation :=
  classifyAuthorization rs.authorizationSchemes (lookupField c.fields authorizationFieldName)

/-! ### The head of a request — what a pre-authentication screen sees

`Route.screen` decides from the head of a request alone, before the required
reads, the guard and the decoder (`AnyRoute.Check.screen`). What it is handed
is this: the same declared fields, cookies and query as the context the guard
receives, with **no body** and **no reading of the clocks**. So "a screen does
not read the body" and "a screen does not consult the clock" are not
disciplines a screen keeps: the body and the time are not in its argument
(`head_rawBody`, `head_time`), and every accessor answers on the head exactly
as on the full context (`head_header` and its siblings). -/

/-- **The head of this context**: its declared fields, cookies and query, with
the body emptied and the reading of the clocks removed. -/
@[no_expose] def head (c : RequestContext rs) : RequestContext rs :=
  { c with rawBody := "", time? := none }

/-- The head carries no body. -/
theorem head_rawBody (c : RequestContext rs) : c.head.rawBody = "" := by unfold head; rfl

/-- The head carries no reading of the clocks: an expiry check on it refuses. -/
theorem head_time (c : RequestContext rs) : c.head.time? = none := by unfold head; rfl

/-- The head carries the query. -/
theorem head_query (c : RequestContext rs) : c.head.query = c.query := by unfold head; rfl

/-- A declared singleton header reads the same on the head. -/
theorem head_header (c : RequestContext rs) (n : Header.Name)
    (h : rs.declaresSingletonHeader n = true) : c.head.header n h = c.header n h := by
  unfold head header; rfl

/-- A declared header's lines read the same on the head. -/
theorem head_headerValues (c : RequestContext rs) (n : Header.Name)
    (h : rs.declaresHeader n = true) : c.head.headerValues n h = c.headerValues n h := by
  unfold head headerValues; rfl

/-- A declared cookie reads the same on the head. -/
theorem head_cookies (c : RequestContext rs) (n : CookieName) (h : rs.declaresCookie n = true) :
    c.head.cookies n h = c.cookies n h := by
  unfold head cookies; rfl

/-- `Authorization` reads the same on the head. -/
theorem head_authorization (c : RequestContext rs) (h : rs.declaresAuthorization = true) :
    c.head.authorization h = c.authorization h := by
  unfold head authorization; rfl

end RequestContext

/-- **The head of what the dispatcher captures does not depend on the body or
the reading**: it is the capture of the query and the fields alone. -/
theorem captureAt_head (t : Option RequestTime) (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) :
    (captureAt t rs q f b).head = captureAt none rs q f "" := by
  unfold captureAt RequestContext.head; rfl

/-! ## Required reads -/

/-- Is the read present in what was captured? A cookie is present when some
piece claims its name (even a malformed one: presence is not validity — the
handler sees `malformed` and fails closed). A family is always "present"; it is
never required. -/
@[no_expose] def Read.presentIn (segs : List (List UInt8)) (fields : List (Header.Name × List String)) :
    Read → Bool
  | .cookie n _ _ => !(ownSegments n.bytes segs).isEmpty
  | .credentialCookie ns _ _ _ _ => ns.any fun n => !(ownSegments n.bytes segs).isEmpty
  | .cookieFamily .. => true
  | .header n _ _ _ _ => !(lookupField fields n).isEmpty
  | .authorization .. => !(lookupField fields authorizationFieldName).isEmpty

/-- The refusal of a required read that is absent, if any. -/
def Read.refusalIfAbsent (segs : List (List UInt8)) (fields : List (Header.Name × List String))
    (r : Read) : Option Refusal :=
  match r.need? with
  | some (.required f) => if r.presentIn segs fields then none else some f
  | _ => none

/-- Is this read present in the context? (`Read.presentIn` over the captured
data, which is private.) -/
@[no_expose] def RequestContext.hasRead {rs : Reads} (c : RequestContext rs) (r : Read) : Bool :=
  r.presentIn c.segs c.fields

/-- The first required read this request lacks, as the refusal for a route of
this kind. Checked by `AnyRoute.run` BEFORE the provider: it is cheaper, and it
is what the OpenAPI `required` claims. -/
@[no_expose] def RequestContext.missingRequired {rs : Reads} (kind : Kind) (c : RequestContext rs) :
    Option HttpErrorResponse :=
  (rs.findSome? (Read.refusalIfAbsent c.segs c.fields)).map (·.pick kind)

/-! ## The OpenAPI projection -/

def Read.toParameter : Read → Option Parameter
  | .cookie n need d => some { name := n.value, location := .cookie
                             , required := need.isRequired, description := d }
  | .header n _ need d _ => some { name := n.value, location := .header
                                 , required := need.isRequired, description := d }
  | _ => none

def Read.securitySchemes : Read → List SecurityScheme
  | .credentialCookie ns _ _ _ _ => ns.map fun n => .cookie n.value
  | .authorization s _ _ => s.map .http
  | _ => []

/-- A credential read: whether it is required, and the scheme keys any ONE of
which satisfies it. -/
def Read.credential? (r : Read) : Option (Bool × List String) :=
  match r with
  | .credentialCookie _ need _ _ _ => some (need.isRequired, r.securitySchemes.map SecurityScheme.key)
  | .authorization _ need _ => some (need.isRequired, r.securitySchemes.map SecurityScheme.key)
  | _ => none

/-- **The refusals a declaration's required reads carry**: each required read's
`Refusal`, which `missingRequired` answers with when the read is absent. A
value in the declaration, so the document reads it off directly — nothing to
declare twice (`missingRequired_shape`). -/
def Reads.requiredRefusals (rs : Reads) : List Refusal :=
  rs.filterMap fun r => match r.need? with
    | some (.required f) => some f
    | _ => none

def Reads.parameters (rs : Reads) : List Parameter := rs.filterMap Read.toParameter

def Reads.cookieFamilies (rs : Reads) : List CookieFamilyDoc :=
  rs.filterMap fun r => match r with
    | .cookieFamily p d => some { prefix_ := p.value, description := d }
    | _ => none

/-- Every choice of one key from each list: the AND of several ORs. -/
def andOfOrs : List (List String) → List (List String)
  | [] => [[]]
  | keys :: rest => keys.flatMap fun k => (andOfOrs rest).map (k :: ·)

/-- The operation's `security` field.

* No credential reads: omitted.
* None required: the empty requirement `{}` (anonymous access) plus each
  optional credential alone.
* Some required: every alternative satisfies every required read
  (`andOfOrs`); then, for each optional credential key, each of those
  alternatives *with* it — so an optional credential beside a required one is
  still referenced (review finding: `bearerAuth` was defined and never used). -/
def Reads.security (rs : Reads) : Option (List (List String)) :=
  let creds := rs.filterMap Read.credential?
  if creds.isEmpty then none
  else
    let required := (creds.filter (·.1)).map (·.2)
    let optional := (creds.filter (!·.1)).flatMap (·.2)
    if required.isEmpty then some ([] :: optional.map ([·]))
    else
      let base := andOfOrs required
      some (base ++ optional.flatMap fun k => base.map (· ++ [k]))

def Reads.securitySchemes (rs : Reads) : List SecurityScheme :=
  rs.flatMap Read.securitySchemes

/-! ## Theorems: the cookie edge -/

private theorem ownSegments_relevant (rs : Reads) (nm : List UInt8) (h : rs.claims nm = true)
    (segs : List (List UInt8)) :
    ownSegments nm (relevantSegments rs segs) = ownSegments nm segs := by
  unfold ownSegments relevantSegments
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases hp : Rfc6265.claimedName p = nm
  · simp [hp, h]
  · simp [hp]

private theorem readingOf_relevant (rs : Reads) (nm : List UInt8) (h : rs.claims nm = true)
    (segs : List (List UInt8)) :
    readingOf nm (relevantSegments rs segs) = readingOf nm segs := by
  simp only [readingOf, ownSegments_relevant rs nm h]

private theorem claims_of_declaresCookie {rs : Reads} {n : CookieName}
    (h : rs.declaresCookie n = true) : rs.claims n.bytes = true := by
  simp only [Reads.declaresCookie, List.any_eq_true] at h
  obtain ⟨r, hr, hm⟩ := h
  simp only [Reads.claims, List.any_eq_true]
  refine ⟨r, hr, ?_⟩
  cases r with
  | cookie m _ _ =>
    simp only [Read.exactCookieNames, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] at hm
    simp [CookieName.bytes, hm]
  | credentialCookie ns _ _ _ _ =>
    simp only [Read.exactCookieNames, List.contains_iff_mem, List.mem_map] at hm
    obtain ⟨m, hm, heq⟩ := hm
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨m, hm, by simp [CookieName.bytes, heq]⟩
  | _ => simp [Read.exactCookieNames] at hm

private theorem claims_of_declaresFamily {rs : Reads} {p : CookiePrefix} (s : String)
    (h : rs.declaresFamily p = true) :
    rs.claims (p.member s).toUTF8.data.toList = true := by
  simp only [Reads.declaresFamily, List.any_eq_true] at h
  obtain ⟨r, hr, hm⟩ := h
  simp only [Reads.claims, List.any_eq_true]
  refine ⟨r, hr, ?_⟩
  cases r with
  | cookieFamily q _ =>
    simp only [beq_iff_eq] at hm
    simp only [CookiePrefix.member_bytes, CookiePrefix.bytes, hm]
    simp [List.isPrefixOf_iff_prefix]
  | _ => simp at hm

private theorem readsCookies_of_claims {rs : Reads} {nm : List UInt8}
    (h : rs.claims nm = true) : rs.readsCookies = true := by
  simp only [Reads.claims, List.any_eq_true] at h
  obtain ⟨r, hr, hm⟩ := h
  simp only [Reads.readsCookies, List.any_eq_true]
  refine ⟨r, hr, ?_⟩
  cases r <;> simp_all

/-- **A declared cookie's reading is exactly what the request's `Cookie:` lines
say about that name** — every value in order, or `none` if any piece claiming
it was rejected — computed over ALL pieces, so the edge's filtering loses
nothing the route may see. -/
theorem cookies_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : CookieName)
    (h : rs.declaresCookie n = true) :
    (capture rs q f b).cookies n h = readingOf n.bytes (cookieSegments (f cookieFieldName)) := by
  have hc := claims_of_declaresCookie h
  simp only [RequestContext.cookies, capture, readsCookies_of_claims hc, ite_true]
  exact readingOf_relevant rs _ hc _

theorem familyCookies_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (p : CookiePrefix) (s : String)
    (h : rs.declaresFamily p = true) :
    (capture rs q f b).familyCookies p s h
      = readingOf (p.member s).toUTF8.data.toList (cookieSegments (f cookieFieldName)) := by
  have hc := claims_of_declaresFamily s h
  simp only [RequestContext.familyCookies, capture, readsCookies_of_claims hc, ite_true]
  exact readingOf_relevant rs _ hc _

/-- **A rejected piece claiming a declared name makes that read `malformed`** —
whatever other copies say. Fails closed; never resolved to another copy. -/
theorem cookie_malformed (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : CookieName)
    (h : rs.declaresCookie n = true) (p : List UInt8)
    (hp : p ∈ cookieSegments (f cookieFieldName))
    (hname : Rfc6265.claimedName p = n.bytes) (hbad : okValue p = none) :
    (capture rs q f b).cookie n h = .malformed := by
  unfold RequestContext.cookie
  rw [cookies_capture]
  have hnot : ((ownSegments n.bytes (cookieSegments (f cookieFieldName))).all
      fun p => (okValue p).isSome) = false := by
    rw [List.all_eq_false]
    exact ⟨p, List.mem_filter.mpr ⟨hp, by simp [hname]⟩, by simp [hbad]⟩
  simp [readingOf, hnot]

/-! ### Non-interference -/

/-- **A header field the edge consults is a declared one** — stated against the
accessors' predicates. The review's mutation (`fieldNames` also emitting
`accept` for an `Authorization` read) breaks this, and with it `capture_congr`. -/
theorem fieldNames_sound (rs : Reads) (n : Header.Name) (h : n ∈ rs.fieldNames) :
    rs.declaresField n = true := by
  simp only [Reads.fieldNames, List.mem_filterMap] at h
  obtain ⟨r, hr, hn⟩ := h
  simp only [Reads.declaresField, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  cases r with
  | header m a need d pl =>
    simp only [Option.some.injEq] at hn; subst hn
    left
    simp only [Reads.declaresHeader, List.any_eq_true]
    exact ⟨_, hr, by simp⟩
  | authorization s need ne =>
    simp only [Option.some.injEq] at hn; subst hn
    right
    refine ⟨rfl, ?_⟩
    simp only [Reads.declaresAuthorization, List.any_eq_true]
    exact ⟨_, hr, rfl⟩
  | _ => simp at hn

/-- **Non-interference at the edge.** Two requests that agree on every declared
header field, and whose `Cookie:` pieces claiming a declared name are the same,
produce the same context — whatever undeclared headers they carry, and whatever
undeclared (malformed or not) cookie pieces. Both hypotheses are stated against
`declaresField` and `claims`, the predicates membership is checked with. -/
theorem capture_congr (t : Option RequestTime) (rs : Reads) (q : Array (String × String))
    (b : String) (f g : Header.Name → List String)
    (hfields : ∀ n, rs.declaresField n = true → f n = g n)
    (hcookies : relevantSegments rs (cookieSegments (f cookieFieldName))
      = relevantSegments rs (cookieSegments (g cookieFieldName))) :
    captureAt t rs q f b = captureAt t rs q g b := by
  simp only [captureAt]
  congr 1
  · rw [hcookies]
  · apply List.map_congr_left
    intro n hn
    rw [hfields n (fieldNames_sound rs n hn)]

/-- Undeclared cookie pieces are invisible to the edge: appending pieces that
claim nothing declared — malformed or not — changes nothing it keeps. -/
theorem relevant_append_undeclared (rs : Reads) (segs junk : List (List UInt8))
    (hj : ∀ p ∈ junk, rs.claims (Rfc6265.claimedName p) = false) :
    relevantSegments rs (segs ++ junk) = relevantSegments rs segs := by
  unfold relevantSegments
  rw [List.filter_append]
  have : junk.filter (fun p => rs.claims (Rfc6265.claimedName p)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [hj p hp]
  rw [this, List.append_nil]

/-- `cookie` is never a declared field: it is reserved. -/
theorem cookie_not_declaredField (rs : Reads) : rs.declaresField cookieFieldName = false := by
  cases h : rs.declaresField cookieFieldName with
  | false => rfl
  | true =>
    exfalso
    simp only [Reads.declaresField, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with hn | ⟨hn, _⟩
    · simp only [Reads.declaresHeader, List.any_eq_true] at hn
      obtain ⟨r, _, hm⟩ := hn
      cases r with
      | header m _ _ _ pl =>
        simp only [beq_iff_eq] at hm
        have : plainHeaderOk m = false := by
          simp only [plainHeaderOk, Bool.not_eq_false', List.any_eq_true, beq_iff_eq]
          exact ⟨cookieFieldName, by simp [reservedRequestHeaders], hm.symm⟩
        rw [this] at pl; cases pl
      | _ => simp at hm
    · simp [cookieFieldName, authorizationFieldName] at hn

/-- **An extra `Cookie:` line of undeclared junk changes nothing.** -/
theorem capture_ignores_undeclared (t : Option RequestTime) (rs : Reads)
    (q : Array (String × String)) (b : String)
    (f : Header.Name → List String) (junk : String)
    (hj : ∀ p ∈ Rfc6265.splitSemis junk.toUTF8.data.toList,
      rs.claims (Rfc6265.claimedName p) = false) :
    captureAt t rs q (fun n => if n == cookieFieldName then f n ++ [junk] else f n) b
      = captureAt t rs q f b := by
  apply capture_congr
  · intro n hn
    by_cases hc : n = cookieFieldName
    · subst hc; rw [cookie_not_declaredField] at hn; cases hn
    · simp [hc]
  · simp only [beq_self_eq_true, ite_true, cookieSegments, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact relevant_append_undeclared rs _ _ hj

/-! ### The edges, as `Formality.Spec`s -/

/-- What a cookie-piece filter must do: keep only claimed pieces, and keep every
claimed piece — for every name the route claims, the pieces claiming it are
exactly the request's. -/
def CookieEdgeSound (keep : Reads → List (List UInt8) → List (List UInt8)) : Prop :=
  ∀ rs segs,
    (∀ p ∈ keep rs segs, rs.claims (Rfc6265.claimedName p) = true) ∧
    (∀ nm, rs.claims nm = true → ownSegments nm (keep rs segs) = ownSegments nm segs)

theorem relevantSegments_sound : CookieEdgeSound relevantSegments := by
  intro rs segs
  exact ⟨fun p hp => (List.mem_filter.mp hp).2, fun nm h => ownSegments_relevant rs nm h segs⟩

/-- The plausible wrong edge: keep every piece and let the handler look up what
it wants — the edge before 2026-09-27. -/
def keepAllSegments (_rs : Reads) (segs : List (List UInt8)) : List (List UInt8) := segs

theorem keepAll_rejected : ¬ CookieEdgeSound keepAllSegments := by
  intro h
  have := (h [] ["x=1".toUTF8.data.toList]).1 "x=1".toUTF8.data.toList
    (List.mem_singleton_self _)
  simp [Reads.claims] at this

def cookieEdgeSpec : Formality.Spec (Reads → List (List UInt8) → List (List UInt8)) :=
  { prop := CookieEdgeSound, impl := relevantSegments, satisfies := relevantSegments_sound
  , counter := keepAllSegments, rejects := keepAll_rejected }

/-- What the context's rejection count must satisfy: appending undeclared junk
does not change it. -/
def CountIgnoresUndeclared (count : Reads → List (List UInt8) → Nat) : Prop :=
  ∀ rs segs junk, (∀ p ∈ junk, rs.claims (Rfc6265.claimedName p) = false) →
    count rs (segs ++ junk) = count rs segs

/-- The count the context exposes: rejected pieces the route can see. -/
def visibleRejections (rs : Reads) (segs : List (List UInt8)) : Nat :=
  ((relevantSegments rs segs).filter fun p => (okValue p).isNone).length

theorem visibleRejections_ok : CountIgnoresUndeclared visibleRejections := by
  intro rs segs junk hj
  simp only [visibleRejections, relevant_append_undeclared rs segs junk hj]

/-- The plausible wrong reading of "their count is visible on the context":
count every rejected piece. Then a request's undeclared junk changes what a
handler observes — the channel non-interference exists to close. -/
def allRejections (_rs : Reads) (segs : List (List UInt8)) : Nat :=
  (segs.filter fun p => (okValue p).isNone).length

theorem allRejections_rejected : ¬ CountIgnoresUndeclared allRejections := by
  intro h
  have := h [] [] ["\"junk\"".toUTF8.data.toList] (by intro p hp; simp at hp; subst hp; rfl)
  -- The junk piece has no `=`, so RFC 6265's pair grammar refuses it.
  obtain ⟨e, he⟩ := Rfc6265.parsePair_error_of_no_eq (p := "\"junk\"".toUTF8.data.toList)
    (by decide)
  have hj : okValue "\"junk\"".toUTF8.data.toList = none := by unfold okValue; rw [he]
  simp [allRejections] at this
  exact this (by simpa using hj)

def rejectionCountSpec : Formality.Spec (Reads → List (List UInt8) → Nat) :=
  { prop := CountIgnoresUndeclared, impl := visibleRejections, satisfies := visibleRejections_ok
  , counter := allRejections, rejects := allRejections_rejected }

theorem rejectedCookies_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (h : rs.readsCookies = true) :
    (capture rs q f b).rejectedCookies = visibleRejections rs (cookieSegments (f cookieFieldName)) := by
  simp [RequestContext.rejectedCookies, capture, h, visibleRejections]

/-- The field lines under one name, from a request's header list. -/
def fieldLinesOf (hs : List (Header.Name × String)) (n : Header.Name) : List String :=
  hs.filterMap fun (m, v) => if m == n then some v else none

/-- What an edge keeps of a header list, given the names it consults. -/
def selectFields (names : Reads → List Header.Name) (rs : Reads)
    (hs : List (Header.Name × String)) : List (Header.Name × List String) :=
  (names rs).map fun n => (n, fieldLinesOf hs n)

private theorem capture_fields (rs : Reads) (q : Array (String × String))
    (hs : List (Header.Name × String)) (b : String) :
    (capture rs q (fieldLinesOf hs) b).fields = selectFields Reads.fieldNames rs hs := rfl

/-- An edge keeps only fields the route declared — `declaresField`, the
accessors' predicate. -/
def OnlyDeclaredFields
    (edge : Reads → List (Header.Name × String) → List (Header.Name × List String)) : Prop :=
  ∀ rs hs, ∀ p ∈ edge rs hs, rs.declaresField p.1 = true

theorem selectFields_onlyDeclared : OnlyDeclaredFields (selectFields Reads.fieldNames) := by
  intro rs hs p hp
  simp only [selectFields, List.mem_map] at hp
  obtain ⟨n, hn, rfl⟩ := hp
  exact fieldNames_sound rs n hn

/-- The plausible wrong edge the review named: an `Authorization` read that also
pulls in `Accept` — the helper grew one name, and a statement defined via the
helper would not notice. -/
def leakyFieldNames (rs : Reads) : List Header.Name :=
  rs.flatMap fun r => match r with
    | .header n _ _ _ _ => [n]
    | .authorization .. => [authorizationFieldName, acceptFieldName]
    | _ => []

theorem leaky_rejected : ¬ OnlyDeclaredFields (selectFields leakyFieldNames) := by
  intro h
  have := h [.auth [.basic] .optional] [] (acceptFieldName, [])
    (by simp [selectFields, leakyFieldNames, fieldLinesOf, Read.auth])
  revert this
  decide

def headerEdgeSpec : Formality.Spec
    (Reads → List (Header.Name × String) → List (Header.Name × List String)) :=
  { prop := OnlyDeclaredFields, impl := selectFields Reads.fieldNames
  , satisfies := selectFields_onlyDeclared
  , counter := selectFields leakyFieldNames, rejects := leaky_rejected }

/-! ## Theorems: headers -/

private theorem lookupField_map (names : List Header.Name) (f : Header.Name → List String)
    (n : Header.Name) (h : names.any (·.value == n.value) = true) :
    lookupField (names.map fun m => (m, f m)) n = f n := by
  induction names with
  | nil => simp at h
  | cons m rest ih =>
    by_cases hm : m = n
    · subst hm; simp [lookupField]
    · have hne : (m == n) = false := by simp [hm]
      have hrest : rest.any (·.value == n.value) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at h
        rcases h with h | h
        · exact absurd (Header.Name.ext (by simpa using h)) hm
        · exact h
      have := ih hrest
      simp only [lookupField, List.map_cons, List.find?_cons, hne] at this ⊢
      exact this

private theorem fieldNames_of_header {rs : Reads} {n : Header.Name}
    (h : rs.declaresHeader n = true) : rs.fieldNames.any (·.value == n.value) = true := by
  simp only [Reads.declaresHeader, List.any_eq_true] at h
  obtain ⟨r, hr, hm⟩ := h
  simp only [Reads.fieldNames, List.any_eq_true, List.mem_filterMap]
  cases r with
  | header m _ _ _ _ => exact ⟨m, ⟨_, hr, rfl⟩, hm⟩
  | _ => simp at hm

private theorem declaresHeader_of_singleton {rs : Reads} {n : Header.Name}
    (h : rs.declaresSingletonHeader n = true) : rs.declaresHeader n = true := by
  simp only [Reads.declaresSingletonHeader, Reads.declaresHeader, List.any_eq_true] at h ⊢
  obtain ⟨r, hr, hm⟩ := h
  refine ⟨r, hr, ?_⟩
  cases r with
  | header m a _ _ _ => cases a <;> simp_all
  | _ => simp at hm

private theorem fieldNames_of_authorization {rs : Reads}
    (h : rs.declaresAuthorization = true) :
    rs.fieldNames.any (·.value == authorizationFieldName.value) = true := by
  simp only [Reads.declaresAuthorization, List.any_eq_true] at h
  obtain ⟨r, hr, hm⟩ := h
  simp only [Reads.fieldNames, List.any_eq_true, List.mem_filterMap]
  cases r with
  | authorization s need ne => exact ⟨authorizationFieldName, ⟨_, hr, rfl⟩, by simp⟩
  | _ => simp at hm

/-- **A declared header's lines are exactly the lines the request carried.** -/
theorem headerValues_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : Header.Name)
    (h : rs.declaresHeader n = true) :
    (capture rs q f b).headerValues n h = f n := by
  simp only [RequestContext.headerValues, capture]
  exact lookupField_map _ f n (fieldNames_of_header h)

theorem header_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : Header.Name)
    (h : rs.declaresSingletonHeader n = true) :
    (capture rs q f b).header n h = Single.ofList (f n) := by
  simp only [RequestContext.header, capture]
  rw [lookupField_map _ f n (fieldNames_of_header (declaresHeader_of_singleton h))]

/-- **The `Authorization` field is the classification of exactly the lines the
request carried**, under the schemes the route declared. -/
theorem authorization_capture (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (h : rs.declaresAuthorization = true) :
    (capture rs q f b).authorization h
      = classifyAuthorization rs.authorizationSchemes (f authorizationFieldName) := by
  simp only [RequestContext.authorization, capture]
  rw [lookupField_map _ f _ (fieldNames_of_authorization h)]

/-- **Regression pin: two `Authorization` lines are never a credential**, for
every declaration and every request, stated about the context a guard receives. -/
theorem authorization_repeated (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (body : String) (h : rs.declaresAuthorization = true)
    (a b : String) (rest : List String)
    (hf : f authorizationFieldName = a :: b :: rest) :
    (capture rs q f body).authorization h = .repeated (rest.length + 2) := by
  rw [authorization_capture, hf]; rfl

theorem authorization_single (schemes : List AuthHeaders.Authorization.Scheme)
    (c : AuthHeaders.Authorization.Credentials) (h : schemes.contains c.scheme = true) :
    classifyAuthorization schemes [AuthHeaders.Authorization.render c] = .present c := by
  have hm : c.scheme ∈ schemes := by simpa using h
  simp [classifyAuthorization, AuthHeaders.Authorization.parse_render, hm]

theorem authorization_undeclared (schemes : List AuthHeaders.Authorization.Scheme)
    (c : AuthHeaders.Authorization.Credentials) (h : schemes.contains c.scheme = false) :
    classifyAuthorization schemes [AuthHeaders.Authorization.render c] = .undeclaredScheme c.scheme := by
  have hm : c.scheme ∉ schemes := by simpa using h
  simp [classifyAuthorization, AuthHeaders.Authorization.parse_render, hm]

/-- The property, over classifiers **quantified over every scheme list** (review
finding 4: impl and counter were on different fixed lists, neither the route's):
several lines never yield a credential, whatever the route accepts. -/
def NoCredentialFromRepeats
    (classify : List AuthHeaders.Authorization.Scheme → List String → AuthHeaders.Authorization.Presentation) : Prop :=
  ∀ schemes a b rest, (classify schemes (a :: b :: rest)).credentials? = none

/-- The plausible wrong guard: read the first line, ignore the rest. -/
def firstWinsAuthorization (schemes : List AuthHeaders.Authorization.Scheme)
    (lines : List String) : AuthHeaders.Authorization.Presentation :=
  match lines with
  | [] => .absent
  | v :: _ => classifyAuthorization schemes [v]

private def sampleBearer : AuthHeaders.Authorization.Credentials :=
  .bearer { value := "t0ken", valid := by decide }

theorem firstWins_rejected : ¬ NoCredentialFromRepeats firstWinsAuthorization := by
  intro h
  have := h [.bearer] (AuthHeaders.Authorization.render sampleBearer) "Bearer other" []
  rw [firstWinsAuthorization, authorization_single [.bearer] sampleBearer rfl] at this
  simp [AuthHeaders.Authorization.Presentation.credentials?] at this

def authorizationSpec :
    Formality.Spec (List AuthHeaders.Authorization.Scheme → List String → AuthHeaders.Authorization.Presentation) :=
  { prop := NoCredentialFromRepeats
  , impl := classifyAuthorization
  , satisfies := fun _ _ _ _ => rfl
  , counter := firstWinsAuthorization
  , rejects := firstWins_rejected }

/-! ## Theorems: required reads -/

/-- **Completeness: a required read that is absent is refused.** No hypothesis
about the checker's output — this is what it must do. -/
theorem refusal_of_absent (segs : List (List UInt8)) (fields : List (Header.Name × List String))
    (rs : Reads) (r : Read) (hr : r ∈ rs) (f : Refusal) (hreq : r.need? = some (.required f))
    (habs : r.presentIn segs fields = false) :
    (rs.findSome? (Read.refusalIfAbsent segs fields)).isSome = true := by
  have hsome : Read.refusalIfAbsent segs fields r = some f := by
    simp [Read.refusalIfAbsent, hreq, habs]
  rw [List.isSome_findSome?, List.any_eq_true]
  exact ⟨r, hr, by rw [hsome]; rfl⟩

theorem missingRequired_complete {rs : Reads} (kind : Kind) (c : RequestContext rs)
    (r : Read) (hr : r ∈ rs) (f : Refusal) (hreq : r.need? = some (.required f))
    (habs : c.hasRead r = false) :
    (c.missingRequired kind).isSome = true := by
  unfold RequestContext.missingRequired
  rw [Option.isSome_map]
  exact refusal_of_absent _ _ rs r hr f hreq habs

/-- **Soundness: a refusal is some required, absent read's refusal**, in the
route's kind's form. -/
theorem missingRequired_sound {rs : Reads} (kind : Kind) (c : RequestContext rs)
    (e : HttpErrorResponse) (h : c.missingRequired kind = some e) :
    ∃ r ∈ rs, ∃ f, r.need? = some (.required f) ∧ c.hasRead r = false
      ∧ e = f.pick kind := by
  unfold RequestContext.missingRequired at h
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r, hr, hrf⟩ := List.exists_of_findSome?_eq_some hf
  refine ⟨r, hr, f, ?_⟩
  unfold Read.refusalIfAbsent at hrf
  split at hrf
  · rename_i g hg
    split at hrf
    · cases hrf
    · rename_i hp; cases hrf
      exact ⟨hg, by simpa [RequestContext.hasRead] using hp, rfl⟩
  · cases hrf

/-- **The required-read check refuses only with a declared read's refusal**,
so its shape is one `Reads.requiredRefusals` lists — what
`AnyRoute.toOperation` publishes for the check. -/
theorem missingRequired_shape {rs : Reads} (kind : Kind) (c : RequestContext rs)
    (e : HttpErrorResponse) (h : c.missingRequired kind = some e) :
    ∃ f ∈ rs.requiredRefusals, e = f.pick kind := by
  obtain ⟨r, hr, f, hreq, _, rfl⟩ := missingRequired_sound kind c e h
  exact ⟨f, List.mem_filterMap.mpr ⟨r, hr, by simp [hreq]⟩, rfl⟩

/-- **rfc9110-11.4-1 at the required-read check: a missing credential is a
`401` with a challenge that fits.** When every required read of the route is
a credential read (the shape of every protected route in the tree:
`Auth.sessionRead true`), whatever the check refuses an API or event-stream
route with is a `401` whose challenges include one fitting the channel of a
declared credential read — for every request. With `missingRequired_complete`
and `run_refuses_required_absent` (`Ndugueo.Theory`) this is what the
dispatcher answers a request missing its credential. -/
theorem missingRequired_credential {rs : Reads} (kind : Kind) (hk : kind ≠ .page)
    (c : RequestContext rs)
    (hcred : ∀ r ∈ rs, ∀ f, r.need? = some (.required f) → r.credentialKind?.isSome = true)
    (e : HttpErrorResponse) (h : c.missingRequired kind = some e) :
    e.status = .unauthorized ∧ e.challenges ≠ [] ∧
      ∃ r ∈ rs, ∃ k, r.credentialKind? = some k ∧ ∃ ch ∈ e.challenges, k.fits ch = true := by
  obtain ⟨r, hr, f, hreq, _, rfl⟩ := missingRequired_sound kind c e h
  obtain ⟨k, hkr⟩ := Option.isSome_iff_exists.mp (hcred r hr f hreq)
  obtain ⟨cr, hm, rfl⟩ := Read.credential_refusal r hkr hreq
  rw [cr.pick_api kind hk]
  obtain ⟨h401, hne, ch, hch, hfit⟩ := cr.api_missing hm
  exact ⟨h401, hne, r, hr, k, hkr, ch, hch, hfit⟩

/-- The property, over presence checks: every read absent under the real
definition is reported absent — no arm is skipped. -/
def PresenceComplete
    (present : List (List UInt8) → List (Header.Name × List String) → Read → Bool) : Prop :=
  ∀ segs fields r, r.presentIn segs fields = false → present segs fields r = false

theorem presentIn_complete : PresenceComplete Read.presentIn := fun _ _ _ h => h

/-- The plausible wrong check the review named: one arm dropped — here headers
are taken as always present, so a required header is never enforced. -/
def presentInNoHeaders (segs : List (List UInt8)) (fields : List (Header.Name × List String)) :
    Read → Bool
  | .header .. => true
  | r => r.presentIn segs fields

theorem presentInNoHeaders_rejected : ¬ PresenceComplete presentInNoHeaders := by
  intro h
  let n : Header.Name := ⟨"x-api-version", by decide, by decide⟩
  have := h [] [] (.header n .singleton .optional none (by decide))
    (by simp [Read.presentIn, lookupField])
  simp [presentInNoHeaders] at this

def presenceSpec : Formality.Spec
    (List (List UInt8) → List (Header.Name × List String) → Read → Bool) :=
  { prop := PresenceComplete, impl := Read.presentIn, satisfies := presentIn_complete
  , counter := presentInNoHeaders, rejects := presentInNoHeaders_rejected }

/-- What "present" means for a declared header, at the edge: the request carried
a line under that name. Ties `presentIn` to `capture`'s input. -/
theorem header_present_iff (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : Header.Name) (a : Arity) (need : Need)
    (d : Option String) (pl : plainHeaderOk n = true)
    (hr : Read.header n a need d pl ∈ rs) :
    (capture rs q f b).hasRead (Read.header n a need d pl) = !(f n).isEmpty := by
  simp only [RequestContext.hasRead, Read.presentIn, capture]
  rw [lookupField_map _ f n (fieldNames_of_header (by
    simp only [Reads.declaresHeader, List.any_eq_true]; exact ⟨_, hr, by simp⟩))]

/-- And for a declared cookie: some piece of the request's `Cookie:` lines
claims its name. -/
theorem cookie_present_iff (rs : Reads) (q : Array (String × String))
    (f : Header.Name → List String) (b : String) (n : CookieName) (need : Need)
    (d : Option String) (hr : Read.cookie n need d ∈ rs) :
    (capture rs q f b).hasRead (Read.cookie n need d)
      = !(ownSegments n.bytes (cookieSegments (f cookieFieldName))).isEmpty := by
  have hdecl : rs.declaresCookie n = true := by
    simp only [Reads.declaresCookie, List.any_eq_true]
    exact ⟨_, hr, by simp [Read.exactCookieNames]⟩
  have hc := claims_of_declaresCookie hdecl
  simp only [RequestContext.hasRead, Read.presentIn, capture, readsCookies_of_claims hc, ite_true,
    ownSegments_relevant rs _ hc]

/-! ## Theorems: the document is the declaration -/

theorem parameters_are_plain_reads (rs : Reads) (p : Parameter) :
    p ∈ rs.parameters ↔ ∃ r ∈ rs, r.toParameter = some p := by
  simp [Reads.parameters, List.mem_filterMap]

/-- A declared plain cookie **is** in the route's parameters. -/
theorem cookie_documented (rs : Reads) (n : CookieName) (need : Need) (d : Option String)
    (h : Read.cookie n need d ∈ rs) :
    { name := n.value, location := .cookie, required := need.isRequired
    , description := d } ∈ rs.parameters :=
  (parameters_are_plain_reads rs _).mpr ⟨_, h, rfl⟩

/-- A declared plain header **is** in the route's parameters, `in: header`. -/
theorem header_documented (rs : Reads) (n : Header.Name) (a : Arity) (need : Need)
    (d : Option String) (hp : plainHeaderOk n = true) (h : Read.header n a need d hp ∈ rs) :
    { name := n.value, location := .header, required := need.isRequired
    , description := d } ∈ rs.parameters :=
  (parameters_are_plain_reads rs _).mpr ⟨_, h, rfl⟩

/-- **No reserved name is ever a header parameter** — by the type. -/
theorem no_reserved_header_parameter (rs : Reads) (p : Parameter)
    (hp : p ∈ rs.parameters) (hloc : p.location = .header) :
    ∀ m ∈ reservedRequestHeaders, m.value ≠ p.name := by
  rw [parameters_are_plain_reads] at hp
  obtain ⟨r, _, hr⟩ := hp
  cases r with
  | cookie n need d => simp [Read.toParameter] at hr; subst hr; simp at hloc
  | header n a need d plain =>
    simp only [Read.toParameter, Option.some.injEq] at hr
    subst hr
    intro m hm heq
    simp only [plainHeaderOk, Bool.not_eq_true', List.any_eq_false] at plain
    exact plain m hm (by simp [heq])
  | credentialCookie _ _ _ _ _ => simp [Read.toParameter] at hr
  | cookieFamily _ _ => simp [Read.toParameter] at hr
  | authorization _ _ _ => simp [Read.toParameter] at hr

theorem credentials_not_parameters (r : Read) (h : r.credential?.isSome = true) :
    r.toParameter = none := by
  cases r <;> simp_all [Read.credential?, Read.toParameter]

private theorem andOfOrs_mem {lists : List (List String)} {alt : List String}
    (h : alt ∈ andOfOrs lists) : ∀ keys ∈ lists, ∃ k ∈ keys, k ∈ alt := by
  induction lists generalizing alt with
  | nil => simp
  | cons ks rest ih =>
    simp only [andOfOrs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨k, hk, alt', halt', rfl⟩ := h
    intro keys hkeys
    simp only [List.mem_cons] at hkeys
    rcases hkeys with rfl | hkeys
    · exact ⟨k, hk, by simp⟩
    · obtain ⟨k', hk', hin⟩ := ih halt' keys hkeys
      exact ⟨k', hk', by simp [hin]⟩

private theorem andOfOrs_nonempty (lists : List (List String)) (hl : ∀ l ∈ lists, l ≠ []) :
    ∃ alt, alt ∈ andOfOrs lists := by
  induction lists with
  | nil => exact ⟨[], by simp [andOfOrs]⟩
  | cons l ls ih =>
    obtain ⟨a, ha⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l (hl l List.mem_cons_self)
    exact ⟨x :: a, by simp only [andOfOrs, List.mem_flatMap, List.mem_map]; exact ⟨x, hx, a, ha, rfl⟩⟩

private theorem andOfOrs_through (lists : List (List String)) (hl : ∀ l ∈ lists, l ≠ [])
    (ks : List String) (hks : ks ∈ lists) (k : String) (hk : k ∈ ks) :
    ∃ alt ∈ andOfOrs lists, k ∈ alt := by
  induction lists with
  | nil => simp at hks
  | cons l ls ih =>
    obtain ⟨a, ha⟩ := andOfOrs_nonempty ls (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [List.mem_cons] at hks
    rcases hks with rfl | hks
    · exact ⟨k :: a, by simp only [andOfOrs, List.mem_flatMap, List.mem_map]; exact ⟨k, hk, a, ha, rfl⟩, by simp⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l (hl l List.mem_cons_self)
      obtain ⟨alt, halt, hin⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hks
      exact ⟨x :: alt, by simp only [andOfOrs, List.mem_flatMap, List.mem_map]; exact ⟨x, hx, alt, halt, rfl⟩, by simp [hin]⟩

private theorem creds_nonempty_of_ne {creds : List (Bool × List String)} {c : Bool × List String}
    (h : c ∈ creds) : creds.isEmpty = false := by
  cases creds with
  | nil => simp at h
  | cons _ _ => rfl

/-- **Every documented alternative satisfies every required credential.** -/
theorem security_covers_required (rs : Reads) (alts : List (List String))
    (hs : rs.security = some alts) (r : Read) (hr : r ∈ rs) (keys : List String)
    (hc : r.credential? = some (true, keys)) :
    ∀ alt ∈ alts, ∃ k ∈ keys, k ∈ alt := by
  simp only [Reads.security] at hs
  have hmem : (true, keys) ∈ rs.filterMap Read.credential? :=
    List.mem_filterMap.mpr ⟨r, hr, hc⟩
  rw [creds_nonempty_of_ne hmem] at hs
  simp only [Bool.false_eq_true, ite_false] at hs
  have hreq : keys ∈ ((rs.filterMap Read.credential?).filter (·.1)).map (·.2) := by
    simp only [List.mem_map, List.mem_filter]
    exact ⟨_, ⟨hmem, rfl⟩, rfl⟩
  have hreqne : (((rs.filterMap Read.credential?).filter (·.1)).map (·.2)).isEmpty = false := by
    cases hl : ((rs.filterMap Read.credential?).filter (·.1)).map (·.2) with
    | nil => rw [hl] at hreq; simp at hreq
    | cons _ _ => rfl
  rw [hreqne] at hs
  simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hs
  subst hs
  intro alt halt
  rcases List.mem_append.mp halt with halt | halt
  · exact andOfOrs_mem halt keys hreq
  · simp only [List.mem_flatMap, List.mem_map] at halt
    obtain ⟨_, _, base, hbase, rfl⟩ := halt
    obtain ⟨k, hk, hin⟩ := andOfOrs_mem hbase keys hreq
    exact ⟨k, hk, List.mem_append_left _ hin⟩

/-- Every credential read names at least one scheme. -/
theorem credential_keys_nonempty (r : Read) (b : Bool) (keys : List String)
    (h : r.credential? = some (b, keys)) : keys ≠ [] := by
  cases r with
  | credentialCookie ns need d ok ne =>
    simp only [Read.credential?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    cases ns with
    | nil => simp at ne
    | cons _ _ => simp [Read.securitySchemes]
  | authorization s need ne =>
    simp only [Read.credential?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    cases s with
    | nil => simp at ne
    | cons _ _ => simp [Read.securitySchemes]
  | _ => simp [Read.credential?] at h

/-- **Every credential a route declares is referenced by the document** — an
optional one beside a required one included (the review's `bearerAuth` case). -/
theorem security_references_every_credential (rs : Reads) (alts : List (List String))
    (hs : rs.security = some alts) (r : Read) (hr : r ∈ rs) (b : Bool) (keys : List String)
    (hc : r.credential? = some (b, keys)) (k : String) (hk : k ∈ keys) :
    ∃ alt ∈ alts, k ∈ alt := by
  have hnonempty : ∀ c ∈ rs.filterMap Read.credential?, c.2 ≠ [] := by
    intro c hc
    obtain ⟨r', _, hr'⟩ := List.mem_filterMap.mp hc
    exact credential_keys_nonempty r' c.1 c.2 hr'
  simp only [Reads.security] at hs
  have hmem : (b, keys) ∈ rs.filterMap Read.credential? := List.mem_filterMap.mpr ⟨r, hr, hc⟩
  rw [creds_nonempty_of_ne hmem] at hs
  simp only [Bool.false_eq_true, ite_false] at hs
  have hreqNe : ∀ l ∈ ((rs.filterMap Read.credential?).filter (·.1)).map (·.2), l ≠ [] := by
    intro l hl
    simp only [List.mem_map, List.mem_filter] at hl
    obtain ⟨c, ⟨hc, _⟩, rfl⟩ := hl
    exact hnonempty c hc
  split at hs
  · rename_i hreq
    simp only [Option.some.injEq] at hs; subst hs
    cases b with
    | false =>
      refine ⟨[k], List.mem_cons_of_mem _ ?_, by simp⟩
      simp only [List.mem_map, List.mem_flatMap, List.mem_filter]
      exact ⟨k, ⟨_, ⟨hmem, rfl⟩, hk⟩, rfl⟩
    | true =>
      have : keys ∈ ((rs.filterMap Read.credential?).filter (·.1)).map (·.2) := by
        simp only [List.mem_map, List.mem_filter]; exact ⟨_, ⟨hmem, rfl⟩, rfl⟩
      rw [List.isEmpty_iff] at hreq; rw [hreq] at this; simp at this
  · simp only [Option.some.injEq] at hs; subst hs
    cases b with
    | true =>
      obtain ⟨alt, halt, hin⟩ := andOfOrs_through _ hreqNe keys
        (by simp only [List.mem_map, List.mem_filter]; exact ⟨_, ⟨hmem, rfl⟩, rfl⟩) k hk
      exact ⟨alt, List.mem_append_left _ halt, hin⟩
    | false =>
      obtain ⟨a, ha⟩ := andOfOrs_nonempty _ hreqNe
      refine ⟨a ++ [k], List.mem_append_right _ ?_, by simp⟩
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨k, ⟨_, ⟨hmem, rfl⟩, hk⟩, a, ha, rfl⟩

/-- **No dangling security reference.** -/
theorem security_keys_defined (rs : Reads) (alts : List (List String))
    (hs : rs.security = some alts) :
    ∀ alt ∈ alts, ∀ k ∈ alt, ∃ s ∈ rs.securitySchemes, s.key = k := by
  have hkeys : ∀ c ∈ rs.filterMap Read.credential?, ∀ k ∈ c.2,
      ∃ s ∈ rs.securitySchemes, s.key = k := by
    intro c hc k hk
    obtain ⟨r, hr, hrc⟩ := List.mem_filterMap.mp hc
    cases r with
    | credentialCookie ns need d ok ne =>
      simp only [Read.credential?, Option.some.injEq] at hrc; subst hrc
      simp only [List.mem_map] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      exact ⟨s, List.mem_flatMap.mpr ⟨_, hr, hs⟩, rfl⟩
    | authorization sch need ne =>
      simp only [Read.credential?, Option.some.injEq] at hrc; subst hrc
      simp only [List.mem_map] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      exact ⟨s, List.mem_flatMap.mpr ⟨_, hr, hs⟩, rfl⟩
    | _ => simp [Read.credential?] at hrc
  have hand : ∀ (lists : List (List String)) alt, alt ∈ andOfOrs lists →
      ∀ k ∈ alt, ∃ keys ∈ lists, k ∈ keys := by
    intro lists
    induction lists with
    | nil => intro alt h; simp [andOfOrs] at h; subst h; simp
    | cons ks rest ih =>
      intro alt h k hk
      simp only [andOfOrs, List.mem_flatMap, List.mem_map] at h
      obtain ⟨k0, hk0, alt', halt', rfl⟩ := h
      simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨ks, by simp, hk0⟩
      · obtain ⟨keys, hkeys, hin⟩ := ih alt' halt' k hk
        exact ⟨keys, by simp [hkeys], hin⟩
  have hreqKey : ∀ alt ∈ andOfOrs (((rs.filterMap Read.credential?).filter (·.1)).map (·.2)),
      ∀ k ∈ alt, ∃ s ∈ rs.securitySchemes, s.key = k := by
    intro alt halt k hk
    obtain ⟨keys, hkeys, hin⟩ := hand _ alt halt k hk
    simp only [List.mem_map, List.mem_filter] at hkeys
    obtain ⟨c, ⟨hc, _⟩, rfl⟩ := hkeys
    exact hkeys c hc k hin
  have hoptKey : ∀ k ∈ ((rs.filterMap Read.credential?).filter (!·.1)).flatMap (·.2),
      ∃ s ∈ rs.securitySchemes, s.key = k := by
    intro k hk
    simp only [List.mem_flatMap, List.mem_filter] at hk
    obtain ⟨c, ⟨hc, _⟩, hk⟩ := hk
    exact hkeys c hc k hk
  simp only [Reads.security] at hs
  split at hs
  · simp at hs
  · split at hs
    · simp only [Option.some.injEq] at hs
      subst hs
      intro alt halt k hk
      simp only [List.mem_cons, List.mem_map] at halt
      rcases halt with rfl | ⟨k', hk', rfl⟩
      · simp at hk
      · simp only [List.mem_singleton] at hk
        rw [hk]; exact hoptKey k' hk'
    · simp only [Option.some.injEq] at hs
      subst hs
      intro alt halt k hk
      rcases List.mem_append.mp halt with halt | halt
      · exact hreqKey alt halt k hk
      · simp only [List.mem_flatMap, List.mem_map] at halt
        obtain ⟨k', hk', base, hbase, rfl⟩ := halt
        rcases List.mem_append.mp hk with hk | hk
        · exact hreqKey base hbase k hk
        · simp only [List.mem_singleton] at hk; rw [hk]
          exact hoptKey k' (List.mem_flatMap.mpr hk')

theorem cookieFamilies_documented (rs : Reads) (f : CookieFamilyDoc) :
    f ∈ rs.cookieFamilies ↔
      ∃ p d, Read.cookieFamily p d ∈ rs ∧ f = { prefix_ := p.value, description := d } := by
  simp only [Reads.cookieFamilies, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hf⟩
    cases r with
    | cookieFamily p d => simp only [Option.some.injEq] at hf; exact ⟨p, d, hr, hf.symm⟩
    | _ => simp at hf
  · rintro ⟨p, d, hr, rfl⟩
    exact ⟨_, hr, rfl⟩

end Ndugueo
