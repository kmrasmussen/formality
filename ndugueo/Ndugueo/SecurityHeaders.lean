-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rfc4648.Encoding


public section
@[expose] section

/-!
# `Ndugueo.SecurityHeaders` — who may frame a response, what a page may load, what it tells the next site, and no CORS

Four response headers decide how a browser treats a page beyond its bytes:
`X-Frame-Options` and CSP `frame-ancestors` (who may embed it), the rest of
`Content-Security-Policy` (what it may load and run), `Referrer-Policy` (what
its outgoing requests say about where they came from) and the
`Access-Control-*` family (which other origins' scripts may read it). Until
2026-10-22 all four were strings a handler could put in `Envelope.headers`, or
leave out — and every page in the tree left them out except the `form_post`
bounce, which spelled its own policy (`Auth.Bounce`, FRAMEWORK GAP).

Found by the RFC 9700 coverage matrix (the standards catalogue's,
finding F2): the authorization server's consent page, where one click grants
a client access, could be framed by any site and clicked through
(clickjacking, RFC 9700 §4.16 MUST). Nothing in the framework said a page
must not be framable, so nothing did.

## The design: typed fields with secure defaults, and one source per header

`Envelope` (`Ndugueo.Route`) carries `framing : Framing := .deny`,
`csp : Option CspPolicy := none` and `referrer : Option ReferrerPolicy :=
none`, and `responseHeaders` renders them. The untyped channel refuses these
names (`reservedHeaderNames`), as it refuses `Set-Cookie` and `Location`, so
each header has exactly ONE source: the typed field.

* **Framing is denied unless a response says otherwise, and cross-origin
  framing cannot be said.** `Framing` has two constructors, `deny` and
  `sameOrigin`; there is no `allowFrom`. Every response the dispatcher sends
  carries `X-Frame-Options` and a CSP `frame-ancestors` from it — the CSP
  directive for user agents with CSP level 2 (it takes precedence there: the
  HTML Standard's "check a navigation response's adherence to
  X-Frame-Options" ignores the legacy header when a policy names
  `frame-ancestors`),
  the legacy header for those without. A page that allows another origin to
  frame it **does not typecheck**.
* **`frame-ancestors` has one source.** `CspDirective` has no constructor for
  it; it is rendered from `framing` into the same header as the page's own
  policy. A page policy cannot widen or contradict the framing.
* **A CSP source can name no other origin.** `CspSource` is `'none'`,
  `'self'` or a SHA-256 hash: there is no host-source, no scheme-source, no
  `'unsafe-inline'`, no `'unsafe-eval'`. So a policy that lists
  `default-src` (the fallback for every fetch directive, CSP3 §6.1.3) admits
  no third-party resource whatever the page's markup contains. Adding a
  host-source constructor later is possible, and is exactly the edit that
  must confront the theorems that rest on its absence.
* **No CORS.** A name beginning `access-control-` is refused from the untyped
  channel and there is no typed one, so no response this framework sends
  carries a CORS header (`Ndugueo.SecurityTheory.responseHeaders_no_cors`).
  RFC 9700 §2.6 permits CORS at a token or metadata endpoint and forbids it
  at the authorization endpoint; when a site first needs it, it arrives as a
  typed, per-route declaration, and the theorem above becomes a per-route
  statement that an authorization endpoint's declaration is empty.

## Why the default is `deny` for every response, not just pages

Clickjacking is the textbook attack a developer does not think of: the page
works, every test passes, and the hole is visible only to someone who frames
it. `helmet` (Express) sets `X-Frame-Options: SAMEORIGIN` and
`frame-ancestors 'self'` on every response by default; we deny outright,
because no page in this tree is framed by anything (checked 2026-10-22: no
`<iframe>` in any site), and `sameOrigin` is one field away for a page that
needs it. On a JSON response the headers are inert and cost a few bytes.

## What is not here

* **Pages served outside the route table** were the hole until 2026-11-14:
  `serveStatic`'s files, `/docs`, `/openapi.json`, the `404`/`405`/`501`,
  the `400` refusals and the handler-threw `500` did not pass through
  `responseHeaders` and carried none of this. Since then the security is a
  field of every `WireResponse` (`ResponseSecurity`, below), rendered by
  `WireResponse.lines`, and the theorems are over the dispatcher's output
  (`Ndugueo.SecurityTheory.model_secured`).
* **What `Std.Http` answers by itself** — a request it cannot parse, a
  handler that escapes `protect` natively — carries none of it.
* **That the browser obeys.** A header is a request to a user agent. A
  browser without CSP level 2 ignores `frame-ancestors` (hence the legacy
  `X-Frame-Options`); one without either is unprotected, and nothing a
  server sends can change that.
-/

namespace Ndugueo

/-! ## The names, each spelled once -/

/-- `X-Frame-Options` (RFC 7034), lower-case as `Std.Http` stores names. -/
def xFrameOptionsFieldName : String := "x-frame-options"
/-- `Content-Security-Policy` (CSP3 §3.1). -/
def contentSecurityPolicyFieldName : String := "content-security-policy"
/-- `Content-Security-Policy-Report-Only` (CSP3 §3.2). Reserved so that a
policy has one source; a report-only policy enforces nothing, so refusing it
costs nothing a page could rely on. -/
def contentSecurityPolicyReportOnlyFieldName : String := "content-security-policy-report-only"
/-- `Referrer-Policy` (W3C Referrer Policy §4.1). -/
def referrerPolicyFieldName : String := "referrer-policy"
/-- The prefix every CORS response header shares (the Fetch Standard's CORS protocol:
`Access-Control-Allow-Origin`, `-Allow-Credentials`, `-Allow-Methods`,
`-Allow-Headers`, `-Max-Age`, `-Expose-Headers`). -/
def corsFieldPrefix : String := "access-control-"

/-- `X-Content-Type-Options` (WHATWG Fetch §3.5, "X-Content-Type-Options
header"). Reserved: it has one source, `ResponseSecurity.lines`, which sends it
on every response. -/
def xContentTypeOptionsFieldName : String := "x-content-type-options"
/-- The one value of `X-Content-Type-Options` Fetch defines: `nosniff`. -/
def nosniffValue : String := "nosniff"

/-- **Is this a CORS response header?** Case-insensitive, as header names are. -/
def isCorsHeader (name : String) : Bool := name.toLower.startsWith corsFieldPrefix

/-! ## Framing -/

/-- **Who may embed a response in a frame.** Two answers, and neither is
"another origin": cross-origin framing has no constructor. -/
inductive Framing where
  /-- Nobody: `X-Frame-Options: DENY`, `frame-ancestors 'none'`. The default. -/
  | deny
  /-- Pages of the same origin only: `SAMEORIGIN`, `frame-ancestors 'self'`. -/
  | sameOrigin
  deriving DecidableEq, Repr, Inhabited

/-- The `X-Frame-Options` value (RFC 7034 §2.1). -/
def Framing.xFrameOptions : Framing → String
  | .deny => "DENY"
  | .sameOrigin => "SAMEORIGIN"

/-! ## Content Security Policy -/

/-- **A CSP source expression** (CSP3 §2.3.1) — the three this framework can
write. No host-source, no scheme-source: **no policy built from these names
another origin.** No `'unsafe-inline'` and no `'unsafe-eval'`: no policy built
from these admits an injected inline script or style. -/
inductive CspSource where
  | none_
  | self_
  /-- `'sha256-<base64>'`: the inline script or style whose SHA-256 digest
  this is. The DIGEST is the field, not its base64: the rendering is
  `Rfc4648.encodeString .base64`, whose output is the base64 alphabet
  (`Rfc4648.encode_ascii`), so no value of this constructor can put a
  `'`, `;` or space into the header and start a directive of its own. -/
  | sha256 (digest : ByteArray)
  deriving DecidableEq

def CspSource.render : CspSource → String
  | .none_ => "'none'"
  | .self_ => "'self'"
  | .sha256 d => "'sha256-" ++ Rfc4648.encodeString .base64 d ++ "'"

/-- **The directives a page policy may set** (CSP3 §6). There is
deliberately no `frame-ancestors`: it is rendered from `Envelope.framing`,
its one source, so a page policy cannot contradict the framing. -/
inductive CspDirective where
  | defaultSrc | scriptSrc | styleSrc | imgSrc | fontSrc | connectSrc | baseUri | formAction
  deriving DecidableEq, Repr

def CspDirective.name : CspDirective → String
  | .defaultSrc => "default-src"
  | .scriptSrc => "script-src"
  | .styleSrc => "style-src"
  | .imgSrc => "img-src"
  | .fontSrc => "font-src"
  | .connectSrc => "connect-src"
  | .baseUri => "base-uri"
  | .formAction => "form-action"

/-- **A page's content policy**: directives with their sources, in order. -/
structure CspPolicy where
  directives : List (CspDirective × List CspSource) := []

/-- The sources a policy lists for a directive — the FIRST occurrence, which
is the one a browser enforces (CSP3 §2.2.1: a repeated directive is ignored). -/
def CspPolicy.sources (p : CspPolicy) (d : CspDirective) : List CspSource :=
  ((p.directives.find? (·.1 == d)).map Prod.snd).getD []

/-- **The policy loads nothing by default**: `default-src 'none'`, so every
fetch directive the policy does not list (CSP3 §6.1.3) refuses every source,
and those it does list can name no other origin (`CspSource`). -/
def CspPolicy.defaultNone (p : CspPolicy) : Prop := p.sources .defaultSrc = [.none_]

/-- One directive as it is written in the header: its name, then each source
after one space — CSP3 §2.3's `serialized-directive = directive-name [
required-ascii-whitespace directive-value ]`. A directive with no source is
its name alone (until 2026-11-14 it was the name and a trailing space, which
the grammar does not produce; no policy in the tree had one). -/
def cspDirectiveText (name : String) (ss : List CspSource) : String :=
  name ++ String.join (ss.map fun s => " " ++ s.render)

/-- The `frame-ancestors` directive's name (CSP3 §6.4.2). -/
def frameAncestorsName : String := "frame-ancestors"

/-- The `frame-ancestors` sources for a framing. -/
def Framing.ancestors : Framing → List CspSource
  | .deny => [.none_]
  | .sameOrigin => [.self_]

/-- **The `Content-Security-Policy` value**: the page's directives, then
`frame-ancestors` from the framing — one header, one policy. -/
def CspPolicy.headerValue (p : CspPolicy) (f : Framing) : String :=
  String.join (p.directives.map fun (d, ss) => cspDirectiveText d.name ss ++ "; ")
    ++ cspDirectiveText frameAncestorsName f.ancestors

/-! ## Referrer policy -/

/-- **What a page's outgoing requests say about where they came from** (W3C
Referrer Policy §3). Only the values that never send a URL's path or query to
another origin: `unsafe-url`, `no-referrer-when-downgrade`, `origin` and
`origin-when-cross-origin` have no constructor. (A browser's own default,
`strict-origin-when-cross-origin`, is what `none` on the envelope leaves in
place.) -/
inductive ReferrerPolicy where
  /-- No `Referer` at all — RFC 9700 §4.2.4's example. -/
  | noReferrer
  | sameOrigin
  | strictOrigin
  | strictOriginWhenCrossOrigin
  deriving DecidableEq, Repr

def ReferrerPolicy.render : ReferrerPolicy → String
  | .noReferrer => "no-referrer"
  | .sameOrigin => "same-origin"
  | .strictOrigin => "strict-origin"
  | .strictOriginWhenCrossOrigin => "strict-origin-when-cross-origin"

/-! ## A response's security, as one value (2026-11-14)

Until 2026-11-14 the four headers above reached the wire only through an
`Envelope` — a routed response. Every response the dispatcher planned without
a route (`Ndugueo.Dispatch`: a static file, `/docs`, `/openapi.json`, the
`404`/`405`/`501`, the `400` refusals, the handler-threw `500`, a stream's
`503`) was a `WireResponse` with none of them: a page from `staticDir` could be
framed by any site, loaded anything, and was sniffed. And no response at all
carried `X-Content-Type-Options: nosniff`.

`ResponseSecurity` is the value those headers are rendered from, and since
2026-11-14 it is a field of `WireResponse` whose `lines` always renders it
(`Ndugueo.WireFields`). So **a planned response without them has no
inhabitant**: the defect is made unrepresentable, the way `Content-Type` was
(`WireResponse` has no field for it; `lines` derives it). What remains a
choice is *which* policy a response is sent under — the envelope's for a
route, the app's `staticSecurity` for a static file, `locked` for the
framework's own answers — and that is what `Ndugueo.SecurityTheory` states
over the dispatcher's output. -/

/-- **The security a response is sent under**: who may frame it, what it may
load, what its requests tell the next site. `X-Content-Type-Options: nosniff`
is not a field: it is sent on every response, unconditionally
(`ResponseSecurity.lines`), because Fetch's `nosniff` only ever refuses a
script or style whose type is not a script or style type, and every type this
framework sends is the one its content is (`staticMediaType`, `BodyPlan`). -/
structure ResponseSecurity where
  framing : Framing := .deny
  /-- The page's content policy, if it has one. `none` sends
  `frame-ancestors` alone. -/
  csp : Option CspPolicy := none
  /-- The `Referrer-Policy`, if one is set; `none` leaves the browser's
  default (`strict-origin-when-cross-origin` in every current engine). -/
  referrer : Option ReferrerPolicy := none

/-- **The one `Content-Security-Policy` value**: the page's directives, then
`frame-ancestors` from the framing. -/
def ResponseSecurity.cspValue (s : ResponseSecurity) : String :=
  (s.csp.getD {}).headerValue s.framing

/-- **The lines a response is sent with, from its security**: `X-Frame-Options`,
`Content-Security-Policy`, `Referrer-Policy` when set, and
`X-Content-Type-Options: nosniff` — always. -/
def ResponseSecurity.lines (s : ResponseSecurity) : List (String × String) :=
  [ (xFrameOptionsFieldName, s.framing.xFrameOptions)
  , (contentSecurityPolicyFieldName, s.cspValue) ]
  ++ (s.referrer.map fun r => (referrerPolicyFieldName, r.render)).toList
  ++ [(xContentTypeOptionsFieldName, nosniffValue)]

/-- **The names `ResponseSecurity.lines` writes** — the four, each lower-case. -/
def securityFieldNames : List String :=
  [xFrameOptionsFieldName, contentSecurityPolicyFieldName, referrerPolicyFieldName,
    xContentTypeOptionsFieldName]

/-- Every line of a response's security is under one of the four names. -/
theorem ResponseSecurity.lines_names (s : ResponseSecurity) :
    ∀ f ∈ s.lines, f.1 ∈ securityFieldNames := by
  intro f hf
  unfold lines at hf
  cases h : s.referrer <;>
    simp only [h, Option.map_none, Option.map_some, Option.toList_none, Option.toList_some,
      List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hf <;>
    rcases hf with rfl | rfl | rfl | rfl <;> simp [securityFieldNames]

/-- **A test on names that none of the four names passes keeps no line of a
response's security.** The shape every "no `Set-Cookie` / no `Location` / no
`Content-Type` among the security headers" lemma takes. -/
theorem ResponseSecurity.filter_lines {p : String × String → Bool} (s : ResponseSecurity)
    (h : ∀ n ∈ securityFieldNames, ∀ v, p (n, v) = false) : s.lines.filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro f hf
  have := h f.1 (s.lines_names f hf) f.2
  simpa using this

/-- **A policy that loads nothing**: `default-src 'none'`. Every fetch
directive falls back to it (CSP3 §6.1.3), so no script, style, image, font,
frame or connection is allowed. -/
def CspPolicy.loadsNothing : CspPolicy := { directives := [(.defaultSrc, [.none_])] }

/-- **What the framework's own answers are sent under** — the `404`, `405`,
`501`, the `400` refusals, `/openapi.json`, the handler-threw `500`, a
stream's `503`, and every `WireResponse` that does not say otherwise (it is
the field's default). None of them is a page that loads anything, so the
policy is `default-src 'none'; frame-ancestors 'none'` — the policy OWASP's
REST Security Cheat Sheet gives for an API response. A text answer that
reflected its input could not then run a script, even in a browser that
sniffed it. -/
def ResponseSecurity.locked : ResponseSecurity := { csp := some .loadsNothing }

/-- **The default policy of an app's static files** (`App.staticSecurity`):

    default-src 'self'; base-uri 'self'; form-action 'self'; frame-ancestors 'none'
    Referrer-Policy: strict-origin-when-cross-origin

* `default-src 'self'` — the page loads scripts, styles, images, fonts and
  connections from its own origin only, and **nothing inline**: neither
  `'unsafe-inline'` nor `'unsafe-eval'` has a constructor (`CspSource`), so an
  injected `<script>`, `onclick=` or `style=` does not run. An inline block
  the page needs is admitted by its digest (`CspSource.sha256`).
* `base-uri` and `form-action` are not fetch directives — they do not fall
  back to `default-src` (CSP3 §6.3.1, §6.4.1) — so they are stated: an
  injected `<base>` cannot re-root the page's relative URLs, and an injected
  `<form>` cannot post to another origin (the "dangling markup" exfiltration).
  OWASP's CSP Cheat Sheet lists both in its baseline policy.
* `frame-ancestors 'none'` with `X-Frame-Options: DENY` — not framable.
* `strict-origin-when-cross-origin` — every current engine's default, sent so
  that the page does not depend on it (W3C Referrer Policy §3.8).

An app whose files need more (a third-party font, inline styles) says so with
its own `staticSecurity`; there is no value of this type that names another
origin, so "more" is `withoutContentPolicy`, which reads as what it is. -/
def ResponseSecurity.staticFiles : ResponseSecurity :=
  { csp := some { directives := [(.defaultSrc, [.self_]), (.baseUri, [.self_]), (.formAction, [.self_])] }
  , referrer := some .strictOriginWhenCrossOrigin }

/-- **Scripts from the page's own origin only; everything else unrestricted**:

    script-src 'self'; base-uri 'self'; form-action 'self'; frame-ancestors 'none'

The wall against script injection — no inline `<script>`, no `on…=`
handler, no `javascript:` URL, no `eval` — for a page that cannot yet live
under `staticFiles` because it loads a third-party stylesheet or font, or sets
inline `style` attributes. Styles, fonts, images and connections are not
restricted, so an injection can still restyle the page or exfiltrate through
an image URL; it cannot run code. -/
def ResponseSecurity.scriptsFromSelf : ResponseSecurity :=
  { csp := some { directives := [(.scriptSrc, [.self_]), (.baseUri, [.self_]), (.formAction, [.self_])] }
  , referrer := some .strictOriginWhenCrossOrigin }

/-- **Not framable, not sniffed, and no content policy**: the page may load
and run whatever its markup names. The explicit opt-out for files that cannot
yet live under `staticFiles` — a page that loads a third-party stylesheet
(`CspSource` names no other origin), or sets inline `style` attributes. Each
use is a page with no second wall against an injection bug; greppable for
that reason. -/
def ResponseSecurity.withoutContentPolicy : ResponseSecurity := {}

end Ndugueo
