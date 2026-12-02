-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Spa
public import Ndugueo.Deriving
public meta import Ndugueo.Spa -- shake: keep (the `#guard`s evaluate `classify` and the shell)

public section
@[expose] section

/-!
# The page gate — a single-page app's page table, as an app would write one

**Building this file IS running the check** (as `test/SiteGate.lean`). Three
pages — `/`, `/standards`, `/standards/:key` — one API route and a shell,
and what must hold of them:

* the app elaborates: `pagesDistinct` and `pagesClear` are decided by the
  kernel; an overlapping page, a page at an API route's path and a page at
  `/docs` are each REFUSED (`#guard_msgs`) — so the gate has been seen to
  fail in the direction that matters;
* the dispatcher answers each page's paths with that page, an unknown key, a
  trailing slash, upper case and a stray path with `404`'s `unrouted`, a
  `POST` to a page with `405 Allow: GET, HEAD`, and the API path with its
  route;
* the shell is sent as `text/html`, `no-cache`, under the shell's policy,
  with the page's title escaped.
-/

namespace Ndugueo.Test.PagesGate

open Ndugueo Ndugueo.Pages Html

def homePage : Page := .fixed (.ofLit "home") [] { title := "Home", description := "The front page" }

def standardsPage : Page :=
  .fixed (.ofLit "standards") [.lit (.ofLit "standards")] { title := "Standards", description := "All of them" }

/-- One page per key; only `rfc6749` exists. -/
def standardPage : Page :=
  { name := .ofLit "standard"
    segs := [.lit (.ofLit "standards"), .param (.ofLit "key") .slug]
    head := fun a => if a.1.val == "rfc6749" then some { title := "RFC 6749 <OAuth>", description := "x" } else none }

def table : List Page := [homePage, standardsPage, standardPage]

structure Item where
  key : String
  deriving ApiType

structure NoIn where
  deriving ApiType

def apiRoute : AnyRoute Unit :=
  anyRoute (fun _ => ())
    ({ method := .get, path := "/api/standards", handler := Route.noAmbient
       program := some fun _ (_ : NoIn) _ => pure (.ok ({ key := "rfc6749" } : Item)) }
      : Route Unit NoIn Item Empty)

def shell : Shell :=
  { look := Look.make (.ofLit "gate") Theme.plain ""
    app := .script (.ofLit "app") "console.log(1)" }

def app : App Unit :=
  { info := { title := "gate", version := "0" }, env := (), deployment := .anyHost "a test app"
    routes := mountShell shell [apiRoute]
    pages := spaPages shell table
    staticDir := none }

/-! ## What the dispatcher does -/

def outcome (m : Method) (path : String) : String :=
  match classify app (some m) path with
  | .page pg => "page " ++ pg.name
  | .route r => "route " ++ r.path
  | .unrouted _ => "unrouted"
  | .methodNotAllowed ms => "405 " ++ ", ".intercalate (ms.map Method.name)
  | .nonNormalPath => "400"
  | _ => "other"

#guard outcome .get "/" == "page home"
#guard outcome .head "/" == "page home"
#guard outcome .get "/standards" == "page standards"
#guard outcome .get "/standards/rfc6749" == "page standard"
#guard outcome .get "/standards/rfc9999" == "unrouted"
#guard outcome .get "/standards/" == "unrouted"
#guard outcome .get "/Standards" == "unrouted"
#guard outcome .get "/standards/RFC6749" == "unrouted"
#guard outcome .get "/standards/rfc6749/x" == "unrouted"
#guard outcome .get "/nope" == "unrouted"
#guard outcome .get "/standards/%72fc6749" == "400"
#guard outcome .post "/standards/rfc6749" == "405 get, head"
#guard outcome .get "/api/standards" == "route /api/standards"
#guard outcome .get shell.app.servedAt == "route /assets/app.js"

/-! ## What the shell is sent as -/

def shellLines : List (String × String) :=
  match app.pages.at "/standards/rfc6749" with
  | some pg => (shellResponse (app.pages.shell pg)).lines
  | none => []

def field (ls : List (String × String)) (n : String) : Option String :=
  (ls.find? (·.1.toLower == n)).map (·.2)

#guard field shellLines "content-type" == some "text/html; charset=utf-8"
#guard field shellLines "cache-control" == some "no-cache"
#guard field shellLines "content-security-policy" == some
  "default-src 'none'; script-src 'self'; style-src 'self'; font-src 'self'; connect-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"

def shellHtml : String :=
  match app.pages.at "/standards/rfc6749" with
  | some pg => (app.pages.shell pg).html
  | none => ""

#guard (shellHtml.splitOn "<title>RFC 6749 &lt;OAuth&gt;</title>").length == 2
#guard (shellHtml.splitOn "<script type=\"module\" src=\"/assets/app.js?v=").length == 2
#guard (shellHtml.splitOn "<div id=\"root\"></div>").length == 2

/-! ## What is refused -/

/-- `/standards/:key` and `/standards/:slug` overlap. -/
def standardPage2 : Page :=
  { name := .ofLit "other"
    segs := [.lit (.ofLit "standards"), .param (.ofLit "slug") .slug]
    head := fun _ => none }

/--
error: could not synthesize default value for field 'pagesDistinct' of 'Ndugueo.App' using tactics
---
error: two page patterns of this app can match the same path
⊢ distinct (spaPages shell [homePage, standardPage, standardPage2]).table = true
-/
#guard_msgs in
example : App Unit :=
  { info := { title := "x", version := "0" }, env := (), deployment := .anyHost "x"
    routes := [], pages := spaPages shell [homePage, standardPage, standardPage2] }

/-- A page whose pattern matches an API route's path. -/
def apiShadow : Page :=
  .fixed (.ofLit "shadow") [.lit (.ofLit "api"), .lit (.ofLit "standards")] { title := "", description := "" }

/--
error: could not synthesize default value for field 'pagesClear' of 'Ndugueo.App' using tactics
---
error: a route of this app is at a path one of its page patterns matches
⊢ ((spaPages shell [apiShadow]).table.all fun p =>
      («match» p.segs "/docs").isNone &&
        [apiRoute].all fun r => (matchChars p.segs (Rfc3986.Normalize.normPath r.path.toList)).isNone) =
    true
-/
#guard_msgs in
example : App Unit :=
  { info := { title := "x", version := "0" }, env := (), deployment := .anyHost "x"
    routes := [apiRoute], pages := spaPages shell [apiShadow] }

/-- A page at `/docs`, which the framework answers itself. -/
def docsPage : Page := .fixed (.ofLit "docs") [.lit (.ofLit "docs")] { title := "", description := "" }

/--
error: could not synthesize default value for field 'pagesClear' of 'Ndugueo.App' using tactics
---
error: a route of this app is at a path one of its page patterns matches
⊢ ((spaPages shell [docsPage]).table.all fun p =>
      («match» p.segs "/docs").isNone &&
        [].all fun r => (matchChars p.segs (Rfc3986.Normalize.normPath r.path.toList)).isNone) =
    true
-/
#guard_msgs in
example : App Unit :=
  { info := { title := "x", version := "0" }, env := (), deployment := .anyHost "x"
    routes := [], pages := spaPages shell [docsPage] }

end Ndugueo.Test.PagesGate
