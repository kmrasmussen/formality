-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Site
public import Ndugueo.Dispatch
public meta import Ndugueo.Site -- shake: keep (the `#guard`s evaluate the envelopes)
public meta import Ndugueo.Dispatch -- shake: keep (the `#guard`s evaluate `classify`)

public section
@[expose] section

/-!
# The site gate — a site in its own look, as an app would write one

**Building this file IS running the check** (as `test/DeadLink.lean`). A small
site — the plain palettes, one page, the theme switch — mounted as
`Ndugueo.Site` intends, and what must hold of it:

* it is an `App`, so `routesDistinct` (the kernel, over the asset routes'
  paths too) accepts it, and a page at an asset's path is refused;
* every route is a program with an empty footprint — the two conditions
  the Worker host's `AnyRoute.portable` checks, so the site compiles into a
  Worker (the host that defines the predicate is outside this change; the
  conditions are restated here);
* the dispatcher routes a `GET` of each linked asset to a route;
* an asset is sent as its media type, `immutable` exactly when `v` is its
  fingerprint, and a page under its look's policy.
-/

namespace Ndugueo.Test.SiteGate

open Ndugueo Html

/-- The look: plain, with the switch. -/
def look : Look := Look.make (.ofLit "gate") Theme.plain "main{max-width:40rem;margin:0 auto;padding:0 1rem}"

structure NoIn where
  deriving ApiType

/-- One page. -/
def home : SiteRoute look String :=
  sitePageRoute look id
    ({ method := .get, path := "/"
       summary := some "The home page"
       handler := Route.noAmbient
       program := some fun host (_ : NoIn) _ =>
         pure (.ok (SitePage.render look { service := "Gate", host } "Home" [H.p [] [H.txt "hello"]])) }
      : Route String NoIn (SitePage look) Empty)

def routes : List (AnyRoute String) := mountSite look [home]

/-- **An app.** Its `routesDistinct` is decided by the kernel over the page's
path and both assets' paths. -/
def app : App String :=
  { info := { title := "site gate", version := "0" }, env := "gate.example"
    deployment := .anyHost "gate.example", routes, staticDir := none }

/-- **The Worker's conditions**: every route a program, every footprint empty. -/
theorem routes_portable : routes.all (fun r => r.isProgram && r.footprint.isEmpty) = true := by decide

/-- The look's stylesheet, as a `Mounted` link — a compile-time fact about the
app's actual table (`mkGet`'s `decide +kernel`). -/
def stylesheetLink : Mounted routes := mkGet routes "/assets/gate.css"
def scriptLink : Mounted routes := mkGet routes "/assets/theme-switch.js"

/-- An asset's path is taken: a page registered there does not compile. -/
def squatter : SiteRoute look String :=
  sitePageRoute look id
    ({ method := .get, path := "/assets/gate.css", handler := Route.noAmbient
       program := some fun host (_ : NoIn) _ => pure (.ok (SitePage.render look { service := "x", host } "x" [])) }
      : Route String NoIn (SitePage look) Empty)

/--
error: could not synthesize default value for field 'routesDistinct' of 'Ndugueo.App' using tactics
---
error: two routes share a method and a path up to normalisation (RFC 3986 §6.2.2): the dispatcher would serve only the first, and the OpenAPI document would describe the last
⊢ (List.map AnyRoute.dispatchKey (mountSite look [home, squatter])).Nodup
-/
#guard_msgs in
example : App String :=
  { info := { title := "x", version := "0" }, env := "", deployment := .anyHost "x"
    routes := mountSite look [home, squatter], staticDir := none }

/-! ## What the dispatcher and the envelopes do -/

/-- The path of the route the dispatcher sends a `GET` of `path` to. -/
def routedPath? (path : String) : Option String :=
  match classify app (some .get) path with
  | .route r => some r.path
  | _ => none

#guard routedPath? look.stylesheet.servedAt == some look.stylesheet.servedAt
#guard routedPath? Theme.script.servedAt == some Theme.script.servedAt
#guard routedPath? "/" == some "/"
#guard routedPath? "/assets/other.css" == none

/-- The field lines an asset is sent with, for a request carrying `v`. -/
def assetLines (a : Html.Asset) (v : Option String) : List (String × String) :=
  (envelopeResponse (RouteResult.ofOk (assetEnvelope a) (assetAnswer a ⟨v⟩))).lines

def field (ls : List (String × String)) (n : String) : Option String := (ls.find? (·.1 == n)).map (·.2)

#guard field (assetLines look.stylesheet (some look.stylesheet.fingerprint)) "cache-control" ==
  some "max-age=31536000, immutable"
#guard field (assetLines look.stylesheet none) "cache-control" == some "no-cache"
#guard field (assetLines look.stylesheet (some "0000000000000000")) "cache-control" == some "no-cache"
#guard field (assetLines look.stylesheet none) "content-type" == some "text/css; charset=utf-8"
#guard field (assetLines Theme.script none) "content-type" == some "text/javascript; charset=utf-8"

/-- The field lines a page is sent with. -/
def pageLines : List (String × String) :=
  let p := SitePage.render look { service := "Gate", host := "gate.example" } "Home" []
  (envelopeResponse (RouteResult.ofOk (SitePage.envelope look) p)).lines

#guard field pageLines "content-security-policy" ==
  some "default-src 'none'; style-src 'self'; script-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"
#guard field pageLines "content-type" == some "text/html; charset=utf-8"

-- Without the switch, no script source is admitted.
#guard ({ look with themeSwitch := false } : Look).policy.headerValue .deny ==
  "default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'"

end Ndugueo.Test.SiteGate
