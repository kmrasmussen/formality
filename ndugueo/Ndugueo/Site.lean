-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Link
public import Ndugueo.Deriving -- shake: keep (`deriving ApiType` runs its handler)
public import Html.Site

public section
@[expose] section

/-!
# `Ndugueo.Site` — a site's pages, its assets and its policy, from one `Look`

`Html.SiteDocument` is a page in a site's own look: a linked stylesheet and,
with the theme switch, a linked script (`Html.Look`). This module is the
server half of the same value:

* `assetRoute a` serves an `Html.Asset`'s bytes at `a.servedAt`, as the media
  type its kind names, cached `immutable` when the request's `v` is the
  fingerprint of those bytes and `no-cache` otherwise (`assetResponseSpec`);
* `Html.Look.policy` is the page's `Content-Security-Policy`, derived from the
  look: `default-src 'none'`, `style-src 'self'`, and `script-src 'self'` when
  the look has a script — no hash, so no SHA-256 ('s gap does not
  arise), and never `'unsafe-inline'` (`CspSource` has no such constructor);
* `SitePage look` is a route's output: HTML with the proof that it is a
  `SiteDocument` rendered in `look` (a field, erased at run time;
  `SitePage.render` makes one);
* `sitePageRoute look …` registers such a route, with the envelope that sends
  the page under `look.policy`; and `mountSite look pages` is the one way to
  turn those into an app's routes — it appends the look's asset routes.

## One fact, not three

A deployed site (2026-11-13) had three things that had to agree by hand:
the stylesheet the page carried, the hash the policy admitted, and (had it
linked one) a route serving it. Here each is a function of the look:

| what | from |
|---|---|
| the head's links | `Html.Look.headTags` (`Html.siteHeadSpec`) |
| the routes serving them | `mountSite` (`mountSite_serves`) |
| the policy admitting them | `Html.Look.policy` (`sitePolicySpec`) |

`mountSite_serves`: every asset a page in `look` links is served by
`mountSite look pages`, by the same comparison `findRoute` dispatches with
(`servesRoute`, pinned to `findRoute` by `link_agrees_with_findRoute`).

TheoDD-comment-required: made unrepresentable — a `SitePage look` carries the
  proof that it was rendered in `look`, and a `SiteRoute look` becomes an
  app's route only through `mountSite look`, which serves `look.assets`. So "a page links an
  asset the app does not serve" has no inhabitant among apps built this way.
  NOT closed: `SitePage look` has an `ApiType` (a route's output must), so a
  generic `anyRouteWith` can still register one outside `mountSite` — with the
  envelope written by hand, which is visible; `anyRoute` would send it as JSON.

## On a Worker

Nothing here performs IO: an asset route is a program with an empty footprint
(`Route.program`, `footprint := []`), so the Worker host's `AnyRoute.portable`
holds of it, and the fingerprint is pure Lean (`Html.fnv1a64`). No FFI is in
the asset path. (`test/SiteGate.lean` checks the portability predicate's two
conditions on a site's routes; the Worker host, which defines it, is outside
this change.)

## The honest wall

* **`X-Content-Type-Options: nosniff` is not sent** by this framework, on
  any response. A script served as `text/javascript` under `script-src 'self'`
  is what a browser runs here either way; `nosniff` is defence in depth
  against a same-origin non-script response being run as one. A change of its
  own, since it alters every response's headers.
* **A page with a form or an image** needs `form-action` / `img-src`, which
  `Look.policy` does not grant (`'none'` and the `default-src` fallback). The
  first site that needs one adds it to the look, where the policy is derived.
-/

namespace Ndugueo

open Html

/-! ## Assets -/

/-- The media type an asset is sent as. -/
def assetMediaType : AssetKind → Rfc9110.MediaType
  | .stylesheet => .css
  | .script => .javascript

/-- An asset route's input: the version the link carried, if any. The field's
name is the query parameter's (`Html.Asset.versionParam`; `assetQuery_names`). -/
structure AssetQuery where
  /-- The fingerprint the page's link names. -/
  v : Option String
  deriving ApiType

/-- **The parameter the route reads is the one the page writes.** -/
theorem assetQuery_names : queryNames AssetQuery = [Html.Asset.versionParam] := by decide

/-- An asset route's output: the bytes, and whether the request named them by
their fingerprint. (Its JSON form is the route's documented output; a client
receives the bytes, as `Content-Type` says, never this JSON.) -/
structure AssetBody where
  text : String
  current : Bool
  deriving ApiType

/-- **What an asset route answers a query with.** -/
def assetAnswer (a : Html.Asset) (q : AssetQuery) : AssetBody :=
  { text := a.content, current := q.v == some a.fingerprint }

/-- **How an asset is sent**: its bytes as its kind's media type; `immutable`
when the request named the bytes by their fingerprint, else `no-cache`. -/
def assetEnvelope (a : Html.Asset) (b : AssetBody) : Envelope :=
  { body := some (.bytes (assetMediaType a.kind) b.text)
    cacheControl := some (if b.current then .immutable else .noCache) }

/-- **The asset's response to a query**: what the route sends. -/
def assetResponse (a : Html.Asset) (q : AssetQuery) : Envelope := assetEnvelope a (assetAnswer a q)

/-- A response is cached `immutable`. -/
def Envelope.isImmutable (e : Envelope) : Prop := e.cacheControl = some .immutable

/-- **An immutable response's URL names the bytes in it**: `immutable` only
when the request's `v` is the fingerprint of the content sent, and the content
sent is the asset's. So a cache that keeps an `immutable` response under its
URL keeps the bytes that URL names, forever, which is what `immutable` promises
(RFC 8246 §2). The counter is "assets are immutable" — the natural first
version, which pins every reader who has ever loaded `/assets/site.css` (or
`?v=<old>`) to those bytes for a year after a deploy changes them. -/
def assetResponseSpec : Formality.Spec (Html.Asset → AssetQuery → Envelope) where
  prop respond := ∀ a q, (respond a q).isImmutable →
    q.v = some a.fingerprint ∧ (respond a q).body = some (.bytes (assetMediaType a.kind) a.content)
  impl := assetResponse
  satisfies := fun a q h => by
    refine ⟨?_, by simp [assetResponse, assetEnvelope, assetAnswer]⟩
    simp only [assetResponse, assetEnvelope, assetAnswer, Envelope.isImmutable] at h
    by_cases hv : (q.v == some a.fingerprint) = true
    · exact beq_iff_eq.mp hv
    · simp [hv] at h
  counter := fun a _ => { body := some (.bytes (assetMediaType a.kind) a.content)
                          cacheControl := some .immutable }
  rejects := by
    intro h
    have := (h (.stylesheet (.ofLit "s") "") ⟨none⟩ (by simp [Envelope.isImmutable])).1
    cases this

/-- **The route serving an asset**: `GET a.servedAt`, a program with nothing in
its footprint (so it runs on any host, a Worker included), answering
`assetResponse a`. `HEAD` is the same route without the body (`routeFor`). -/
def assetRoute {Env : Type} (a : Html.Asset) : AnyRoute Env :=
  anyRouteWith (fun _ => ()) (assetEnvelope a)
    ({ method := .get, path := a.servedAt
       summary := some ("Static asset " ++ a.name.name ++ a.kind.extension)
       description := some "Its bytes are a Lean value. Cached immutable when `v` is their fingerprint."
       handler := Route.noAmbient
       program := some fun _ q _ => pure (.ok (assetAnswer a q)) }
      : Route Unit AssetQuery AssetBody Empty)

theorem assetRoute_path {Env : Type} (a : Html.Asset) : (assetRoute (Env := Env) a).path = a.servedAt := rfl
theorem assetRoute_method {Env : Type} (a : Html.Asset) : (assetRoute (Env := Env) a).method = .get := rfl

/-! ## The policy a look's pages are sent under -/

/-- **A look's `Content-Security-Policy`**: nothing by default; stylesheets from
this origin; scripts from this origin when the look has one; no `<base>`, no
form submission. `frame-ancestors` comes from the envelope's framing (`deny`). -/
def _root_.Html.Look.policy (l : Html.Look) : CspPolicy :=
  { directives :=
      [(.defaultSrc, [.none_]), (.styleSrc, [.self_])] ++
      (if l.scripts.isEmpty then [] else [(.scriptSrc, [.self_])]) ++
      [(.baseUri, [.none_]), (.formAction, [.none_])] }

/-- What a page policy must say for a look: load nothing by default, and admit
every asset the look links, by kind. -/
def AdmitsLook (l : Html.Look) (p : CspPolicy) : Prop :=
  p.defaultNone ∧ CspSource.self_ ∈ p.sources .styleSrc ∧
    (l.scripts ≠ [] → CspSource.self_ ∈ p.sources .scriptSrc)

theorem Look.policy_admits (l : Html.Look) : AdmitsLook l l.policy := by
  unfold AdmitsLook Html.Look.policy CspPolicy.defaultNone CspPolicy.sources
  by_cases h : l.scripts.isEmpty = true
  · simp [h]
    exact List.isEmpty_iff.mp h
  · simp [h]

/-- The blog's policy of 2026-11-13: the inline shell stylesheet by its hash,
nothing else. Correct for that page; for a page in a look it admits neither
the linked stylesheet nor the switch's script. -/
def inlineShellPolicy : CspPolicy :=
  { directives := [(.defaultSrc, [.none_]), (.styleSrc, [.sha256 ByteArray.empty]),
                   (.baseUri, [.none_]), (.formAction, [.none_])] }

/-- **A look's policy admits its assets, and nothing by default.** The counter
is the policy carried over from the inline-shell page — the edit a site makes
when it switches to its own stylesheet and keeps its policy. -/
def sitePolicySpec : Formality.Spec (Html.Look → CspPolicy) where
  prop policy := ∀ l, AdmitsLook l (policy l)
  impl := Html.Look.policy
  satisfies := Look.policy_admits
  counter := fun _ => inlineShellPolicy
  rejects := by
    intro h
    have := (h ⟨.stylesheet (.ofLit "s") "", rfl, true⟩).2.1
    simp [inlineShellPolicy, CspPolicy.sources] at this

/-! ## Pages -/

/-- **A page rendered in `look`**: HTML, with the proof that it is the
rendering of a `SiteDocument` whose look is `look`. So a route whose output is
`SitePage look` sends pages that link `look`'s assets and no others, and the
proof is a field rather than a convention (it is erased at run time).
`SitePage.render` is the way to make one. -/
structure SitePage (look : Html.Look) where
  /-- The rendered page. -/
  html : String
  /-- It is a page in `look`. -/
  rendered : ∃ (masthead : Html.Masthead) (title : String) (body : List Html.Html) (lang : String),
    html = ({ look, masthead, title, body, lang } : Html.SiteDocument).render

/-- **Render a page in `look`.** -/
def SitePage.render (look : Html.Look) (masthead : Html.Masthead) (title : String)
    (body : List Html.Html) (lang : String := "en") : SitePage look :=
  ⟨({ look, masthead, title, body, lang } : Html.SiteDocument).render, masthead, title, body, lang, rfl⟩

/-- A site page is a page: a missing required read redirects (`Refusal.page`). -/
instance {look : Html.Look} : ResponseKind (SitePage look) := ⟨.page⟩

/-- Its JSON form, the route's documented output: `{"html"}`. Nothing decodes
one; a client receives HTML. -/
instance {look : Html.Look} : ApiType (SitePage look) where
  encode p := strObj [("html", p.html)]
  decode _ := .error (.here (.other "SitePage is a page, not a value a client sends"))
  schema := strObjSchema ["html"]

instance {look : Html.Look} : Json.Schema.Conforms (SitePage look) where
  valid p := strObj_valid [("html", p.html)] (by simp)

/-- **How a site page is sent**: its HTML, under its look's policy. -/
def SitePage.envelope (look : Html.Look) (p : SitePage look) : Envelope :=
  { body := some (.bytes .html p.html), csp := some look.policy }

/-- The policy a site page is sent under is its look's, whatever the page. -/
theorem SitePage.envelope_csp (look : Html.Look) (p : SitePage look) :
    (SitePage.envelope look p).csp = some look.policy := rfl

/-- A page route of a site, not yet an app's route: `mountSite look` makes it
one, beside the look's assets. (Its constructor is public: wrapping some other
route in one only adds the look's assets beside it, which is harmless.) -/
structure SiteRoute (look : Html.Look) (Env : Type) where
  route : AnyRoute Env

/-- **Register a site page route**: its output is a page in `look`, sent under
`look.policy`. -/
def sitePageRoute {Env Deps In Err : Type} [ApiType In] [ApiErrorLike Err] (look : Html.Look)
    (provide : Env → Deps) (r : Route Deps In (SitePage look) Err) : SiteRoute look Env :=
  SiteRoute.mk (anyRouteWith provide (SitePage.envelope look) r)

/-- The route's path is the one the definition names. -/
theorem sitePageRoute_path {Env Deps In Err : Type} [ApiType In] [ApiErrorLike Err] (look : Html.Look)
    (provide : Env → Deps) (r : Route Deps In (SitePage look) Err) :
    (sitePageRoute look provide r).route.path = r.path := rfl

/-- **A site's routes**: its pages, then a route for every asset of its look. -/
def mountSite {Env : Type} (look : Html.Look) (pages : List (SiteRoute look Env)) : List (AnyRoute Env) :=
  pages.map (·.route) ++ look.assets.map assetRoute

/-- **Every asset a page in `look` links is served by `mountSite look`**: a
`GET` to its path is in the table, by the comparison the dispatcher uses. -/
theorem mountSite_serves {Env : Type} (look : Html.Look) (pages : List (SiteRoute look Env))
    (a : Html.Asset) (ha : a ∈ look.assets) :
    servesRoute (mountSite look pages) .get a.servedAt = true := by
  unfold servesRoute mountSite
  rw [List.any_eq_true]
  exact ⟨assetRoute a, List.mem_append_right _ (List.mem_map_of_mem ha), by simp [assetRoute_method, assetRoute_path] <;> decide⟩

/-- **A link to an asset of the look, as a `Mounted` link** (`Ndugueo.Link`):
evidence about the app's actual table, transported by `mountedAppend` into a
larger one. -/
def mountSite_link {Env : Type} (look : Html.Look) (pages : List (SiteRoute look Env))
    (a : Html.Asset) (ha : a ∈ look.assets) : Mounted (mountSite look pages) :=
  { method := .get, path := a.servedAt, mounted := mountSite_serves look pages a ha }

#print axioms assetQuery_names
#print axioms assetResponseSpec
#print axioms Look.policy_admits
#print axioms sitePolicySpec
#print axioms mountSite_serves

end Ndugueo
