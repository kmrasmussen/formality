-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Document
public import Html.Theme
import Html.Theory
public import Spec

public section
@[expose] section

/-
# `Html.SiteDocument` — a page in a site's own look, linked rather than inlined

`Html.Document` is the auth pages' form: one fixed stylesheet, inline, admitted
by its SHA-256. This is the other form, for a site that brings its own look:

* the stylesheet is an `Asset` (`Html.Asset`) the app serves itself, linked by
  `<link rel="stylesheet" href="/assets/<name>.css?v=<fingerprint>">`, so the
  policy is `style-src 'self'` and needs no hash;
* with the theme switch (`Html.Theme`), a classic `<script src>` in `<head>` —
  `script-src 'self'`, never inline — and the control after `<main>`.

What does NOT change, by construction exactly as for `Document`: there is no
head field. Charset, viewport and colour-scheme meta, the title, then the
look's links — `SiteDocument.render_eq` states the rendered string for every
value. The masthead is a field without a default, shown first in `<main>`.

## A look is one value

`Look` holds the site's stylesheet (the theme's colour rules, then the site's
own rules: `Look.make`) and whether it has the switch. Its assets are a
function of it (`Look.assets`), and so is everything that must agree with
them: the head's links (here), the routes that serve them and the policy that
admits them. A page cannot link an asset its look does not have, and a site
server serves every asset of the look its pages are rendered in.
-/

namespace Html

/-- **A site's look**: its stylesheet, and whether pages carry the theme
switch. Build one with `Look.make`, once, as a top-level value: the stylesheet's
fingerprint is then computed once per process. -/
structure Look where
  /-- The site's stylesheet. -/
  stylesheet : Asset
  /-- It is a stylesheet. -/
  stylesheet_kind : stylesheet.kind = .stylesheet := by rfl
  /-- Pages carry the theme switch: its script in `<head>`, its control in the body. -/
  themeSwitch : Bool := true

/-- **A look from palettes and rules**: the stylesheet is the theme's colour
rules for `palettes` (`Theme.css`: following the system, overridable), then
`rules`, the site's own CSS, which uses the palette as `var(--bg)` and so on. -/
def Look.make (name : AssetName) (palettes : Theme.Palettes) (rules : String)
    (themeSwitch : Bool := true) : Look :=
  { stylesheet := .stylesheet name (Theme.css palettes ++ rules), themeSwitch }

/-- The scripts a page in this look loads. -/
def Look.scripts (l : Look) : List Asset := if l.themeSwitch then [Theme.script] else []

/-- **Every asset a page in this look links**: the stylesheet, then the scripts. -/
def Look.assets (l : Look) : List Asset := l.stylesheet :: l.scripts

/-- `<link rel="stylesheet" href="…">`. -/
def Asset.linkTag (a : Asset) : Html := H.link [H.rel "stylesheet", H.href a.href]

/-- `<script src="…"></script>`: classic and synchronous (no `defer`, no
`async`), so it runs before the body is parsed. See `Html.Theme` for why. -/
def Asset.scriptTag (a : Asset) : Html := H.scriptSrc a.href

/-- How a page links an asset, by its kind. -/
def Asset.tag (a : Asset) : Html :=
  match a.kind with
  | .stylesheet => a.linkTag
  | .script => a.scriptTag

/-- **What the look puts in `<head>`**: the scripts first (each a blocking
fetch the stylesheet need not wait on), then the stylesheet. -/
def Look.headTags (l : Look) : List Html := l.scripts.map Asset.tag ++ [l.stylesheet.tag]

/-- **What the look puts after `<main>`**: the control, if it has the switch. -/
def Look.bodyTail (l : Look) : List Html := if l.themeSwitch then [Theme.button] else []

/-- **A whole page in a site's look.** As `Document`, there is no head to write. -/
structure SiteDocument where
  /-- The look: stylesheet and switch. -/
  look : Look
  /-- The service and host, shown first. Not optional. -/
  masthead : Masthead
  /-- The `<title>`. Text, escaped. -/
  title : String
  /-- The body's content, inside `<main>` after the masthead. -/
  body : List Html
  /-- `<html lang>`. An attribute value, escaped. -/
  lang : String := "en"

/-- **The head every site document has**: charset, viewport, colour scheme,
title, then the look's links. A function of the title and the look alone. -/
def SiteDocument.headOf (l : Look) (title : String) : List Html :=
  [charsetMeta, viewportMeta, colorSchemeMeta, H.title title] ++ l.headTags

def SiteDocument.toHtml (d : SiteDocument) : Html :=
  H.html [H.lang d.lang]
    [ H.head (SiteDocument.headOf d.look d.title)
    , H.body [] (H.main_ [] (d.masthead.toHtml :: d.body) :: d.look.bodyTail) ]

/-- **The page.** -/
def SiteDocument.render (d : SiteDocument) : String := renderDocument d.toHtml

/-! ## What every site document renders to -/

/-- The markup a page in look `l` links its assets with. -/
def Look.headMarkup (l : Look) : String := renderList l.headTags

/-- The markup after `<main>`. -/
def Look.tailMarkup (l : Look) : String := renderList l.bodyTail

private theorem sea1 : escapeAttr "utf-8" = "utf-8" := escapeAttr_plain _ (by kernel_decide)
private theorem sea2 : escapeAttr "viewport" = "viewport" := escapeAttr_plain _ (by kernel_decide)
private theorem sea3 : escapeAttr "width=device-width, initial-scale=1" =
    "width=device-width, initial-scale=1" := escapeAttr_plain _ (by kernel_decide)
private theorem sea4 : escapeAttr "color-scheme" = "color-scheme" := escapeAttr_plain _ (by kernel_decide)
private theorem sea5 : escapeAttr "light dark" = "light dark" := escapeAttr_plain _ (by kernel_decide)

/-- **What every site document renders to, exactly**: the same head lead as a
`Document` (charset, viewport, colour scheme), the escaped title, the look's
links; then the masthead and the content inside `<main>`, and the look's tail.
Nothing the author writes reaches the head except the title, through
`escapeText`. -/
theorem SiteDocument.render_eq (d : SiteDocument) :
    d.render =
      "<!DOCTYPE html>\n<html lang=\"" ++ escapeAttr d.lang ++ "\"><head>" ++ Document.headLead ++
      "<title>" ++ escapeText d.title ++ "</title>" ++ d.look.headMarkup ++
      "</head><body><main><header><strong>" ++ escapeText d.masthead.service ++
      "</strong><code>" ++ escapeText d.masthead.host ++ "</code></header>" ++
      renderList d.body ++ "</main>" ++ d.look.tailMarkup ++ "</body></html>" := by
  simp [SiteDocument.render, SiteDocument.toHtml, SiteDocument.headOf, renderDocument, Masthead.toHtml,
    H.html, H.head, H.body, H.main_, H.header, H.strong, H.code, H.title, H.el, H.meta_, H.voidEl,
    viewportMeta, charsetMeta, colorSchemeMeta, H.name_, H.content_, H.charset, H.lang, H.attr, H.txt,
    Html.render, Html.renderList, Html.renderAttrs, Attr.render, Document.headLead,
    Look.headMarkup, Look.tailMarkup, sea1, sea2, sea3, sea4, sea5]
  -- As `Document.render_eq`: split each run of markup the statement writes as
  -- one literal into the renderer's pieces, by `decide` on closed strings.
  have r1 : ("<!DOCTYPE html>\n<html lang=\"" : String) = "<!DOCTYPE html>\n" ++ "<html" ++ " lang=\"" := by
    decide
  have r2 : ("\"><head>" : String) = "\"" ++ ">" ++ "<head>" := by decide
  have r3 : ("<meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, \
initial-scale=1\"><meta name=\"color-scheme\" content=\"light dark\">" : String) =
      "<meta charset=\"utf-8\">" ++
      "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
      "<meta name=\"color-scheme\" content=\"light dark\">" := by simp
  have r4 : ("</title>" : String) = "</" ++ "title" ++ ">" := by decide
  have r5 : ("</head><body><main><header><strong>" : String) =
      "</" ++ "head" ++ ">" ++ "<body>" ++ "<main>" ++ "<header>" ++ "<strong>" := by decide
  have r6 : ("</strong><code>" : String) = "</" ++ "strong" ++ ">" ++ "<code>" := by decide
  have r7 : ("</code></header>" : String) = "</" ++ "code" ++ ">" ++ "</" ++ "header" ++ ">" := by decide
  have r8 : ("</main>" : String) = "</" ++ "main" ++ ">" := by decide
  have r9 : ("</body></html>" : String) = "</" ++ "body" ++ ">" ++ "</" ++ "html" ++ ">" := by decide
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]
  simp only [String.append_assoc]

/-- The stylesheet's link, rendered: its `href` is the asset's URL. -/
theorem Asset.linkTag_render (a : Asset) :
    render a.linkTag = "<link rel=\"stylesheet\" href=\"" ++ escapeAttr a.href.toString ++ "\">" := by
  have e : escapeAttr "stylesheet" = "stylesheet" := escapeAttr_plain _ (by kernel_decide)
  simp [Asset.linkTag, H.link, H.voidEl, H.rel, H.href, H.attr, H.urlAttr, render, renderAttrs,
    Attr.render, e]
  have r1 : ("<link rel=\"stylesheet\" href=\"" : String) =
      "<link" ++ " rel=\"" ++ "stylesheet" ++ "\"" ++ " href=\"" := by decide
  have r2 : ("\">" : String) = "\"" ++ ">" := by decide
  have r3 : (" rel=\"stylesheet\"" : String) = " rel=\"" ++ "stylesheet" ++ "\"" := by decide
  rw [r1, r2, r3]
  simp only [String.append_assoc]

/-- **Every asset the head links is an asset of the look**, and every asset of
the look is linked: the head's tags are exactly the look's assets' tags (in
head order). So what a site server serves — `Look.assets` — is what the page
asks for. -/
theorem Look.headTags_assets (l : Look) :
    l.headTags.Perm (l.assets.map Asset.tag) := by
  simp only [Look.headTags, Look.assets, List.map_cons]
  exact List.perm_append_singleton _ _ |>.trans (List.Perm.refl _)

/-- The script's tag, rendered: its `src` is the asset's URL, and it has no
`defer` or `async`, so it runs before the body is parsed. -/
theorem Asset.scriptTag_render (a : Asset) :
    render a.scriptTag = "<script src=\"" ++ escapeAttr a.href.toString ++ "\"></script>" := by
  simp [Asset.scriptTag, H.scriptSrc, H.src, H.urlAttr, render, RawText.render, renderAttrs,
    Attr.render, StaticScript.empty]
  have r1 : ("<script src=\"" : String) = "<script" ++ " src=\"" := by decide
  have r2 : ("\"></script>" : String) = "\"" ++ ">" ++ "</script>" := by decide
  rw [r1, r2]
  simp only [String.append_assoc]

/-! ## The defect this rules out, as a `Spec` -/

/-- A head that links the stylesheet and forgets the scripts: the plausible
first version, written when the switch was added to the body but its script
was not added to the head. The control then never appears (it is `hidden`
until the script shows it), silently. -/
def stylesheetOnlyHead (l : Look) (title : String) : List Html :=
  [charsetMeta, viewportMeta, colorSchemeMeta, H.title title, l.stylesheet.tag]

/-- **Every site head carries the viewport and links every asset of its
look.** Over head builders; the counter is `stylesheetOnlyHead`, refuted on a
look with the switch. -/
def siteHeadSpec : Formality.Spec (Look → String → List Html) where
  prop build := ∀ l t, viewportMeta ∈ build l t ∧ ∀ a ∈ l.assets, a.tag ∈ build l t
  impl := SiteDocument.headOf
  satisfies := fun l t => by
    refine ⟨by simp [SiteDocument.headOf], fun a ha => ?_⟩
    simp only [Look.assets, List.mem_cons] at ha
    simp only [SiteDocument.headOf, Look.headTags, List.mem_append, List.mem_cons, List.mem_map]
    rcases ha with rfl | ha
    · simp
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  counter := stylesheetOnlyHead
  rejects := by
    intro h
    have := (h ⟨.stylesheet (.ofLit "s") "", rfl, true⟩ "").2 Theme.script (by simp [Look.assets, Look.scripts])
    simp [stylesheetOnlyHead, Asset.tag, Theme.script, Asset.script, Asset.scriptTag, H.scriptSrc,
      Asset.stylesheet, Asset.linkTag, H.el, H.link, H.voidEl, H.title, charsetMeta, viewportMeta, colorSchemeMeta, H.meta_] at this

/-- The switch's script is served at a path the kernel computes, so an app's
`routesDistinct` and `mkLink` see it (`Asset.href_toString`: the page links
the same path). -/
theorem Theme.script_servedAt : Theme.script.servedAt = "/assets/theme-switch.js" := by decide +kernel

#print axioms Theme.script_servedAt
#print axioms SiteDocument.render_eq
#print axioms Asset.linkTag_render
#print axioms Asset.scriptTag_render
#print axioms Look.headTags_assets
#print axioms siteHeadSpec

end Html
