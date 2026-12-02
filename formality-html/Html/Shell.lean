-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Site

public section
@[expose] section

/-!
# `Html.Shell` — the document a single-page application is served as

A single-page app's server sends one document for every page: a head that
names the page (title, description, the link-preview tags), the app's
stylesheet and script, and an empty element the script renders into. This is
that document, as a value, in the same discipline as `Html.Document` and
`Html.SiteDocument`: **there is no head field to write**. What varies per page
is text (`title`, `description`), which reaches the head only through the
escaper; what varies per app is assets (`Look`, the app's script), which the
server serves from the same values.

## What is in it

* charset, viewport and colour-scheme `<meta>` (as every document here);
* `<title>`, `<meta name="description">`, and Open Graph's `og:title` /
  `og:description` (what a chat app or a search engine shows for a link);
* `<meta name="…" content="…">` for each `stamps` entry — the app's
  interface fingerprint, for instance, which lets a client tell it is talking
  to another version of the interface;
* the look's links (the theme switch's classic script, then the stylesheet);
* the app's script as `<script type="module" src="…">` — deferred by the
  module semantics (HTML §4.12.1), so it runs after the document is parsed
  and needs no `defer`;
* `<div id="root">` and a `<noscript>` saying the app needs JavaScript;
* the look's tail (the theme switch's control).

## What is NOT here

* **Server rendering of the page's body.** The shell is the same markup for
  every page but the head. A reader without JavaScript sees the title, the
  description and the `<noscript>` text; a crawler that does not run scripts
  indexes only those. That is the honest difference from a framework that
  renders the body on the server (Next.js): stated, not hidden.
-/

namespace Html

/-- **An application's shell, per app**: its look (stylesheet, theme switch)
and its script. -/
structure Shell where
  look : Look
  /-- The app's script: an ES module. -/
  app : Asset
  app_script : app.kind = .script := by rfl
  /-- The id of the element the app renders into. -/
  rootId : String := "root"
  /-- `<html lang>`. -/
  lang : String := "en"

/-- **Every asset a shell links**: the look's, then the app's script. -/
def Shell.assets (s : Shell) : List Asset := s.look.assets ++ [s.app]

/-- `<script type="module" src="…"></script>`. -/
def Asset.moduleTag (a : Asset) : Html := .rawText (.script [H.type_ "module", H.src a.href] .empty)

/-- The `<head>` of a page in this shell. -/
def Shell.headOf (s : Shell) (title description : String) (stamps : List (String × String)) : List Html :=
  [charsetMeta, viewportMeta, colorSchemeMeta, H.title title,
   H.meta_ [H.name_ "description", H.content_ description],
   H.meta_ [H.attr "property" "og:title", H.content_ title],
   H.meta_ [H.attr "property" "og:description", H.content_ description]] ++
  stamps.map (fun (n, v) => H.meta_ [H.name_ n, H.content_ v]) ++
  s.look.headTags ++ [s.app.moduleTag]

/-- **A page in this shell**: the head for this title and description, the
empty root, the `<noscript>` notice, the look's tail. -/
def Shell.toHtml (s : Shell) (title description : String) (stamps : List (String × String)) : Html :=
  H.html [H.lang s.lang]
    [ H.head (s.headOf title description stamps)
    , H.body [] ([H.div [H.id_ s.rootId] [],
                  H.el "noscript" [] [H.p [] [H.txt "This application needs JavaScript."]]] ++
                 s.look.bodyTail) ]

/-- **The shell document**, rendered. -/
def Shell.render (s : Shell) (title description : String) (stamps : List (String × String) := []) : String :=
  renderDocument (s.toHtml title description stamps)

/-- **The head links exactly the shell's assets**: the look's (its own
theorem, `Look.headTags_assets`) and the app's script. So what a site server
serves — `Shell.assets` — is what the page asks for. -/
theorem Shell.assets_linked (s : Shell) (a : Asset) (h : a ∈ s.assets) :
    a ∈ s.look.assets ∨ a = s.app := by
  simpa [Shell.assets] using h

end Html
