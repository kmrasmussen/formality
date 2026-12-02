-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Site
public import Check

public section
@[expose] section

/-
# `Html.Test.Site` — assets, the theme switch, and site documents

What the theorems in `Html.Asset`, `Html.Theme` and `Html.Site` cannot say:
that FNV-1a here IS FNV-1a (the published test vectors), and what a concrete
page in a concrete look renders to — the strings a browser will act on.
-/

namespace Html.Test

open Html Check

/-- A look as a site would write one: the plain palettes, one rule. -/
def demoLook : Look := Look.make (.ofLit "demo") Theme.plain "main{max-width:40rem;margin:0 auto}"

/-- `percentEncodePath` as it was until 2026-11-13, over `String.splitOn`. -/
def legacyPercentEncodePath (s : String) : String :=
  joinSlash (((s.splitOn "/").map percentEncode).filter (fun seg => !seg.isEmpty))

def siteSuite : CheckM Unit := do
  -- `pathSegments` (List.splitOn) against the String.splitOn it replaced.
  for p in ["", "/", "//", "///", "a", "a/b", "/a/b/", "a//b", "//evil.com", " / ", "a b/c?d#e",
            "ü/ß/€", "assets/site.css", "x/", "/x", "%2F/%", "a/./../b", "😀/😀"] do
    checkEq s!"pathSegments agrees with String.splitOn on {repr p}" (percentEncodePath p) (legacyPercentEncodePath p)
  -- FNV-1a 64: the reference vectors (draft-eastlake-fnv, the FNV test suite).
  checkEq "fnv1a64 of the empty string" (hex64 (fnv1a64 "".toUTF8)) "CBF29CE484222325"
  checkEq "fnv1a64 of \"a\"" (hex64 (fnv1a64 "a".toUTF8)) "AF63DC4C8601EC8C"
  checkEq "fnv1a64 of \"foobar\"" (hex64 (fnv1a64 "foobar".toUTF8)) "85944171F73967E8"
  checkEq "hex64 pads to sixteen digits" (hex64 1) "0000000000000001"
  -- The fingerprint changes with the content.
  check "a changed stylesheet gets a changed fingerprint"
    ((Asset.stylesheet (.ofLit "a") "x{}").fingerprint != (Asset.stylesheet (.ofLit "a") "y{}").fingerprint) ""
  -- Where an asset is served, and how it is linked.
  checkEq "the stylesheet is served at /assets/<name>.css" demoLook.stylesheet.servedAt "/assets/demo.css"
  checkEq "the switch's script is served at /assets/theme-switch.js" Theme.script.servedAt
    "/assets/theme-switch.js"
  checkEq "the link carries the fingerprint as v" demoLook.stylesheet.href.toString
    ("/assets/demo.css?v=" ++ demoLook.stylesheet.fingerprint)
  -- A page.
  let d : SiteDocument :=
    { look := demoLook, masthead := { service := "Parfit Labs", host := "blog.example" }
      title := "Hello </title>", body := [H.p [] [H.txt "hi"]] }
  let out := d.render
  check "a site page carries the viewport"
    ((out.splitOn "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">").length == 2) out
  check "a site page links its stylesheet"
    ((out.splitOn ("<link rel=\"stylesheet\" href=\"" ++ demoLook.stylesheet.href.toString ++ "\">")).length == 2) out
  check "a site page loads the switch's script, synchronously"
    ((out.splitOn ("<script src=\"" ++ Theme.script.href.toString ++ "\"></script>")).length == 2) out
  check "the script comes before the stylesheet"
    (decide (((out.splitOn "<script src=").headD "").length < ((out.splitOn "<link rel=").headD "").length)) out
  check "no inline script" ((out.splitOn "<script>").length == 1) out
  check "no inline style" ((out.splitOn "<style").length == 1) out
  check "the switch is a hidden button after <main>"
    ((out.splitOn ("</main><button type=\"button\" id=\"" ++ Theme.buttonId ++ "\"")).length == 2) out
  check "the switch is hidden until its script shows it" ((out.splitOn " hidden ").length == 2) out
  check "the title cannot leave <title>" ((out.splitOn "</title>").length == 2) out
  -- Without the switch: no script, no control.
  let plainOut := { d with look := { demoLook with themeSwitch := false } }.render
  check "no switch: no script" ((plainOut.splitOn "<script").length == 1) plainOut
  check "no switch: no button" ((plainOut.splitOn "<button").length == 1) plainOut
  -- The stylesheet: the three colour rules, the site's rules after them.
  let css := demoLook.stylesheet.content
  check "the light default is on :root"
    ((css.splitOn ":root{color-scheme:light;--bg:#ffffff;").length == 2) css
  check "the system's dark yields to a chosen light"
    ((css.splitOn ("@media (prefers-color-scheme:dark){:root:not([" ++ Theme.themeAttribute ++
      "=light]){color-scheme:dark;--bg:#121212;")).length == 2) css
  check "a chosen dark applies whatever the system"
    ((css.splitOn (":root[" ++ Theme.themeAttribute ++ "=dark]{color-scheme:dark;")).length == 2) css
  check "the site's rules come last" (css.endsWith "main{max-width:40rem;margin:0 auto}") css
  check "the switch's class is styled"
    ((css.splitOn ("." ++ Theme.buttonClass ++ "{position:fixed;")).length == 2) css
  check "motion only without a reduced-motion preference"
    ((css.splitOn "@media (prefers-reduced-motion:no-preference)").length == 2) css
  -- The script and the markup name the same things (one constant each).
  let js := Theme.script.content
  for name in [Theme.buttonId, Theme.modeId, Theme.themeAttribute, Theme.storageKey] do
    check s!"the script names {name}" ((js.splitOn ("\"" ++ name ++ "\"")).length == 2) js
  check "the script cycles system → light → dark → system"
    ((js.splitOn "{\"system\":\"light\",\"light\":\"dark\",\"dark\":\"system\"}").length == 2) js
  check "the script survives a storage that throws" ((js.splitOn "catch(e)").length == 3) js

end Html.Test
