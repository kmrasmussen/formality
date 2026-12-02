-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Dsl
public import Spec
import Html.Theory
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-
# `Html.Document` — a whole page, whose head cannot omit the viewport

`renderDocument : Html → String` takes any `Html` and prepends the doctype; the
`<head>` is whatever the caller built. On 2026-11-13 a passkey
confirmation page, opened on a phone, was found unusably small ("very
non-mobile designed, very tiny"): its head held a charset and a title and nothing else. Without
`<meta name="viewport" content="width=device-width, initial-scale=1">` a phone
lays a page out at a desktop width (~980 CSS px) and then shrinks it to the
screen, so 16px text renders at about 6px and a button is a speck. The
authorization server's pages had the same head. Each was a call site that had
to *remember* the viewport, and every one forgot.

A `Document` has no head field. Its head is computed — charset, viewport,
color scheme, title, the shell stylesheet — so a page rendered through
`Document.render` carries the viewport whatever its author wrote.
`Document.render_eq` states the rendered string exactly, for every document.

TheoDD-comment-required: made unrepresentable — `Document` has no field a head
  could be written into; `Document.render` emits the viewport meta for every
  value of the type (`Document.render_eq`), so "a page without a viewport"
  has no inhabitant among Documents. `headSpec` records the defect as its
  counter. NOT closed for `renderDocument`, which still takes a caller's
  `<head>`: packages above this one still render through it, and retiring it
  is their migration, not this one.

## The shell stylesheet, and the CSP

The stylesheet is one constant, `Shell.style`, inline. A page under
`default-src 'none'` loads no stylesheet from anywhere — its own origin
included — so the only way to style it without widening the policy to
`style-src 'self'` and adding a route is an inline `<style>` admitted by its
hash: `style-src 'sha256-<base64 of SHA-256 of Shell.style.css>'`. Never
`'unsafe-inline'`.

For the hash to admit the element, the bytes hashed must be the bytes between
`<style>` and `</style>` — a raw text element, which a browser hashes without
decoding entities. So `StaticStyle` (the sibling of `Html.StaticScript`)
admits only characters that cannot end the element, and `render_style` proves
the element is emitted verbatim. (Until 2026-11-23 the alphabet also excluded
`>`, which made `escapeText` the identity on a sheet; that exclusion was
dropped for the child combinator, and the identity is now conditional on the
sheet having no `>` — `escapeText_style_of_no_gt`.) This package has no SHA-256
(it is pure Lean, and hand-rolled crypto is a defect), so the digest is computed
where OpenSSL is: each server hashes `Shell.style.css`
(a `pageStyleDigest` in each server's own package).

**Not unrepresentable: a policy that admits a different stylesheet.** The CSP
lives in the server's policy, the digest in the server, the stylesheet here;
they agree because each server names `Shell.style` and each package's test
reads the stylesheet back out of a rendered page and hashes it. The step that
would make it one fact — a response envelope built FROM a `Document`,
deriving `style-src` from it — is designed but not built: the server is a
package above this one, and changing it is its own issue.

## What the stylesheet is, and is not

"Basic better UI", not a design system: one readable column (max 34rem,
1rem side padding), 17px base type (also above the 16px below which iOS
zooms into a focused input), full-width controls at least 44px tall (WCAG 2.2
§2.5.5's target size, Apple HIG's 44pt), light and dark from
`prefers-color-scheme`, and five classes (`Shell.Class`). No web font, no
image, no script.
-/

namespace Html

/-! ## `StaticStyle` — a stylesheet that is a constant, rendered verbatim -/

-- `isStyleChar`, `StaticStyle`, `StaticStyle.ofLit` and its `Append` live in
-- `Html.RawText`, because `Html.Core`'s `RawText.style` names the type. What
-- stays here is what needs `Html.Theory`.

/-- Every character of the alphabet but `>` is one `escapeText` leaves alone.
`>` — the child combinator, admitted 2026-11-23 — is the one it rewrites, and
the element does not go through `escapeText` (`render_style`). -/
theorem isStyleChar_plain (c : Char) (h : isStyleChar c = true) (hgt : c ≠ '>') :
    escapeTextChar c = c.toString := by
  unfold escapeTextChar
  split
  · simp [isStyleChar] at h
  · simp [isStyleChar] at h
  · simp_all
  · rfl

private theorem escapeTextL_style (cs : List Char)
    (h : cs.all isStyleChar = true) (hgt : '>' ∉ cs) :
    (escapeTextL cs).toList = cs := by
  induction cs with
  | nil => simp [escapeTextL]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : c ≠ '>' := fun hc => hgt (by simp [hc])
    rw [escapeTextL, String.toList_append, isStyleChar_plain c h.1 hc, char_toList,
      ih h.2 (fun hm => hgt (List.mem_cons_of_mem c hm))]
    rfl

/-- **`escapeText` does not change a stylesheet that has no child combinator.**
Every other character of the alphabet is one it leaves alone; `>`, admitted
2026-11-23, is the one it rewrites. So this is the claim every sheet written
before that date satisfies — and the reason no CSP hash of one changed. -/
theorem escapeText_style_of_no_gt (s : StaticStyle) (h : '>' ∉ s.css.toList) :
    escapeText s.css = s.css := by
  rw [escapeText_eq]
  apply String.ext
  exact escapeTextL_style _ s.inert h

/-- **The stylesheet is emitted byte for byte**: a CSP `'sha256-…'` source
computed over `s.css` admits exactly the element this renderer writes. The raw
text path does not escape, so this holds for every character of the alphabet —
including `>`. -/
theorem render_style (s : StaticStyle) :
    render (H.style s) = "<style>" ++ s.css ++ "</style>" := by
  simp [H.style, render, RawText.render, renderAttrs, String.append_assoc]

/-- **A joined sheet is those bytes too**: a CSP hash computed over the parts'
`++` chain admits exactly the element a `StaticStyle.join` renders. -/
theorem render_join (ss : List StaticStyle) :
    render (H.style (StaticStyle.join ss)) =
      "<style>" ++ ss.foldr (fun s acc => s.css ++ acc) "" ++ "</style>" := by
  rw [render_style, StaticStyle.join_css]

/-- **And for a sheet with no child combinator it is still the bytes the old
door wrote** (an element with an escaped `text` child): `escapeText` is the
identity on the rest of the alphabet, so no sheet written before 2026-11-23 and
no CSP hash of one changed when `>` was admitted. -/
theorem render_style_as_text_of_no_gt (s : StaticStyle) (h : '>' ∉ s.css.toList) :
    render (H.style s) = "<style>" ++ escapeText s.css ++ "</style>" := by
  rw [render_style, escapeText_style_of_no_gt s h]

/-- A stylesheet holds no `<`: in particular no `</style>`. -/
theorem staticStyle_no_lt (s : StaticStyle) : '<' ∉ s.css.toList :=
  StaticStyle.no_lt s

/-- **The alphabet, with teeth.** The property: no character it admits can end
the element (`<`), and none is a quote, so the sheet carries no string literal
and hence no data. The counter is "printable ASCII", the alphabet written
first, which admits `</style><script>…`. -/
def styleAlphabetSpec : Formality.Spec (Char → Bool) where
  prop admit := ∀ c, admit c = true → c ≠ '<' ∧ c ≠ '"' ∧ c ≠ '\''
  impl := isStyleChar
  satisfies := fun c h =>
    ⟨by rintro rfl; simp [isStyleChar] at h,
     by rintro rfl; simp [isStyleChar] at h,
     by rintro rfl; simp [isStyleChar] at h⟩
  counter := fun c => ' ' ≤ c && c ≤ '~'
  rejects := by
    intro h
    exact (h '<' (by decide)).1 rfl

/-! ## The shell: one stylesheet, five classes

The design requirement for the shell (2026-11-13): *"an auth page needs to look safe and secure
and trustworthy and robust."* Read as: calm and specific. A neutral page, one
sober accent reserved for the primary action, one column, generous spacing,
nothing decorative. The page says where the person is (the masthead: the
service and its host, on every document) and what they are deciding (rows,
not run-on prose). One primary action; the rest visibly secondary. Focus is
always visible; a disabled button looks busy. Every text colour pair meets
WCAG AA (4.5:1) in both schemes, and a control's border meets WCAG 2.2
§1.4.11's 3:1 against the page — the pairs and their ratios are measured in
`Html.Test`.

Nothing is fetched: no web font, no image, no third-party anything. That is a
security property before it is a style choice. -/

namespace Shell

/-- The colours, as custom properties, light then dark. -/
def palette : StaticStyle :=
  .ofLit ":root{color-scheme:light dark;--fg:#1c1c21;--bg:#f6f6f8;--card:#ffffff;--muted:#575763;" ++
  .ofLit "--line:#d0d0d9;--control:#767682;--accent:#244fb8;--on-accent:#ffffff;--warn-line:#a1500a;--warn-bg:#fff7ea}" ++
  .ofLit "@media (prefers-color-scheme:dark){:root{--fg:#ececf1;--bg:#131317;--card:#1c1c22;" ++
  .ofLit "--muted:#a6a6b4;--line:#3a3a45;--control:#8a8a98;--accent:#93aeff;--on-accent:#0b0b10;" ++
  .ofLit "--warn-line:#e8a04a;--warn-bg:#2a1f12}}"

/-- Type, column, masthead. -/
def layout : StaticStyle :=
  .ofLit "*,*::before,*::after{box-sizing:border-box}html{-webkit-text-size-adjust:100%;text-size-adjust:100%}" ++
  .ofLit "body{margin:0;background:var(--bg);color:var(--fg);" ++
  .ofLit "font:1.0625rem/1.55 system-ui,-apple-system,Segoe UI,Roboto,Helvetica,Arial,sans-serif}" ++
  .ofLit "main{max-width:34rem;margin:0 auto;padding:0 1rem 3rem}" ++
  .ofLit "header{display:flex;flex-wrap:wrap;justify-content:space-between;gap:.25rem 1rem;" ++
  .ofLit "padding:.9rem 0;margin-bottom:1.5rem;border-bottom:1px solid var(--line);" ++
  .ofLit "font-size:.9375rem;color:var(--muted)}header strong{color:var(--fg)}" ++
  .ofLit "h1{font-size:1.5rem;line-height:1.25;margin:0 0 1rem}" ++
  .ofLit "h2{font-size:1.15rem;line-height:1.3;margin:1.5rem 0 .5rem}" ++
  .ofLit "p,ul{margin:.75rem 0}ul{padding-left:1.25rem}li{margin:.3rem 0}a{color:var(--accent)}" ++
  .ofLit "code{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:.9em}" ++
  -- Long words (an e-mail, a URL, a client id) break rather than widen the
  -- page: no horizontal scroll at 320 px, or at 200% zoom.
  .ofLit "main{overflow-wrap:anywhere}"

/-- Rows (`dl`), panels, warnings, status. -/
def blocks : StaticStyle :=
  .ofLit "dl{margin:1rem 0;background:var(--card);border:1px solid var(--line);border-radius:.6rem}" ++
  .ofLit "dl div{padding:.7rem 1rem;border-top:1px solid var(--line)}dl div:first-child{border-top:0}" ++
  .ofLit "dt{font-size:.875rem;color:var(--muted)}dd{margin:.15rem 0 0}dd ul{margin:.25rem 0}" ++
  .ofLit ".card{margin:1rem 0;padding:.1rem 1rem;background:var(--card);" ++
  .ofLit "border:1px solid var(--line);border-radius:.6rem}" ++
  .ofLit ".warn{border-color:var(--warn-line);border-left-width:4px;background:var(--warn-bg)}" ++
  .ofLit ".muted{color:var(--muted)}.status{min-height:1.55em;margin:1rem 0;color:var(--muted)}"

/-- Controls: full width, at least 2.75rem (44px) tall, the primary action
filled, the rest outlined; focus always visible; disabled looks busy. -/
def controls : StaticStyle :=
  .ofLit "form{margin:1.25rem 0}label{display:block;margin:1rem 0;font-weight:500}" ++
  .ofLit "input,select,textarea,button{display:block;width:100%;min-height:2.75rem;margin-top:.4rem;" ++
  .ofLit "padding:.6rem .85rem;font:inherit;color:var(--fg);background:var(--card);" ++
  .ofLit "border:1px solid var(--control);border-radius:.5rem}" ++
  .ofLit "input[type=checkbox],input[type=radio]{display:inline-block;width:auto;min-height:0}" ++
  .ofLit "button{margin-top:1.25rem;cursor:pointer;font-weight:600;color:var(--on-accent);" ++
  .ofLit "background:var(--accent);border-color:var(--accent)}" ++
  .ofLit "button:disabled{opacity:.6;cursor:progress}" ++
  .ofLit ".actions{display:flex;flex-wrap:wrap;gap:.75rem;margin-top:1.5rem}" ++
  .ofLit ".actions button{flex:1 1 12rem;margin-top:0}" ++
  .ofLit ".actions button+button{color:var(--fg);background:transparent;border-color:var(--control)}" ++
  .ofLit "a:focus-visible,button:focus-visible,input:focus-visible,select:focus-visible," ++
  .ofLit "textarea:focus-visible{outline:3px solid var(--accent);outline-offset:2px}"

/-- **The shell stylesheet**: every document carries exactly this. The sections
are joined by `StaticStyle.join`, not a `++` chain — a sheet is a list of
sections, and `join_css` says its `.css` is the chain's bytes. -/
def style : StaticStyle := StaticStyle.join [palette, layout, blocks, controls]

/-- The classes `style` defines, and nothing else: a page names one by
constructor, so a typo is a compile error rather than an unstyled element. -/
inductive Class where
  /-- A bordered panel: one grant, one consent entry. -/
  | card
  /-- A panel that warns: amber edge. Use with `card`. -/
  | warn
  /-- A row of buttons: the FIRST is the primary action, the rest secondary.
  So a form lists approve before deny. -/
  | actions
  /-- Secondary text: a footnote. -/
  | muted
  /-- The one place a page reports progress and errors (`role="status"`). -/
  | status
  deriving DecidableEq, Repr

/-- The class's name, as the stylesheet's selector spells it. -/
def Class.name : Class → String
  | .card => "card" | .warn => "warn" | .actions => "actions" | .muted => "muted" | .status => "status"

/-- `class="…"` for some of the shell's classes. -/
def classes (cs : List Class) : Attr := H.klass (" ".intercalate (cs.map Class.name))

/-- `class="…"` for one. -/
def Class.attr (c : Class) : Attr := classes [c]

/-- **Rows**: "label — value" pairs as a description list, the shape of a
decision someone has to read: who, what, where. -/
def rows (rs : List (String × List Html)) : Html :=
  H.dl [] (rs.map fun (k, v) => H.div [] [H.dt [] [H.txt k], H.dd [] v])

end Shell

/-! ## The document -/

/-- **Where the person is**: the service's name and the host serving the
page, shown at the top of every document. A page that asks for a passkey or
a grant names who is asking before anything else. -/
structure Masthead where
  /-- The service, as its operator names it (`Parfit Labs`). -/
  service : String
  /-- The host serving the page, as it appears in the address bar. -/
  host : String
  deriving Repr

/-- The masthead's markup: the service in bold, the host in code. -/
def Masthead.toHtml (m : Masthead) : Html :=
  H.header [] [H.strong [] [H.txt m.service], H.code [] [H.txt m.host]]

/-- **A whole page.** Where it is (the masthead), a title, a language, and the
body's content. There is no head to write: `Document.render` writes it, the
viewport included. -/
structure Document where
  /-- The service and host, shown first. Not optional: a page that cannot say
  where the person is should not be shown to them. -/
  masthead : Masthead
  /-- The `<title>`. Text, escaped. -/
  title : String
  /-- The body's content, laid out in the shell's one column (`<main>`). -/
  body : List Html
  /-- The page's language (`<html lang>`). An attribute value, escaped. -/
  lang : String := "en"

/-- `<meta name="viewport" content="width=device-width, initial-scale=1">` —
the page is laid out at the device's width, not a desktop's. -/
def viewportMeta : Html :=
  H.meta_ [H.name_ "viewport", H.content_ "width=device-width, initial-scale=1"]

/-- `<meta charset="utf-8">`. -/
def charsetMeta : Html := H.meta_ [H.charset "utf-8"]

/-- `<meta name="color-scheme" content="light dark">`: the browser's own
controls and canvas follow the scheme before the stylesheet applies. -/
def colorSchemeMeta : Html := H.meta_ [H.name_ "color-scheme", H.content_ "light dark"]

/-- **The head every document has**, as a function of its title alone. -/
def Document.headOf (title : String) : List Html :=
  [charsetMeta, viewportMeta, colorSchemeMeta, H.title title, H.style Shell.style]

/-- The document as an `Html` tree. -/
def Document.toHtml (d : Document) : Html :=
  H.html [H.lang d.lang]
    [H.head (Document.headOf d.title), H.body [] [H.main_ [] (d.masthead.toHtml :: d.body)]]

/-- **The page.** -/
def Document.render (d : Document) : String := renderDocument d.toHtml

/-- The head's markup before the title: charset, viewport, color scheme. -/
def Document.headLead : String :=
  "<meta charset=\"utf-8\">" ++
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
  "<meta name=\"color-scheme\" content=\"light dark\">"

private theorem escapeAttrL_plain (cs : List Char) (h : cs.all (fun c => !isDangerousAttr c) = true) :
    (escapeAttrL cs).toList = cs := by
  induction cs with
  | nil => simp [escapeAttrL]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hc : escapeAttrChar c = c.toString := by
      have := h.1
      unfold escapeAttrChar; split <;> simp_all [isDangerousAttr, isDangerousText]
    rw [escapeAttrL, String.toList_append, hc, char_toList, ih h.2]
    rfl

/-- `escapeAttr` leaves a string with no dangerous character alone. -/
theorem escapeAttr_plain (s : String) (h : s.toList.all (fun c => !isDangerousAttr c) = true) :
    escapeAttr s = s := by
  rw [escapeAttr_eq]; apply String.ext; exact escapeAttrL_plain _ h

private theorem ea1 : escapeAttr "utf-8" = "utf-8" := escapeAttr_plain _ (by kernel_decide)
private theorem ea2 : escapeAttr "viewport" = "viewport" := escapeAttr_plain _ (by kernel_decide)
private theorem ea3 : escapeAttr "width=device-width, initial-scale=1" = "width=device-width, initial-scale=1" := escapeAttr_plain _ (by kernel_decide)
private theorem ea4 : escapeAttr "color-scheme" = "color-scheme" := escapeAttr_plain _ (by kernel_decide)
private theorem ea5 : escapeAttr "light dark" = "light dark" := escapeAttr_plain _ (by kernel_decide)
private theorem ea6 : escapeAttr "name" = "name" := escapeAttr_plain _ (by kernel_decide)
private theorem ea7 : escapeAttr "content" = "content" := escapeAttr_plain _ (by kernel_decide)

/-- **What every document renders to, exactly**: for every masthead, title,
language and body, the head is `headLead`, the escaped title and the shell
stylesheet verbatim; then the masthead, then the content, inside `<main>`.
Nothing the author writes reaches the head except the title, through
`escapeText`. -/
theorem Document.render_eq (d : Document) :
    d.render =
      "<!DOCTYPE html>\n<html lang=\"" ++ escapeAttr d.lang ++ "\"><head>" ++ Document.headLead ++
      "<title>" ++ escapeText d.title ++ "</title>" ++ "<style>" ++ Shell.style.css ++ "</style>" ++
      "</head><body><main><header><strong>" ++ escapeText d.masthead.service ++
      "</strong><code>" ++ escapeText d.masthead.host ++ "</code></header>" ++
      renderList d.body ++ "</main></body></html>" := by
  simp [Document.render, Document.toHtml, Document.headOf, renderDocument, Masthead.toHtml, H.html,
    H.head, H.body, H.main_, H.header, H.strong, H.code, H.title, H.el, H.meta_, H.voidEl, viewportMeta,
    charsetMeta, colorSchemeMeta, H.name_, H.content_, H.charset, H.lang, H.attr, H.txt, Html.render,
    Html.renderList, Html.renderAttrs, Attr.render, render_style, Document.headLead, ea1, ea2, ea3, ea4, ea5]
  -- The renderer writes a tag in pieces (`"</" ++ name ++ ">"`); the statement
  -- writes runs of markup as one literal. Split each run into the pieces, by
  -- `decide` on closed strings, then both sides are the same chain.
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
  have r8 : ("</main></body></html>" : String) =
      "</" ++ "main" ++ ">" ++ "</" ++ "body" ++ ">" ++ "</" ++ "html" ++ ">" := by decide
  rw [r1, r2, r3, r4, r5, r6, r7, r8]
  simp only [String.append_assoc]

/-! ## The defect this type removes, as a `Spec` -/

/-- A head builder as `pageHtml` had one until 2026-11-13: a charset and a
title. The plausible thing to write, and the defect. -/
def charsetTitleHead (title : String) : List Html := [charsetMeta, H.title title]

/-- **Every head carries the viewport and the shell stylesheet.** Over head
builders; the counter is the head the first authorization pages shipped with (a charset and a title, nothing else). -/
def headSpec : Formality.Spec (String → List Html) where
  prop build := ∀ t, viewportMeta ∈ build t ∧ H.style Shell.style ∈ build t
  impl := Document.headOf
  satisfies := fun t => by simp [Document.headOf]
  counter := charsetTitleHead
  rejects := by
    intro h
    have := (h "").1
    simp [charsetTitleHead, viewportMeta, charsetMeta, H.meta_, H.voidEl, H.title, H.el,
      H.name_, H.charset, H.content_, H.attr] at this

#print axioms render_style
#print axioms render_join
#print axioms StaticStyle.join_css
#print axioms render_style_as_text_of_no_gt
#print axioms escapeText_style_of_no_gt
#print axioms Document.render_eq
#print axioms headSpec

end Html
