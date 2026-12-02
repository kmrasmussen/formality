-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Asset
public import Html.Dsl
public import Spec
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-
# `Html.Theme` — light, dark, the system's choice, and a switch to override it

What a site gets: its colours as two palettes, a stylesheet that follows the
reader's system (`prefers-color-scheme`) unless the reader chose otherwise, and
a small control fixed in the lower right that cycles *system → light → dark →
system*, remembered per browser (`localStorage`).

## What holds with no script

The stylesheet follows the system scheme by itself. The control is rendered
`hidden` and only the script un-hides it, so a reader without script sees the
system scheme and no control that would do nothing.

## No flash of the wrong theme, and no inline script

The reader's choice lives in `localStorage`, which only a script can read, so
the attribute the stylesheet keys on (`data-theme` on `<html>`) can only be set
by a script. Two ways to run it before the first paint: inline in `<head>`
(which needs `'unsafe-inline'` or a hash — the hash being what a Worker cannot
compute), or a **classic, synchronous, same-origin** `<script src>` in `<head>`.
`Html.SiteDocument` does the second: the parser stops at the script, the
script sets the attribute on the root element (which exists by then), and the
body is parsed and painted afterwards. The cost is one blocking request on the
first visit; the asset is `immutable`, so every later page reads it from cache.
Its listener for the button waits for `DOMContentLoaded`.

## The cascade, as a model with a theorem

The stylesheet's three colour rules are DATA (`Theme.rules`), and both the CSS
text and the model below are computed from that one list:

```css
:root{color-scheme:light;…light…}
@media (prefers-color-scheme:dark){:root:not([data-theme=light]){color-scheme:dark;…dark…}}
:root[data-theme=dark]{color-scheme:dark;…dark…}
```

`cascade` is CSS Cascading 4 §6 restricted to what these rules can differ in:
a rule applies when its media query and selector match; among those, the
highest specificity wins (Selectors 4 §17: `:root` is (0,1,0); `:root[a=b]` and
`:root:not([a=b])` are (0,2,0) — `:not` counts its argument); among equals, the
later one. `cascade_resolves` proves that for every system scheme and every
choice the scheme in force is the choice, or the system's when the choice is
"system". `rulesSpec`'s counter is the stylesheet written first — the dark
media rule on plain `:root` — under which "light" on a dark system stays dark.

TheoDD-comment-required: not provable — that a browser's cascade is `cascade`
  on these rules is a statement about browsers. The model is stated, small and
  cited, and the rendered CSS is computed from the same rules, so the theorem
  and the stylesheet cannot be about different rules. Checked by hand in
  Firefox and Chromium is NOT claimed: nothing in this change ran a browser.

## The names, each spelled once

The attribute (`data-theme`), its values (`Scheme.name`), the storage key, and
the two element ids are Lean constants; the CSS, the script and the button's
markup are all built from them. The script is the one place they appear as
JavaScript, and it is generated, not written beside them.
-/

namespace Html.Theme

/-! ## Schemes and choices -/

/-- A colour scheme. -/
inductive Scheme where
  | light
  | dark
  deriving DecidableEq, Repr

/-- As CSS's `color-scheme` and `prefers-color-scheme` spell it, and as the
`data-theme` attribute's value. -/
def Scheme.name : Scheme → String
  | .light => "light"
  | .dark => "dark"

/-- **What the reader chose**: follow the system, or one scheme. -/
inductive Choice where
  | system
  | fixed (s : Scheme)
  deriving DecidableEq, Repr

/-- The scheme in force, for a reader's choice on a system preferring `sys`. -/
def Choice.resolve : Choice → Scheme → Scheme
  | .system, sys => sys
  | .fixed s, _ => s

/-- The choice's name, in storage and on the control. -/
def Choice.name : Choice → String
  | .system => "system"
  | .fixed s => s.name

/-- The next choice when the control is pressed: system → light → dark → system. -/
def Choice.next : Choice → Choice
  | .system => .fixed .light
  | .fixed .light => .fixed .dark
  | .fixed .dark => .system

/-- The control visits every choice: three presses come back, and every choice
is reached from `system`. -/
theorem Choice.next_cycle (c : Choice) : c.next.next.next = c := by
  rcases c with _ | ⟨_ | _⟩ <;> rfl

/-! ## The rules, and the cascade they make -/

/-- **What a rule's selector asks of the root element's `data-theme`.** -/
inductive Guard where
  /-- `:root` — nothing. -/
  | any
  /-- `:root[data-theme=s]`. -/
  | is (s : Scheme)
  /-- `:root:not([data-theme=s])`. -/
  | isNot (s : Scheme)
  deriving DecidableEq, Repr

/-- Whether the guard matches, for a reader's choice. The script sets the
attribute to the scheme's name for a fixed choice and removes it for `system`. -/
def Guard.matches : Guard → Choice → Bool
  | .any, _ => true
  | .is s, c => c == .fixed s
  | .isNot s, c => c != .fixed s

/-- The selector's specificity, in its only varying column (Selectors 4 §17):
`:root` (0,1,0); one attribute selector more, plain or inside `:not`, (0,2,0). -/
def Guard.specificity : Guard → Nat
  | .any => 1
  | .is _ => 2
  | .isNot _ => 2

/-- **A colour rule**: under a media condition (or none), for a guard, the
scheme whose colours it sets. -/
structure Rule where
  media : Option Scheme
  guard : Guard
  sets : Scheme
  deriving DecidableEq, Repr

/-- The rule applies, on a system preferring `sys`, for choice `c`. -/
def Rule.applies (r : Rule) (sys : Scheme) (c : Choice) : Bool :=
  (match r.media with | none => true | some m => m == sys) && r.guard.matches c

/-- **The cascade, restricted to these rules**: of the rules that apply, the
one of highest specificity; of equals, the later. The scheme it sets. -/
def cascade (rs : List Rule) (sys : Scheme) (c : Choice) : Option Scheme :=
  (rs.foldl (fun (best : Option Rule) r =>
      if r.applies sys c then
        match best with
        | none => some r
        | some b => if b.guard.specificity ≤ r.guard.specificity then some r else some b
      else best) none).map (·.sets)

/-- **The stylesheet's colour rules.** -/
def rules : List Rule :=
  [ ⟨none, .any, .light⟩
  , ⟨some .dark, .isNot .light, .dark⟩
  , ⟨none, .is .dark, .dark⟩ ]

/-- **The scheme in force is the reader's choice, or the system's.** For every
system preference and every choice. -/
theorem cascade_resolves (sys : Scheme) (c : Choice) : cascade rules sys c = some (c.resolve sys) := by
  rcases sys with _ | _ <;> rcases c with _ | ⟨_ | _⟩ <;> rfl

/-- The rules written first: dark on plain `:root` under the media query. -/
def naiveRules : List Rule :=
  [ ⟨none, .any, .light⟩
  , ⟨some .dark, .any, .dark⟩
  , ⟨none, .is .dark, .dark⟩ ]

/-- **The rules, with teeth.** The counter is `naiveRules`: a reader on a dark
system who chooses light still gets dark, because the media rule matches and,
written later at the same specificity as the light default, wins. -/
def rulesSpec : Formality.Spec (List Rule) where
  prop rs := ∀ sys c, cascade rs sys c = some (Choice.resolve c sys)
  impl := rules
  satisfies := cascade_resolves
  counter := naiveRules
  rejects := by
    intro h
    have := h .dark (.fixed .light)
    simp [cascade, naiveRules, Rule.applies, Guard.matches, Guard.specificity, Choice.resolve] at this

/-! ## Palettes -/

/-- Whether a string is a CSS hex colour: `#` and 3, 4, 6 or 8 hex digits. -/
def isHexColour (s : String) : Bool :=
  match s.toList with
  | '#' :: ds => [3, 4, 6, 8].contains ds.length &&
      ds.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  | _ => false

/-- **A colour**: a hex literal, checked where it is written. A hex colour has
no character that could end a declaration, so a palette cannot inject CSS. -/
structure Colour where
  hex : String
  valid : isHexColour hex = true

/-- A colour from a literal. -/
abbrev Colour.ofLit (s : String) (h : isHexColour s = true := by kernel_decide) : Colour := ⟨s, h⟩

/-- The custom properties a palette sets, which a site's rules use as
`var(--bg)` and so on (`Var.ref`). -/
inductive Var where
  /-- The page. -/
  | bg
  /-- Text. -/
  | fg
  /-- Secondary text: dates, the masthead's host. -/
  | muted
  /-- Rules and borders. -/
  | line
  /-- Links and focus rings. -/
  | accent
  deriving DecidableEq, Repr

def Var.name : Var → String
  | .bg => "--bg" | .fg => "--fg" | .muted => "--muted" | .line => "--line" | .accent => "--accent"

/-- `var(--…)`, for a site writing its rules with `++`. -/
def Var.ref (v : Var) : String := "var(" ++ v.name ++ ")"

/-- **One scheme's colours.** -/
structure Palette where
  bg : Colour
  fg : Colour
  muted : Colour
  line : Colour
  accent : Colour

def Palette.get (p : Palette) : Var → Colour
  | .bg => p.bg | .fg => p.fg | .muted => p.muted | .line => p.line | .accent => p.accent

/-- The declarations: `--bg:#…;--fg:#…;…`. -/
def Palette.declarations (p : Palette) : String :=
  String.join ([Var.bg, .fg, .muted, .line, .accent].map fun v => v.name ++ ":" ++ (p.get v).hex ++ ";")

/-- A site's two palettes. -/
structure Palettes where
  light : Palette
  dark : Palette

def Palettes.get (ps : Palettes) : Scheme → Palette
  | .light => ps.light
  | .dark => ps.dark

/-- **Plain**: a white page and near-black text; in the dark, the reverse.
Every text colour meets WCAG 2.2 AA (4.5:1) against its page, and `line` —
the switch's border, a control boundary — meets §1.4.11's 3:1:

| pair | light | dark |
|---|---|---|
| fg / bg | 17.4 | 15.9 |
| muted / bg | 6.7 | 7.9 |
| accent / bg | 6.7 | 9.0 |
| line / bg | 3.2 | 3.5 |

(Computed with WCAG 2.2's relative-luminance formula, 2026-11-13.) -/
def plain : Palettes where
  light := { bg := .ofLit "#ffffff", fg := .ofLit "#1a1a1a", muted := .ofLit "#5c5c5c"
             line := .ofLit "#8f8f8f", accent := .ofLit "#1d4ed8" }
  dark := { bg := .ofLit "#121212", fg := .ofLit "#ececec", muted := .ofLit "#a8a8a8"
            line := .ofLit "#6b6b6b", accent := .ofLit "#8ab4ff" }

/-! ## The names the stylesheet, the script and the markup share -/

/-- The attribute on `<html>` a fixed choice sets. -/
def themeAttribute : String := "data-theme"
/-- The `localStorage` key the choice is kept under. -/
def storageKey : String := "formality-theme"
/-- The control's id. -/
def buttonId : String := "theme-switch"
/-- The id of the control's text naming the current choice. -/
def modeId : String := "theme-switch-mode"
/-- The control's class (the stylesheet's selector for it). -/
def buttonClass : String := "theme-switch"

/-! ## The stylesheet -/

/-- A guard as a selector suffix after `:root`. -/
def Guard.selector : Guard → String
  | .any => ""
  | .is s => "[" ++ themeAttribute ++ "=" ++ s.name ++ "]"
  | .isNot s => ":not([" ++ themeAttribute ++ "=" ++ s.name ++ "])"

/-- One rule as CSS, its declarations for each scheme given by `decl`. A
palette's are `Palette.declarations` (`Rule.css`); a design system brings more
custom properties (`Html.Tokens`), set by the same rules, so the theorem about
which scheme is in force (`cascade_resolves`) is about its stylesheet too. -/
def Rule.cssWith (decl : Scheme → String) (r : Rule) : String :=
  let block := ":root" ++ r.guard.selector ++ "{color-scheme:" ++ r.sets.name ++ ";" ++
    decl r.sets ++ "}"
  match r.media with
  | none => block
  | some m => "@media (prefers-color-scheme:" ++ m.name ++ "){" ++ block ++ "}"

/-- One rule as CSS. -/
def Rule.css (ps : Palettes) (r : Rule) : String :=
  Rule.cssWith (fun sc => (ps.get sc).declarations) r

/-- The control: fixed in the lower right (inside the safe area on a phone with
a notch), at least 44px tall (WCAG 2.2 §2.5.5's target size), its focus always
visible, hidden until the script shows it, and a page that leaves room for it
at the bottom. Colour transitions only for a reader who has not asked for
reduced motion (`prefers-reduced-motion`, Media Queries 5 §12.1). -/
def switchCss : String :=
  "body{background:" ++ Var.bg.ref ++ ";color:" ++ Var.fg.ref ++ "}" ++
  "." ++ buttonClass ++ "{position:fixed;z-index:10;" ++
  "right:max(1rem,env(safe-area-inset-right));bottom:max(1rem,env(safe-area-inset-bottom));" ++
  "min-height:2.75rem;padding:.5rem .9rem;font:inherit;font-size:.875rem;line-height:1.2;" ++
  "color:" ++ Var.fg.ref ++ ";background:" ++ Var.bg.ref ++ ";border:1px solid " ++ Var.line.ref ++ ";" ++
  "border-radius:999px;cursor:pointer}" ++
  "." ++ buttonClass ++ "[hidden]{display:none}" ++
  "." ++ buttonClass ++ ":focus-visible{outline:3px solid " ++ Var.accent.ref ++ ";outline-offset:2px}" ++
  "html:has(." ++ buttonClass ++ ":not([hidden])) body{padding-bottom:4.5rem}" ++
  "@media (prefers-reduced-motion:no-preference){body,." ++ buttonClass ++
  "{transition:background-color .2s,color .2s}}"

/-- **The theme's stylesheet**: the three colour rules (`rules`), then the
control's. A site's own rules follow it in the same file (`Look.make`). -/
def css (ps : Palettes) : String := String.join (rules.map (Rule.css ps)) ++ switchCss

/-- **The colour rules for any declarations, then the control's**: what
`css` is for a palette, for a design system's larger set of custom
properties (`Html.Tokens.System.css`). The same `rules`, so the same cascade. -/
def cssWith (decl : Scheme → String) : String := String.join (rules.map (Rule.cssWith decl)) ++ switchCss

/-- `css` is `cssWith` at a palette's declarations: one rendering of the rules. -/
theorem css_eq_cssWith (ps : Palettes) : css ps = cssWith (fun sc => (ps.get sc).declarations) := rfl

/-! ## The script -/

/-- A JavaScript string literal of a constant with no quote or backslash. -/
def jsStr (s : String) : String := "\"" ++ s ++ "\""

/-- **The script**: read the stored choice and apply it to `<html>` at once
(before the body is parsed: it is loaded synchronously in `<head>`), then, once
the document is parsed, show the control, label it, and cycle on press. A
storage that throws (disabled, private mode) leaves the choice for this page
only. A change in another tab (`storage`) is followed.

Generated from the constants above, so the attribute, the key, the ids and the
choice names cannot disagree with the stylesheet and the markup. -/
def scriptSource : String :=
  "(function(){\"use strict\";" ++
  "var root=document.documentElement;" ++
  "var KEY=" ++ jsStr storageKey ++ ",ATTR=" ++ jsStr themeAttribute ++ ";" ++
  "var NEXT={" ++
    jsStr Choice.system.name ++ ":" ++ jsStr (Choice.system.next.name) ++ "," ++
    jsStr (Choice.fixed .light).name ++ ":" ++ jsStr ((Choice.fixed .light).next.name) ++ "," ++
    jsStr (Choice.fixed .dark).name ++ ":" ++ jsStr ((Choice.fixed .dark).next.name) ++ "};" ++
  "function valid(v){return v===" ++ jsStr Scheme.light.name ++ "||v===" ++ jsStr Scheme.dark.name ++ ";}" ++
  "function read(){try{var v=window.localStorage.getItem(KEY);return valid(v)?v:" ++
    jsStr Choice.system.name ++ ";}catch(e){return " ++ jsStr Choice.system.name ++ ";}}" ++
  "function write(v){try{if(valid(v)){window.localStorage.setItem(KEY,v);}" ++
    "else{window.localStorage.removeItem(KEY);}}catch(e){}}" ++
  "function apply(v){if(valid(v)){root.setAttribute(ATTR,v);}else{root.removeAttribute(ATTR);}}" ++
  "var choice=read();apply(choice);" ++
  "function wire(){" ++
    "var b=document.getElementById(" ++ jsStr buttonId ++ "),m=document.getElementById(" ++ jsStr modeId ++ ");" ++
    "if(!b||!m){return;}" ++
    "function show(){m.textContent=choice;}" ++
    "show();b.hidden=false;" ++
    "b.addEventListener(\"click\",function(){choice=NEXT[choice];write(choice);apply(choice);show();});" ++
    "window.addEventListener(\"storage\",function(e){if(e.key===KEY){choice=read();apply(choice);show();}});" ++
  "}" ++
  "if(document.readyState===\"loading\"){document.addEventListener(\"DOMContentLoaded\",wire);}else{wire();}" ++
  "})();\n"

/-- **The theme switch's script, as an asset.** One value, so it is fingerprinted
once per process. -/
def script : Asset := .script (.ofLit "theme-switch") scriptSource

/-! ## The control's markup -/

/-- **The control**: a real `<button type="button">`, `hidden` until the script
shows it. Its accessible name is its text, "Theme: system" (and so on), whose
choice part is a polite live region so a screen reader announces the new
choice on press. -/
def button : Html :=
  H.button [H.type_ "button", H.id_ buttonId, H.klass buttonClass, H.flag "hidden",
      H.title_ "Colour scheme: system, light or dark"]
    [H.txt "Theme: ", H.span [H.id_ modeId, H.attr "aria-live" "polite"] [H.txt Choice.system.name]]

#print axioms cascade_resolves
#print axioms rulesSpec
#print axioms Choice.next_cycle

end Html.Theme
