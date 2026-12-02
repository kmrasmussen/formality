-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Theme
public import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Html.Tokens` — the Formality design system, defined once

The tokens every Formality page is styled with — its colours in light and
dark, and its corner radius — as one Lean value (`formality`), rendered two
ways from that value:

* **as CSS custom properties** (`System.css`), set by `Html.Theme`'s three
  colour rules, so the scheme in force is the reader's choice or the system's
  (`Theme.cascade_resolves` is about these rules) and the theme switch works
  on every page that uses them. This is the stylesheet a site's `Look`
  begins with;
* **as Tailwind's theme** (`System.tailwindTheme`), an `@theme inline` block
  that maps each utility colour (`bg-background`, `text-muted-foreground`,
  `border-border`, …) to its custom property. shadcn/ui's components are
  written against exactly these utility names, so they take Formality's
  colours with no edit.

## Why here, and not in the website

A token is a property of HTML pages, not of one site: the standards
catalogue spells the same palette as CSS text today, and the authorization
pages and a blog each have their own. The renderer that already owns the
light/dark cascade and its theorem is this package (`Html.Theme`), so the
design system's values live beside it, and a site — React or server-rendered —
reads them from here.

## Names: the role's, prefixed

A role's custom property is `--f-<role>` (`Role.var`), not shadcn's bare
`--muted`: `Html.Theme`'s switch uses `--muted` and `--accent` with other
meanings (muted *text*, the link colour), and one page carries both. The
Tailwind theme maps the bare utility name to the prefixed property
(`--color-muted: var(--f-muted)`), which is the only place the two meet. The
theme's own five properties are set from roles (`System.themeVars`), so the
switch is drawn in the system's colours.

## Contrast, measured

WCAG 2.2 relative luminance, computed 2026-11-16 for the text pairs a page
draws (≥ 4.5:1 is AA for text):

| pair | light | dark |
|---|---|---|
| foreground / background | 18.7 | 16.9 |
| foreground / card | 19.2 | 15.1 |
| muted-foreground / background | 7.5 | 10.8 |
| muted-foreground / muted | 6.8 | 8.5 |
| primary-foreground / primary | 6.6 | 9.2 |
| primary (as link) / background | 6.3 | 9.2 |
| destructive-foreground / destructive | 5.5 | 5.5 |

The theme switch's border is `muted-foreground` (7.5 / 10.8 against the
page), over WCAG §1.4.11's 3:1 for a control boundary; `border` itself is a
divider, not a control, and is deliberately faint.

TheoDD-comment-required: not provable — WCAG's luminance uses a real power
(2.4), which this package has no arithmetic for; the figures are computed
outside Lean and stated here, as `Theme.plain` states its own.
-/

namespace Html.Tokens

open Html.Theme

/-- **A colour role**: what a colour is FOR. The first nineteen are shadcn/ui's
vocabulary (its components use them by name); the rest are Formality's
status colours: what a requirement's state is. -/
inductive Role where
  | background | foreground
  | card | cardForeground
  | popover | popoverForeground
  | primary | primaryForeground
  | secondary | secondaryForeground
  | muted | mutedForeground
  | accent | accentForeground
  | destructive | destructiveForeground
  | border | input | ring
  | proved | derived | residue | missing | unstatable | stated | other
  deriving DecidableEq, Repr

/-- Every role, in the order the stylesheet sets them. -/
def Role.all : List Role :=
  [.background, .foreground, .card, .cardForeground, .popover, .popoverForeground,
   .primary, .primaryForeground, .secondary, .secondaryForeground, .muted, .mutedForeground,
   .accent, .accentForeground, .destructive, .destructiveForeground, .border, .input, .ring,
   .proved, .derived, .residue, .missing, .unstatable, .stated, .other]

theorem Role.mem_all (r : Role) : r ∈ Role.all := by cases r <;> decide

/-- The role's name as a Tailwind colour: `bg-<name>`, `text-<name>`. -/
def Role.name : Role → String
  | .background => "background" | .foreground => "foreground"
  | .card => "card" | .cardForeground => "card-foreground"
  | .popover => "popover" | .popoverForeground => "popover-foreground"
  | .primary => "primary" | .primaryForeground => "primary-foreground"
  | .secondary => "secondary" | .secondaryForeground => "secondary-foreground"
  | .muted => "muted" | .mutedForeground => "muted-foreground"
  | .accent => "accent" | .accentForeground => "accent-foreground"
  | .destructive => "destructive" | .destructiveForeground => "destructive-foreground"
  | .border => "border" | .input => "input" | .ring => "ring"
  | .proved => "status-proved" | .derived => "status-derived" | .residue => "status-residue"
  | .missing => "status-missing" | .unstatable => "status-unstatable"
  | .stated => "status-stated" | .other => "status-other"

/-- **No two roles share a name**, so no utility is set twice. -/
theorem Role.names_nodup : (Role.all.map Role.name).Nodup := by decide

/-- The role's custom property: `--f-<name>`. -/
def Role.var (r : Role) : String := "--f-" ++ r.name

/-- **A scheme's colours**: one per role. -/
abbrev Scheme' := Role → Colour

/-- **A design system**: the colours of each scheme, and the base corner
radius, in `rem` (the components derive `sm`/`md`/`lg`/`xl` from it, as
shadcn/ui's theme does). -/
structure System where
  light : Scheme'
  dark : Scheme'
  /-- The radius in hundredths of a `rem` (`62` is `0.62rem`): a number, so
  the stylesheet cannot be handed a declaration through it. -/
  radiusCentirem : Nat

def System.get (s : System) : Scheme → Scheme'
  | .light => s.light
  | .dark => s.dark

/-- The `Html.Theme` palette a scheme's roles give: the page, the text, the
muted text, the control's border, the link colour. The theme switch is drawn
with these. -/
def toPalette (c : Scheme') : Palette :=
  { bg := c .background, fg := c .foreground, muted := c .mutedForeground
    line := c .mutedForeground, accent := c .primary }

/-- A scheme's declarations: the theme's five properties, then every role's. -/
def declarations (c : Scheme') : String :=
  (toPalette c).declarations ++ String.join (Role.all.map fun r => r.var ++ ":" ++ (c r).hex ++ ";")

/-- The radius as a CSS length. -/
def System.radius (s : System) : String :=
  toString (s.radiusCentirem / 100) ++ "." ++
    (let f := s.radiusCentirem % 100; (if f < 10 then "0" else "") ++ toString f) ++ "rem"

/-- **The system's stylesheet**: `Html.Theme`'s colour rules over every
role (`Theme.cssWith`), the radius, and the theme switch's rules. A site's
`Look` begins with it. -/
def System.css (s : System) : String :=
  ":root{--f-radius:" ++ s.radius ++ "}" ++ Theme.cssWith (fun sc => declarations (s.get sc))

/-- **The system as Tailwind's theme**: every role's utility colour, and the
radius scale, as references to the custom properties `css` sets. `inline`, so
a utility resolves the property where it is used, and a scheme change (the
switch, the system) recolours every component. -/
def System.tailwindTheme (_ : System) : String :=
  "@theme inline{" ++
  String.join (Role.all.map fun r => "--color-" ++ r.name ++ ":var(" ++ r.var ++ ");") ++
  "--radius-sm:calc(var(--f-radius) - 4px);--radius-md:calc(var(--f-radius) - 2px);" ++
  "--radius-lg:var(--f-radius);--radius-xl:calc(var(--f-radius) + 4px);}\n"

/-! ## The Formality system -/

/-- Light: the palette of the standards catalogue's own page, its page,
surface, text and link colours, extended to every role. -/
def formalityLight : Scheme'
  | .background => .ofLit "#f9f9f7" | .foreground => .ofLit "#0b0b0b"
  | .card => .ofLit "#fcfcfb" | .cardForeground => .ofLit "#0b0b0b"
  | .popover => .ofLit "#fcfcfb" | .popoverForeground => .ofLit "#0b0b0b"
  | .primary => .ofLit "#1c5cab" | .primaryForeground => .ofLit "#ffffff"
  | .secondary => .ofLit "#efeee9" | .secondaryForeground => .ofLit "#0b0b0b"
  | .muted => .ofLit "#efeee9" | .mutedForeground => .ofLit "#52514e"
  | .accent => .ofLit "#efeee9" | .accentForeground => .ofLit "#0b0b0b"
  | .destructive => .ofLit "#c62f2f" | .destructiveForeground => .ofLit "#ffffff"
  | .border => .ofLit "#e1e0d9" | .input => .ofLit "#e1e0d9" | .ring => .ofLit "#1c5cab"
  | .proved => .ofLit "#0ca30c" | .derived => .ofLit "#2a78d6" | .residue => .ofLit "#eda100"
  | .missing => .ofLit "#d03b3b" | .unstatable => .ofLit "#6250d6" | .stated => .ofLit "#5fa8a8"
  | .other => .ofLit "#b9b8b1"

/-- Dark: the same, from the palette's dark half. -/
def formalityDark : Scheme'
  | .background => .ofLit "#0d0d0d" | .foreground => .ofLit "#f0efec"
  | .card => .ofLit "#1a1a19" | .cardForeground => .ofLit "#f0efec"
  | .popover => .ofLit "#1a1a19" | .popoverForeground => .ofLit "#f0efec"
  | .primary => .ofLit "#86b6ef" | .primaryForeground => .ofLit "#0d0d0d"
  | .secondary => .ofLit "#262624" | .secondaryForeground => .ofLit "#f0efec"
  | .muted => .ofLit "#262624" | .mutedForeground => .ofLit "#c3c2b7"
  | .accent => .ofLit "#262624" | .accentForeground => .ofLit "#f0efec"
  | .destructive => .ofLit "#c62f2f" | .destructiveForeground => .ofLit "#ffffff"
  | .border => .ofLit "#2c2c2a" | .input => .ofLit "#2c2c2a" | .ring => .ofLit "#86b6ef"
  | .proved => .ofLit "#0ca30c" | .derived => .ofLit "#3987e5" | .residue => .ofLit "#c98500"
  | .missing => .ofLit "#d03b3b" | .unstatable => .ofLit "#9085e9" | .stated => .ofLit "#3f8f8f"
  | .other => .ofLit "#4a4945"

/-- **The Formality design system.** -/
def formality : System := { light := formalityLight, dark := formalityDark, radiusCentirem := 62 }

#print axioms Role.names_nodup

end Html.Tokens
