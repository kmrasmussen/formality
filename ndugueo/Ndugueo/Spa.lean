-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Site
public import Ndugueo.PagesTheory
public import Ndugueo.Api.Skew
public import Html.Shell

public section
@[expose] section

/-!
# `Ndugueo.Spa` — a single-page application: its shell, its assets, its interface

`Ndugueo.Pages` is the page table and `classify`'s `.page` serves it. This is
the rest of what an SPA needs from its server, each a function of one value:

* **the shell** (`Html.Shell`): `spaPages shell table stamps` is the app's
  `PageTable` — each page answered with the shell document carrying that
  page's title and description, under `Shell.policy`;
* **the assets**: `mountShell shell routes` adds a route for each of the
  shell's assets (`Html.Asset`, cached `immutable` by fingerprint,
  `Ndugueo.assetResponseSpec`), and `mountShell_serves` says every asset the
  shell links is served, by the comparison the dispatcher uses;
* **the interface** (`Interface`): the page table and the API surface, as one
  value with a canonical rendering and a fingerprint. The shell carries it in
  a `<meta>`, the generated client sends it as a request header, and an API
  route that reads the header records a mismatch (`noteInterface`) — the seam
  for version skew between a browser and a rolling deploy, present
  from the first version; nothing is refused on it yet.

## The policy

    default-src 'none'; script-src 'self'; style-src 'self'; font-src 'self'; connect-src 'self';
    base-uri 'none'; form-action 'none'; frame-ancestors 'none'

`connect-src 'self'` is what a site's look does not have and an SPA needs: it
calls its own API. `font-src 'self'` lets the app's stylesheet use fonts it
serves itself (a self-hosted typeface); without it `default-src 'none'`
refuses them and the page silently falls back to system fonts (found
2026-11-16 on the project's website). Nothing inline runs (`CspSource` has no
`'unsafe-inline'`), nothing loads from another origin, and no `<form>`
submits anywhere (a sign-in page will widen `form-action` where it is
derived, here). **What this refuses of a React + Radix app**: a component that
injects a `<style>` element or writes a `style="…"` ATTRIBUTE into server
markup; styles set through the CSSOM (`element.style.x = …`, which React's
`style` prop does) are not governed by `style-src` and work.
-/

namespace Ndugueo

open Html Pages

/-! ## The policy -/

/-- **An SPA shell's content policy.** -/
def _root_.Html.Shell.policy (_ : Html.Shell) : CspPolicy :=
  { directives :=
      [(.defaultSrc, [.none_]), (.scriptSrc, [.self_]), (.styleSrc, [.self_]),
       (.fontSrc, [.self_]), (.connectSrc, [.self_]), (.baseUri, [.none_]), (.formAction, [.none_])] }

/-- What a shell's policy must say: load nothing by default; this origin's
scripts, stylesheets and connections. -/
def AdmitsShell (p : CspPolicy) : Prop :=
  p.defaultNone ∧ CspSource.self_ ∈ p.sources .scriptSrc ∧ CspSource.self_ ∈ p.sources .styleSrc ∧
    CspSource.self_ ∈ p.sources .connectSrc

theorem Shell.policy_admits (s : Html.Shell) : AdmitsShell s.policy := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Html.Shell.policy, CspPolicy.defaultNone, CspPolicy.sources] <;> decide

/-- **The shell's policy admits it, and loads nothing by default.** The counter
is the look's own policy (`Look.policy`), which a site moving from
server-rendered pages to an app would keep: it has no `connect-src`, so under
`default-src 'none'` the app's first `fetch` of its own API is refused. -/
def shellPolicySpec : Formality.Spec (Html.Shell → CspPolicy) where
  prop policy := ∀ s, AdmitsShell (policy s)
  impl := Html.Shell.policy
  satisfies := Shell.policy_admits
  counter := fun s => s.look.policy
  rejects := by
    intro h
    let l : Html.Look := { stylesheet := .stylesheet (.ofLit "s") "", themeSwitch := false }
    have := (h { look := l, app := .script (.ofLit "a") "" }).2.2.2
    simp [Html.Look.policy, CspPolicy.sources, l, Html.Look.scripts] at this

/-! ## The page table -/

/-- **An SPA's pages**: `table`, each answered with `shell` rendered for the
page's head, under the shell's policy. `stamps` are `<meta name content>`
pairs every page carries (the interface fingerprint, `Interface.stamp`). -/
def spaPages (shell : Html.Shell) (table : List Page) (stamps : List (String × String) := []) :
    PageTable :=
  { table
    shell := fun m => { html := shell.render m.head.title m.head.description stamps
                        csp := shell.policy } }

/-- A page is sent under the shell's policy, whatever the page. -/
theorem spaPages_csp (shell : Html.Shell) (table : List Page) (stamps : List (String × String))
    (m : PageMatch) : ((spaPages shell table stamps).shell m).csp = shell.policy := rfl

/-! ## The assets -/

/-- **An SPA's routes**: its own (the API), then a route for every asset of
the shell. -/
def mountShell {Env : Type} (shell : Html.Shell) (routes : List (AnyRoute Env)) : List (AnyRoute Env) :=
  routes ++ shell.assets.map assetRoute

/-- **Every asset the shell links is served** by `mountShell`, as the
dispatcher compares. -/
theorem mountShell_serves {Env : Type} (shell : Html.Shell) (routes : List (AnyRoute Env))
    (a : Html.Asset) (ha : a ∈ shell.assets) :
    servesRoute (mountShell shell routes) .get a.servedAt = true := by
  unfold servesRoute mountShell
  rw [List.any_eq_true]
  exact ⟨assetRoute a, List.mem_append_right _ (List.mem_map_of_mem ha),
    by simp [assetRoute_method, assetRoute_path] <;> decide⟩

/-! ## The interface, and its fingerprint -/

/-- A pattern, rendered canonically: `/standards/:key(slug)`. -/
def _root_.Ndugueo.Pages.Seg.canonical : Seg → String
  | .lit s => s.val
  | .param n k => ":" ++ n.val ++ "(" ++ k.name ++ ")"

def _root_.Ndugueo.Pages.Page.canonical (p : Page) : String :=
  p.name.val ++ " /" ++ "/".intercalate (p.segs.map Seg.canonical) ++
    String.join (p.search.map fun f => " ?" ++ f.name.val ++ "=" ++ "|".intercalate (f.choices.map (·.val)))

/-- **An application's interface**: what a client built against it relies on —
its pages (names, patterns, parameter types, search fields) and its API surface
(`Api.Surface`: every route's method, path, input and output shape). Not its
page heads, its data or its code. -/
structure Interface where
  pages : List Page
  surface : Api.Surface

/-- The interface of a table and a route list. -/
def Interface.of {Env : Type} (pages : List Page) (routes : List (AnyRoute Env)) : Interface :=
  { pages, surface := Api.Surface.ofRoutes routes }

/-- **Its canonical rendering**: the pages one per line, then the surface's
canonical JSON (`Api.Surface.canonical`, the API gate's form). -/
def Interface.canonical (i : Interface) : String :=
  "formality-interface/1\n" ++ String.join (i.pages.map fun p => p.canonical ++ "\n") ++
    Rfc8259.jsonText i.surface.canonical

/-- **Its fingerprint**: FNV-1a (64 bit) of the canonical rendering, in lower-case
hex. Pure, so a Worker computes it; not a security property (as an asset's
fingerprint, `Html.Asset`): it names a version, it authenticates nothing. -/
def Interface.fingerprint (i : Interface) : String :=
  (Html.hex64 (Html.fnv1a64 i.canonical.toUTF8)).toLower

/-- The `<meta name>` the shell carries the fingerprint under. -/
def Interface.metaName : String := "formality-interface"

/-- The shell's stamp: `[(metaName, fingerprint)]`. -/
def Interface.stamp (i : Interface) : List (String × String) := [(Interface.metaName, i.fingerprint)]

/-- **The request header a generated client sends its interface fingerprint
in.** A route that wants to know declares it (`Interface.read`). -/
def Interface.header : Std.Http.Header.Name := ⟨"formality-interface", by decide, by decide⟩

/-- The read a route declares to see the client's fingerprint. -/
def Interface.read : Read :=
  .plainHeader Interface.header
    (description := some "The interface fingerprint the client was generated from (a mismatch is recorded).")

/-- **Record a client generated from another interface**: an `api-skew` event
(`Api.judgeClient`; no released history yet, so a mismatch is `unjudged`,
and a missing header `undeclared`). Never refused. -/
def noteInterface {ε : Effect.Footprint} (i : Interface) (route : String) (h : Single String)
    (hk : Effect.Kind.log ∈ ε := by decide) : Effect.Program ε Unit :=
  match Api.judgeClient i.fingerprint i.surface none h with
  | some skew => Effect.emit (.apiSkew route skew) hk
  | none => pure ()

/-- A client on this interface is not reported. -/
theorem noteInterface_current {ε : Effect.Footprint} (i : Interface) (route : String)
    (hk : Effect.Kind.log ∈ ε) : noteInterface i route (.one i.fingerprint) hk = pure () := by
  simp [noteInterface, Api.judgeClient]

#print axioms shellPolicySpec
#print axioms mountShell_serves

end Ndugueo
