-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.Dispatch
public import Spec
public meta import Spec
import KernelDecide
public meta import KernelDecide

public section
@[expose] section

/-!
# `Ndugueo.PagesTheory` — the dispatcher serves a page's shell exactly where a page is

`Ndugueo.Pages` proves that a pattern's matcher and its renderer are inverse.
This module states what the dispatcher does with them:

* `classify_page_iff` — when `classify` answers `.page`: a normal path, not
  `/openapi.json` or `/docs`, no route at it, a `GET` or `HEAD`, and a page of
  the table resolving there;
* `classify_page_sound` — **the shell is served only at a page's rendering**:
  some page of the table renders, with some arguments, to the path routed, and
  the head served is that page's head for those arguments;
* `classify_page_complete` — **and at every one**: a `GET` or `HEAD` to the
  rendering of any page whose head names a page is answered `.page`
  (using the app's `pagesClear`: no route, and not `/docs`, sits there);
* `pageShellSpec` — the property of the first, with the catch-all that SPA
  servers usually ship as its `counter`: "serve `index.html` for every path
  nothing else answered". It is refuted on a one-page app and `/nope`.

TheoDD-comment-required: regression theorem added — `pageShellSpec` (its
counter, the catch-all shell, is refuted) and `classify_page_sound`; the
catch-all is the defect class "a mistyped URL is a 200 and a blank page",
which this framework has no instance of because it never had pages; the
Spec pins that it does not acquire one.
-/

namespace Ndugueo

open Pages

theorem pageFor_some {Env : Type} {app : App Env} {m : Method} {path : String} {pg : PageMatch}
    (h : pageFor app m path = some pg) : (m = .get ∨ m = .head) ∧ app.pages.at path = some pg := by
  unfold pageFor at h
  split at h
  · rename_i hm
    simp only [Bool.or_eq_true, Method.beq_eq_true] at hm
    exact ⟨hm, h⟩
  · cases h

/-- **When the dispatcher answers with a page.** -/
theorem classify_page_iff {Env : Type} (app : App Env) (m : Method) (path : String) (pg : PageMatch) :
    classify app (some m) path = .page pg ↔
      pathNonNormal path = false ∧ dispatchPath path ≠ "/openapi.json" ∧
        dispatchPath path ≠ "/docs" ∧ routeFor app m path = none ∧ pageFor app m path = some pg := by
  unfold classify
  by_cases h0 : pathNonNormal path = true
  · simp [h0]
  simp only [Bool.not_eq_true] at h0
  simp only [h0, Bool.false_eq_true, ite_false, true_and]
  by_cases h1 : dispatchPath path = "/openapi.json"
  · simp [h1]
  by_cases h2 : dispatchPath path = "/docs"
  · simp [h2]
  simp only [h1, h2, beq_iff_eq, ite_false, ne_eq, not_false_eq_true, true_and]
  cases hr : routeFor app m path with
  | some r0 => simp
  | none =>
    simp only [true_and]
    cases hp : pageFor app m path with
    | some pg0 => simp
    | none =>
      simp only [reduceCtorEq, iff_false]
      split <;> simp

/-- **The shell is served only at a page's rendering**, with that page's head. -/
theorem classify_page_sound {Env : Type} (app : App Env) (m? : Option Method) (path : String)
    (pg : PageMatch) (h : classify app m? path = .page pg) :
    ∃ p ∈ app.pages.table, ∃ a, render p.segs a = dispatchPath path ∧
      p.head a = some pg.head ∧ pg.name = p.name.val := by
  cases m? with
  | none =>
    unfold classify at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
  | some m =>
    obtain ⟨_, _, _, _, hp⟩ := (classify_page_iff app m path pg).mp h
    exact resolve_sound (pageFor_some hp).2

theorem render_ne_of_dot {segs : List Seg} {a : Args (kinds segs)} {s : String}
    (hs : '.' ∈ s.toList) : render segs a ≠ s := by
  intro e
  have : '.' ∈ renderChars segs a := by
    have := congrArg String.toList e; simp only [render, String.toList_ofList] at this; rw [this]; exact hs
  rcases renderChars_chars segs a '.' this with h | h
  · exact absurd h (by decide)
  · exact isSegChar_ne_dot h rfl

/-- **A page is served at every rendering whose head names a page**, on `GET`
and `HEAD`. This is where the app's `pagesClear` is used: no route sits at the
path (so `routeFor` finds none), and it is not `/docs`. -/
theorem classify_page_complete {Env : Type} (app : App Env) {p : Page} (hp : p ∈ app.pages.table)
    (a : Args (kinds p.segs)) (hd : PageHead) (hh : p.head a = some hd)
    (m : Method) (hm : m = .get ∨ m = .head) :
    ∃ pg, classify app (some m) (render p.segs a) = .page pg := by
  have hclear := List.all_eq_true.mp app.pagesClear p hp
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at hclear
  obtain ⟨hdocs, hroutes⟩ := hclear
  have hself := render_dispatchPath p.segs a
  -- No route of the table is at the rendering.
  have hnone : ∀ m', findRoute app.routes m' (render p.segs a) = none := by
    intro m'
    unfold findRoute
    rw [List.find?_eq_none]
    intro r hr hrm
    simp only [Bool.and_eq_true, beq_iff_eq] at hrm
    have e := hrm.2
    rw [hself] at e
    have := hroutes r hr
    have hm : matchChars p.segs (Rfc3986.Normalize.normPath r.path.toList) =
        «match» p.segs (dispatchPath r.path) := by
      simp [«match», dispatchPath]
    rw [hm, e, match_render] at this
    cases this
  have hroute : routeFor app m (render p.segs a) = none := by
    unfold routeFor; rw [hnone m]; simp [hnone]
  have hpage : (app.pages.at (render p.segs a)).isSome = true := by
    unfold PageTable.at; rw [hself]; exact resolve_complete hp a hd hh
  obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp hpage
  refine ⟨pg, (classify_page_iff app m _ pg).mpr ⟨render_normal _ _, ?_, ?_, hroute, ?_⟩⟩
  · rw [hself]; exact render_ne_of_dot (by decide)
  · rw [hself]; intro e; rw [← e, match_render] at hdocs; cases hdocs
  · unfold pageFor
    have : (m == .get || m == .head) = true := by rcases hm with rfl | rfl <;> rfl
    simp only [this, ↓reduceIte, hpg]

/-! ## With teeth: the catch-all shell is refuted -/

/-- **The catch-all**: what an SPA server usually does — serve the shell (here,
the first page's) for every `GET` nothing else answered, so that client-side
routing can take over. A mistyped URL is then a `200` and an empty view. -/
def classifyCatchAll {Env : Type} (app : App Env) (m? : Option Method) (path : String) : Dispatch Env :=
  match classify app m? path, app.pages.table with
  | .unrouted .get, p :: _ => .page ⟨p.name.val, { title := "", description := "" }⟩
  | d, _ => d

/-- The property: whatever page the dispatcher serves at a path, some page of
the table renders to that path, with that head. -/
def ServesOnlyPages (d : App Unit → Option Method → String → Dispatch Unit) : Prop :=
  ∀ app m? path pg, d app m? path = .page pg →
    ∃ p ∈ app.pages.table, ∃ a, render p.segs a = dispatchPath path ∧ p.head a = some pg.head

/-- The page at `/`. -/
def homePage : Page := Page.fixed (.ofLit "home") [] { title := "Home", description := "" }

/-- A one-page app: `/`, and nothing else. -/
def homeOnly : App Unit :=
  { info := { title := "home", version := "0" }, env := (), deployment := .anyHost "a theorem's app"
    routes := []
    pages := { table := [homePage] } }

theorem homeOnly_nope : classify homeOnly (some .get) "/nope" = .unrouted .get := by
  have h0 : pathNonNormal "/nope" = false := by decide +kernel
  have h1 : dispatchPath "/nope" = "/nope" := by decide +kernel
  have h2 : homeOnly.pages.at "/nope" = none := by decide +kernel
  have h3 : allowedMethods homeOnly "/nope" = [] := by decide +kernel
  have hr : routeFor homeOnly .get "/nope" = none := rfl
  have hp : pageFor homeOnly .get "/nope" = none := by
    unfold pageFor; rw [h2]; split <;> rfl
  unfold classify
  simp only [h0, h1, hr, hp, h3, Bool.false_eq_true, ite_false]
  rfl

/-- **The shell is served only where a page is** — `classify` satisfies it
(`classify_page_sound`); the catch-all does not: on a one-page app it serves
the shell at `/nope`, which no page renders to. -/
def pageShellSpec : Formality.Spec (App Unit → Option Method → String → Dispatch Unit) where
  prop := ServesOnlyPages
  impl := classify
  satisfies := fun app m? path pg h => by
    obtain ⟨p, hp, a, hr, hh, _⟩ := classify_page_sound app m? path pg h
    exact ⟨p, hp, a, hr, hh⟩
  counter := classifyCatchAll
  rejects := by
    intro h
    have hc : classifyCatchAll homeOnly (some .get) "/nope" =
        .page ⟨"home", { title := "", description := "" }⟩ := by
      simp only [classifyCatchAll, homeOnly_nope]; rfl
    obtain ⟨p, hp, a, hr, _⟩ := h homeOnly (some .get) "/nope" _ hc
    simp only [homeOnly, List.mem_singleton] at hp
    subst hp
    have h1 : dispatchPath "/nope" = "/nope" := by decide +kernel
    have h2 : render homePage.segs a = "/" := rfl
    rw [h1, h2] at hr
    exact absurd hr (by decide)

#print axioms classify_page_iff
#print axioms classify_page_sound
#print axioms classify_page_complete
#print axioms pageShellSpec

end Ndugueo
