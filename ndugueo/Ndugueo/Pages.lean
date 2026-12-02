-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Ndugueo.PathNorm
public import Spec
public meta import Spec
public import KernelDecide
public meta import KernelDecide
import all Init.Data.List.SplitOn.Basic

public section
@[expose] section

/-!
# `Ndugueo.Pages` — an app's page routes, with typed path parameters

A single-page application has two kinds of URL. **API routes** (`Route`) answer
JSON and are what the OpenAPI document describes. **Page routes** are the
addresses a person sees in the location bar — `/`, `/standards`,
`/standards/rfc6749` — and the server's whole job for one of them is to send
the application's shell, with that page's title and description, so that a
link preview, a reload and a pasted URL all work. What the usual SPA server
does instead is serve the shell for *every* path (a catch-all `index.html`),
so a mistyped URL is a `200` and a blank page; and the browser's route table
is a second, hand-written list that agrees with the server's by convention.

Here a page route is one Lean value (`Page`), and an app's pages are one list
(`App.pages`, `Ndugueo.Dispatch`). From that list:

* the dispatcher serves the shell for exactly the paths a page matches, and a
  real `404` for every other path (`Ndugueo.Dispatch.classify`'s `.page`;
  `pageShellSpec` there, whose counter is the catch-all);
* A site generator writes the browser's route table from it, so
  a link in the client names a page of this list with that page's parameters.

## Paths are patterns with typed captures

`Route.path` is a `String` compared for equality (a stated gap):
a route registered as `/u/:handle` matches only the literal `/u/:handle`. A
page's path is instead a list of segments, each a literal or a typed parameter
(`Seg`), and the values of its parameters are a tuple of Lean values
(`Args`). Two functions connect them, and the central theorem is that they are
inverse — **exactly**, not up to normalisation:

`Pattern.matches_iff_render : match segs path = some a ↔ render segs a = path`

So every path a page is served at is the rendering of one argument tuple, and
every argument tuple renders to a path that page is served at. There is no
second spelling of a page: no trailing slash, no upper case, no
percent-encoding of a slug (`/standards/` and `/Standards/rfc6749` are not
pages; they are `404`).

The one parameter kind is `slug` (`[a-z0-9-]+`, the alphabet of
`Html.AssetName`). It is chosen so that a rendered path needs no encoding and
is always its own RFC 3986 normal form (`render_normal`): the server's `400`
for non-normal paths (`PathNorm`) can never refuse a link this module wrote.
A parameter kind whose values need percent-encoding (free text, non-ASCII)
is a later addition; it must come with its own round trip through
formality-rfc3986's encoder.

## The honest wall

* API routes still have `String` paths: the two vocabularies are separate.
  Moving `Route.path` onto `Seg` touches `findRoute`, `servesRoute`,
  `routesDistinct`, the OpenAPI paths and `RouteKey` — a change of its own
  rather than one slipped in here.
* `Page.head` is pure: whether `/standards/rfc9999` exists is decided from data
  compiled into the app. A page whose existence depends on a database would
  need an effectful head (a program), which this does not provide.
-/

namespace Ndugueo.Pages

/-! ## Segments and slugs -/

/-- The characters of a literal segment or a slug: lower-case ASCII letters,
digits and `-`. All are RFC 3986 `unreserved`, none is `/`, `.` or `%`. -/
def isSegChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'

/-- A segment: non-empty, in `isSegChar`'s alphabet. -/
def isSegment (s : List Char) : Bool := !s.isEmpty && s.all isSegChar

theorem isSegChar_ne_slash {c : Char} (h : isSegChar c = true) : c ≠ '/' := by
  rintro rfl; simp [isSegChar] at h

theorem isSegChar_ne_pct {c : Char} (h : isSegChar c = true) : c ≠ '%' := by
  rintro rfl; simp [isSegChar] at h

theorem isSegChar_ne_dot {c : Char} (h : isSegChar c = true) : c ≠ '.' := by
  rintro rfl; simp [isSegChar] at h

theorem isSegment_ne_nil {s : List Char} (h : isSegment s = true) : s ≠ [] := by
  rintro rfl; simp [isSegment] at h

theorem isSegment_all {s : List Char} (h : isSegment s = true) : ∀ c ∈ s, isSegChar c = true := by
  simp only [isSegment, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  exact h.2

/-- **A slug**: the value of a `slug` parameter, and the text of a literal
segment. Checked where it is made. -/
structure Slug where
  val : String
  valid : isSegment val.toList = true

/-- A slug from a literal, checked by the kernel where it is written. -/
abbrev Slug.ofLit (s : String) (h : isSegment s.toList = true := by kernel_decide) : Slug := ⟨s, h⟩

/-- A slug from text, if it is one: what a parameter's parser does. -/
def Slug.parse? (s : String) : Option Slug :=
  if h : isSegment s.toList = true then some ⟨s, h⟩ else none

theorem Slug.ext {a b : Slug} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

instance : DecidableEq Slug := fun a b =>
  if h : a.val = b.val then isTrue (Slug.ext h) else isFalse (fun e => h (e ▸ rfl))

theorem Slug.parse?_val (s : Slug) : Slug.parse? s.val = some s := by
  simp [Slug.parse?, s.valid]

/-! ## Identifiers: page and parameter names

A page's name and a parameter's name become TypeScript property names in the
generated route table, so they are identifiers: a lower-case letter, then
letters and digits. -/

def isIdentStart (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isIdentChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

def isIdent : List Char → Bool
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentChar

/-- **A name** — of a page, or of a parameter. -/
structure Ident where
  val : String
  valid : isIdent val.toList = true

abbrev Ident.ofLit (s : String) (h : isIdent s.toList = true := by kernel_decide) : Ident := ⟨s, h⟩

/-! ## Patterns -/

/-- What a parameter's values are. One kind today; see the module docstring. -/
inductive ParamKind where
  /-- `[a-z0-9-]+`: a `Slug`. -/
  | slug
  deriving DecidableEq, Repr

def ParamKind.name : ParamKind → String
  | .slug => "slug"

/-- The Lean type of a parameter's values. -/
@[reducible] def ParamKind.Val : ParamKind → Type
  | .slug => Slug

/-- **One segment of a page's path**: a literal, or a named, typed parameter. -/
inductive Seg where
  | lit (s : Slug)
  | param (name : Ident) (kind : ParamKind)

/-- The kinds of a pattern's parameters, in order. -/
@[reducible] def kinds : List Seg → List ParamKind
  | [] => []
  | .lit _ :: ss => kinds ss
  | .param _ k :: ss => k :: kinds ss

/-- **A pattern's argument tuple**: one value per parameter, in order. -/
@[reducible] def Args : List ParamKind → Type
  | [] => Unit
  | k :: ks => k.Val × Args ks

/-- The segments a pattern renders to, for an argument tuple. -/
def pieces : (segs : List Seg) → Args (kinds segs) → List (List Char)
  | [], _ => []
  | .lit l :: ss, a => l.val.toList :: pieces ss a
  | .param _ .slug :: ss, (v, a) => v.val.toList :: pieces ss a

/-- Match a path's segments against a pattern. -/
def matchParts : (segs : List Seg) → List (List Char) → Option (Args (kinds segs))
  | [], [] => some ()
  | [], _ :: _ => none
  | _ :: _, [] => none
  | .lit l :: ss, p :: ps => if p = l.val.toList then matchParts ss ps else none
  | .param _ .slug :: ss, p :: ps =>
    if h : isSegment p = true then
      (matchParts ss ps).map fun a => ((⟨String.ofList p, by simpa using h⟩ : Slug), a)
    else none

/-- Split at every `/`, prepending `acc` reversed to the first piece. Core's
`List.splitOn` is the same function (`splitSlash_eq`), but its body is not
exposed to importing modules, so the kernel cannot evaluate it where an app is
checked (`App.pagesDistinct`, `App.pagesClear`: `decide +kernel`). This one
is. -/
def splitSlashAux : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: cs, acc => if c = '/' then acc.reverse :: splitSlashAux cs [] else splitSlashAux cs (c :: acc)

/-- Split at every `/`. -/
def splitSlash (l : List Char) : List (List Char) := splitSlashAux l []

theorem splitSlashAux_eq : ∀ (l acc : List Char),
    splitSlashAux l acc = List.splitOnPPrepend (· == '/') l acc
  | [], _ => by simp [splitSlashAux, List.splitOnPPrepend]
  | c :: cs, acc => by
    unfold splitSlashAux List.splitOnPPrepend
    by_cases h : c = '/'
    · simp [h, splitSlashAux_eq cs []]
    · simp [h, splitSlashAux_eq cs (c :: acc)]

theorem splitSlash_eq (l : List Char) : splitSlash l = l.splitOn '/' := by
  rw [splitSlash, splitSlashAux_eq]; rfl

/-- The path's characters after its leading `/`, as segments: `/` has none. -/
def partsOf (rest : List Char) : List (List Char) := if rest = [] then [] else splitSlash rest

/-- **The path a pattern renders to** (as characters): `/`, then the segments
joined by `/`. -/
def renderChars (segs : List Seg) (a : Args (kinds segs)) : List Char :=
  '/' :: ['/'].intercalate (pieces segs a)

/-- **Match a path** (as characters). -/
def matchChars (segs : List Seg) : List Char → Option (Args (kinds segs))
  | '/' :: rest => matchParts segs (partsOf rest)
  | _ => none

/-- **The path a pattern renders to.** -/
def render (segs : List Seg) (a : Args (kinds segs)) : String := String.ofList (renderChars segs a)

/-- **Match a path against a pattern**: its argument tuple, or `none`. -/
def «match» (segs : List Seg) (path : String) : Option (Args (kinds segs)) := matchChars segs path.toList

/-! ### The round trip -/

theorem matchParts_param_seg {n : Ident} {ss : List Seg} {p : List Char} {ps : List (List Char)}
    (hp : isSegment p = true) :
    matchParts (.param n .slug :: ss) (p :: ps) =
      ((matchParts ss ps).map (fun a => ((⟨String.ofList p, by simpa using hp⟩ : Slug), a)) :
        Option (Args (kinds (.param n .slug :: ss)))) := by
  simp [matchParts, hp]

theorem matchParts_iff : ∀ (segs : List Seg) (ps : List (List Char)) (a : Args (kinds segs)),
    matchParts segs ps = some a ↔ pieces segs a = ps
  | [], [], a => by simp [matchParts, pieces]
  | [], _ :: _, _ => by simp [matchParts, pieces]
  | .lit _ :: _, [], _ => by simp [matchParts, pieces]
  | .param _ .slug :: _, [], (_, _) => by simp [matchParts, pieces]
  | .lit l :: ss, p :: ps, a => by
    have ih := matchParts_iff ss ps a
    simp only [matchParts, pieces, List.cons.injEq]
    by_cases hp : p = l.val.toList
    · subst hp; simp only [↓reduceIte, true_and]; exact ih
    · simp only [hp, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      exact fun h => absurd h.symm hp
  | .param n .slug :: ss, p :: ps, (v, a) => by
    have ih := matchParts_iff ss ps a
    by_cases hp : isSegment p = true
    · rw [matchParts_param_seg hp]
      simp only [pieces, List.cons.injEq]
      cases hm : matchParts ss ps with
      | none =>
        simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
        intro _ h2
        have := ih.mpr h2
        rw [hm] at this; cases this
      | some a' =>
        rw [hm] at ih
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, rfl⟩
          exact ⟨by rw [← h1]; simp, ih.mp rfl⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Slug.ext (by simp [← h1]), Option.some.inj (ih.mpr h2)⟩
    · simp only [matchParts, hp, ↓reduceDIte, pieces, reduceCtorEq, false_iff, List.cons.injEq,
        not_and]
      intro h; subst h; exact absurd v.valid hp

theorem pieces_valid : ∀ (segs : List Seg) (a : Args (kinds segs)),
    ∀ x ∈ pieces segs a, isSegment x = true
  | [], _ => by simp [pieces]
  | .lit l :: ss, a => by
    intro x hx
    simp only [pieces, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact l.valid
    · exact pieces_valid ss a x hx
  | .param _ .slug :: ss, (v, a) => by
    intro x hx
    simp only [pieces, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact v.valid
    · exact pieces_valid ss a x hx

theorem pieces_no_slash (segs : List Seg) (a : Args (kinds segs)) :
    ∀ x ∈ pieces segs a, '/' ∉ x := fun x hx h =>
  isSegChar_ne_slash (isSegment_all (pieces_valid segs a x hx) '/' h) rfl

theorem intercalate_head {x : List Char} {xs : List (List Char)} :
    ∃ t, ['/'].intercalate (x :: xs) = x ++ t := by
  cases xs with
  | nil => exact ⟨[], by simp⟩
  | cons y ys => exact ⟨_, by rw [List.intercalate_cons_cons, List.append_assoc]⟩

theorem intercalate_ne_nil {ls : List (List Char)} (hne : ls ≠ []) (hx : ∀ x ∈ ls, x ≠ []) :
    ['/'].intercalate ls ≠ [] := by
  match ls, hne with
  | x :: xs, _ =>
    have hx0 := hx x (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := intercalate_head (x := x) (xs := xs)
    rw [ht]; simp [hx0]

theorem partsOf_render (segs : List Seg) (a : Args (kinds segs)) :
    partsOf (['/'].intercalate (pieces segs a)) = pieces segs a := by
  unfold partsOf
  by_cases h : pieces segs a = []
  · simp [h]
  · have hne := intercalate_ne_nil h (fun x hx => isSegment_ne_nil (pieces_valid segs a x hx))
    simp only [hne, ↓reduceIte, splitSlash_eq]
    exact List.splitOn_intercalate '/' (pieces_no_slash segs a) h

theorem intercalate_partsOf (rest : List Char) : ['/'].intercalate (partsOf rest) = rest := by
  unfold partsOf
  split
  · rename_i h; subst h; rfl
  · rw [splitSlash_eq]; exact List.intercalate_splitOn '/'

/-- **Match and render are inverse, on characters.** -/
theorem matchChars_iff (segs : List Seg) (path : List Char) (a : Args (kinds segs)) :
    matchChars segs path = some a ↔ renderChars segs a = path := by
  match path with
  | [] => simp [matchChars, renderChars]
  | c :: rest =>
    by_cases hc : c = '/'
    · subst hc
      simp only [matchChars, renderChars, List.cons.injEq, true_and]
      rw [matchParts_iff]
      constructor
      · intro h; rw [h]; exact intercalate_partsOf rest
      · intro h; rw [← h]; exact (partsOf_render segs a).symm
    · have : matchChars segs (c :: rest) = none := by
        unfold matchChars; split
        · rename_i h; cases h; exact absurd rfl hc
        · rfl
      simp only [this, reduceCtorEq, false_iff, renderChars, List.cons.injEq, not_and]
      exact fun h => absurd h.symm hc

/-- **Match and render are inverse** — the central fact of this module: a path
matches a pattern with arguments `a` exactly when it IS the rendering of `a`.
So the server serves a page at a path iff the client's link builder could have
written that path, and from one argument tuple only. -/
theorem match_iff_render (segs : List Seg) (path : String) (a : Args (kinds segs)) :
    «match» segs path = some a ↔ render segs a = path := by
  unfold «match» render
  rw [matchChars_iff]
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [← h]; simp

/-- Every rendering matches, with its own arguments. -/
theorem match_render (segs : List Seg) (a : Args (kinds segs)) :
    «match» segs (render segs a) = some a := (match_iff_render segs _ a).mpr rfl

/-! ### A rendered path is a same-origin path in normal form -/

theorem mem_intercalate_slash : ∀ (ls : List (List Char)) (c : Char),
    c ∈ ['/'].intercalate ls → c = '/' ∨ ∃ l ∈ ls, c ∈ l
  | [], _, h => by simp at h
  | [x], c, h => Or.inr ⟨x, by simp, by simpa using h⟩
  | x :: y :: rest, c, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
    · exact Or.inl h
    · rcases mem_intercalate_slash (y :: rest) c h with h | ⟨l, hl, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hc⟩

/-- A rendered path's characters: `/` and the segment alphabet, nothing else. -/
theorem renderChars_chars (segs : List Seg) (a : Args (kinds segs)) :
    ∀ c ∈ renderChars segs a, c = '/' ∨ isSegChar c = true := by
  intro c hc
  simp only [renderChars, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact Or.inl rfl
  · rcases mem_intercalate_slash _ c hc with h | ⟨l, hl, hcl⟩
    · exact Or.inl h
    · exact Or.inr (isSegment_all (pieces_valid segs a l hl) c hcl)

theorem hasEU_of_no_pct : ∀ (l : List Char), '%' ∉ l → Rfc3986.Normalize.hasEncodedUnreserved l = false
  | [], _ => by simp [Rfc3986.Normalize.hasEncodedUnreserved]
  | c :: rest, h => by
    have hc : c ≠ '%' := fun e => h (e ▸ List.mem_cons_self ..)
    rw [Rfc3986.Normalize.hasEU_plain rest hc]
    exact hasEU_of_no_pct rest (fun hr => h (List.mem_cons_of_mem _ hr))

theorem pctNorm_of_no_pct : ∀ (l : List Char), '%' ∉ l → Rfc3986.Normalize.pctNorm false l = l
  | [], _ => by simp [Rfc3986.Normalize.pctNorm]
  | c :: rest, h => by
    have hc : c ≠ '%' := fun e => h (e ▸ List.mem_cons_self ..)
    rw [Rfc3986.Normalize.pctNorm_plain false rest hc,
      pctNorm_of_no_pct rest (fun hr => h (List.mem_cons_of_mem _ hr))]
    simp [Rfc3986.Normalize.lowIf]

theorem dotStart_of_ne {c : Char} (r : List Char) (hc : c ≠ '.') : Rfc3986.dotStart (c :: r) = false := by
  unfold Rfc3986.dotStart; split <;> simp_all

theorem noDotsFrom_of_no_dot : ∀ (l : List Char) (b : Bool), '.' ∉ l → Rfc3986.noDotsFrom b l = true
  | [], _, _ => by simp [Rfc3986.noDotsFrom]
  | c :: rest, b, h => by
    have hc : c ≠ '.' := fun e => h (e ▸ List.mem_cons_self ..)
    simp only [Rfc3986.noDotsFrom, dotStart_of_ne rest hc, Bool.and_false, Bool.not_false,
      Bool.true_and]
    exact noDotsFrom_of_no_dot rest _ (fun hr => h (List.mem_cons_of_mem _ hr))

/-- **A rendered path is its own normal form**: no percent-encoding at all, no
dot segment. So the dispatcher's `400` for non-normal paths (`PathNorm`) never
refuses a path this module rendered, and a front proxy matching raw bytes sees
the path the page is served at. -/
theorem renderChars_no_pct (segs : List Seg) (a : Args (kinds segs)) : '%' ∉ renderChars segs a :=
  fun h => by
    rcases renderChars_chars segs a '%' h with e | e
    · exact absurd e (by decide)
    · exact isSegChar_ne_pct e rfl

theorem render_normal (segs : List Seg) (a : Args (kinds segs)) :
    pathNonNormal (render segs a) = false := by
  have hchars := renderChars_chars segs a
  have hpct := renderChars_no_pct segs a
  have hdot : '.' ∉ renderChars segs a := fun h => by
    rcases hchars '.' h with e | e
    · exact absurd e (by decide)
    · exact isSegChar_ne_dot e rfl
  simp only [pathNonNormal, render, String.toList_ofList, Rfc3986.Normalize.normalUpToCase,
    Rfc3986.Normalize.hasDotSegment, hasEU_of_no_pct _ hpct, pctNorm_of_no_pct _ hpct,
    Rfc3986.noDots, noDotsFrom_of_no_dot _ true hdot]
  rfl

theorem pctCase_of_no_pct : ∀ (l : List Char), '%' ∉ l → Rfc3986.Normalize.pctCase l = l
  | [], _ => by simp [Rfc3986.Normalize.pctCase]
  | c :: rest, h => by
    have hc : c ≠ '%' := fun e => h (e ▸ List.mem_cons_self ..)
    rw [Rfc3986.Normalize.pctCase.eq_def]
    simp only [hc, ↓reduceIte]
    rw [pctCase_of_no_pct rest (fun hr => h (List.mem_cons_of_mem _ hr))]

/-- **A rendered path is routed by itself**: the dispatcher's key for it
(`dispatchPath`) is the path, character for character. -/
theorem render_dispatchPath (segs : List Seg) (a : Args (kinds segs)) :
    dispatchPath (render segs a) = render segs a := by
  have hn := render_normal segs a
  have ha : acceptPath (render segs a) = some (dispatchPath (render segs a)) := by
    simp [acceptPath, hn]
  exact acceptPath_eq_self ha (by
    rw [render, String.toList_ofList]; exact pctCase_of_no_pct _ (renderChars_no_pct segs a))

/-- **A rendered path stays on this origin**: it begins with one `/` and never
`//`, so as a link or a redirect target it is a path on the current origin,
never a network-path reference to another host (RFC 3986 §4.2). -/
theorem render_sameOrigin (segs : List Seg) (a : Args (kinds segs)) :
    ∃ rest, (render segs a).toList = '/' :: rest ∧ rest.head? ≠ some '/' := by
  refine ⟨['/'].intercalate (pieces segs a), by simp [render, renderChars], ?_⟩
  cases hp : pieces segs a with
  | nil => simp
  | cons x xs =>
    have hx := pieces_valid segs a x (by rw [hp]; exact List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := intercalate_head (x := x) (xs := xs)
    rw [ht]
    match x, hx with
    | c :: x', hx =>
      have := isSegChar_ne_slash (isSegment_all hx c (List.mem_cons_self ..))
      simp [this]

/-! ## Pages and the page table -/

/-- **What a page's shell says about the page**: the tab's title and the
description link previews and search engines show. Text; the shell escapes
it. -/
structure PageHead where
  title : String
  description : String
  deriving DecidableEq, Repr

/-! ## Search state: what a view keeps in the query string

A page's view state — a filter, an open section, a selection — belongs in its
URL, so that back, forward, reload and a shared link reproduce what was seen.
`SearchField` declares one piece of it; the state is one optional value per
field (`SearchState`), and two functions connect it to the query's pairs
(already percent-decoded, as `URLSearchParams` and Ndugueo's query parser give
them): `SearchField.print` and `SearchField.parse`, with
`parse_print : parse fs (print fs st) = st` for every valid state, and
`parse_idem` (what `parse` returns, printed and parsed again, is itself).

One field kind today: a choice among slugs. `parse` is lenient — an unknown
key, a value outside the choices, a repeated key (the first wins, as
`URLSearchParams.get`) are ignored, never refused — because an old link must
still open its page. `print` is canonical: declared fields only, in declared
order, a field without a value absent. -/

/-- **One field of a page's search state**: its query key, and the values it
may take. -/
structure SearchField where
  name : Ident
  choices : List Slug

/-- The state: one optional value per field, in order. -/
abbrev SearchState := List (Option Slug)

/-- A field's value in a query: the FIRST pair under its key, if its value is
one of the choices. -/
def SearchField.read (f : SearchField) (q : List (String × String)) : Option Slug :=
  match q.find? (·.1 == f.name.val) with
  | some (_, v) => f.choices.find? (·.val == v)
  | none => none

/-- **Parse a query into a state.** -/
def SearchField.parse (fs : List SearchField) (q : List (String × String)) : SearchState :=
  fs.map (·.read q)

/-- **Print a state as a query's pairs.** -/
def SearchField.print : List SearchField → SearchState → List (String × String)
  | f :: fs, v :: st => (v.map fun s => [(f.name.val, s.val)]).getD [] ++ SearchField.print fs st
  | _, _ => []

/-- A state for these fields: one value per field, each among its choices. -/
def SearchField.Valid : List SearchField → SearchState → Prop
  | [], [] => True
  | f :: fs, v :: st => (∀ s, v = some s → s ∈ f.choices) ∧ SearchField.Valid fs st
  | _, _ => False

/-- **A page route**: a name (the generated client's key for it), a path
pattern, the head of each page the pattern names — `none` for arguments
that name no page (`/standards/no-such-key`), which the server answers `404`
— and its search state's fields. -/
structure Page where
  name : Ident
  segs : List Seg
  head : Args (kinds segs) → Option PageHead
  search : List SearchField := []

/-- A page with no parameters, always present. -/
def Page.fixed (name : Ident) (segs : List Seg) (h : PageHead)
    (_ : kinds segs = [] := by rfl) (search : List SearchField := []) : Page :=
  { name, segs, head := fun _ => some h, search }

/-! ### The search state's round trip -/

theorem SearchField.read_cons_ne (f : SearchField) (e : String × String) (q : List (String × String))
    (h : e.1 ≠ f.name.val) : f.read (e :: q) = f.read q := by
  unfold SearchField.read
  simp [h]

theorem SearchField.read_print_other (g : SearchField) :
    ∀ (fs : List SearchField) (st : SearchState), (∀ f ∈ fs, f.name.val ≠ g.name.val) →
      ∀ q, g.read (SearchField.print fs st ++ q) = g.read q
  | [], _, _, _ => by simp [SearchField.print]
  | _ :: _, [], _, _ => by simp [SearchField.print]
  | f :: fs, v :: st, h, q => by
    have hf : f.name.val ≠ g.name.val := h f (List.mem_cons_self ..)
    have ih := SearchField.read_print_other g fs st (fun f' hf' => h f' (List.mem_cons_of_mem _ hf')) q
    cases v with
    | none => simpa [SearchField.print] using ih
    | some s =>
      simp only [SearchField.print, Option.map_some, Option.getD_some,
        List.cons_append]
      rw [SearchField.read_cons_ne g _ _ hf]
      exact ih

theorem SearchField.find_choice {cs : List Slug} {s : Slug} (h : s ∈ cs) :
    cs.find? (·.val == s.val) = some s := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    rw [List.find?_cons]
    by_cases hc : c.val = s.val
    · simp only [hc, beq_self_eq_true]; exact congrArg some (Slug.ext hc)
    · have hb : (c.val == s.val) = false := by simpa using hc
      simp only [hb]
      rcases List.mem_cons.mp h with e | h
      · exact absurd (congrArg Slug.val e).symm hc
      · exact ih h

/-- **The round trip**: a valid state, printed and parsed, is itself — given
that no two fields share a key. -/
theorem SearchField.parse_print : ∀ (fs : List SearchField) (st : SearchState),
    (fs.map (·.name.val)).Nodup → SearchField.Valid fs st →
      SearchField.parse fs (SearchField.print fs st) = st
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | f :: fs, v :: st, hd, ⟨hv, hrest⟩ => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
    have hother : ∀ g ∈ fs, g.name.val ≠ f.name.val := fun g hg e => hd.1 ⟨g, hg, e⟩
    unfold SearchField.parse
    simp only [List.map_cons, List.cons.injEq]
    constructor
    · cases v with
      | none =>
        simp only [SearchField.print, Option.map_none, Option.getD_none, List.nil_append]
        have := SearchField.read_print_other f fs st hother []
        simp only [List.append_nil] at this
        rw [this]; simp [SearchField.read]
      | some s =>
        simp only [SearchField.print, Option.map_some, Option.getD_some, List.singleton_append]
        simp [SearchField.read, SearchField.find_choice (hv s rfl)]
    · have ih := SearchField.parse_print fs st hd.2 hrest
      unfold SearchField.parse at ih
      conv => rhs; rw [← ih]
      apply List.map_congr_left
      intro g hg
      have hgf : f.name.val ≠ g.name.val := fun e => hother g hg e.symm
      cases v with
      | none => simp [SearchField.print]
      | some s =>
        simp only [SearchField.print, Option.map_some, Option.getD_some, List.singleton_append]
        exact SearchField.read_cons_ne g (f.name.val, s.val) _ hgf

theorem SearchField.read_valid (f : SearchField) (q : List (String × String)) :
    ∀ s, f.read q = some s → s ∈ f.choices := by
  intro s h
  unfold SearchField.read at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · cases h

/-- What `parse` returns is valid. -/
theorem SearchField.parse_valid : ∀ (fs : List SearchField) (q : List (String × String)),
    SearchField.Valid fs (SearchField.parse fs q)
  | [], _ => trivial
  | f :: fs, q => ⟨f.read_valid q, SearchField.parse_valid fs q⟩

/-- **Parsing is canonical**: what `parse` returns, printed and parsed again,
is itself — whatever the query held (unknown keys, repeats, values outside
the choices). -/
theorem SearchField.parse_idem (fs : List SearchField) (q : List (String × String))
    (hd : (fs.map (·.name.val)).Nodup) :
    SearchField.parse fs (SearchField.print fs (SearchField.parse fs q)) = SearchField.parse fs q :=
  SearchField.parse_print fs _ hd (SearchField.parse_valid fs q)

/-- **A matched page**: which page, and its head. What the shell is rendered
from. -/
structure PageMatch where
  name : String
  head : PageHead
  deriving DecidableEq, Repr

/-- The page at `path`, if this page's pattern matches it and its head names a
page. -/
def Page.resolve (p : Page) (path : String) : Option PageMatch :=
  («match» p.segs path).bind fun a => (p.head a).map fun h => ⟨p.name.val, h⟩

/-- **The page a table serves at `path`**: the first that resolves. (A
well-formed table has at most one pattern matching any path: `distinct`.) -/
def resolve (pages : List Page) (path : String) : Option PageMatch :=
  pages.findSome? (·.resolve path)

theorem Page.resolve_eq_some {p : Page} {path : String} {m : PageMatch} :
    p.resolve path = some m ↔
      ∃ a, render p.segs a = path ∧ p.head a = some m.head ∧ m.name = p.name.val := by
  unfold Page.resolve
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, match_iff_render]
  constructor
  · rintro ⟨a, ha, h, hh, rfl⟩; exact ⟨a, ha, hh, rfl⟩
  · rintro ⟨a, ha, hh, hn⟩
    refine ⟨a, ha, m.head, hh, ?_⟩
    cases m; simp_all

/-- **A table serves a page at `path` only where some page's pattern renders
to `path`** — with arguments whose head is the head served. No path is served
that no page could have linked to. -/
theorem resolve_sound {pages : List Page} {path : String} {m : PageMatch}
    (h : resolve pages path = some m) :
    ∃ p ∈ pages, ∃ a, render p.segs a = path ∧ p.head a = some m.head ∧ m.name = p.name.val := by
  unfold resolve at h
  obtain ⟨p, hp, hr⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨p, hp, Page.resolve_eq_some.mp hr⟩

/-- **Every page of a table is served at its rendering**, whenever its head
names a page. -/
theorem resolve_complete {pages : List Page} {p : Page} (hp : p ∈ pages)
    (a : Args (kinds p.segs)) (h : PageHead) (hh : p.head a = some h) :
    (resolve pages (render p.segs a)).isSome = true := by
  unfold resolve
  rw [List.findSome?_isSome_iff]
  exact ⟨p, hp, by
    rw [Option.isSome_iff_exists]
    exact ⟨⟨p.name.val, h⟩, Page.resolve_eq_some.mpr ⟨a, rfl, hh, rfl⟩⟩⟩

/-! ### No two patterns of a table overlap -/

/-- Two segments can match the same text: two literals only if equal; a
parameter matches every literal (a literal is a slug). -/
def Seg.compatible : Seg → Seg → Bool
  | .lit a, .lit b => a.val == b.val
  | _, _ => true

/-- **Two patterns can match one path**: as long, and compatible segment by
segment. -/
def overlap : List Seg → List Seg → Bool
  | [], [] => true
  | s :: ss, t :: ts => s.compatible t && overlap ss ts
  | _, _ => false

/-- **No pair of a table's patterns overlaps** — decided where an app is
written (`App.pagesDistinct`). -/
def distinct : List Page → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !overlap p.segs q.segs) && distinct ps

theorem overlap_of_pieces : ∀ (s t : List Seg) (a : Args (kinds s)) (b : Args (kinds t)),
    pieces s a = pieces t b → overlap s t = true
  | [], [], _, _, _ => rfl
  | [], .lit _ :: _, _, _, h => by simp [pieces] at h
  | [], .param _ .slug :: _, _, (_, _), h => by simp [pieces] at h
  | .lit _ :: _, [], _, _, h => by simp [pieces] at h
  | .param _ .slug :: _, [], (_, _), _, h => by simp [pieces] at h
  | .lit l :: ss, .lit l' :: ts, a, b, h => by
    simp only [pieces, List.cons.injEq] at h
    have e : l.val = l'.val := by
      have := congrArg String.ofList h.1; simpa using this
    simp [overlap, Seg.compatible, e, overlap_of_pieces ss ts a b h.2]
  | .lit _ :: ss, .param _ .slug :: ts, a, (_, b), h => by
    simp only [pieces, List.cons.injEq] at h
    simp [overlap, Seg.compatible, overlap_of_pieces ss ts a b h.2]
  | .param _ .slug :: ss, .lit _ :: ts, (_, a), b, h => by
    simp only [pieces, List.cons.injEq] at h
    simp [overlap, Seg.compatible, overlap_of_pieces ss ts a b h.2]
  | .param _ .slug :: ss, .param _ .slug :: ts, (_, a), (_, b), h => by
    simp only [pieces, List.cons.injEq] at h
    simp [overlap, Seg.compatible, overlap_of_pieces ss ts a b h.2]

/-- **Patterns that do not overlap never match one path**, so in a `distinct`
table at most one page answers any path, whatever order the table is in. -/
theorem match_disjoint {s t : List Seg} (h : overlap s t = false) (path : String)
    (a : Args (kinds s)) (b : Args (kinds t))
    (ha : «match» s path = some a) (hb : «match» t path = some b) : False := by
  rw [match_iff_render] at ha hb
  have e : renderChars s a = renderChars t b := by
    have := congrArg String.toList (ha.trans hb.symm); simpa [render] using this
  simp only [renderChars, List.cons.injEq, true_and] at e
  have e2 := congrArg partsOf e
  rw [partsOf_render, partsOf_render] at e2
  rw [overlap_of_pieces s t a b e2] at h
  cases h

#print axioms match_iff_render
#print axioms render_normal
#print axioms render_sameOrigin
#print axioms render_dispatchPath
#print axioms resolve_sound
#print axioms resolve_complete
#print axioms match_disjoint
#print axioms SearchField.parse_print
#print axioms SearchField.parse_idem

end Ndugueo.Pages
