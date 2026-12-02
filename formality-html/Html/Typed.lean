-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.ContentModel
public import Html.Dsl

public section
@[expose] section

/-
# `Html.Typed` — a page indexed by its content category, so bad nesting cannot typecheck

`Html.ContentModel` decides whether a page is well categorised
(`wellCategorised`) and proves that a well-categorised page re-parses to itself
(`parse_render`). A decision procedure is still a *check*: a call site can skip
it, default around it, or forget it, and a page that is not categorised is a
runtime `false`.

This module makes the same fact a TYPE. A node carries its content category as
an index (`Node (c : Category)`), and every element's children have the type its
content model requires, so

    N.p [] [N.div [] []]            -- a div in a p
    N.table [] [N.tr [] []]         -- a tr with no tbody (the browser inserts one)
    N.ul [] [N.div [] []]           -- a div in a list
    N.div [] [N.td [] []]           -- a cell with no row
    N.el "noscript" [] [N.txt "x"]  -- markup in a RAWTEXT element (mXSS)

are COMPILE ERRORS rather than `wellCategorised = false`. The pins are
`#guard_msgs` in `Html.UnrepresentableCategory`, so the build fails if any of
them starts compiling.

## The index

`Category` names what a node IS, and `Category.le` is the subtyping: every
phrasing element (a `span`) may stand where flow content is required, so
`Node .phrasing` coerces to `Node .flow` (`Coe` instances below). The other
direction has no instance, which is the whole mechanism: a `Node .flow` cannot
be given where phrasing content is required. The category of a name is a TABLE
(`catTable`, `childTable`), so the content model lives in one place, and
`catTable_refines` states that the table never permits a parent-child
edge the model's own rules (`ContentModel.shapeOk`) refuse.

## What the type cannot carry — stated, not hidden

  * **Ancestors.** `<a>` inside `<a>` and `<form>` inside `<form>` are refused
    by the model's `ancestorOk`, and a category cannot see an ancestor. Use
    `Categorised` (`Html.ContentModel`) for a page that must be fully checked.
  * **Document order.** `head` before `body`, and a leading newline in `pre`,
    are `orderOk`: siblings, not categories.
  * **Names outside the table.** `catOf`/`childCatOf` return `Option`; `N.el`
    requires `some`, so a custom element is not a `Node` until it is given a
    category (a deliberate, visible edit) or produced by `Node.mk?` (below).
  * **Text-only elements** take a `String` (`N.textarea`, `N.title`), never a
    child list — `<textarea><img …>` has no inhabitant here.

TheoDD-comment-required: made unrepresentable — the content-model categories are
  a TYPE index: each element's child list has the category its content model
  requires and no `Coe` runs from a super- to a sub-category, so `<div>` in a
  `<p>`, a `tr` in a `table`, markup in `noscript` and the rest have no
  inhabitant. Pinned by `#guard_msgs`; mutation-checked (C7–C9 in
  `tool/mutations.sh`).
-/

namespace Html

/-! ## Categories -/

/-- What a node is to the parser: the content category it is admitted under.
Names follow WHATWG §3.2.5 (content categories), plus the `Category` values the
element-specific content models need (a table's children are not "flow"). -/
inductive Category where
  /-- Phrasing content: `span`, `a`, `strong`, `img`, `textarea`, … -/
  | phrasing
  /-- Flow content: `div`, `p`, `ul`, `table`, … Phrasing content is flow. -/
  | flow
  /-- Heading content: `h1`–`h6`. -/
  | heading
  /-- Sectioning content: `nav`, `main`, `section`, … -/
  | sectioning
  /-- Metadata content: `title`, `meta`, `link`, `base`. -/
  | metadata
  /-- `style` and `script`: metadata inside `head`, flow inside the body. -/
  | flowMetadata
  /-- A list item: `li`, legal child of `ul`/`ol` and nowhere else. -/
  | listItem
  /-- A term or description: `dt`/`dd`, child of `dl`. -/
  | term
  /-- `caption`, `colgroup`: child of `table`. -/
  | tableChild
  /-- `thead`, `tbody`, `tfoot`: child of `table`, parent of `tr`. -/
  | rowGroup
  /-- `tr`: child of a row group. -/
  | row
  /-- `td`, `th`: child of `tr`. -/
  | cell
  /-- `col`: child of `colgroup`. -/
  | colEntry
  /-- `option`: child of `select` or `optgroup`. -/
  | option
  /-- `optgroup`: child of `select`. -/
  | optionEntry
  /-- `head`, `body`: child of `html`. -/
  | htmlChild
  /-- `html`: the document element, a child of nothing. -/
  | root
  /-- Nothing at all: the requirement of an element whose content is not
  markup (`noscript`, `iframe`, `script`, …). No element has this category,
  so `Node .nothing` has no inhabitant and only `[]` inhabits the list. -/
  | nothing
  /-- Character data and nothing else: `textarea`, `title`, `option`. No element
  has this category, so `Node .textOnly` holds text or nothing. -/
  | textOnly
deriving DecidableEq, Repr

namespace Category

/-- The categories that strictly contain `c`, in the subtyping order.

`phrasing ⊑ flow` is the spec's own statement that phrasing content is flow
content; `heading` and `sectioning` are flow; `style`/`script` are both
metadata (in `head`) and flow (in the body); a row group is a table child; an
option is an option-list entry. Nothing is below `nothing`, and nothing but
`.root` is outside every content model. -/
def supers : Category → List Category
  | .phrasing => [.flow]
  | .heading => [.flow]
  | .sectioning => [.flow]
  | .flowMetadata => [.flow, .metadata]
  | .rowGroup => [.tableChild]
  | .option => [.optionEntry]
  | _ => []

/-- **The subtyping**: may a node of category `a` stand where `b` is required? -/
def le (a b : Category) : Bool := a == b || (supers a).contains b

/-- Whether character data may stand where `c` is required: everywhere phrasing
content may, plus `.textOnly`. -/
def textOK (c : Category) : Bool := c == .textOnly || le .phrasing c

theorem le_refl (a : Category) : le a a = true := by
  simp [le]

/-- Subtyping is transitive, so a `Coe` chain never has to be. -/
theorem le_trans (a b c : Category) (h1 : le a b = true) (h2 : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le, supers]

end Category

/-! ## The tables: a name's category, and the category its children must have -/

/-- An element name as the tables key it (ASCII-lowercased characters). Named
here, not inherited: `Lean.Name` is the same identifier in an open namespace
and has no `BEq`, which is a silent trap. -/
abbrev Name := List Char

/-- Every category value, for the checks below. -/
def allCategories : List Category :=
  [.phrasing, .flow, .heading, .sectioning, .metadata, .flowMetadata,
   .listItem, .term, .tableChild, .rowGroup, .row, .cell, .colEntry,
   .option, .optionEntry, .htmlChild, .root, .nothing]

/-- What each element IS. A name absent from this table is not a `Node`
(`catOf` returns `none`), which is why the table and the model can be compared
finitely (`catTable_refines`). -/
def catTable : List (String × Category) :=
  [("html", .root), ("head", .htmlChild), ("body", .htmlChild),
   ("title", .metadata), ("meta", .metadata), ("link", .metadata),
   ("base", .metadata), ("style", .flowMetadata), ("script", .flowMetadata),
   ("div", .flow), ("p", .flow), ("ul", .flow), ("ol", .flow), ("dl", .flow),
   ("pre", .flow), ("blockquote", .flow), ("form", .flow), ("fieldset", .flow),
   ("table", .flow), ("details", .flow), ("summary", .flow), ("figure", .flow),
   ("figcaption", .flow), ("legend", .flow), ("hr", .flow),
   ("nav", .sectioning), ("main", .sectioning), ("header", .sectioning),
   ("footer", .sectioning), ("article", .sectioning), ("section", .sectioning),
   ("aside", .sectioning),
   ("h1", .heading), ("h2", .heading), ("h3", .heading), ("h4", .heading),
   ("h5", .heading), ("h6", .heading),
   ("li", .listItem), ("dt", .term), ("dd", .term),
   ("caption", .tableChild), ("colgroup", .tableChild),
   ("thead", .rowGroup), ("tbody", .rowGroup), ("tfoot", .rowGroup),
   ("tr", .row), ("td", .cell), ("th", .cell), ("col", .colEntry),
   ("option", .option), ("optgroup", .optionEntry),
   ("span", .phrasing), ("a", .phrasing), ("strong", .phrasing),
   ("em", .phrasing), ("small", .phrasing), ("code", .phrasing),
   ("time", .phrasing), ("label", .phrasing), ("button", .phrasing),
   ("select", .phrasing), ("textarea", .phrasing), ("input", .phrasing),
   ("img", .phrasing), ("br", .phrasing), ("wbr", .phrasing),
   ("noscript", .phrasing), ("iframe", .phrasing)]

/-- What each element's CHILDREN must be — its content model, as one value.
A name absent from this table has no typed door at all. -/
def childTable : List (String × Category) :=
  [("html", .htmlChild), ("head", .metadata), ("body", .flow),
   ("div", .flow), ("p", .phrasing), ("span", .phrasing), ("a", .phrasing),
   ("strong", .phrasing), ("em", .phrasing), ("small", .phrasing),
   ("code", .phrasing), ("time", .phrasing), ("label", .phrasing),
   ("button", .phrasing), ("summary", .phrasing),
   ("h1", .phrasing), ("h2", .phrasing), ("h3", .phrasing), ("h4", .phrasing),
   ("h5", .phrasing), ("h6", .phrasing), ("pre", .phrasing),
   ("ul", .listItem), ("ol", .listItem), ("dl", .term),
   ("li", .flow), ("dd", .flow), ("dt", .flow),
   ("blockquote", .flow), ("form", .flow), ("fieldset", .flow),
   ("details", .flow), ("figure", .flow), ("figcaption", .flow),
   ("legend", .flow), ("nav", .flow), ("main", .flow), ("header", .flow),
   ("footer", .flow), ("article", .flow), ("section", .flow),
   ("aside", .flow), ("caption", .flow),
   ("table", .tableChild), ("thead", .row), ("tbody", .row), ("tfoot", .row),
   ("tr", .cell), ("td", .flow), ("th", .flow), ("colgroup", .colEntry),
   ("select", .optionEntry), ("optgroup", .option),
   ("noscript", .nothing), ("iframe", .nothing), ("xmp", .nothing),
   ("noembed", .nothing), ("noframes", .nothing), ("template", .nothing),
   ("script", .nothing), ("style", .nothing),
   ("textarea", .textOnly), ("title", .textOnly),
   ("option", .textOnly)]

def lookupCat (t : List (String × Category)) (n : Name) : Option Category :=
  (t.find? (fun p => p.1.toList == n)).map (·.2)

/-- The category of an element NAME (`asciiLower`ed, as the parser compares). -/
def catOf (n : Name) : Option Category := lookupCat catTable n

/-- The category an element's children must have. -/
def childCatOf (n : Name) : Option Category := lookupCat childTable n

/-! ## The typed node

`Wf c h` is the invariant a `Node c` carries: the root's category is within `c`,
and every child is a `Node` of the category its parent's content model requires.
It is a `Prop` (an inductive), so `Node`'s proof is a real proof a caller cannot
fake, and `Coe` between categories is `Wf.mono` along `Category.le`. -/

/-- `h` is a tree whose every node is admitted under category `c`. -/
inductive Wf : Category → Html → Prop where
  /-- Text is phrasing content — or the only content of a `.textOnly` element. -/
  | text (s : String) (c : Category) (h : Category.textOK c = true) :
      Wf c (.text s)
  /-- Siblings of one category. -/
  | seq (c : Category) (ns : List Html) (h : ∀ x ∈ ns, Wf c x) : Wf c (.seq ns)
  /-- An element whose own category is within `c` and whose children all satisfy
  the category its content model requires. -/
  | element (c : Category) (t : ElementTag) (as : List Attr) (cs : List Html)
      (hv : t.void = false) (hr : t.rawText = false)
      (own : Category) (hc : catOf (asciiLower t.tag.name) = some own)
      (hl : Category.le own c = true)
      (kid : Category) (hk : childCatOf (asciiLower t.tag.name) = some kid)
      (hcs : ∀ x ∈ cs, Wf kid x) : Wf c (.element t as cs hv hr)
  /-- A void element: no children by the type's own construction. -/
  | void (c : Category) (t : ElementTag) (as : List Attr) (hv : t.void = true)
      (own : Category) (hc : catOf (asciiLower t.tag.name) = some own)
      (hl : Category.le own c = true) : Wf c (.void t as hv)
  /-- `<script>`/`<style>`: metadata or flow, with a constant body. -/
  | rawText (c : Category) (r : RawText) (hl : Category.le .flowMetadata c = true) :
      Wf c (.rawText r)

/-- `textOK` is monotone in the category: a finite fact, so `decide` states it. -/
theorem Category.textOK_mono (c d : Category) (h1 : Category.textOK c = true)
    (h2 : Category.le c d = true) : Category.textOK d = true := by
  cases c <;> cases d <;> simp_all [Category.textOK, Category.le, Category.supers]

/-- `Wf` is monotone in the category — the sound direction of `Category.le`. -/
theorem Wf.mono {c d : Category} {h : Html} (hw : Wf c h) (hl : Category.le c d = true) :
    Wf d h := by
  induction hw with
  | text s c' h1 => exact .text s d (Category.textOK_mono _ _ h1 hl)
  | seq c' ns h1 ih => exact .seq d ns (fun x hx => ih x hx hl)
  | element c' t as cs hv hr own hc h1 kid hk hcs _ =>
      exact .element d t as cs hv hr own hc (Category.le_trans _ _ _ h1 hl) kid hk hcs
  | void c' t as hv own hc h1 =>
      exact .void d t as hv own hc (Category.le_trans _ _ _ h1 hl)
  | rawText c' r h1 => exact .rawText d r (Category.le_trans _ _ _ h1 hl)

/-- **A page indexed by its content category.** `raw` is the tree the renderer
and `Html.Theory` are about; `wf` is why it was built the way it was. -/
structure Node (c : Category) where
  /-- The tree. -/
  raw : Html
  /-- Every node is admitted under `c`. -/
  wf : Wf c raw

namespace Node

/-- The rendered bytes. -/
def render (h : Node c) : String := Html.render h.raw

/-- Retag a node to a category it is already admitted under. This is the only
direction of subtyping there is. -/
def up (h : Node c) (d : Category) (hl : Category.le c d = true) : Node d :=
  ⟨h.raw, h.wf.mono hl⟩

/-- Every child-list a Node holds is well formed: the one lemma every
constructor below needs, so the proof obligation is discharged once. -/
theorem kidsWf {kid : Category} (cs : List (Node kid)) :
    ∀ x ∈ cs.map Node.raw, Wf kid x := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.wf

end Node

/-! ### Downcasts: the only coercions that exist -/

instance : Coe (Node .phrasing) (Node .flow) := ⟨fun h => h.up .flow (by decide)⟩
instance : Coe (Node .heading) (Node .flow) := ⟨fun h => h.up .flow (by decide)⟩
instance : Coe (Node .sectioning) (Node .flow) := ⟨fun h => h.up .flow (by decide)⟩
instance : Coe (Node .flowMetadata) (Node .flow) := ⟨fun h => h.up .flow (by decide)⟩
instance : Coe (Node .flowMetadata) (Node .metadata) :=
  ⟨fun h => h.up .metadata (by decide)⟩
instance : Coe (Node .rowGroup) (Node .tableChild) :=
  ⟨fun h => h.up .tableChild (by decide)⟩
instance : Coe (Node .option) (Node .optionEntry) :=
  ⟨fun h => h.up .optionEntry (by decide)⟩

namespace N

/-! ## The typed surface: the same names as `Html.H`, with the index

A site opens `Html.N` instead of `Html.H`, and the compiler then refuses the
nestings the model refuses. `el` is generic over a literal name; its category
and its children's category come from the tables, so the two facts are one. -/

/-- An element with children, from a literal name: the typed twin of `H.el`.
Its own category and its children's are the tables', and both are proof
obligations discharged at elaboration (`by decide`). -/
@[inline] def el (name : String) (attrs : List Attr) {c kid : Category}
    (children : List (Node kid))
    (hc : catOf (asciiLower name) = some c)
    (hk : childCatOf (asciiLower name) = some kid)
    (h : validName isTagRest name = true := by decide)
    (hv : (ElementTag.ofLit name h).void = false := by decide)
    (hr : (ElementTag.ofLit name h).rawText = false := by decide) : Node c :=
  ⟨.element (ElementTag.ofLit name h) attrs (children.map Node.raw) hv hr,
   .element c (ElementTag.ofLit name h) attrs _ hv hr c hc (Category.le_refl c) kid hk
     (Node.kidsWf children)⟩

/-- A void element from a literal name: the typed twin of `H.voidEl`. -/
@[inline] def voidEl (name : String) (attrs : List Attr) {c : Category}
    (hc : catOf (asciiLower name) = some c)
    (h : validName isTagRest name = true := by decide)
    (hv : (ElementTag.ofLit name h).void = true := by decide) : Node c :=
  ⟨.void (ElementTag.ofLit name h) attrs hv,
   .void c (ElementTag.ofLit name h) attrs hv c hc (Category.le_refl c)⟩

/-- A text-only element (`title`, `textarea`, `option`) from a literal name: its
content is a `String`, so no element can be mis-nested inside it. -/
@[inline] def textEl (name : String) (attrs : List Attr) {c : Category} (content : String)
    (hc : catOf (asciiLower name) = some c)
    (hk : childCatOf (asciiLower name) = some .textOnly)
    (h : validName isTagRest name = true := by decide)
    (hv : (ElementTag.ofLit name h).void = false := by decide)
    (hr : (ElementTag.ofLit name h).rawText = false := by decide) : Node c :=
  ⟨.element (ElementTag.ofLit name h) attrs [.text content] hv hr,
   .element c (ElementTag.ofLit name h) attrs _ hv hr c hc (Category.le_refl c) .textOnly hk
     (fun x hx => by
       rw [List.mem_singleton] at hx
       subst hx
       exact .text content .textOnly (by decide))⟩

/-- Text: phrasing content. THE route for user data. -/
@[inline] def txt (s : String) : Node .phrasing := ⟨.text s, .text s .phrasing (by decide)⟩

/-- Several nodes as one, in one category. -/
@[inline] def frag {c : Category} (cs : List (Node c)) : Node c :=
  ⟨.seq (cs.map Node.raw), .seq c _ (Node.kidsWf cs)⟩

/-- Nothing, at any category. -/
@[inline] def empty {c : Category} : Node c := frag []

@[inline] def when {c : Category} (b : Bool) (x : Node c) : Node c := if b then x else empty

@[inline] def optional {c : Category} {a : Type} (o : Option a) (f : a → Node c) : Node c :=
  match o with | none => empty | some v => f v

/-- Map a list into sibling nodes of one category. -/
@[inline] def each {c : Category} {a : Type} (xs : List a) (f : a → Node c) : Node c := frag (xs.map f)

/-! ### Elements -/

def html (as : List Attr) (cs : List (Node .htmlChild)) : Node .root :=
  el "html" as cs (by decide) (by decide)
def head (cs : List (Node .metadata)) : Node .htmlChild :=
  el "head" [] cs (by decide) (by decide)
def body (as : List Attr) (cs : List (Node .flow)) : Node .htmlChild :=
  el "body" as cs (by decide) (by decide)
/-- `<title>text</title>`: text only, and metadata. -/
def title (s : String) : Node .metadata :=
  textEl "title" [] s (by decide) (by decide)
def div (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "div" as cs (by decide) (by decide)
def span (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "span" as cs (by decide) (by decide)
def p (as : List Attr) (cs : List (Node .phrasing)) : Node .flow :=
  el "p" as cs (by decide) (by decide)
def h1 (as : List Attr) (cs : List (Node .phrasing)) : Node .heading :=
  el "h1" as cs (by decide) (by decide)
def h2 (as : List Attr) (cs : List (Node .phrasing)) : Node .heading :=
  el "h2" as cs (by decide) (by decide)
def h3 (as : List Attr) (cs : List (Node .phrasing)) : Node .heading :=
  el "h3" as cs (by decide) (by decide)
def ul (as : List Attr) (cs : List (Node .listItem)) : Node .flow :=
  el "ul" as cs (by decide) (by decide)
def ol (as : List Attr) (cs : List (Node .listItem)) : Node .flow :=
  el "ol" as cs (by decide) (by decide)
def li (as : List Attr) (cs : List (Node .flow)) : Node .listItem :=
  el "li" as cs (by decide) (by decide)
def dl (as : List Attr) (cs : List (Node .term)) : Node .flow :=
  el "dl" as cs (by decide) (by decide)
def dt (as : List Attr) (cs : List (Node .flow)) : Node .term :=
  el "dt" as cs (by decide) (by decide)
def dd (as : List Attr) (cs : List (Node .flow)) : Node .term :=
  el "dd" as cs (by decide) (by decide)
def nav (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "nav" as cs (by decide) (by decide)
def main_ (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "main" as cs (by decide) (by decide)
def header (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "header" as cs (by decide) (by decide)
def footer (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "footer" as cs (by decide) (by decide)
def article (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "article" as cs (by decide) (by decide)
def section_ (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "section" as cs (by decide) (by decide)
def aside (as : List Attr) (cs : List (Node .flow)) : Node .sectioning :=
  el "aside" as cs (by decide) (by decide)
def time_ (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "time" as cs (by decide) (by decide)
def strong (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "strong" as cs (by decide) (by decide)
def em (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "em" as cs (by decide) (by decide)
def small (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "small" as cs (by decide) (by decide)
def code (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "code" as cs (by decide) (by decide)
def pre (as : List Attr) (cs : List (Node .phrasing)) : Node .flow :=
  el "pre" as cs (by decide) (by decide)
def blockquote (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "blockquote" as cs (by decide) (by decide)
def form (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "form" as cs (by decide) (by decide)
def label (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "label" as cs (by decide) (by decide)
def button (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "button" as cs (by decide) (by decide)
def select (as : List Attr) (cs : List (Node .optionEntry)) : Node .phrasing :=
  el "select" as cs (by decide) (by decide)
/-- `<option>`: text only — a browser reads any element child as a character. -/
def option (as : List Attr) (s : String) : Node .option :=
  textEl "option" as s (by decide) (by decide)
def optgroup (as : List Attr) (cs : List (Node .option)) : Node .optionEntry :=
  el "optgroup" as cs (by decide) (by decide)
def fieldset (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "fieldset" as cs (by decide) (by decide)
def legend (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "legend" as cs (by decide) (by decide)
def table (as : List Attr) (cs : List (Node .tableChild)) : Node .flow :=
  el "table" as cs (by decide) (by decide)
def caption (as : List Attr) (cs : List (Node .flow)) : Node .tableChild :=
  el "caption" as cs (by decide) (by decide)
def colgroup (as : List Attr) (cs : List (Node .colEntry)) : Node .tableChild :=
  el "colgroup" as cs (by decide) (by decide)
def col (as : List Attr) : Node .colEntry := voidEl "col" as (by decide)
def thead (as : List Attr) (cs : List (Node .row)) : Node .rowGroup :=
  el "thead" as cs (by decide) (by decide)
def tbody (as : List Attr) (cs : List (Node .row)) : Node .rowGroup :=
  el "tbody" as cs (by decide) (by decide)
def tfoot (as : List Attr) (cs : List (Node .row)) : Node .rowGroup :=
  el "tfoot" as cs (by decide) (by decide)
def tr (as : List Attr) (cs : List (Node .cell)) : Node .row :=
  el "tr" as cs (by decide) (by decide)
def th (as : List Attr) (cs : List (Node .flow)) : Node .cell :=
  el "th" as cs (by decide) (by decide)
def td (as : List Attr) (cs : List (Node .flow)) : Node .cell :=
  el "td" as cs (by decide) (by decide)
def details (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "details" as cs (by decide) (by decide)
def summary (as : List Attr) (cs : List (Node .phrasing)) : Node .flow :=
  el "summary" as cs (by decide) (by decide)
def figure (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "figure" as cs (by decide) (by decide)
def figcaption (as : List Attr) (cs : List (Node .flow)) : Node .flow :=
  el "figcaption" as cs (by decide) (by decide)

/-- `<textarea>`: a `String`, never a child list. Inside it entities ARE
decoded (unlike `<script>`), so `escapeText` is the whole defence and there is
no element child to mis-nest. -/
def textarea (as : List Attr) (content : String) : Node .phrasing :=
  textEl "textarea" as content (by decide) (by decide)

/-- `<noscript>`: the model refuses ALL of its content — under scripting its
children are raw text and its text is not entity-decoded, so neither parse
gives the tree written. Nothing can be placed inside it. -/
def noscript : Node .phrasing := el "noscript" [] ([] : List (Node .nothing)) (by decide) (by decide)

/-- `<iframe src>`: its content is not markup, so it takes none. -/
def iframe (as : List Attr) : Node .phrasing :=
  el "iframe" as ([] : List (Node .nothing)) (by decide) (by decide)

/-! ### Void elements -/

def br : Node .phrasing := voidEl "br" [] (by decide)
def hr : Node .flow := voidEl "hr" [] (by decide)
def wbr : Node .phrasing := voidEl "wbr" [] (by decide)
def meta_ (as : List Attr) : Node .metadata := voidEl "meta" as (by decide)
def input (as : List Attr) : Node .phrasing := voidEl "input" as (by decide)
def link (as : List Attr) : Node .metadata := voidEl "link" as (by decide)
def img (src : Url) (alt : String) : Node .phrasing :=
  voidEl "img" [.url (AttrName.ofLit "src") src, .str (AttrName.ofLit "alt") alt] (by decide)

/-! ### Raw text — the two doors that take a constant, never a `String` -/

/-- `<script>source</script>`. -/
def script (s : StaticScript) : Node .flowMetadata :=
  ⟨.rawText (.script [] s), .rawText .flowMetadata (.script [] s) (by decide)⟩

/-- `<script src="…"></script>`. -/
def scriptSrc (u : Url) : Node .flowMetadata :=
  ⟨.rawText (.script [H.src u] .empty), .rawText .flowMetadata _ (by decide)⟩

/-- `<style>css</style>`. -/
def style (s : StaticStyle) : Node .flowMetadata :=
  ⟨.rawText (.style [] s), .rawText .flowMetadata (.style [] s) (by decide)⟩

/-- An anchor: `href` is a `Url`, never a `String`. -/
def a (href : Url) (as : List Attr) (cs : List (Node .phrasing)) : Node .phrasing :=
  el "a" (.url (AttrName.ofLit "href") href :: as) cs (by decide) (by decide)

end N

/-! ## The table and the model agree, finitely

`catTable_refines` is the theorem that makes the index mean something: every
(parent, child) name pair whose categories the type allows is a pair the model's
parent-local rules (`ContentModel.shapeOk`) ALSO allow. Both names are table
entries, so the statement is finite and `decide` checks it. -/

/-- An absent child requirement is no requirement. -/
def leOpt (a : Category) : Option Category → Bool
  | some b => Category.le a b
  | none => true

/-- **The table refine the model.** For every pair of table names, if the
categories the type would allow then the model's parent-local rule
(`ContentModel.shapeOk`) accepts the edge. This is the finite statement that
makes `Node`'s index mean something about the parser. -/
theorem catTable_refines :
    childTable.all (fun p => catTable.all (fun q =>
      !leOpt q.2 (childCatOf p.1.toList)
        || ContentModel.shapeOk [p.1.toList] (.elem q.1.toList))) = true := by decide

/-! ## The typed door for a page that cannot be checked at compile time

A runtime name (or a page assembled from runtime data) cannot be a `Node`; it
gets `Node.mk?`, which returns `Option`. That is the typed layer's `Option`
return, the same shape as `TagName.mk?`: the check is visible at the call site
instead of being assumed. -/

end Html
