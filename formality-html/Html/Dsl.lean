-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Core

public section
@[expose] section

/-
# `Html.Dsl` — the ergonomic surface, so nobody reaches for string concatenation

Nothing here weakens anything in `Html.Core`; every function below is a thin
constructor application. The purpose is that a view written with this DSL reads
like markup, **because a view that reads badly gets rewritten with string
concatenation by the next person, and then the whole `Html.Theory` argument is
worth nothing.** Ergonomics is a security property here, not a convenience.

## EVERY NAME IS CHECKED AT ELABORATION TIME

Every tag and attribute name below is an `ElementTag.ofLit` / `AttrName.ofLit`,
whose validity proof is discharged by `decide` **at elaboration time**. A typo
producing an invalid name (`"di v"`) is a compile error in THIS file, so no
malformed name can reach runtime — not as an exception, and not as a silent
`none` that some call site defaults into `"div"`.

That is why the list below is literals rather than a `String -> Html` helper: a
helper taking a runtime string would have to return `Option Html`, and every
call site would then have a decision to get wrong.

## VOIDNESS IS NOT A SECOND FACT HERE

`ElementTag.ofLit` computes voidness from `Html.voidElements`, so `br` is void
because the WHATWG list says so, not because this file remembered to call
`voidEl`. The predecessor this package replaced had `el` and `voidEl` as two
separate helpers over a `TagName` carrying no voidness, which meant
`el "br" [] [child]` type-checked and rendered `<br>child</br>`. Here the
`Html.element` constructor's `(h : t.void = false)` argument makes that a type
error, and `Html.void`'s `(h : t.void = true)` makes the converse one.

So this file has no `voidEl`. There is one `el` for elements with children and
one `voidEl`-shaped constructor per actual void element, and the type stops
them being confused.

## WHAT IS DELIBERATELY MISSING

There is no `Html.raw`, no `unsafeHtml`, no `trustedString`. Adding one is the
single change that would void every theorem in `Html.Theory`, so the absence is
load-bearing rather than an oversight. A caller who needs markup builds it out
of these constructors. See `Html.Core`'s note on where such a hatch would have
to live if one is ever genuinely needed.

There is no `H.el "script"` or `H.el "style"` either: `el` carries a third
obligation, `rawText = false`, so `el "script" [] [txt s]` is a compile error
(inside `<script>` HTML entities are NOT decoded — WHATWG §13.2.5 — so escaping
does not sanitise, and `alert(1)` has nothing to escape). `H.script`,
`H.scriptSrc` and `H.style` are the doors, and they take a `StaticScript`, a
`Url` and a `StaticStyle` — never a `String`, never an `Html`.

## ATTRIBUTE NAMES HAVE KINDS

`attr`, `flag` and `urlAttr` each carry a second obligation: the name's
`attrKind`. `attr "class" v` compiles; `attr "href" v`, `attr "onclick" v`,
`attr "style" v` and `attr "HREF" v` do not — the first wants `urlAttr` and a
`Url`, the others have no door at all. (Until 2026-11-14 `attr` checked only
the name's characters, which made `Attr.url` a suggestion.)
-/

namespace Html
namespace H

/-! ## Elements -/

/-- Build an element with children from a literal tag name, checked at
elaboration.

The `hv` argument is what makes `el "br" [] [child]` a compile error: `br` is
in `Html.voidElements`, so `ElementTag.ofLit "br" |>.void` is `true` and the
`decide` default cannot discharge `... = false`. `hr` does the same for
`el "script"` and `el "style"`, in any letter case. -/
@[inline] def el (name : String) (attrs : List Attr) (children : List Html)
    (h : validName isTagRest name = true := by decide)
    (hv : (ElementTag.ofLit name h).void = false := by decide)
    (hr : (ElementTag.ofLit name h).rawText = false := by decide) : Html :=
  .element (ElementTag.ofLit name h) attrs children hv hr

/-- Build a VOID element from a literal tag name. Symmetrically, `voidEl "div"`
is a compile error. -/
@[inline] def voidEl (name : String) (attrs : List Attr)
    (h : validName isTagRest name = true := by decide)
    (hv : (ElementTag.ofLit name h).void = true := by decide) : Html :=
  .void (ElementTag.ofLit name h) attrs hv

def html (as : List Attr) (cs : List Html) : Html := el "html" as cs
def head (cs : List Html) : Html := el "head" [] cs
def body (as : List Attr) (cs : List Html) : Html := el "body" as cs
def title (s : String) : Html := el "title" [] [.text s]
def div (as : List Attr) (cs : List Html) : Html := el "div" as cs
def span (as : List Attr) (cs : List Html) : Html := el "span" as cs
def p (as : List Attr) (cs : List Html) : Html := el "p" as cs
def h1 (as : List Attr) (cs : List Html) : Html := el "h1" as cs
def h2 (as : List Attr) (cs : List Html) : Html := el "h2" as cs
def h3 (as : List Attr) (cs : List Html) : Html := el "h3" as cs
def ul (as : List Attr) (cs : List Html) : Html := el "ul" as cs
def ol (as : List Attr) (cs : List Html) : Html := el "ol" as cs
def li (as : List Attr) (cs : List Html) : Html := el "li" as cs
/-- A description list: `dt`/`dd` pairs, the shape of "label: value" rows. -/
def dl (as : List Attr) (cs : List Html) : Html := el "dl" as cs
def dt (as : List Attr) (cs : List Html) : Html := el "dt" as cs
def dd (as : List Attr) (cs : List Html) : Html := el "dd" as cs
def nav (as : List Attr) (cs : List Html) : Html := el "nav" as cs
def main_ (as : List Attr) (cs : List Html) : Html := el "main" as cs
def header (as : List Attr) (cs : List Html) : Html := el "header" as cs
def footer (as : List Attr) (cs : List Html) : Html := el "footer" as cs
def article (as : List Attr) (cs : List Html) : Html := el "article" as cs
def section_ (as : List Attr) (cs : List Html) : Html := el "section" as cs
def aside (as : List Attr) (cs : List Html) : Html := el "aside" as cs
def time_ (as : List Attr) (cs : List Html) : Html := el "time" as cs
def strong (as : List Attr) (cs : List Html) : Html := el "strong" as cs
def em (as : List Attr) (cs : List Html) : Html := el "em" as cs
def small (as : List Attr) (cs : List Html) : Html := el "small" as cs
def code (as : List Attr) (cs : List Html) : Html := el "code" as cs
def pre (as : List Attr) (cs : List Html) : Html := el "pre" as cs
def blockquote (as : List Attr) (cs : List Html) : Html := el "blockquote" as cs
def form (as : List Attr) (cs : List Html) : Html := el "form" as cs
def label (as : List Attr) (cs : List Html) : Html := el "label" as cs
def button (as : List Attr) (cs : List Html) : Html := el "button" as cs
def select (as : List Attr) (cs : List Html) : Html := el "select" as cs
def option (as : List Attr) (cs : List Html) : Html := el "option" as cs
/-- A group of controls with a caption (`legend`). Added 2026-10-22 for `Html.Form`:
a radio group, a checkbox group and a form section render as one. -/
def fieldset (as : List Attr) (cs : List Html) : Html := el "fieldset" as cs
def legend (as : List Attr) (cs : List Html) : Html := el "legend" as cs
def table (as : List Attr) (cs : List Html) : Html := el "table" as cs
def thead (as : List Attr) (cs : List Html) : Html := el "thead" as cs
def tbody (as : List Attr) (cs : List Html) : Html := el "tbody" as cs
def tr (as : List Attr) (cs : List Html) : Html := el "tr" as cs
def th (as : List Attr) (cs : List Html) : Html := el "th" as cs
def td (as : List Attr) (cs : List Html) : Html := el "td" as cs
/-- A disclosure widget: `<details>` with its `<summary>` first. The browser
shows and hides the rest WITHOUT SCRIPT, which is why a site that ships no
JavaScript wants it — a "show answer" disclosure and a collapsible outline are
both this element. -/
def details (as : List Attr) (cs : List Html) : Html := el "details" as cs
def summary (as : List Attr) (cs : List Html) : Html := el "summary" as cs

/-- `<style>css</style>`: the only door from a stylesheet to an `Html` value.
The body is a `StaticStyle`, so it holds no `<` and no runtime string reaches
it (`Html.RawText`). Until 2026-11-14 this took `List Html`, i.e. `H.txt` of
any `String` — the convention "only pass a literal" was all that stood between
a request and a stylesheet. -/
def style (s : StaticStyle) : Html := .rawText (.style [] s)

/-- An anchor. The `href` is a `Url`, not a `String` — there is no way to write
`a [href "javascript:alert(1)"]` because `href` does not accept a `String`. -/
def a (href : Url) (as : List Attr) (cs : List Html) : Html :=
  el "a" (.url (AttrName.ofLit "href") href :: as) cs

/-- A `<textarea>`.

**Called out because it is the interesting case.** Inside `<textarea>`, HTML
entities ARE decoded (unlike `<script>`/`<style>`), so text escaping is the
correct and sufficient defence: `&lt;/textarea&gt;` shows the user the
characters `</textarea>` rather than closing the element. The classic payload
`</textarea><script>alert(1)</script>` is therefore handled by the very same
`escapeText` every other text node uses, with nothing special here. -/
def textarea (as : List Attr) (content : String) : Html :=
  el "textarea" as [.text content]

/-! ## Void elements

Each is a `voidEl`, so each carries `void = true` from `Html.voidElements` and
none of them can be given children. -/

def br : Html := voidEl "br" []
def hr : Html := voidEl "hr" []
def wbr : Html := voidEl "wbr" []
def meta_ (as : List Attr) : Html := voidEl "meta" as
def input (as : List Attr) : Html := voidEl "input" as
def link (as : List Attr) : Html := voidEl "link" as
def img (src : Url) (alt : String) : Html :=
  voidEl "img" [.url (AttrName.ofLit "src") src, .str (AttrName.ofLit "alt") alt]

/-! ## Attributes

Each is a literal `AttrName`, proof by `decide`. `attr` is the escape hatch for
a name not listed here — and note it still cannot take a *runtime* string,
because the proof obligation is discharged at elaboration. `AttrName.mk?` is
the (`Option`-returning) route for a genuinely dynamic name. -/

/-- A string-valued attribute from a literal name whose kind is `.text`.

`attr "href" v` and `attr "onclick" v` are compile errors (the `hk` default
cannot prove `attrKind "href" = .text`): a URL-valued name takes a `Url`
through `urlAttr`, and a handler, `style`, `srcdoc` or `attributeName` takes
nothing at all. -/
@[inline] def attr (name value : String)
    (h : validName isAttrRest name = true := by decide)
    (hk : attrKind name = .text := by decide) : Attr :=
  .str ⟨name, h, hk⟩ value

/-- A boolean attribute from a literal name of kind `.text`. Renders as the
bare name or not at all — never `="false"`, which HTML reads as true. -/
@[inline] def flag (name : String) (on : Bool := true)
    (h : validName isAttrRest name = true := by decide)
    (hk : attrKind name = .text := by decide) : Attr :=
  .bool ⟨name, h, hk⟩ on

/-- A URL-valued attribute from a literal name of kind `.url`. -/
@[inline] def urlAttr (name : String) (u : Url)
    (h : validName isAttrRest name = true := by decide)
    (hk : attrKind name = .url := by decide) : Attr :=
  .url ⟨name, h, hk⟩ u

def klass (v : String) : Attr := attr "class" v
def id_ (v : String) : Attr := attr "id" v
def name_ (v : String) : Attr := attr "name" v
def type_ (v : String) : Attr := attr "type" v
def value_ (v : String) : Attr := attr "value" v
def placeholder (v : String) : Attr := attr "placeholder" v
def title_ (v : String) : Attr := attr "title" v
def alt_ (v : String) : Attr := attr "alt" v
def role (v : String) : Attr := attr "role" v
def lang (v : String) : Attr := attr "lang" v
def rel (v : String) : Attr := attr "rel" v
def target (v : String) : Attr := attr "target" v
def rows (n : Nat) : Attr := attr "rows" (toString n)
def cols (n : Nat) : Attr := attr "cols" (toString n)
def maxlength (n : Nat) : Attr := attr "maxlength" (toString n)
/-- `open` on `<details>`: shown expanded. -/
def open_ : Attr := flag "open"
def charset (v : String) : Attr := attr "charset" v
def content_ (v : String) : Attr := attr "content" v
def datetime (v : String) : Attr := attr "datetime" v
def method_ (v : String) : Attr := attr "method" v
def for_ (v : String) : Attr := attr "for" v
def required : Attr := flag "required"
def disabled : Attr := flag "disabled"
def checked : Attr := flag "checked"
def autofocus : Attr := flag "autofocus"

/-- `action` takes a `Url`, so a form cannot post to a `javascript:` target. -/
def action (u : Url) : Attr := urlAttr "action" u

/-- `href` as a standalone attribute, for elements other than `<a>`. -/
def href (u : Url) : Attr := urlAttr "href" u

/-- `src` as a standalone attribute. -/
def src (u : Url) : Attr := urlAttr "src" u

/-! ## Scripts

Two doors, neither taking a `String`. What a script may DO is the server's
policy's business; what this layer guarantees is that no request can write a
byte between `<script>` and `</script>`. -/

/-- `<script>source</script>`, an inline script whose source is a
`StaticScript` (`Html.RawText`): no `<`, no quote, so no data. A page served
under the stack's CSP runs it only if the policy admits its hash. -/
def script (s : StaticScript) : Html := .rawText (.script [] s)

/-- `<script src="…"></script>`: an external script, classic and synchronous.
The `Url` cannot be `javascript:` or `data:`; WHICH origin it loads from is the
CSP's to restrict, not this type's (`Html.Core`, "What this does not do"). -/
def scriptSrc (u : Url) : Html := .rawText (.script [src u] .empty)

/-! ## Text and sequences -/

/-- A text node. THE route for user data into a document. -/
@[inline] def txt (s : String) : Html := .text s

/-- Several nodes as one. -/
@[inline] def frag (cs : List Html) : Html := .seq cs

/-- Nothing. -/
@[inline] def empty : Html := .seq []

/-- Render `x` if the condition holds, otherwise nothing. -/
@[inline] def when (c : Bool) (x : Html) : Html := if c then x else empty

/-- Render `some`'s content, or nothing. -/
@[inline] def optional {a : Type} (o : Option a) (f : a → Html) : Html :=
  match o with | none => empty | some v => f v

/-- Map a list into sibling nodes. The shape almost every list view needs. -/
@[inline] def each {a : Type} (xs : List a) (f : a → Html) : Html :=
  .seq (xs.map f)

end H
end Html
