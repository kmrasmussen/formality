-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Escape
public import Html.Url
public import Html.RawText

public section
@[expose] section

/-
# `Html.Core` — the document type in which XSS is unrepresentable

`render : Html → String` is the only way to obtain output. Every `String` a
caller puts into an `Html` enters through a constructor the renderer escapes.
There is **no constructor carrying raw markup**, so there is no "trust me, this
is already safe" hole to audit. The property is enforced by the inductive
type's *shape*, not by a convention reviewers must uphold.

Contrast every mainstream template engine, where the escape decision is a
per-call-site fact — `{{ x }}` vs `{{{ x }}}`, `escape(x)` vs `x`,
`dangerouslySetInnerHTML`. Those are two independent facts (the string's
provenance, and the call site's choice) that merely happen to agree. XSS is
what it looks like when they stop agreeing.

## SEVEN CONTEXTS, SEVEN TYPES

HTML is not one grammar. Escaping correct in one context is wrong in another,
so each context gets a *type* rather than a discipline:

  | context                    | type                     | how a value gets in                     |
  |----------------------------|--------------------------|-----------------------------------------|
  | text between tags          | `Html.text`              | `escapeText` at render                  |
  | ordinary attr value        | `Attr.str`               | `escapeAttr`; NAME must be `.text` kind |
  | URL-valued attr            | `Attr.url`               | a `Url`; NAME must be `.url` kind       |
  | attribute NAME             | `AttrName k`             | validity AND kind proofs are FIELDS     |
  | element NAME               | `TagName` / `ElementTag` | validity proof is a FIELD               |
  | `<script>` / `<style>` body| `RawText`                | `StaticScript` / `StaticStyle` only     |
  | event handler, `style=`, `srcdoc`, `attributeName` | — | **no constructor**              |

Each of the last four rows is an XSS with no escaping rule violated anywhere:
`<div {user}>` with `user = "onload=alert(1)"` contains no `<`, `>`, `"` or
`&`. Nor does a hostile tag name. Nor does `href="javascript:alert(1)"`. Nor
does `onclick="alert(1)"`, nor `<script>alert(1)</script>` with the text
escaped — inside `<script>` entities are not decoded and the text runs.

## The two holes closed on 2026-11-14

Until then the table had five rows and two of them were a convention:

  * `Attr.str` took any valid name, so `H.attr "href" "javascript:alert(1)"`
    and `H.attr "onclick" userInput` compiled, and `Attr.url` /
    `Attr.unsafeScript` — which exist to make those two cases visible —
    could simply be walked around.
  * `Html.element` took any non-void tag, so `H.el "script" [] [H.txt s]`
    made a runtime string into executing JavaScript (`escapeText` takes out
    the `<`, but `alert(1)` has nothing for it to take out).

And the docstring of `Attr.unsafeScript` cited `Html.Theory.hasUnsafeScript`
as the decision procedure for "this page contains no handlers". It did not
exist: a check that could not fail because it was never written.

TheoDD-comment-required: made unrepresentable — `AttrName` is indexed by
  `AttrKind`, a function of the name (`attrKind`, ASCII case-insensitive), and
  carries `attrKind name = k` as a field; `Attr.str`/`Attr.bool` take an
  `AttrName .text` and `Attr.url` an `AttrName .url`, and no constructor takes
  an `AttrName .script`, `.style`, `.markup` or `.attrRef`. `Html.element`
  takes `t.rawText = false`, and `<script>`/`<style>` bodies exist only as
  `RawText`, whose bodies are `StaticScript`/`StaticStyle`. So
  `attr "onclick" s`, `attr "HREF" s`, `attr "style" s` and
  `el "script" [] [txt s]` have no inhabitant: each is a compile error, pinned
  by `#guard_msgs` in `Html.Test.Xss`. `Attr.unsafeScript` is deleted; the
  check it cited became `Html.attr_kind_settable`, a theorem about every
  `Attr`. The Specs (`Html.attrDoorSpec`, `Html.elementDoorSpec`) carry the
  old permissive doors as their counters.

## WHAT THIS DOES *NOT* DO

  * **No rich-text sanitising.** There is no "allow some tags from user
    markdown" path. Adding one is the single change that would break every
    theorem in `Html.Theory`, and it is the one place to be careful.
  * **No dynamic CSS or JS.** There is no way to put a runtime value inside
    `<style>`, `<script>`, a `style=` attribute or an event handler.
  * **No origin policy for loads.** `Url` rules out `javascript:` and `data:`,
    not a hostile `https` host: `<script src>`, `<link href>`, `<iframe src>`
    and `<base href>` built from a request-derived `Url` load from wherever it
    points. That is the Content-Security-Policy's job, and this renderer has
    no policy of its own.
  * **No content model IN THE TYPE (yet).** `<div>` inside `<p>`, `<li>`
    outside a list, text in a `<table>`, an element inside `<textarea>` are NOT
    well-formedness trivia: the browser's tree builder rewrites them (closes the
    `p`, inserts a `tbody`, reads the child as text), so the DOM it holds is
    not the tree rendered — which is where mutation XSS lives. This text used
    to call them "out of scope"; that has since been reversed. What exists is
    `Html.ContentModel`: a model of the tree builder, the decision procedure
    `wellCategorised`, and the theorem `parse_render` (a well-categorised page
    re-parses to itself). Since 2026-11-23 the content model is also a TYPE:
    `Html.Typed`'s `Node (c : Category)` refuses `<div>` inside `<p>`, a `tr` in
    a `table`, markup in `noscript` AT COMPILE TIME. `Html` (this file) remains the untyped tree the renderer and
    `Html.Theory` are about. Void-element children ARE excluded by the type
    (below) because `<img>` with children silently reparents in real browsers.
-/

namespace Html

/-! ## Validated names

**The proof is a FIELD, not a construction-path invariant.**

The obvious design gives `TagName` a `private` constructor plus one checked
builder, then argues "every value came through the builder, so it is valid".
That argument is a *convention* — exactly the kind this project deletes — and
in Lean it is not even sound: a `private` constructor is reachable from inside
the defining module, and structure-update syntax can mint a value with any
name at all.

So the validity proof lives IN the structure. A `TagName` is a string TOGETHER
WITH evidence it passes `validName`. There is no way to have one without the
other, which makes `Html.Theory.tagName_safe` a theorem about the *type* rather
than about a code path someone must not stray from — it is stated for ALL
`t : TagName`, with no hypothesis about how `t` was built. -/

/-- Legal first character of a tag or attribute name. -/
def isNameStart (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Legal subsequent character of a tag name. -/
def isTagRest (c : Char) : Bool := isNameStart c || ('0' ≤ c && c ≤ '9')

/-- Legal subsequent character of an attribute name. Hyphen is permitted for
`data-*` and `aria-*`. -/
def isAttrRest (c : Char) : Bool := isTagRest c || c == '-'

/-- Non-empty, letter-initial, remaining characters in `rest`.

Deliberately far narrower than WHATWG allows: the spec's name grammar admits
characters that break out of a tag in quirks parsers, and nothing here needs
them. Narrowing a grammar is always safe in the emitting direction — we are a
producer, not a parser. -/
def validName (rest : Char → Bool) (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isNameStart c && cs.all rest

/-- A name's characters, ASCII-lowercased: how HTML compares element and
attribute names (WHATWG §13.1.2.1, §13.1.2.3 — "ASCII case-insensitive").

**Every classification below goes through this**, because a browser reads
`<SCRIPT>`, `<Br>`, `HREF=` and `OnClick=` exactly as their lowercase
spellings, and `validName` admits upper case. A classification by exact
spelling would be a classification `attr "HREF"` walks around. Lists of
characters rather than a `String` so that `decide` reduces it in the kernel. -/
def asciiLower (s : String) : List Char := s.toList.map Char.toLower

/-- A validated HTML element name: the string, plus the proof it is safe. -/
structure TagName where
  /-- The raw name. -/
  name : String
  /-- Evidence the name is `[A-Za-z][A-Za-z0-9]*`. Carried, not assumed. -/
  valid : validName isTagRest name = true
deriving DecidableEq, Repr

/-- Build a tag name from a RUNTIME string, rejecting anything outside
`[A-Za-z][A-Za-z0-9]*`. `Option` because the check can genuinely fail. -/
def TagName.mk? (s : String) : Option TagName :=
  if h : validName isTagRest s then some ⟨s, h⟩ else none

/-- Build a tag name from a LITERAL, discharging the proof by `decide` at
elaboration time.

`TagName.ofLit "div"` compiles. `TagName.ofLit "di v"` is a **compile error**,
so a malformed literal can never reach runtime as a silent `none` that some
call site then defaults into `"div"`. This is the constructor every static tag
in a page should use. -/
abbrev TagName.ofLit (s : String)
    (h : validName isTagRest s = true := by decide) : TagName := ⟨s, h⟩

/-! ## Attribute kinds — what a value MEANS is decided by the name

An attribute's value is not one context. `class="…"` is inert text;
`href="…"` is a URL the browser navigates to; `onclick="…"` is JavaScript;
`style="…"` is CSS; `<iframe srcdoc="…">` is a whole HTML document, whose
entities the browser decodes and then parses; SVG's `attributeName="href"` on
`<animate>`/`<set>` makes the element's `values`/`to` the value of an `href`
(the classic `<set attributeName="href" to="javascript:…">` bypass).
Escaping is correct for the first and irrelevant to every other one: no
character of `javascript:alert(1)` is one `escapeAttr` changes.

So the NAME decides the kind, by one function, and the kind is part of the
name's type. The kinds are named for what the value IS, not for which
constructor accepts them. -/

/-- What an attribute's value is to a browser. -/
inductive AttrKind where
  /-- Inert text: escaping is the whole story. `class`, `id`, `alt`, `data-*`. -/
  | text
  /-- A URL the browser navigates to, fetches, or submits to. -/
  | url
  /-- JavaScript: every `on*` name. -/
  | script
  /-- CSS: `style`. -/
  | style
  /-- An HTML document: `srcdoc`. -/
  | markup
  /-- The name of ANOTHER attribute, whose value this element then sets (SVG
  Animations' `attributeName`). -/
  | attrRef
deriving DecidableEq, Repr

/-- The URL-valued attribute names, lowercase.

From the WHATWG attribute index (§"Attributes" in the index, the rows whose
value is "Valid URL potentially surrounded by spaces", "Valid non-empty URL…",
a URL list or a srcset), plus the legacy ones browsers still fetch or navigate
through (`background`, `codebase`, `longdesc`, `lowsrc`, `dynsrc`, `profile`,
`classid`, `archive`, `icon`) and `xmlns`. A list in one place; narrower than a
browser would have to be is not a concern for a producer, and a name missing
from it is caught by nothing — which is why `Html.Theory` pins each one
(`urlAttrNames_url`) and the list is stated as a spec input. -/
def urlAttrNames : List String :=
  ["href", "src", "action", "formaction", "cite", "data", "poster", "srcset",
   "imagesrcset", "ping", "itemid", "itemtype", "manifest", "background",
   "codebase", "longdesc", "lowsrc", "dynsrc", "profile", "classid", "archive",
   "icon", "xmlns"]

/-- `attrKind` over lowercased characters. `on` first: EVERY name beginning
`on` is a handler, including ones WHATWG adds after this was written. -/
def attrKindOf : List Char → AttrKind
  | 'o' :: 'n' :: _ => .script
  | l =>
    if l == "style".toList then .style
    else if l == "srcdoc".toList then .markup
    else if l == "attributename".toList then .attrRef
    else if urlAttrNames.any (·.toList == l) then .url
    else .text

/-- **The kind of an attribute name**, ASCII case-insensitively. -/
def attrKind (s : String) : AttrKind := attrKindOf (asciiLower s)

/-- A validated HTML attribute name OF A KIND: the string, the proof it is
safe to write between `<tag ` and `=`, and the proof of what its value means.

The kind is an INDEX, not a field a caller chooses: `kind` is a proof that the
index is `attrKind name`, so `AttrName .text` cannot hold `"onclick"` or
`"HREF"` however it was built — anonymous constructor and structure update
included, since both must supply a `kind` proof for the name they write. -/
structure AttrName (k : AttrKind) where
  /-- The raw name. -/
  name : String
  /-- Evidence the name is `[A-Za-z][A-Za-z0-9-]*`. Carried, not assumed. -/
  valid : validName isAttrRest name = true
  /-- Evidence the name's kind is `k`. Carried, not assumed. -/
  kind : attrKind name = k
deriving DecidableEq, Repr

/-- Build an attribute name from a runtime string, and learn its kind.
`Option` because the name can be malformed; the kind is the name's, so it is
returned rather than asked for — a caller wanting a `.text` name matches on
it, and the `.script` case is in front of them. -/
def AttrName.mk? (s : String) : Option ((k : AttrKind) × AttrName k) :=
  if h : validName isAttrRest s then some ⟨attrKind s, ⟨s, h, rfl⟩⟩ else none

/-- An attribute name from a LITERAL, its validity and its kind checked by
`decide` at elaboration time. The kind comes from the expected type, so
`(AttrName.ofLit "onclick" : AttrName .text)` is a compile error. -/
abbrev AttrName.ofLit {k : AttrKind} (s : String)
    (h : validName isAttrRest s = true := by decide)
    (hk : attrKind s = k := by decide) : AttrName k := ⟨s, h, hk⟩

/-! ## Element kinds — void, raw text, normal

WHATWG §13.1.2 classifies elements by what may follow the start tag.

**Void elements** (`area base br col embed hr img input link meta source track
wbr`) have no end tag and no children. `<br>foo</br>` is not "unusual HTML",
it is a document whose parse does not match what the author wrote — a browser
reparents the children, and `<img>...</img>` in particular puts the children
*after* the image.

**Raw text elements** (`script`, `style`) hold text the tokenizer does not
decode (`Html.RawText`'s header). An `Html.text` child would be escaped and
then run anyway.

Both used to be weaker than they look. The predecessor had `element` and
`void` constructors over a tag that did not know its voidness, so
`Html.element brTag [] [child]` type checked. The next version
made voidness a `Bool` FIELD of `ElementTag` with `ofLit` filling it in — but a
field a caller can fill in is a second fact: `⟨TagName.ofLit "br", false⟩` was
a non-void `br`, and with a raw-text field `⟨TagName.ofLit "script", false,
false⟩` would have been an XSS. So since 2026-11-14 both are FUNCTIONS of the
name (`ElementTag.void`, `ElementTag.rawText`), lowercased like every other
name comparison: there is no value of the type whose classification disagrees
with its name, and `el "BR"`, `el "SCRIPT"` are classified as browsers read
them. -/

/-- The WHATWG §13.1.2 void-element list, in one place.

`area base br col embed hr img input link meta source track wbr`. (`param` was
removed from the standard; it is omitted deliberately — including a
deprecated element would be inventing spec.) -/
def voidElements : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link",
   "meta", "source", "track", "wbr"]

/-- The WHATWG §13.1.2 raw text elements: `script`, `style`. -/
def rawTextElements : List String := ["script", "style"]

/-- An element name. Its voidness and raw-text-ness are computed from it. -/
structure ElementTag where
  /-- The validated name. -/
  tag : TagName
deriving DecidableEq, Repr

/-- Whether the element is void (§13.1.2): no end tag, no children. -/
def ElementTag.void (t : ElementTag) : Bool :=
  voidElements.any (·.toList == asciiLower t.tag.name)

/-- Whether the element is a raw text element (§13.1.2): `script`, `style`. -/
def ElementTag.rawText (t : ElementTag) : Bool :=
  rawTextElements.any (·.toList == asciiLower t.tag.name)

/-- An `ElementTag` from a literal. -/
abbrev ElementTag.ofLit (s : String)
    (h : validName isTagRest s = true := by decide) : ElementTag :=
  ⟨⟨s, h⟩⟩

/-- Build from a runtime string. -/
def ElementTag.mk? (s : String) : Option ElementTag :=
  (TagName.mk? s).map (fun t => ⟨t⟩)

/-! ## Attributes

`Attr` pairs a name of the right KIND with a value of the matching type.
Three constructors, for the two kinds a page may set from data:

  * `str` — an `AttrName .text` and a `String`, escaped at render;
  * `url` — an `AttrName .url` and a `Url`, which cannot state a scheme;
  * `bool` — an `AttrName .text`, present or absent.

There is no constructor for `.script`, `.style`, `.markup` or `.attrRef`
names. An event handler used to have one (`unsafeScript`, "the visible danger
the design calls for"); it is gone, for two reasons. No page in the tree used
it. And no page COULD: the Content-Security-Policy a site here ships admits
no `'unsafe-inline'` and no `'unsafe-hashes'` (CSP Level 3, §6.1's
`no-unsafe-sources`), so a handler attribute is
refused by every browser that enforces the policy. A constructor whose output
the platform's own policy blocks is not a capability, it is a trap. The same
holds for `style=`. If a handler is ever needed it must be a `StaticScript`
with a hash the policy derives, designed together with the server's own
policy, not a `String`. -/

/-- One attribute. -/
inductive Attr where
  /-- `name="escaped value"`, for a name whose value is inert text. -/
  | str (name : AttrName .text) (value : String)
  /-- `name="url"`, for a URL-valued name; the URL's scheme is structurally
  constrained. The reason `href` is not an `Attr.str` — and the reason it
  CANNOT be one. -/
  | url (name : AttrName .url) (value : Url)
  /-- A boolean attribute: present, or absent. Never `="false"`.

  Modelled separately because **`disabled="false"` is TRUE in HTML** — presence
  is the whole semantics — and a `String`-valued attribute API invites exactly
  that bug. `Attr.bool n false` renders nothing at all. -/
  | bool (name : AttrName .text) (on : Bool)

/-- The attribute's name, as rendered. -/
def Attr.name : Attr → String
  | .str n _ | .bool n _ => n.name
  | .url n _ => n.name

/-! ## Raw text elements -/

/-- A raw text element (§13.1.2): `<script>` or `<style>`, with attributes and
a body of the element's own constant type. The ONLY way to put anything
between `<script>` and `</script>`, or `<style>` and `</style>`. -/
inductive RawText where
  /-- `<script attrs>body</script>`. An external script is
  `script [src u] StaticScript.empty`. -/
  | script (attrs : List Attr) (body : StaticScript)
  /-- `<style attrs>body</style>`. -/
  | style (attrs : List Attr) (body : StaticStyle)

/-! ## The document

Five constructors, none admitting raw markup:

  * `text` — a string, escaped at render. Where every piece of user data goes.
  * `element` — a tag that is neither void nor raw text (both enforced by
    arguments), attributes, children.
  * `void` — a VOID tag (likewise enforced), attributes, no children field to
    populate.
  * `rawText` — `<script>` or `<style>`, whose body is a constant type.
  * `seq` — siblings, so a component can return several nodes.

There is no `Html.raw : String → Html`. -/

/-- A well-formed HTML fragment. -/
inductive Html where
  /-- Text content. Escaped with `escapeText` at render time. -/
  | text (s : String)
  /-- A normal element with children. `h` is what makes
  `element brTag [] [child]` a type error rather than bad HTML; `hr` is what
  makes `element scriptTag [] [.text s]` one rather than an XSS. -/
  | element (t : ElementTag) (attrs : List Attr) (children : List Html)
      (h : t.void = false := by decide) (hr : t.rawText = false := by decide)
  /-- A void element: no closing tag, and **no children field to fill in**. -/
  | void (t : ElementTag) (attrs : List Attr) (h : t.void = true := by decide)
  /-- `<script>` or `<style>`, with a constant body. -/
  | rawText (r : RawText)
  /-- A sequence of sibling nodes. -/
  | seq (nodes : List Html)

/-! ### There is deliberately no `raw` escape hatch — and why

A `raw : String → Html` constructor would break every theorem in
`Html.Theory`: `render_countLt` would become false at once, since a raw string
can contain any number of `<`. That is not by itself a reason to have no escape
hatch — real codebases need one, and a package that forces users to fork it has
failed. It is a reason for the hatch to live *outside the type whose properties
are proved*.

There is no such hatch in this version. If one is added it must be a separate
type (`UnsafeHtml`) with its own render function, so `Html`'s theorems keep
their meaning and a search for the second type finds every use. Stated here so
the next person does not add the easy version.

Not provable, stated as the obstacle: Lean has no way to stop a downstream
package from defining its own `String → Html` function. What makes that not a
hole is that any such function must go through `Html.text` (which escapes),
`TagName.mk?`/`AttrName.mk?` (which return `Option`, so the check is visible at
the call site), or a `StaticScript`/`StaticStyle` (whose alphabet proof must be
supplied). There is no fourth door — but "there is no fourth door" is a claim
about the constructor list, checked by reading it, not a theorem. -/

/-! ## Rendering -/

/-- Render one attribute, including the leading space. -/
def Attr.render : Attr → String
  | .str n v => " " ++ n.name ++ "=\"" ++ escapeAttr v ++ "\""
  | .url n v => " " ++ n.name ++ "=\"" ++ escapeAttr v.toString ++ "\""
  | .bool n on => if on then " " ++ n.name else ""

/-- Render a list of attributes. -/
def renderAttrs (as : List Attr) : String :=
  as.foldl (fun acc a => acc ++ a.render) ""

/-- Render a raw text element. The body is written VERBATIM: inside these
elements a browser decodes no entity, so escaping would change the bytes the
browser reads (and the bytes a CSP hash covers) without making anything safer.
What makes the body safe to write is its type: no `<`
(`StaticScript.no_lt`, `StaticStyle.no_lt`). -/
def RawText.render : RawText → String
  | .script as s => "<script" ++ renderAttrs as ++ ">" ++ s.source ++ "</script>"
  | .style as s => "<style" ++ renderAttrs as ++ ">" ++ s.css ++ "</style>"

/-! ### `render` / `renderList`: why a `mutual` block and not a fold

The obvious definition writes children as
`cs.attach.foldl (fun acc c => acc ++ render c) ""`. It compiles — `attach`
supplies the termination evidence — but it makes `render` a **well-founded**
recursion whose equation lemma mentions `attach`, and every proof by induction
on `Html` then has to reason about a fold over an attached list. The
predecessor's counting theorem was not provable in any reasonable number of
lines that way.

Splitting into `render` / `renderList` makes both **structural** recursions with
clean equation lemmas, and the induction principle Lean derives for the pair
(`render.induct`) is exactly the one the counting proof needs. This is a real
and reusable finding about proving over tree-shaped data in Lean 4.33.

**The one place a `String` becomes output** is `escapeText` / `escapeAttr`,
here and in `Attr.render`. Searching for `escape` audits the entire escaping
story: four call sites, and no others can exist, because no constructor of
`Html` or `Attr` carries markup. The raw-text bodies are the one place output
is NOT escaped, and their types are the reason that is safe. -/

mutual

/-- Render an HTML fragment. Total, structural recursion. -/
def render : Html → String
  | .text s => escapeText s
  | .element t as cs _ _ =>
      "<" ++ t.tag.name ++ renderAttrs as ++ ">" ++ renderList cs
        ++ "</" ++ t.tag.name ++ ">"
  | .void t as _ => "<" ++ t.tag.name ++ renderAttrs as ++ ">"
  | .rawText r => r.render
  | .seq ns => renderList ns

/-- Render a list of sibling nodes, concatenated. -/
def renderList : List Html → String
  | [] => ""
  | h :: hs => render h ++ renderList hs

end

/-- Render a full document with the doctype.

The doctype is not decoration: without it browsers use *quirks mode*, whose
parser differs in ways that have historically been XSS vectors. Emitting it is
part of the security story, which is why `renderDocument` exists rather than
callers prepending a string of their own. -/
def renderDocument (h : Html) : String := "<!DOCTYPE html>\n" ++ render h

end Html
