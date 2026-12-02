-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html
public import Check

public section
@[expose] section

/-
# `Html.Test.Xss` -- real payloads against the real renderer

## WHY A TEST SUITE WHEN `Html.Theory` HAS THIRTY-ONE THEOREMS

Because the theorems stop exactly one step short of "no XSS", and that step is
named in `Html.Theory`'s header: **there is no model of the HTML parser.** The
theorems say `render (.text s)` contains no `<` for every `s`. What they cannot
say is that a browser handed the output builds the DOM the author wrote, since
that is a fact about a C++ program in Chromium.

So this file is not redundant with the theory -- it is the empirical half of a
deliberate split:

  * the theorems cover ALL inputs for the properties that are statable;
  * these checks cover the specific payloads that have owned real sites, for
    the property that is not.

A payload here failing means either the renderer is wrong or a theorem is
vacuous, and both are worth knowing.

## WHAT REPLACED WHAT

`formality-html/test/Test.lean` was three lines:

    import Html
    open Html
    def main : IO Unit := IO.println "stub"

and the package's `lake build` reported "Build completed successfully (18
jobs)" the whole time, because a stub is a valid program. **A check you have
never seen fail is not yet a check**, and a check that asserts nothing has
never been able to fail at all. That is another instance of the pattern
CLAUDE.md warns about, found in the package whose own `Theory.lean` documents
three earlier ones.
-/

namespace Html.Test
open Check
open Html
open Html.H

/-! ## The payloads

Drawn from the OWASP XSS filter-evasion list and from the classic breakout
shapes. Each is checked in the context where it is actually dangerous -- a text
node, an attribute value, a URL -- because a payload neutralised in one context
can be live in another, which is the entire reason `Html.Core` has five types
rather than one escape function. -/

/-- Payloads that must never survive into a TEXT context as markup. -/
def textPayloads : List String :=
  [ "<script>alert(1)</script>"
  , "</textarea><script>alert(1)</script>"
  , "</title></style></script><img src=x onerror=alert(1)>"
  , "<img src=x onerror=alert(1)>"
  , "<svg/onload=alert(1)>"
  , "<iframe src=javascript:alert(1)>"
  , "<body onload=alert(1)>"
  , "\"><script>alert(1)</script>"
  , "'><script>alert(1)</script>"
  , "<<SCRIPT>alert(1);//<</SCRIPT>"
  , "<scr<script>ipt>alert(1)</scr</script>ipt>"
  , "&lt;script&gt;alert(1)&lt;/script&gt;"
  , "&#60;script&#62;alert(1)"
  , "<!--<script>alert(1)</script>-->"
  , "<style>@import'javascript:alert(1)';</style>"
  ]

/-- Payloads aimed at breaking OUT of a quoted attribute value. -/
def attrPayloads : List String :=
  [ "\" onmouseover=\"alert(1)"
  , "' onmouseover='alert(1)"
  , "\"><img src=x onerror=alert(1)>"
  , "x\" onload=\"alert(1)"
  , "javascript:alert(1)"
  , "x&quot; onerror=&quot;alert(1)"
  ]

/-! ## Text context -/

def textSuite : CheckM Unit := do
  for p in textPayloads do
    let out := render (txt p)
    -- The headline property, checked empirically for each payload: no `<` and
    -- no `>` survive at all. Not "no <script>" -- no angle bracket.
    check s!"text: no open-angle survives [{p}]" (!out.toList.any (· == '<')) out
    check s!"text: no close-angle survives [{p}]" (!out.toList.any (· == '>')) out
    -- And the literal string that would make it a tag is absent.
    check s!"text: no script tag [{p}]" ((out.splitOn "<script").length == 1) out
  -- Escaping is single-pass: a literal ampersand becomes exactly one entity,
  -- never a double-escape, and an entity in the INPUT does not survive decoded.
  checkEq "text: bare ampersand" (render (txt "a & b")) "a &amp; b"
  checkEq "text: entity in input is escaped, not passed through"
    (render (txt "&lt;")) "&amp;lt;"
  checkEq "text: angle brackets" (render (txt "<>")) "&lt;&gt;"
  checkEq "text: empty" (render (txt "")) ""

/-! ## Attribute context -/

def attrSuite : CheckM Unit := do
  for p in attrPayloads do
    let out := render (div [klass p] [])
    -- The only double quotes in the output are the two the renderer wrote.
    check s!"attr: no bare double-quote survives [{p}]"
      ((out.toList.countP (· == '"')) == 2) out
    check s!"attr: no bare single-quote survives [{p}]"
      (!out.toList.any (· == '\'')) out
    -- The angle-bracket check belongs on the VALUE, not on `out`: `out` is a
    -- whole element and legitimately contains the `<` of its own `<div>` tag.
    -- Checking the wrong string here is how a security suite ends up asserting
    -- something impossible and getting "fixed" by weakening it -- so the
    -- assertion moved to the escaper's output, where the property actually is.
    check s!"attr: value contributes no open-angle [{p}]"
      (!(escapeAttr p).toList.any (· == '<')) (escapeAttr p)
    check s!"attr: the element's open-angle count is the author's [{p}]"
      (countLt out == angleBudget (div [klass p] [])) out
  checkEq "attr: double quote becomes an entity"
    (render (div [klass "\""] [])) "<div class=\"&quot;\"></div>"
  checkEq "attr: single quote becomes a NUMERIC entity"
    (render (div [klass "'"] [])) "<div class=\"&#39;\"></div>"
  -- A boolean attribute is present or absent, never ="false" (which HTML reads
  -- as TRUE -- the bug `Attr.bool` exists to make unrepresentable).
  checkEq "attr: bool true renders bare"
    (render (input [H.required])) "<input required>"
  checkEq "attr: bool false renders NOTHING"
    (render (input [H.flag "required" false])) "<input>"

/-! ## URL context -- where escaping is irrelevant and the scheme is everything -/

def urlSuite : CheckM Unit := do
  -- The scheme-relative attack the predecessor's `url_scheme` could not
  -- exclude. `toString_no_scheme_relative` now proves this for all inputs;
  -- these pin the specific strings.
  checkEq "url: double slash collapses" (Url.path "//evil.com").toString "/evil.com"
  checkEq "url: triple slash collapses" (Url.path "///evil.com").toString "/evil.com"
  checkEq "url: leading slash" (Url.path "/evil.com").toString "/evil.com"
  checkEq "url: interior double slash" (Url.path "a//b").toString "/a/b"
  checkEq "url: trailing slash dropped" (Url.path "a/").toString "/a"
  checkEq "url: empty path" (Url.path "").toString "/"
  checkEq "url: only slashes" (Url.path "///").toString "/"
  -- A `javascript:` string cannot name a scheme because `:` is encoded.
  checkEq "url: colon is encoded, so a path cannot become a scheme"
    (Url.path "javascript:alert(1)").toString "/javascript%3Aalert%281%29"
  checkEq "url: https" (Url.https "example.com" "a/b").toString
    "https://example.com/a/b"
  checkEq "url: https bare host" (Url.https "example.com").toString
    "https://example.com"
  checkEq "url: mailto" (Url.mailto "a@b.c").toString "mailto:a%40b.c"
  -- The 2026-10-11 additions: a query and a port on `https`, and cleartext to
  -- loopback only. The shape a presigned S3 GET has.
  checkEq "url: https with port and query"
    (Url.https "s3.example.com" "bucket/listings/7/a1" [("X-Amz-Credential", "AK/20261011/us-east-1/s3/aws4_request")] (some 8443)).toString
    "https://s3.example.com:8443/bucket/listings/7/a1?X-Amz-Credential=AK%2F20261011%2Fus-east-1%2Fs3%2Faws4_request"
  checkEq "url: a host cannot smuggle userinfo or a port"
    (Url.https "bank.example@evil.example:99").toString
    "https://bank.example%40evil.example%3A99"
  checkEq "url: http only to loopback, path and query encoded"
    (Url.httpLoopback 24600 "b/k" [("a", "1&2")]).toString
    "http://127.0.0.1:24600/b/k?a=1%262"
  checkEq "url: http loopback with no path"
    (Url.httpLoopback 80).toString "http://127.0.0.1:80"
  -- Query strings.
  checkEq "url: query" (Url.path "s" [("q", "a b")]).toString "/s?q=a%20b"
  checkEq "url: query ampersand is encoded in the VALUE"
    (Url.path "s" [("q", "a&b")]).toString "/s?q=a%26b"
  -- Non-ASCII encodes as UTF-8 bytes (RFC 3986 section 2.5).
  checkEq "url: non-ascii is utf-8 percent-encoded"
    (Url.path "æ").toString "/%C3%A6"
  -- And the whole thing still gets attribute-escaped on the way into a page.
  checkEq "url: in an href, the ampersand becomes an entity"
    (render (H.a (Url.path "s" [("a", "1"), ("b", "2")]) [] [txt "x"]))
    "<a href=\"/s?a=1&amp;b=2\">x</a>"

/-! ## Structure -- the void-element and budget guarantees, observed -/

def structureSuite : CheckM Unit := do
  checkEq "void: br has no closing tag" (render br) "<br>"
  checkEq "void: hr has no closing tag" (render hr) "<hr>"
  checkEq "void: img" (render (img (Url.path "a.png") "alt text"))
    "<img src=\"/a.png\" alt=\"alt text\">"
  checkEq "element: empty still closes" (render (div [] [])) "<div></div>"
  checkEq "element: nesting"
    (render (div [] [span [] [txt "x"]])) "<div><span>x</span></div>"
  checkEq "seq concatenates" (render (frag [txt "a", txt "b"])) "ab"
  checkEq "seq empty" (render empty) ""
  checkEq "when true" (render (H.when true (txt "x"))) "x"
  checkEq "when false" (render (H.when false (txt "x"))) ""
  checkEq "each" (render (H.each [1, 2, 3] (fun n => txt (toString n)))) "123"
  checkEq "optional none"
    (render (H.optional (none : Option Nat) (fun _ => txt "x"))) ""
  checkEq "optional some"
    (render (H.optional (some 1) (fun n => txt (toString n)))) "1"
  checkEq "attributes render in order"
    (render (div [klass "a", id_ "b"] [])) "<div class=\"a\" id=\"b\"></div>"
  checkEq "doctype" (renderDocument (div [] [])) "<!DOCTYPE html>\n<div></div>"
  -- The counting theorem, observed on a concrete document.
  let doc := div [klass "<>"] [txt "<script>", br, span [] [txt "&"]]
  checkEq "angle budget equals actual open-angle count"
    (countLt (render doc)) (angleBudget doc)
  -- Raw text elements: the body is the constant, verbatim, and the only `<`
  -- are the element's own (the bypasses are compile errors in
  -- `Html.Unrepresentable`).
  let sc := H.script (.ofLit "document.forms[0].submit()")
  checkEq "an inline script renders verbatim"
    (render sc) "<script>document.forms[0].submit()</script>"
  checkEq "an external script has an empty body"
    (render (H.scriptSrc (.path "a.js"))) "<script src=\"/a.js\"></script>"
  checkEq "a LocalPath is a URL value, rendered as itself"
    (render (H.form [H.action (.localPath ⟨"/logout?x=1", by decide⟩)] []))
    "<form action=\"/logout?x=1\"></form>"
  checkEq "a raw text element's angle budget is its two tags"
    (countLt (render sc)) (angleBudget sc)
  -- A runtime attribute name is classified as browsers read it.
  check "mk?: onclick is a handler" ((AttrName.mk? "onclick").map (·.1) == some .script) ""
  check "mk?: OnClick is a handler" ((AttrName.mk? "OnClick").map (·.1) == some .script) ""
  check "mk?: HREF is a URL" ((AttrName.mk? "HREF").map (·.1) == some .url) ""
  check "mk?: data-href is text" ((AttrName.mk? "data-href").map (·.1) == some .text) ""

/-! ## Time -/

/-! ## `Html.Document`: the shell every page renders through -/

def documentSuite : CheckM Unit := do
  let d : Document :=
    { masthead := { service := "Parfit <Labs>", host := "auth.example" }
      title := "Confirm </title><script>"
      body := [p [] [txt "hi"]] }
  let out := d.render
  check "a document carries the viewport"
    ((out.splitOn "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">").length == 2) out
  check "the title cannot leave <title>"
    ((out.splitOn "</title>").length == 2) out
  check "the masthead names the host" ((out.splitOn "<code>auth.example</code>").length == 2) out
  check "the masthead's service is escaped" ((out.splitOn "Parfit &lt;Labs&gt;").length == 2) out
  -- The stylesheet read back OUT of the page is `Shell.style.css`, byte for byte:
  -- what a CSP hash must cover.
  let inPage := ((out.splitOn "<style>").getD 1 "").splitOn "</style>" |>.headD ""
  checkEq "the page's stylesheet is the shell's, verbatim" inPage Shell.style.css
  check "one stylesheet" ((out.splitOn "<style>").length == 2) out
  -- Every `Shell.Class` names a selector the sheet defines: a renamed
  -- selector without its constructor fails here.
  for c in [Shell.Class.card, .warn, .actions, .muted, .status] do
    check s!"class .{c.name} is styled" ((Shell.style.css.splitOn ("." ++ c.name ++ "{")).length > 1) c.name
  checkEq "rows render as a description list"
    (render (Shell.rows [("Client", [txt "x"])])) "<dl><div><dt>Client</dt><dd>x</dd></div></dl>"
  -- Many sheets as one: the bytes are the parts', in order (a `++` chain's
  -- association), and the element carries them verbatim.
  -- A sheet may use the child combinator (`>`): it is data in a raw text
  -- element, and the renderer passes it through. The old text door, which went
  -- through `escapeText`, wrote `&gt;` — a silently-dropped child selector
  -- (2026-10-13) and the reason the alphabet had to widen.
  checkEq "a style may use a child combinator"
    (render (H.style (.ofLit "details>summary{font-weight:600}")))
    "<style>details>summary{font-weight:600}</style>"
  let many := StaticStyle.join [.ofLit "a{color:red}", .ofLit "b{color:blue}"]
  checkEq "join: the parts' bytes, in order" many.css "a{color:red}b{color:blue}"
  checkEq "join: rendered verbatim"
    (render (H.style many)) "<style>a{color:red}b{color:blue}</style>"
  checkEq "join: the empty list is the empty sheet" (StaticStyle.join []).css ""

def timeSuite : CheckM Unit := do
  checkEq "iso: the epoch" (Time.isoUtc 0) "1970-01-01T00:00:00Z"
  checkEq "iso: a known instant" (Time.isoUtc 1000000000) "2001-09-09T01:46:40Z"
  checkEq "iso: a leap day" (Time.isoUtc 951782400) "2000-02-29T00:00:00Z"
  checkEq "iso: end of a year" (Time.isoUtc 1009843199) "2001-12-31T23:59:59Z"
  checkEq "leap: 2000 is a leap year" (Time.isLeap 2000) true
  checkEq "leap: 1900 is NOT" (Time.isLeap 1900) false
  checkEq "leap: 2024 is" (Time.isLeap 2024) true
  checkEq "relative: now" (Time.relativeTime 100 100) "just now"
  checkEq "relative: under a minute" (Time.relativeTime 159 100) "just now"
  checkEq "relative: one minute" (Time.relativeTime 160 100) "1 minute ago"
  checkEq "relative: minutes" (Time.relativeTime 400 100) "5 minutes ago"
  checkEq "relative: one hour" (Time.relativeTime 3700 100) "1 hour ago"
  checkEq "relative: hours" (Time.relativeTime 11000 100) "3 hours ago"
  checkEq "relative: one day" (Time.relativeTime 86500 100) "1 day ago"
  checkEq "relative: days" (Time.relativeTime 300000 100) "3 days ago"
  -- Clock skew: a future timestamp must not underflow into a huge number.
  checkEq "relative: a FUTURE timestamp reads as now"
    (Time.relativeTime 100 5000) "just now"

/-! ## Runtime name validation

`TagName.mk?` / `AttrName.mk?` are the `Option`-returning route for a genuinely
dynamic name. Nothing in a normal page should use them, but they exist, so what
they reject is worth pinning. -/

def nameSuite : CheckM Unit := do
  check "mk?: accepts a plain name" (TagName.mk? "div").isSome ""
  check "mk?: rejects a space" (TagName.mk? "di v").isNone ""
  check "mk?: rejects empty" (TagName.mk? "").isNone ""
  check "mk?: rejects a leading digit" (TagName.mk? "1div").isNone ""
  check "mk?: rejects a leading hyphen" (TagName.mk? "-div").isNone ""
  check "mk?: rejects an open-angle" (TagName.mk? "di<v").isNone ""
  check "mk?: rejects a hyphen in a TAG name" (TagName.mk? "my-tag").isNone ""
  check "mk?: ACCEPTS a hyphen in an ATTR name" (AttrName.mk? "data-x").isSome ""
  check "mk?: rejects a quote" (AttrName.mk? "a\"b").isNone ""
  check "mk?: rejects an equals sign" (AttrName.mk? "onload=x").isNone ""
  -- ElementTag computes voidness from the WHATWG list, not from the caller.
  checkEq "elementTag: br is void" ((ElementTag.mk? "br").map (·.void)) (some true)
  checkEq "elementTag: div is not" ((ElementTag.mk? "div").map (·.void)) (some false)
  checkEq "elementTag: BR is void, as browsers read it" ((ElementTag.mk? "BR").map (·.void)) (some true)
  checkEq "elementTag: Script is raw text" ((ElementTag.mk? "Script").map (·.rawText)) (some true)
  checkEq "elementTag: textarea is NOT raw text (it decodes entities)"
    ((ElementTag.mk? "textarea").map (·.rawText)) (some false)

end Html.Test
