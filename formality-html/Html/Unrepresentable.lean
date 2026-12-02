-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Html.Dsl

/-
# `Html.Unrepresentable` — the bypasses that must not compile

`Html.Core` claims several defects have NO INHABITANT: the claim is that a
term does not elaborate, so the evidence is an elaboration failure, pinned
here by `#guard_msgs` with the exact error. A `#guard_msgs` block fails the
build both when the term starts compiling (the error vanishes) and when it
fails for a different reason (the message changes), so each block below is a
check that can fail — and each was seen to, by deleting the obligation it
pins (`tool/mutations.sh`, X1-X5).

Until 2026-11-14, `Html.Core`'s void-element note said the
`element brTag [] [child]` failure was "confirmed by a compile-failure check in
the test suite". There was none: that claim is pinned here too.
-/

namespace Html.Unrepresentable
open Html Html.H

/-! ## Attribute names of the wrong kind -/

-- An event handler from data: no door.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "onclick" = AttrKind.text
is false
-/
#guard_msgs in
example (s : String) : Attr := attr "onclick" s

-- A URL-valued name with a `String`: the door is `urlAttr`, which takes a `Url`.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "href" = AttrKind.text
is false
-/
#guard_msgs in
example : Attr := attr "href" "javascript:alert(1)"

-- The same, in upper case: browsers read `HREF` as `href`, and so does `attrKind`.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "HREF" = AttrKind.text
is false
-/
#guard_msgs in
example : Attr := attr "HREF" "javascript:alert(1)"

-- An inline style from data.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "style" = AttrKind.text
is false
-/
#guard_msgs in
example (s : String) : Attr := attr "style" s

-- A document in an attribute.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "srcdoc" = AttrKind.text
is false
-/
#guard_msgs in
example (s : String) : Attr := attr "srcdoc" s

-- SVG's `<set attributeName="href" to="javascript:…">`.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "attributeName" = AttrKind.text
is false
-/
#guard_msgs in
example : Attr := attr "attributeName" "href"

-- A handler as a boolean attribute.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "onload" = AttrKind.text
is false
-/
#guard_msgs in
example : Attr := flag "onload"

-- A handler through the URL door (a `Url` is not JavaScript-safe either:
-- `onclick="/a"` is a regular expression literal).
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: Tactic `decide` proved that the proposition
  attrKind "onclick" = AttrKind.url
is false
-/
#guard_msgs in
example : Attr := urlAttr "onclick" (.path "a")

-- The anonymous constructor must supply the kind proof, so it cannot lie.
/--
error: Tactic `decide` proved that the proposition
  attrKind "onclick" = AttrKind.text
is false
-/
#guard_msgs in
example (s : String) : Attr := .str ⟨"onclick", by decide, by decide⟩ s

/-! ## Raw text elements -/

-- Text in a `<script>`: escaped, and run anyway.
/--
error: could not synthesize default value for parameter 'hr' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "script" ⋯).rawText = false
is false
-/
#guard_msgs in
example (s : String) : Html := el "script" [] [txt s]

-- In upper case.
/--
error: could not synthesize default value for parameter 'hr' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "SCRIPT" ⋯).rawText = false
is false
-/
#guard_msgs in
example (s : String) : Html := el "SCRIPT" [] [txt s]

-- A stylesheet from data.
/--
error: could not synthesize default value for parameter 'hr' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "style" ⋯).rawText = false
is false
-/
#guard_msgs in
example (s : String) : Html := el "style" [] [txt s]

-- Even with no children: a `<script src>` is `H.scriptSrc`, so every script on
-- a page is one of two greppable doors.
/--
error: could not synthesize default value for parameter 'hr' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "script" ⋯).rawText = false
is false
-/
#guard_msgs in
example : Html := el "script" [src (.path "a.js")] []

/-! ## Void elements (the check `Html.Core` claimed and did not have) -/

/--
error: could not synthesize default value for parameter 'hv' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "br" ⋯).void = false
is false
-/
#guard_msgs in
example : Html := el "br" [] [txt "child"]

/--
error: could not synthesize default value for parameter 'hv' using tactics
---
error: Tactic `decide` proved that the proposition
  (ElementTag.ofLit "BR" ⋯).void = false
is false
-/
#guard_msgs in
example : Html := el "BR" [] [txt "child"]

/-! ## What still compiles

The doors, so a regression that made everything a compile error would show up
too. -/

example (s : String) : Attr := attr "data-x" s
example (s : String) : Attr := attr "class" s
example (s : String) : Attr := attr "aria-label" s
example : Attr := urlAttr "formaction" (.path "a")
example : Html := scriptSrc (.path "a.js")
example : Html := script (.ofLit "go()")
example : Html := style (.ofLit "a{color:red}")
-- The child combinator, since 2026-11-23: it is data in a raw
-- text element, and `>` used to be refused for no structural reason. The
-- alphabet still refuses `<` (`StaticStyle.no_lt`; mutation S2-prime).
example : Html := style (.ofLit "details>summary{font-weight:600}")
example : Html := el "textarea" [] [txt "</textarea><script>"]

end Html.Unrepresentable
