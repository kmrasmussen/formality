-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

import Html.Typed

/-!
# `Html.UnrepresentableCategory` — the nestings that must not typecheck

`Html.Typed` claims the content model is a TYPE. The evidence is that a term
does not elaborate, pinned here by `#guard_msgs` with the exact error, in the
same shape as `Html.Unrepresentable`: a block fails the build when the term
starts compiling (a loosened `catTable`/`childTable` or a widened
`Category.le`) and when it fails for a different reason.
-/

namespace Html.UnrepresentableCategory
open Html Html.N

-- A `div` inside a `p`: the browser closes the `p` before the `div` starts.
/--
error: Application type mismatch: The argument
  div [] []
has type
  Node Category.flow
but is expected to have type
  Node Category.phrasing
in the application
  List.cons (div [] [])
-/
#guard_msgs in
example : Node .flow := p [] [div [] []]

-- A `tr` with no row group: the browser inserts a `tbody`.
/--
error: Application type mismatch: The argument
  tr [] []
has type
  Node Category.row
but is expected to have type
  Node Category.tableChild
in the application
  List.cons (tr [] [])
-/
#guard_msgs in
example : Node .flow := table [] [tr [] []]

-- A `div` in a list.
/--
error: Application type mismatch: The argument
  div [] []
has type
  Node Category.flow
but is expected to have type
  Node Category.listItem
in the application
  List.cons (div [] [])
-/
#guard_msgs in
example : Node .flow := ul [] [div [] []]

-- A cell with no row.
/--
error: Application type mismatch: The argument
  td [] []
has type
  Node Category.cell
but is expected to have type
  Node Category.flow
in the application
  List.cons (td [] [])
-/
#guard_msgs in
example : Node .flow := div [] [td [] []]

-- Markup inside `noscript`: mXSS (under scripting its children are raw text).
/--
error: Tactic `decide` proved that the proposition
  childCatOf (asciiLower "noscript") = some Category.phrasing
is false
-/
#guard_msgs in
example : Node .phrasing := el "noscript" [] [txt "x"] (by decide) (by decide)

-- A list item in a description list.
/--
error: Application type mismatch: The argument
  li [] []
has type
  Node Category.listItem
but is expected to have type
  Node Category.term
in the application
  List.cons (li [] [])
-/
#guard_msgs in
example : Node .flow := dl [] [li [] []]

-- The positive controls: the same shapes, correctly nested, compile.
example : Node .flow := div [] [p [] [txt "x"], span [] [txt ("y" ++ "z")]]
example : Node .flow := div [] [ul [] [li [] [div [] []]]]
example : Node .flow := table [] [tbody [] [tr [] [td [] [p [] [txt "x"]]]]]
example : Node .htmlChild :=
  body [] [p [] [txt "x"], p [] [a (.path "/" []) [] [txt "y"]]]
example : Node .flow := p [] [txt "a", strong [] [txt "b"]]
example : Node .flow := dl [] [dt [] [txt "a"], dd [] [txt "b"]]
example : Node .flow := table [] [caption [] [txt "c"], tbody [] [tr [] [th [] []]]]
example : Node .phrasing := select [] [option [] "a", optgroup [] [option [] "b"]]
example : Node .flow := form [] [textarea [] "hello"]
example : Node .metadata := title "t"

end Html.UnrepresentableCategory
