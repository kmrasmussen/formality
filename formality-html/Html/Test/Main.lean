-- SPDX-FileCopyrightText: 2026 The Formality Project authors
-- SPDX-License-Identifier: Apache-2.0

module

public import Html.Test.Xss
public import Html.Test.Site
public import Check

public section
@[expose] section

/-
# `Html.Test.Main` -- the test executable

Uses `Check.main`, which runs `Check.selfCheck` FIRST and aborts with exit code
2 if the harness cannot detect seven deliberately-failing assertions. That is
the negative control: without it, "all suites passed" is indistinguishable from
"the runner silently did nothing", which is the default outcome of a harness
nobody broke on purpose.

## NOTE ON THE MODULE NAME

This is `Html.Test.Main`, not `Test`. Seven packages in this tree declare a
root module literally named `Test`, and on a shared `LEAN_PATH` one silently
shadows another -- a failure that has taken a build down with an error naming
nothing. Everything this package ships lives under the `Html.` root for that
reason.
-/

open Check
open Html.Test

def main : IO UInt32 :=
  Check.main "formality-html"
    [ ("escaping: text context", textSuite)
    , ("escaping: attribute context", attrSuite)
    , ("urls: scheme and structure", urlSuite)
    , ("document structure", structureSuite)
    , ("documents and the shell", documentSuite)
    , ("time formatting", timeSuite)
    , ("runtime name validation", nameSuite)
    , ("site documents, assets and the theme switch", siteSuite)
    ]
